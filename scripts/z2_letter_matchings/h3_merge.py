"""Merge the H3 pieces written by h3_two_regular.py.

  python3 -I -B scripts/z2_letter_matchings/h3_merge.py

Reads OUTDIR/pieces/*.summary.json and *.jsonl; checks that every record index of every
graph appears exactly once (against the counts in the pickle); writes under OUTDIR:
h3_two_regular.jsonl, h3_summary.json, h3_counter.txt, h3_quotient_counter.txt,
h3_two_regular.out (copy of stdout).  Counters use method A values; disagreements are
counted separately.
"""
import glob
import json
import os
import pickle
import re
import sys
from collections import Counter, defaultdict

PKL = "/Users/antoniomachuca/conway_scratch/z2_kdeg2_20261023/q0_ctl.pkl"
OUTDIR = "/Users/antoniomachuca/conway_scratch/letter_matchings_p47/h3"
PIECES = os.path.join(OUTDIR, "pieces")
GRAPHS = ["BvLS", "Gamma'", "Gamma3", "Gamma4", "Paley9"]
ANTI = ("Vpq-Vppqq", "Vpqq-Vppq")


def ef_key(s):
    return tuple(int(v) for v in s.split(","))


def main():
    out = []

    def emit(s):
        out.append(s)

    data = pickle.load(open(PKL, "rb"))
    expect = Counter(c["graph"] for c in data)
    sums = []
    for fn in sorted(glob.glob(os.path.join(PIECES, "*.summary.json"))):
        with open(fn) as fh:
            sums.append(json.load(fh))
    lines = []
    for fn in sorted(glob.glob(os.path.join(PIECES, "*.jsonl"))):
        with open(fn) as fh:
            for ln in fh:
                if ln.strip():
                    lines.append(json.loads(ln))

    problems = []
    cover = defaultdict(Counter)
    for s in sums:
        for r in s["records"]:
            cover[s["graph"]][r["idx"]] += 1
    for g in GRAPHS:
        n = expect.get(g, 0)
        dup = sorted(i for i, c in cover[g].items() if c > 1)
        missing = [i for i in range(n) if cover[g][i] == 0]
        extra = sorted(i for i in cover[g] if not (0 <= i < n))
        if dup or missing or extra:
            problems.append(f"{g}: duplicates {dup} missing {missing} extra {extra}")

    stats = {g: Counter() for g in GRAPHS}
    dis_fields = {g: Counter() for g in GRAPHS}
    fail_kinds = Counter()
    for s in sums:
        st = stats[s["graph"]]
        for r in s["records"]:
            st["records"] += 1
            st["bases_A"] += r["bases_A"]
            st["bases_B"] += r["bases_B"]
            st["skipped_A"] += r["skipped_A"]
            st["skipped_B"] += r["skipped_B"]
            st["bases_mismatch_records"] += 0 if r["bases_equal"] else 1
            st["record_errors_A"] += 1 if r["err_A"] else 0
            st["record_errors_B"] += 1 if r["err_B"] else 0
            st["record_asserts_A"] += len(r["fails_A"])
            st["record_asserts_B"] += len(r["fails_B"])
            st["base_asserts_A"] += r["base_fails_A"]
            st["base_asserts_B"] += r["base_fails_B"]
            st["base_errors_A"] += r["base_errors_A"]
            st["base_errors_B"] += r["base_errors_B"]
            st["disagree_bases"] += r["n_disagree"]
    for L in lines:
        g = L["graph"]
        for fld in L.get("AB_diff", []):
            dis_fields[g][fld] += 1
        if "only" in L:
            dis_fields[g]["only_in_" + L["only"]] += 1
        rA = L.get("A")
        if rA and "fails" in rA:
            for msg in rA["fails"]:
                fail_kinds[re.sub(r"\d+", "#", msg)] += 1

    c1, c2 = Counter(), Counter()
    for L in lines:
        rA = L.get("A")
        if not rA or "error" in rA:
            continue
        g = L["graph"]
        kE, kF = rA["kappa_e"], rA["kappa_f"]
        for name, val in rA["pairs"].items():
            ok, lengths, within, inv = val
            if name in ANTI:
                invs = str(inv[0]) if inv else "NA"
            else:
                invs = "-"
            c1[(g, kE, kF, name, str(lengths), invs)] += 1
        Q = rA["Q"]
        if Q.get("Vpq") and Q.get("Vpqq"):
            c2[(g, kE, rA["n_e"], Q["Vpq"][1], Q["Vpqq"][1], Q["Vpq"][2])] += 1
        else:
            c2[(g, kE, rA["n_e"], "NA", "NA", "NA")] += 1

    order = {g: i for i, g in enumerate(GRAPHS)}
    lines.sort(key=lambda L: (order.get(L["graph"], 99), L["idx"], ef_key(L["ef"])))
    with open(os.path.join(OUTDIR, "h3_two_regular.jsonl"), "w") as fh:
        for L in lines:
            fh.write(json.dumps(L, sort_keys=True) + "\n")

    def dump_counter(path, counter):
        keyed = sorted(counter.items(), key=lambda kv: tuple(str(x) for x in kv[0]))
        with open(path, "w") as fh:
            for key, cnt in keyed:
                fh.write(" | ".join(str(x) for x in key) + "\t" + str(cnt) + "\n")

    dump_counter(os.path.join(OUTDIR, "h3_counter.txt"), c1)
    dump_counter(os.path.join(OUTDIR, "h3_quotient_counter.txt"), c2)

    summary = {
        "pieces_summaries": len(sums), "jsonl_lines": len(lines),
        "coverage_problems": problems,
        "per_graph": {g: dict(stats[g]) for g in GRAPHS},
        "disagreement_fields": {g: dict(dis_fields[g]) for g in GRAPHS},
        "assert_message_kinds": fail_kinds.most_common(),
        "counter1_keys": len(c1), "counter2_keys": len(c2),
    }
    with open(os.path.join(OUTDIR, "h3_summary.json"), "w") as fh:
        json.dump(summary, fh, indent=1, sort_keys=True)

    emit(f"H3 merge: {len(sums)} piece summaries, {len(lines)} JSONL lines")
    emit("coverage problems: " + ("none" if not problems else "; ".join(problems)))
    for g in GRAPHS:
        st = stats[g]
        emit(f"{g}: records={st['records']} K_bases A={st['bases_A']} B={st['bases_B']} "
             f"skipped A={st['skipped_A']} B={st['skipped_B']} "
             f"base_asserts A={st['base_asserts_A']} B={st['base_asserts_B']} "
             f"record_asserts A={st['record_asserts_A']} B={st['record_asserts_B']}")
        emit(f"   errors A={st['base_errors_A'] + st['record_errors_A']} "
             f"B={st['base_errors_B'] + st['record_errors_B']} "
             f"disagree_bases={st['disagree_bases']} "
             f"base_set_mismatch_records={st['bases_mismatch_records']} "
             f"fields={dict(dis_fields[g]) if dis_fields[g] else 'none'}")
    emit("assert message kinds (method A, numbers replaced by #):")
    for msg, cnt in fail_kinds.most_common(12):
        emit(f"   {cnt:6d}  {msg}")
    emit(f"counter1 keys: {len(c1)} (h3_counter.txt); counter2 keys: {len(c2)} "
         f"(h3_quotient_counter.txt)")
    text = "\n".join(out) + "\n"
    print(text, end="")
    with open(os.path.join(OUTDIR, "h3_two_regular.out"), "w") as fh:
        fh.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())

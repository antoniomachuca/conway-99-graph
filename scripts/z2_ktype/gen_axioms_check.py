"""Generator for AxiomsKType.lean (Helper spec H5 / task task_16601974e416).
"""
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

FILES = [
    "Conway/Z2CnfCuts2.lean",
    "Conway/Z2KTypeDefs.lean",
]
for i in range(22):
    FILES.append(f"Conway/Z2KTypeChunks/C{i:02d}.lean")
FILES.append("Conway/Z2KType.lean")

EXPECTED_COUNTS = {
    "Conway/Z2CnfCuts2.lean": 20,
    "Conway/Z2KTypeDefs.lean": 36,
    "Conway/Z2KType.lean": 7,
}
for i in range(16):
    EXPECTED_COUNTS[f"Conway/Z2KTypeChunks/C{i:02d}.lean"] = 16
for i in range(16, 22):
    EXPECTED_COUNTS[f"Conway/Z2KTypeChunks/C{i:02d}.lean"] = 6


def extract_theorems(rel_path):
    full_path = os.path.join(ROOT, rel_path)
    theorems = []
    ns_stack = []
    sec_stack = []

    with open(full_path, "r", encoding="utf-8") as f:
        for line in f:
            line_str = line.rstrip("\n")
            # match namespace
            m_ns = re.match(r"^namespace\s+([A-Za-z0-9_]+)", line_str)
            if m_ns:
                ns_stack.append(m_ns.group(1))
                continue
            # match section
            m_sec = re.match(r"^section(?:\s+([A-Za-z0-9_]+))?", line_str)
            if m_sec:
                sec_name = m_sec.group(1) if m_sec.group(1) else ""
                sec_stack.append(sec_name)
                continue
            # match end
            m_end = re.match(r"^end(?:\s+([A-Za-z0-9_]+))?", line_str)
            if m_end:
                end_name = m_end.group(1)
                if sec_stack:
                    if end_name is None or end_name == sec_stack[-1] or sec_stack[-1] == "":
                        sec_stack.pop()
                        continue
                if ns_stack:
                    if end_name is None or end_name == ns_stack[-1]:
                        ns_stack.pop()
                        continue
            # match theorem NAME at column 0
            m_thm = re.match(r"^theorem\s+([A-Za-z0-9_]+)", line_str)
            if m_thm:
                name = m_thm.group(1)
                full_name = ".".join(ns_stack + [name])
                theorems.append(full_name)

    return theorems


def main():
    all_theorems = []
    for rel_path in FILES:
        thms = extract_theorems(rel_path)
        expected = EXPECTED_COUNTS[rel_path]
        assert len(thms) == expected, f"{rel_path}: got {len(thms)} theorems, expected {expected}"
        print(f"{rel_path}: {len(thms)} theorems")
        all_theorems.extend(thms)

    assert len(all_theorems) == 355, f"Total theorems {len(all_theorems)}, expected 355"
    assert len(set(all_theorems)) == len(all_theorems), "Duplicate theorem name found"
    print(f"Total theorems: {len(all_theorems)} (all unique)")

    out_lean = os.path.join(ROOT, "scripts/z2_ktype/AxiomsKType.lean")
    with open(out_lean, "w", encoding="utf-8") as f:
        f.write("import Conway.Z2KType\n\n")
        for thm in all_theorems:
            f.write(f"#print axioms {thm}\n")

    print(f"Successfully wrote {out_lean}")


if __name__ == "__main__":
    main()

# Reproduction Report: `#print axioms` for KType (Helper H5)

## 1. Wrapper Execution Metadata (scratch/b1_ktype/h5_axioms_01.json)
- returncode: 0
- peak_rss_bytes: 70342272
- elapsed_seconds: 4.062529792019632
- stop_reason: None

## 2. File Checksums
- sha256(AxiomsKType.lean): f79735eb91098a97f6476995c016167432f861c9e7ec40b9fa00b6c40d275f44
- sha256(axioms_raw.txt): cc3c6d4d1199185c1028004e129786feba1fbfac164fdf7db8824318047a2ec9

## 3. Section 3 Tally
Total declaration lines checked: 355
- `[]`: 8
- `[propext]`: 302
- `[Quot.sound]`: 0
- `[propext, Quot.sound]`: 45
- other: 0

No occurrences of `sorryAx`, `Classical.choice`, or project-specific axioms.

## 4. Key Declarations (Verbatim)
- `Cuts2.cutAll_eval`:
  `'Matrix99.Z2Block.Cuts2.cutAll_eval' depends on axioms: [propext, Quot.sound]`
- `KType.kvec_mem`:
  `'Matrix99.Z2Block.KType.kvec_mem' depends on axioms: [propext, Quot.sound]`
- `KType.top_ok`:
  `'Matrix99.Z2Block.KType.top_ok' depends on axioms: [propext]`
- `KType.chunks_all`:
  `'Matrix99.Z2Block.KType.chunks_all' depends on axioms: [propext, Quot.sound]`
- `KType.kvec_good`:
  `'Matrix99.Z2Block.KType.kvec_good' depends on axioms: [propext, Quot.sound]`
- `KType.noInvolution_of_ktype_cnfs`:
  `'Matrix99.Z2Block.KType.noInvolution_of_ktype_cnfs' depends on axioms: [propext, Quot.sound]`

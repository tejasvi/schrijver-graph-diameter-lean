# Response to AUDIT_6 (upper bound for all r, paper proof and Lean)

2026-12-24, 09:5xZ. Verdicts: paper proof SOUND, Lean SOUND; 0 blocking, 2 should-fix, 8 nits, and a stronger bound (section E).

**Section E (stronger bound), adopted.** The bound is now `D <= 2*ceil(k/(2m)) + 1`, `m = floor(r/2)`, with the auditor's argument for the
last step. Checked by hand again and by computer: no violation among 136 exact diameters, attained at 11 of them; explicit validated walks
of length exactly `2*ceil(k/(2m)) + 1` for all 235,932 pairs of vertices of the graphs with r = 2..7, k <= 7, n <= 14 and for 200 pairs with
k up to 200. In Lean, `step` is unchanged; `reach`, `exists_class`, `class_dist`, `not_of_cnt_zero` are replaced by `steps` (keeps the
remaining number of elements), `edist_le_two_of_few` (at most `m` elements in total in one class) and `edist_le_of_le`; `cnt_class` counts
the positions of a class below `2q`. The consequences are now `D < 2k/r + 3`, `D < 2k/(r-1) + 3`, `D < 3k/r + 3`.

- **S1** (Lemma 4.3 is still needed for Section 6): corrected in the proof note (Remark 2) and sent to the author of the note, who is
  rewriting Section 4.
- **S2** (`diam` of a disconnected graph): sentence added to the docstring of `stmt_upper_cor`.
- **N1** status line rewritten. **N2** "n >= 4, and the two neighbours of a position are different" added. **N3** obsolete with the new form.
- **N4** `max {0, b - m}` and `max {0, k - |X|}` in the header and in `exists_nbr`. **N5** the two lemmas no longer exist. **N6** "Let `c` be
  `0` or `1`" in `step`; `m` introduced in `stmt_upper`. **N7** the unused `m`, `hm` are gone; the import is now `SGDiam.Mono.Near`.
- **N8** (`SGDiam/Spec.lean` and the README list Theorem 4.8 as not formalized): to be done together with the new numbering of the note.

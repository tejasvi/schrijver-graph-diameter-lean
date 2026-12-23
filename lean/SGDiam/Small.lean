import SGDiam.Check
import SGDiam.Spec

/-!
# Kernel checks for the graphs `SG(2k+2,k)`, `k ≤ 12`

Each diameter is `diam_eq_of_check` applied to a `diamCheck` evaluated by `decide +kernel`; the lists are the
indices (into `sgMasks n k`) of one vertex from each rotation orbit, and `(s, l)` is a pair at distance equal to
the diameter. The two distances are `dist_eq_of_check`, from the breadth-first search at the first vertex.
These certificates (the lists, the pairs and the indices) were found by a separate script and are not trusted; the
kernel checks them.
-/

namespace SGDiam

open SGCrit

theorem diam_4_1 : (SG 4 1).diam = 1 :=
  diam_eq_of_check (D := 0) (reps := [0]) (s := 0) (l := 1) (by decide) (by decide +kernel)

theorem diam_6_2 : (SG 6 2).diam = 2 :=
  diam_eq_of_check (D := 1) (reps := [0, 1]) (s := 0) (l := 1) (by decide) (by decide +kernel)

theorem diam_8_3 : (SG 8 3).diam = 3 :=
  diam_eq_of_check (D := 2) (reps := [0, 1]) (s := 0) (l := 2) (by decide) (by decide +kernel)

theorem diam_10_4 : (SG 10 4).diam = 3 :=
  diam_eq_of_check (D := 2) (reps := [0, 1, 2]) (s := 0) (l := 2) (by decide) (by decide +kernel)

theorem diam_12_5 : (SG 12 5).diam = 4 :=
  diam_eq_of_check (D := 3) (reps := [0, 1, 2]) (s := 0) (l := 2) (by decide) (by decide +kernel)

theorem diam_14_6 : (SG 14 6).diam = 5 :=
  diam_eq_of_check (D := 4) (reps := [0, 1, 2, 3]) (s := 1) (l := 4) (by decide) (by decide +kernel)

theorem dist_u14_w14 : (SG 14 6).dist u14 w14 = 5 :=
  dist_eq_of_check (t := 4) (s := 1) (l := 31) (by decide) u14 w14 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem diam_16_7 : (SG 16 7).diam = 6 :=
  diam_eq_of_check (D := 5) (reps := [0, 1, 2, 3]) (s := 1) (l := 11) (by decide) (by decide +kernel)

theorem diam_18_8 : (SG 18 8).diam = 6 :=
  diam_eq_of_check (D := 5) (reps := [0, 1, 2, 3, 4]) (s := 1) (l := 4) (by decide) (by decide +kernel)

theorem diam_20_9 : (SG 20 9).diam = 7 :=
  diam_eq_of_check (D := 6) (reps := [0, 1, 2, 3, 4]) (s := 1) (l := 5) (by decide) (by decide +kernel)

theorem diam_22_10 : (SG 22 10).diam = 8 :=
  diam_eq_of_check (D := 7) (reps := [0, 1, 2, 3, 4, 5]) (s := 2) (l := 16) (by decide) (by decide +kernel)

theorem dist_u22_w22 : (SG 22 10).dist u22 w22 = 8 :=
  dist_eq_of_check (t := 7) (s := 2) (l := 16) (by decide) u22 w22 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem diam_24_11 : (SG 24 11).diam = 9 :=
  diam_eq_of_check (D := 8) (reps := [0, 1, 2, 3, 4, 5]) (s := 2) (l := 18) (by decide) (by decide +kernel)

theorem diam_26_12 : (SG 26 12).diam = 9 :=
  diam_eq_of_check (D := 8) (reps := [0, 1, 2, 3, 4, 5, 6]) (s := 2) (l := 7) (by decide) (by decide +kernel)

end SGDiam

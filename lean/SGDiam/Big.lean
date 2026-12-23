import SGDiam.Small

/-!
# Kernel checks for `SG(2k+3,k)`, `7 ≤ k ≤ 11` (204 to 650 vertices, 12 to 26 rotation orbits)

As in `SGDiam.Small`, the orbit representatives and the pairs were found by a separate script and are not
trusted; the kernel checks them.
-/

namespace SGDiam

open SGCrit

set_option maxHeartbeats 1000000 in
theorem diam_17_7 : (SG 17 7).diam = 5 :=
  diam_eq_of_check (D := 4) (reps := [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 17]) (s := 9) (l := 18) (by decide)
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem diam_19_8 : (SG 19 8).diam = 6 :=
  diam_eq_of_check (D := 5) (reps := [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 19, 20]) (s := 12) (l := 67)
    (by decide) (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem diam_21_9 : (SG 21 9).diam = 6 :=
  diam_eq_of_check (D := 5) (reps := [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 21, 22, 23, 30])
    (s := 11) (l := 22) (by decide) (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem diam_23_10 : (SG 23 10).diam = 6 :=
  diam_eq_of_check (D := 5)
    (reps := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 23, 24, 25, 26, 33])
    (s := 3) (l := 434) (by decide) (by decide +kernel)

set_option maxHeartbeats 1000000 in
theorem diam_25_11 : (SG 25 11).diam = 7 :=
  diam_eq_of_check (D := 6)
    (reps := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 25, 26, 27, 28, 29, 36, 37])
    (s := 14) (l := 397) (by decide) (by decide +kernel)

end SGDiam

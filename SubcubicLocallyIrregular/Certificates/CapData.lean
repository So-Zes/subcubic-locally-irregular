import Mathlib

/-!
# Responses of two closed branches

Each pair of child constraints at a point or triangle supplies a common parent count in both
ordinary colours. The tables record the count, the joining ports and the interior colours of the
triangle. See Section 6 of the paper.
-/

namespace SubcubicLocallyIrregular.CapCertificate

/-- The common parent count minus one for the two ordinary hues, indexed by node and child
constraints. -/
def degree : Array Nat := #[
  0, 0, 1, 0, 0, 0, 0, 1, 0, 0,
  1, 1, 0, 1, 0, 0, 0, 1, 2, 1,
  0, 0, 0, 1, 0, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- The two local child ports and their two remote partners for each parent hue and pair of
constraints. -/
def states : Array Nat := #[
  0, 0, 9070, 9070, 1020, 4050, 5040, 2010, 6040, 3010,
  907, 907, 9988, 9988, 1927, 4957, 5947, 2917, 6947, 3917,
  102, 405, 9172, 9475, 4455, 1122, 5142, 2415, 6455, 3122,
  504, 201, 9574, 9271, 1524, 4251, 2233, 5566, 3524, 6251,
  604, 301, 9674, 9371, 4655, 1322, 5342, 2615, 6655, 3322,
  0, 0, 9070, 9070, 4060, 1030, 2010, 2010, 3010, 3010,
  907, 907, 9977, 9977, 1938, 1928, 2917, 2937, 3917, 3928,
  406, 103, 9183, 9182, 4153, 1132, 2435, 2132, 6153, 3123,
  201, 203, 9271, 9273, 4253, 1223, 5241, 2211, 6241, 3211,
  301, 301, 9371, 9382, 1635, 1332, 5341, 2311, 6341, 3311]

/-- Internal edge hues of each triangle realizing the chosen response to its two children. -/
def triangleEdges : Array Nat := #[
  12, 9, 12, 9, 12, 1, 12, 25, 12, 25,
  12, 9, 12, 9, 2, 7, 12, 1, 12, 7,
  4, 9, 18, 15, 9, 1, 1, 1, 9, 9,
  4, 9, 4, 9, 9, 9, 8, 25, 8, 25,
  4, 25, 4, 15, 1, 1, 8, 25, 8, 25]

end SubcubicLocallyIrregular.CapCertificate

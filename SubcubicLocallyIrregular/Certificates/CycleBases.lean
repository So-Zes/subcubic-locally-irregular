import Mathlib

/-!
# Short chains and binary cycles

The one-site and two-site relations seed the calculation for ordinary cycles. Four repeating
binary relations and their closing ports handle a cycle with one pendant edge. See Section 6 of
the paper.
-/

namespace SubcubicLocallyIrregular.CycleCertificate

/-- End relations for one ordinary site between two external incidences. -/
def oneSite : Array Nat := #[
  1766668906446846579662853, 255008775752368554172421, 212921557229930532591539, 1766668906236979432588807, 1809253215176173079187893]

/-- End relations for an ordered pair of ordinary sites between two external incidences. -/
def twoSites : Array Nat := #[
  297925128971241232978352, 212921556668755459210608, 2115021491548449727790123, 298091150512469404742019, 2115021817712162807471528,
  212507317826838341385648, 212507313882744085303664, 2110905886037001088499243, 297510239059142518799747, 2110905886037049406881704,
  2072436374107132866031613, 1769614618955472875220863, 298090176475463459765182, 1944683446404870582778877, 2029852065693420698434559,
  297925128947675819142069, 212921556656047722786677, 2115021476838410239832507, 298091150277246916201351, 2115021816022906265926589,
  2115021655652610231471608, 1812198927649080545570174, 2115021491521567795723199, 2115021654805096145334779, 2115021817992759463611374]

/-- The relation for an incoming edge of an ordinary hue followed by a bare site in the two-colour
chain. -/
def binaryIncoming : Array Nat := #[
  598205195096066]

/-- The direct-edge relation in two hues and four consecutive powers obtained by adding bare
sites. -/
def binaryPowers : Array Nat := #[
  847180152441350, 1618898815574021, 246635022012464, 1868070938741800, 1973080060332550]

/-- A pair of closing ports for each of the four repeating binary chain relations. -/
def binaryEnds : Array Nat := #[
  20, 28, 20, 20]

end SubcubicLocallyIrregular.CycleCertificate

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import HodgeAtoms.Blueprint.Attr

public section

namespace HodgeAtoms

/-- If the image of a monic polynomial under a ring map to a field is `X ^ a`, the
degree of the polynomial is `a`. Pure algebra; no geometry. -/
theorem natDegree_eq_of_map_eq_X_pow {S K : Type*} [CommRing S] [Field K] (ev : S →+* K)
    {G : Polynomial S} (hG : G.Monic) (a : ℕ) (h : G.map ev = Polynomial.X ^ a) :
    G.natDegree = a := by
  have h1 : (G.map ev).natDegree = a := by rw [h, Polynomial.natDegree_X_pow]
  rwa [Polynomial.Monic.natDegree_map hG ev] at h1

/-- If the image of a monic polynomial under a ring map to a field is `(X - C c) ^ b`,
the degree of the polynomial is `b`. Pure algebra; no geometry. -/
theorem natDegree_eq_of_map_eq_X_sub_C_pow {S K : Type*} [CommRing S] [Field K] (ev : S →+* K)
    {F : Polynomial S} (hF : F.Monic) {c : K} (b : ℕ)
    (h : F.map ev = (Polynomial.X - Polynomial.C c) ^ b) :
    F.natDegree = b := by
  have hX : (Polynomial.X - Polynomial.C c : Polynomial K).natDegree = 1 := by
    rw [sub_eq_add_neg, ← Polynomial.C_neg]
    exact Polynomial.natDegree_X_add_C _
  have h1 : (F.map ev).natDegree = b := by
    rw [h, Polynomial.natDegree_pow, hX, mul_one]
  rwa [Polynomial.Monic.natDegree_map hF ev] at h1

end HodgeAtoms

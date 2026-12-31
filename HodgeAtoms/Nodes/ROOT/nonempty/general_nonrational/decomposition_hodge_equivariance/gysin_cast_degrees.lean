module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api

public noncomputable section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The integer-indexed oriented Gysin pushforward, transported along given identifications of
the source and target degrees, agrees with the natural-indexed one. -/
theorem complexOrientedGysinPushforward_cast_degrees
    (R : Type) [CommRing R]
    (nD nZ : ℕ) (D Z : Type) [TopologicalSpace D] [T2Space D]
    [ChartedSpace (Fin nD → ℝ) D] [CompactSpace D]
    [TopologicalSpace Z] [T2Space Z] [ChartedSpace (Fin nZ → ℝ) Z] [CompactSpace Z]
    (oD : TauCeti.HomologicalOrientation D (Fin nD → ℝ) nD)
    (oZ : TauCeti.HomologicalOrientation Z (Fin nZ → ℝ) nZ)
    (pi : TopCat.of D ⟶ TopCat.of Z)
    (m : ℕ) (hm : 0 ≤ (m : ℤ)) (ht : 0 ≤ (m : ℤ) - ((nD : ℤ) - (nZ : ℤ)))
    (a t : ℕ) (hin : a = (m : ℤ).toNat)
    (hout : ((m : ℤ) - ((nD : ℤ) - (nZ : ℤ))).toNat = t)
    (x : Cohomology R (TopCat.of D) a) :
    (eqToIso (congrArg (Cohomology R (TopCat.of Z)) hout)).toLinearEquiv
      ((@eqToHom (ModuleCat R) _ _ _ (dite_eq_left ht)).hom
        (complexOrientedGysinPushforward R nD nZ D Z oD oZ pi (m : ℤ)
          ((@eqToHom (ModuleCat R) _ _ _ (dite_eq_left hm).symm).hom
            ((eqToIso (congrArg (Cohomology R (TopCat.of D)) hin)).toLinearEquiv x)))) =
    complexOrientedGysinPushforwardNat R nD nZ D Z oD oZ pi a t (by omega) x := by
  subst a
  subst t
  rw [complexOrientedGysinPushforward_nonneg R nD nZ D Z oD oZ pi m hm ht]
  have hpairM : ∀ {M N : ModuleCat R} (h1 : M = N) (h2 : N = M) (v : N),
      (ModuleCat.Hom.hom (eqToHom h1)) ((ModuleCat.Hom.hom (eqToHom h2)) v) = v := by
    intro M N h1 h2 v
    cases h1
    cases h2
    rfl
  have hselfC : ∀ {M : ModuleCat R} (h : M = M) (v : M),
      (ConcreteCategory.hom (eqToHom h)) v = v := by
    intro M h v
    cases h
    rfl
  simp only [LinearMap.comp_apply, CategoryTheory.Iso.toLinearEquiv_apply,
    CategoryTheory.eqToIso.hom]
  rw [hpairM, hpairM, hselfC, hselfC]

end HodgeAtoms

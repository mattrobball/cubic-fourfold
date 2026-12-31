module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.canonical_poincare_pairing
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.canonical_poincare_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- The selected Betti Poincaré pairing integrates the native Tau Ceti cup product under
the total comparison. -/
@[blueprint "HodgeAtoms.canonicalPoincarePairing_apply"]
theorem canonicalPoincarePairing_apply
    (Y : SmoothProjectiveComplexVariety)
    (x y : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :
    let T := TopCat.of (ComplexPoint Y.over)
    let H := fun r : ℕ => ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
    letI : DirectSum.GSemiring H := singularCohomologyGSemiring T ℂ
    (canonicalPoincarePairing Y).1 x y =
      integration (TopologicalSpace.dim Y.over.left) Y.over
        ((complexBettiToTauCeti T).symm
          (complexBettiToTauCeti T x * complexBettiToTauCeti T y)) := by
  let d := TopologicalSpace.dim Y.over.left
  let : SmoothOfRelativeDimension d Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  let T := TopCat.of (ComplexPoint Y.over)
  let H := fun r : ℕ => ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
  let : DirectSum.GSemiring H := singularCohomologyGSemiring T ℂ
  let cmp := complexBettiToTauCeti T
  let pair := tauCetiPoincarePairing d Y.over
  let transported := pair.compl₁₂ cmp.toLinearMap cmp.toLinearMap
  have hForward (p : ℕ) (a : Singular.Cohomology ℂ T p) :
      cmp (DirectSum.of _ p a) = DirectSum.of H p ((complexBettiCompare T p).symm a) := by
    change complexBettiToTauCeti T (DirectSum.of _ p a) = _
    rw [complexBettiToTauCeti.eq_def, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_of]
    simp only [LinearEquiv.coe_coe]
    rfl
  have hInverse : cmp.symm.toLinearMap =
      DirectSum.lmap (fun p => (complexBettiCompare T p).toLinearMap) := by
    apply DirectSum.linearMap_ext
    intro p
    apply LinearMap.ext
    intro a
    change cmp.symm (DirectSum.lof ℂ ℕ H p a) =
      DirectSum.lmap (fun q => (complexBettiCompare T q).toLinearMap) (DirectSum.lof ℂ ℕ H p a)
    rw [DirectSum.lof_eq_of, DirectSum.lmap_of]
    apply cmp.injective
    rw [LinearEquiv.apply_symm_apply, hForward]
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have hCup (p q : ℕ) (a : H p) (b : H q) :
      DirectSum.of H p a * DirectSum.of H q b =
        DirectSum.of H (p + q)
          (T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
            (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
            (P := ModuleCat.of ℂ ℂ) (MonoidalCategory.leftUnitor _).inv
            (MonoidalCategory.leftUnitor _).hom p q (p + q) rfl a b) := by
    rw [DirectSum.of_mul_of]
    let cupOf (S : DirectSum.GSemiring H) : H (p + q) :=
      letI : DirectSum.GSemiring H := S
      GradedMonoid.GMul.mul a b
    have hCupOf := congrArg cupOf (singularCohomologyGSemiring.eq_def T ℂ)
    exact congrArg (DirectSum.of H (p + q)) hCupOf
  have hHomogeneous (p q : ℕ) (a : Singular.Cohomology ℂ T p)
      (b : Singular.Cohomology ℂ T q) :
      transported (DirectSum.of _ p a) (DirectSum.of _ q b) =
        integration d Y.over (DirectSum.of _ (p + q)
          (complexBettiCompare T (p + q)
            (T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
              (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
              (P := ModuleCat.of ℂ ℂ) (MonoidalCategory.leftUnitor _).inv
              (MonoidalCategory.leftUnitor _).hom p q (p + q) rfl
              ((complexBettiCompare T p).symm a) ((complexBettiCompare T q).symm b)))) := by
    simp only [transported, pair, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
      tauCetiPoincarePairing_apply, hForward, hCup]
    exact congrArg (integration d Y.over)
      (DirectSum.lmap_of (fun n => (complexBettiCompare T n).toLinearMap) (p + q) _)
  have hSelected : transported = (canonicalPoincarePairing Y).1 := by
    rw [canonicalPoincarePairing.eq_def]
    refine (poincare_pairing d Y.over).choose_spec.2.1 transported ?_
    intro p q a b
    have h := hHomogeneous p q a b
    simp only [T, d, ← complexBettiCompare_eq_choose] at h ⊢
    exact h
  change (canonicalPoincarePairing Y).1 x y = integration d Y.over (cmp.symm (cmp x * cmp y))
  calc
    _ = transported x y := congrArg (fun B : LinearMap.BilinForm ℂ _ => B x y) hSelected.symm
    _ = pair (cmp x) (cmp y) := LinearMap.compl₁₂_apply _ _ _ _ _
    _ = integration d Y.over
        (DirectSum.lmap (fun p => (complexBettiCompare T p).toLinearMap) (cmp x * cmp y)) :=
      tauCetiPoincarePairing_apply d Y.over (cmp x) (cmp y)
    _ = _ := congrArg (integration d Y.over) (LinearMap.congr_fun hInverse (cmp x * cmp y)).symm

end HodgeAtoms

module
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

public section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.ComplexProjectiveSpace
open Stacks.SectionsToProjectiveSpace Stacks.TwistPullbackPinned
namespace HodgeAtoms
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse
local notation "S" => Spec (CommRingCat.of ℂ)

/-- The normalized coordinate fractions detect equality with a homogeneous complex point. -/
theorem seidelRatioChartExt {n : ℕ} (i : Fin (n+1))
    (v : CoordinateSpace n) (hv : v ≠ 0) (hi : v i ≠ 0)
    (g : S ⟶ Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{0} n)
    (hg : ⊤ ≤ g ⁻¹ᵁ Proj.basicOpen (coordGrading.{0} n) (MvPolynomial.X i))
    (he : ∀ j, g.appLE _ ⊤ hg ((Proj.awayToSection (coordGrading.{0} n)
      (MvPolynomial.X i)).hom (coordFrac.{0} i j)) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (v j * (v i)⁻¹)) :
    g = chartIntegralProj v hv := by
  rw [chartIntegralProj_eq_chartIntegralProjAt v hv i hi]
  let U := Proj.basicOpen (coordGrading.{0} n) (MvPolynomial.X i)
  let q := chartIntegralProjAt v i hi
  have hq : ⊤ ≤ q ⁻¹ᵁ U := by
    unfold q chartIntegralProjAt U
    rw [Scheme.Hom.comp_preimage, top_unique
      (Proj.top_le_awayι_preimage_basicOpen (𝒜 := UniversalGrading n)
        (MvPolynomial.isHomogeneous_X _ i) Nat.one_pos)]
    exact le_rfl
  have h : g.appLE U ⊤ hg = q.appLE U ⊤ hq := by
    have : IsIso (Proj.awayToSection (coordGrading.{0} n) (MvPolynomial.X i)) := by
      rw [← Proj.basicOpenIsoAway_hom (coordGrading.{0} n) (MvPolynomial.X i)
        (X_mem_coordGrading_one i) Nat.one_pos]
      infer_instance
    rw [← cancel_epi (Proj.awayToSection (coordGrading.{0} n) (MvPolynomial.X i))]
    refine CommRingCat.hom_ext (Stacks.ProjectiveSpaceModuli.away_ringHom_ext_coordFrac i fun j => ?_)
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
    rw [he]
    have hq' := Proj.comp_awayι_appLE_awayToSection (𝒜 := UniversalGrading n) (MvPolynomial.isHomogeneous_X _ i)
      Nat.one_pos (Spec.map (CommRingCat.ofHom (awayCoordinateEvaluation v i hi))) hq
      (coordFrac.{0} i j)
    refine Eq.trans ?_ hq'.symm
    rw [← Scheme.ΓSpecIso_inv_naturality, ConcreteCategory.comp_apply]
    exact congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
      (by simpa only [coordinateEvaluationHom_X, pow_one] using!
        (awayCoordinateEvaluation_mk v i hi 1 (MvPolynomial.X j)
          (MvPolynomial.isHomogeneous_X _ j)).symm)
  have hc : g.resLE U ⊤ hg = q.resLE U ⊤ hq := by
    refine Stacks.ProjGlobalSectionsAppTop.ext_of_appTop_basicOpen (coordGrading.{0} n)
      Nat.one_pos (X_mem_coordGrading_one i) ?_
    rw [Scheme.Hom.appTop, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top,
      Scheme.Hom.resLE_app_top, h]
  have h1 := congrArg (fun c => c ≫ U.ι) hc
  simp only [Scheme.Hom.resLE_comp_ι] at h1
  have : IsIso (Scheme.Opens.ι (⊤ : (S).Opens)) := by
    rw [← Scheme.topIso_hom]; infer_instance
  exact (cancel_epi _).mp h1

/-- A normalized family of regular functions has the prescribed projective value. -/
theorem seidelRatioChartPoint {Z : Scheme.{0}} {n : ℕ} (i : Fin (n+1))
    (t : Fin (n+1) → Γ(Z, ⊤)) (ht : Ideal.span (Set.range t) = ⊤) (hti : t i = 1)
    (x : S ⟶ Z) (v : CoordinateSpace n) (hv : v ≠ 0) (hi : v i ≠ 0)
    (hx : ∀ j, x.appTop (t j) = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (v j * (v i)⁻¹)) :
    x ≫ toProjectiveSpaceAtUniverse t ht = chartIntegralProj v hv := by
  have he : ⊤ ≤ toProjectiveSpaceAtUniverse t ht ⁻¹ᵁ
      Proj.basicOpen (coordGrading.{0} n) (MvPolynomial.X i) := by
    rw [preimage_basicOpen t ht i, hti, Scheme.basicOpen_one]
  refine seidelRatioChartExt i v hv hi _ (fun a _ => he (show x a ∈ (⊤ : Z.Opens) from trivial)) ?_
  intro j
  rw [← Scheme.Hom.appLE_comp_appLE x _ _ ⊤ ⊤ he le_top,
    ConcreteCategory.comp_apply, appLE_top_coordFrac t ht i j hti he]
  exact hx j

end HodgeAtoms

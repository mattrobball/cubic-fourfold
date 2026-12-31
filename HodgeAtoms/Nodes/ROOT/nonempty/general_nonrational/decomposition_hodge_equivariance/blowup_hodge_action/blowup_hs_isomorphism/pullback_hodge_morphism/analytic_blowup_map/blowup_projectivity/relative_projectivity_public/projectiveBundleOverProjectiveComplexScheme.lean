module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
public import Hironaka.Scheme.ProjectiveBundle.BlowUp
public import Hironaka.Scheme.BlowUp.ProductCenter
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.hc_projective_composite
public import Hironaka.Scheme.Resolution.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.closed_immersion_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity.relative_projectivity_private.helpers_0
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.Topology.Sheaves.Abelian
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.CategoryTheory.Sites.Limits
import TauCeti.CategoryTheory.Sites.Whiskering

public section

open CategoryTheory

namespace HodgeAtoms



@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity.relative_projectivity.projectiveBundleOverProjectiveComplexScheme"]
theorem projectiveBundleOverProjectiveComplexScheme
    {X B : AlgebraicGeometry.Scheme}
    (s : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℂ))
    [AlgebraicGeometry.IsProjective s]
    (φ : B ⟶ X)
    [AlgebraicGeometry.IsGrothendieckProjective φ] :
    AlgebraicGeometry.IsProjective (φ ≫ s) := by
  let S := AlgebraicGeometry.Spec (CommRingCat.of ℂ)
  obtain ⟨P⟩ := (inferInstance : AlgebraicGeometry.IsProjective s).nonempty_presentation
  let _ : AlgebraicGeometry.IsGrothendieckProjective s := by
    rw [← P.immersion_toBase]
    exact @closedProjectiveSpaceGrothendieck P.ambientDimension X P.immersion P.isClosedImmersion
  obtain ⟨E, hE, hEft, i, hi, hiπ⟩ :=
    (inferInstance : AlgebraicGeometry.IsGrothendieckProjective φ).exists_isClosedImmersion
  have hBundle : AlgebraicGeometry.IsGrothendieckProjective (E.projectiveBundleπ ≫ s) :=
    @projective_bundle_comp_projective X S inferInstance E hE hEft s inferInstance
  have hiProjective : AlgebraicGeometry.IsGrothendieckProjective i :=
    @«ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.closed_immersion_projective»
      B E.projectiveBundle i hi
  have hComposite : AlgebraicGeometry.IsGrothendieckProjective (φ ≫ s) := by
    rw [← hiπ, Category.assoc]
    exact @composition_projective B E.projectiveBundle S inferInstance i
      (E.projectiveBundleπ ≫ s) hiProjective hBundle
  have hSpec : AlgebraicGeometry.IsProjective (𝟙 S) := by
    let A := MvPolynomial (Fin 1) (ULift.{0} ℤ)
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 1) (ULift.{0} ℤ)
    let _ := MvPolynomial.gradedAlgebra (σ := Fin 1) (R := ULift.{0} ℤ)
    let f : A →+* S.presheaf.obj (Opposite.op ⊤) :=
      MvPolynomial.eval₂Hom (((Int.castRingHom _).comp ULift.ringEquiv.toRingHom))
        (fun _ => 1)
    have hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤ := by
      apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
      have hX : MvPolynomial.X (0 : Fin 1) ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal :=
        HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 (by decide : 0 < (1 : ℕ))
          (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 1))
      have h := Ideal.mem_map_of_mem f hX
      have hfX : f (MvPolynomial.X (0 : Fin 1)) = 1 :=
        MvPolynomial.eval₂Hom_X' _ _ _
      rw [hfX] at h
      exact h
    let j := AlgebraicGeometry.Proj.fromOfGlobalSections 𝒜 f hf
    let k : S ⟶ ProjectiveSpace (Fin 1) S :=
      CategoryTheory.Limits.pullback.lift (𝟙 S) j (by simp)
    have hk : k ≫ ProjectiveSpace.toBase (Fin 1) S = 𝟙 S := by
      exact CategoryTheory.Limits.pullback.lift_fst _ _ _
    let _ : AlgebraicGeometry.IsClosedImmersion
        (k ≫ ProjectiveSpace.toBase (Fin 1) S) := by rw [hk]; infer_instance
    let _ : AlgebraicGeometry.IsClosedImmersion k :=
      AlgebraicGeometry.IsClosedImmersion.of_comp k (ProjectiveSpace.toBase (Fin 1) S)
    exact ⟨⟨{ ambientDimension := 0, immersion := k, immersion_toBase := hk }⟩⟩
  let T : AlgebraicGeometry.AlgScheme ℂ :=
    AlgebraicGeometry.AlgScheme.ofHom (𝟙 S) {} inferInstance
  exact @hironakaGrothendieckProjectiveToHC T hSpec B (φ ≫ s) hComposite


end HodgeAtoms

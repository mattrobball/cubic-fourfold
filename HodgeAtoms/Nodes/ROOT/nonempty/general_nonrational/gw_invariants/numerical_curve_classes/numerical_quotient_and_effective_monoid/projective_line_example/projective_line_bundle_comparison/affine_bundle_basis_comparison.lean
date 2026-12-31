module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.top_chart_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.basis_proj_comparison
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

/-- For a quasi-coherent sheaf on an affine scheme, a specified basis of its global sections induces the corresponding basis-coordinate isomorphism from polynomial Proj to the glued projective bundle. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison"]
noncomputable def HodgeAtoms.affineBundleBasisComparison (X : Scheme.{u}) [IsAffine X]
    (F : X.Modules) [F.IsQuasicoherent] (ι : Type u)
    (b : Module.Basis ι Γ(X, ⊤) Γ(F, ⊤)) :
    Proj (MvPolynomial.homogeneousSubmodule ι Γ(X, ⊤)) ≅ F.projectiveBundle := by
  letI : IsIso (colimit.ι ((projectiveBundleGluingData F).functor)
      ⟨⊤, isAffineOpen_top X⟩) := HodgeAtoms.projectiveBundle_topChart_isIso X F
  let e := asIso (colimit.ι ((projectiveBundleGluingData F).functor) ⟨⊤, isAffineOpen_top X⟩)
  let grading : GradedRing (SymmetricAlgebra.grading Γ(X, ⊤) Γ(F, ⊤)) := inferInstance
  exact HodgeAtoms.basisProjComparison.{0, u} Γ(X, ⊤) Γ(F, ⊤) ι
    (gradedRing := grading) b ≪≫ e

/-- The affine basis-coordinate comparison lies over the structure morphism of the affine
base: composed with the projective bundle projection, it is the coefficient projection of
the polynomial `Proj` followed by the canonical identification of the top affine chart. -/
theorem HodgeAtoms.affineBundleBasisComparison_hom_comp_projectiveBundleπ
    {X : Scheme.{u}} [IsAffine X] (F : X.Modules) [F.IsQuasicoherent] (ι : Type u)
    (b : Module.Basis ι Γ(X, ⊤) Γ(F, ⊤)) :
    (HodgeAtoms.affineBundleBasisComparison X F ι b).hom ≫ F.projectiveBundleπ =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule ι Γ(X, ⊤)) ≫
        (affineOpens_isAffineOpen (⟨⊤, isAffineOpen_top X⟩ : X.affineOpens)).isoSpec.inv ≫
          (⊤ : X.Opens).ι := by
  let grading : GradedRing (SymmetricAlgebra.grading Γ(X, ⊤) Γ(F, ⊤)) :=
    inferInstance
  let cmp := HodgeAtoms.basisProjComparison.{0, u} Γ(X, ⊤) Γ(F, ⊤) ι
    (gradedRing := grading) b
  have hbasis : cmp.hom ≫ affineProjectiveBundle.π Γ(X, ⊤) Γ(F, ⊤) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule ι Γ(X, ⊤)) := by
    letI gradingTau : GradedRing
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) Γ(F, ⊤)) := grading
    let e := SymmetricAlgebra.equivMvPolynomial b
    let f : TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, ⊤) Γ(F, ⊤) →+*ᵍ
        MvPolynomial.homogeneousSubmodule ι Γ(X, ⊤) :=
      { toRingHom := e.toRingEquiv.toRingHom
        map_mem := fun h =>
          (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff Γ(X, ⊤) Γ(F, ⊤) b _ _).2 h }
    have hsurj : Function.Surjective f := by
      intro y
      refine ⟨e.symm y, ?_⟩
      show e (e.symm y) = y
      exact AlgEquiv.apply_symm_apply _ _
    let hf := HomogeneousIdeal.irrelevant_le_map_of_surjective f hsurj
    have hcmp : cmp.hom = Proj.map f hf := by
      exact Proj.mapIso_hom _ _ _ _
    rw [hcmp]
    unfold affineProjectiveBundle.π
    erw [AlgebraicGeometry.Proj.map_toSpecZero_assoc f hf]
    have h0 : (SymmetricAlgebra.gradingZeroEquiv Γ(X, ⊤) Γ(F, ⊤)).toCommRingCatIso.hom ≫
          CommRingCat.ofHom f.gradedZeroRingHom =
        CommRingCat.ofHom (algebraMap Γ(X, ⊤)
          (MvPolynomial.homogeneousSubmodule ι Γ(X, ⊤) 0)) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      show f.gradedZeroRingHom
          (SymmetricAlgebra.gradingZeroEquiv Γ(X, ⊤) Γ(F, ⊤) r) =
        algebraMap Γ(X, ⊤) (MvPolynomial.homogeneousSubmodule ι Γ(X, ⊤) 0) r
      apply Subtype.ext
      erw [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap]
      show e (algebraMap Γ(X, ⊤) (SymmetricAlgebra Γ(X, ⊤) Γ(F, ⊤)) r) =
        algebraMap Γ(X, ⊤) (MvPolynomial ι Γ(X, ⊤)) r
      exact AlgEquiv.commutes e r
    rw [Proj.toSpecCoeff_def]
    erw [Category.assoc, ← Spec.map_comp, h0]
    unfold Proj.toSpecZero
    simp only [Category.assoc]
  have htop : colimit.ι ((projectiveBundleGluingData F).functor)
        ⟨⊤, isAffineOpen_top X⟩ ≫ F.projectiveBundleπ =
      affineProjectiveBundle.π Γ(X, ⊤) Γ(F, ⊤) ≫
        (affineOpens_isAffineOpen (⟨⊤, isAffineOpen_top X⟩ : X.affineOpens)).isoSpec.inv ≫
          (⊤ : X.Opens).ι := by
    have h := (projectiveBundleGluingData F).ι_toBase ⟨⊤, isAffineOpen_top X⟩
    exact h
  letI topIsoInst : IsIso (colimit.ι ((projectiveBundleGluingData F).functor)
      ⟨⊤, isAffineOpen_top X⟩) := HodgeAtoms.projectiveBundle_topChart_isIso X F
  let topIso := asIso (colimit.ι ((projectiveBundleGluingData F).functor)
    ⟨⊤, isAffineOpen_top X⟩)
  show (cmp ≪≫ topIso).hom ≫ F.projectiveBundleπ =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule ι Γ(X, ⊤)) ≫
        (affineOpens_isAffineOpen (⟨⊤, isAffineOpen_top X⟩ : X.affineOpens)).isoSpec.inv ≫
          (⊤ : X.Opens).ι
  have htopIsoHom : topIso.hom =
      colimit.ι ((projectiveBundleGluingData F).functor) ⟨⊤, isAffineOpen_top X⟩ := rfl
  erw [Iso.trans_hom, htopIsoHom, Category.assoc, htop, ← Category.assoc, hbasis]

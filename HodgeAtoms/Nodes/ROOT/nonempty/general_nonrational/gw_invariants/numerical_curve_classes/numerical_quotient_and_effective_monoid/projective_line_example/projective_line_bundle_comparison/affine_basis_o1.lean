module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.RingTheory.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.basis_proj_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.top_chart_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The affine basis-coordinate comparison identifies the tautological invertible sheaf on the
projective bundle with the degree-one twisting sheaf on the polynomial `Proj`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_basis_o1"]
theorem affineBundleBasisComparison_pullback_schemeTautologicalO1
    {T : Scheme.{u}} [IsAffine T] (F : T.Modules) [F.IsQuasicoherent]
    (ι : Type u) (b : Module.Basis ι Γ(T, ⊤) Γ(F, ⊤)) :
    Nonempty ((Scheme.Modules.pullback
      (HodgeAtoms.affineBundleBasisComparison T F ι b).hom).obj
      (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι Γ(T, ⊤)) 1) := by
  let Ac := ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra T).obj
    (⟨F, inferInstance⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf T)).obj
  let Utop : T.affineOpens := ⟨⊤, isAffineOpen_top T⟩
  let Us : T.AffineZariskiSite := ⟨⊤, isAffineOpen_top T⟩
  let topChart : (projectiveBundleGluingData F).functor.obj Utop ⟶ F.projectiveBundle :=
    colimit.ι ((projectiveBundleGluingData F).functor) Utop
  let isoRel := HodgeAtoms.Stack.projectiveBundleIsoRelativeProj
    (⟨F, inferInstance⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf T)
  let chartToRel := HodgeAtoms.Stack.projectiveBundleChartToRelProj
    (⟨F, inferInstance⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf T) Utop
  let ιrel := Ac.relativeProjCover.f Us
  have hcomp1 : topChart ≫ isoRel.hom = chartToRel ≫ ιrel := by
    haveI : HasColimit ((projectiveBundleGluingData F).functor) := inferInstance
    have htop : topChart =
        colimit.ι ((projectiveBundleGluingData F).functor) Utop := rfl
    rw [htop]
    let cTop : Cocone ((projectiveBundleGluingData F).functor) :=
      { pt := colimit Ac.relativeProjGluingData.functor
        ι :=
          { app := fun U =>
              HodgeAtoms.Stack.projectiveBundleChartToRelProj
                  (⟨F, inferInstance⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf T) U ≫
                colimit.ι Ac.relativeProjGluingData.functor ⟨U.1, U.2⟩
            naturality := fun U V i => by
              simpa only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] using
                HodgeAtoms.Stack.projectiveBundleChartToRelProj_naturality
                  (⟨F, inferInstance⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf T) i } }
    exact colimit.ι_desc cTop Utop
  have hO1obj : (HodgeAtoms.Stack.schemeTautologicalO1
        (⟨F, inferInstance⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf T)).obj =
      (Scheme.Modules.pullback isoRel.hom).obj (Ac.relativeProjTwistingSheaf 1) :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj isoRel.hom _
  have hQCac : ∀ n, (Ac.X n).IsQuasicoherent :=
    fun n => (TauCeti.AlgebraicGeometry.isGradedQuasicoherentAlgebra_iff Ac).mp
      ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra T).obj
        (⟨F, inferInstance⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf T)).property n
  have relStep : (Scheme.Modules.pullback ιrel).obj (Ac.relativeProjTwistingSheaf 1) ≅
      Proj.twistingSheaf (Ac.gradedSectionsGrading ⊤) 1 := by
    haveI := hQCac
    exact (Scheme.Modules.restrictFunctorIsoPullback ιrel).symm.app _ ≪≫
      CategoryTheory.CommMon.restrictRelativeProjTwistingSheafIso Ac 1 Us
  have haH : ∀ i, SymmetricAlgebra.ι Γ(T, ⊤) Γ(F, ⊤) (b i) ∈
      SymmetricAlgebra.grading Γ(T, ⊤) Γ(F, ⊤) 1 := by
    intro i
    simp [SymmetricAlgebra.grading]
  have hcoverH : ⨆ i, Proj.basicOpen
        (SymmetricAlgebra.grading Γ(T, ⊤) Γ(F, ⊤))
        (SymmetricAlgebra.ι Γ(T, ⊤) Γ(F, ⊤) (b i)) = ⊤ := by
    let idG : TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(T, ⊤) Γ(F, ⊤) →+*ᵍ
        SymmetricAlgebra.grading Γ(T, ⊤) Γ(F, ⊤) :=
      ⟨RingHom.id _, fun h => h⟩
    have hfId : HomogeneousIdeal.irrelevant
          (SymmetricAlgebra.grading Γ(T, ⊤) Γ(F, ⊤)) ≤
        HomogeneousIdeal.map idG
          (HomogeneousIdeal.irrelevant
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(T, ⊤) Γ(F, ⊤))) :=
      HomogeneousIdeal.irrelevant_le_map_of_surjective idG (fun y => ⟨y, rfl⟩)
    have hTau := TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top
      Γ(T, ⊤) Γ(F, ⊤) b b.span_eq
    apply eq_top_iff.mpr
    intro x _
    rw [TopologicalSpace.Opens.mem_iSup]
    have hxTau : (Proj.map idG hfId) x ∈ ⨆ i, Proj.basicOpen
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(T, ⊤) Γ(F, ⊤))
        (SymmetricAlgebra.ι Γ(T, ⊤) Γ(F, ⊤) (b i)) := by
      rw [hTau]
      trivial
    rw [TopologicalSpace.Opens.mem_iSup] at hxTau
    obtain ⟨i, hi⟩ := hxTau
    refine ⟨i, ?_⟩
    have hi' : x ∈ (Proj.map idG hfId) ⁻¹ᵁ Proj.basicOpen
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(T, ⊤) Γ(F, ⊤))
        (SymmetricAlgebra.ι Γ(T, ⊤) Γ(F, ⊤) (b i)) := hi
    rwa [Proj.map_preimage_basicOpen] at hi'
  have symStep : (Scheme.Modules.pullback chartToRel).obj
        (Proj.twistingSheaf (Ac.gradedSectionsGrading ⊤) 1) ≅
      Proj.twistingSheaf
        (SymmetricAlgebra.grading Γ(T, ⊤) Γ(F, ⊤)) 1 := by
    let fwd := HodgeAtoms.Stack.symmetricAlgebraSectionsGradedHom
      (⟨F, inferInstance⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf T) ⊤
      (isAffineOpen_top T)
    let inv := HodgeAtoms.Stack.symmetricAlgebraSectionsGradedHomInv
      (⟨F, inferInstance⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf T) ⊤
      (isAffineOpen_top T)
    have hfwdIrrel : HomogeneousIdeal.irrelevant (Ac.gradedSectionsGrading ⊤) ≤
        (HomogeneousIdeal.irrelevant
          (SymmetricAlgebra.grading Γ(T, ⊤) Γ(F, ⊤))).map fwd :=
      HodgeAtoms.Stack.symmetricAlgebraSectionsGradedHom_irrelevant _ _ _
    have stepA : (Scheme.Modules.pullback (Proj.map fwd hfwdIrrel)).obj
          (Proj.twistingSheaf
            (SymmetricAlgebra.grading Γ(T, ⊤) Γ(F, ⊤)) 1) ≅
        Proj.twistingSheaf (Ac.gradedSectionsGrading ⊤) 1 :=
      Proj.pullbackTwistingSheafIso fwd hfwdIrrel
        (fun i => SymmetricAlgebra.ι Γ(T, ⊤) Γ(F, ⊤) (b i)) haH hcoverH 1
    let eC := Proj.mapIso fwd inv
      (fun x => (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv
        (⟨F, inferInstance⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf T)
        (isAffineOpen_top T)).apply_symm_apply x)
      (fun x => (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraSectionsEquiv
        (⟨F, inferInstance⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf T)
        (isAffineOpen_top T)).symm_apply_apply x)
    have stepA' : (Scheme.Modules.pullback eC.hom).obj
          (Proj.twistingSheaf
            (SymmetricAlgebra.grading Γ(T, ⊤) Γ(F, ⊤)) 1) ≅
        Proj.twistingSheaf (Ac.gradedSectionsGrading ⊤) 1 :=
      (Scheme.Modules.pullbackCongr (Proj.mapIso_hom fwd inv _ _)).app _ ≪≫ stepA
    have heCinv : eC.inv = chartToRel :=
      Proj.mapIso_inv fwd inv _ _
    exact (Scheme.Modules.pullbackCongr heCinv.symm).app _ ≪≫
      (Scheme.Modules.pullback eC.inv).mapIso stepA'.symm ≪≫
      (Scheme.Modules.pullbackComp eC.inv eC.hom).app _ ≪≫
      (Scheme.Modules.pullbackCongr eC.inv_hom_id).app _ ≪≫
      (Scheme.Modules.pullbackId _).app _
  have topStep : (Scheme.Modules.pullback topChart).obj
        (HodgeAtoms.Stack.schemeTautologicalO1
          (⟨F, inferInstance⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf T)).obj ≅
      Proj.twistingSheaf
        (SymmetricAlgebra.grading Γ(T, ⊤) Γ(F, ⊤)) 1 :=
    (Scheme.Modules.pullback topChart).mapIso (eqToIso hO1obj) ≪≫
      (Scheme.Modules.pullbackComp topChart isoRel.hom).app _ ≪≫
      (Scheme.Modules.pullbackCongr hcomp1).app _ ≪≫
      (Scheme.Modules.pullbackComp chartToRel ιrel).symm.app _ ≪≫
      (Scheme.Modules.pullback chartToRel).mapIso relStep ≪≫
      symStep
  let grading : GradedRing (SymmetricAlgebra.grading Γ(T, ⊤) Γ(F, ⊤)) :=
    inferInstance
  let cmp := HodgeAtoms.basisProjComparison.{0, u} Γ(T, ⊤) Γ(F, ⊤) ι
    (gradedRing := grading) b
  have polyStep : (Scheme.Modules.pullback cmp.hom).obj
        (Proj.twistingSheaf
          (SymmetricAlgebra.grading Γ(T, ⊤) Γ(F, ⊤)) 1) ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι Γ(T, ⊤)) 1 := by
    letI gradingTau : GradedRing
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(T, ⊤) Γ(F, ⊤)) := grading
    let e := SymmetricAlgebra.equivMvPolynomial b
    let f : TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(T, ⊤) Γ(F, ⊤) →+*ᵍ
        MvPolynomial.homogeneousSubmodule ι Γ(T, ⊤) :=
      { toRingHom := e.toRingEquiv.toRingHom
        map_mem := fun h =>
          (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff Γ(T, ⊤) Γ(F, ⊤) b _ _).2 h }
    have hf : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι Γ(T, ⊤)) ≤
        HomogeneousIdeal.map f
          (HomogeneousIdeal.irrelevant
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(T, ⊤) Γ(F, ⊤))) :=
      HomogeneousIdeal.irrelevant_le_map_of_surjective f e.surjective
    have hcmp : cmp.hom = Proj.map f hf :=
      Proj.mapIso_hom _ _ _ _
    rw [hcmp]
    exact Proj.pullbackTwistingSheafIso f hf
      (fun i => SymmetricAlgebra.ι Γ(T, ⊤) Γ(F, ⊤) (b i)) haH hcoverH 1
  have haff : (HodgeAtoms.affineBundleBasisComparison T F ι b).hom =
      cmp.hom ≫ topChart :=
    HodgeAtoms.affineBundleBasisComparison_hom_eq F ι b
  exact ⟨(Scheme.Modules.pullbackCongr haff).app _ ≪≫
    (Scheme.Modules.pullbackComp cmp.hom topChart).symm.app _ ≪≫
    (Scheme.Modules.pullback cmp.hom).mapIso topStep ≪≫ polyStep⟩

end HodgeAtoms

end

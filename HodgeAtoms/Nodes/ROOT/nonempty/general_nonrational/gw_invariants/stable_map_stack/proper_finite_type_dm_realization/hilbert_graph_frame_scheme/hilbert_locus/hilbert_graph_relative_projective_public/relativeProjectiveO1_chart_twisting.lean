module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_relative_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.affine_trivialization.lift_global_sections_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.pullback_sections_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.linear_forms_twisting
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- For any index type `J` and basis `bJ` of the global sections of the free sheaf of rank
`e + 1` on `Spec ℂ`, pulling back the degree-one Serre twist on relative projective `e`-space
over `Spec ℂ` along the affine basis-comparison chart determined by `bJ` gives the degree-one
twisting sheaf on the corresponding polynomial `Proj`. -/
theorem relativeProjectiveO1_pullback_chart_twisting (e : ℕ) (J : Type 0)
    (bJ : Module.Basis J Γ(Base, ⊤) Γ(relativeProjectiveCarrier Base e, ⊤)) :
    let E := relativeProjectiveCarrier Base e
    letI : E.IsQuasicoherent := (QuasicoherentSheaf.free Base (ULift.{0} (Fin (e + 1)))).property
    let chart := affineBundleBasisComparison Base E J bJ
    let grading := MvPolynomial.homogeneousSubmodule J Γ(Base, ⊤)
    Nonempty ((Scheme.Modules.pullback chart.hom).obj (relativeProjectiveO1 Base e).obj ≅
      Proj.twistingSheaf grading 1) := by
  intro E chart grading
  obtain ⟨hchart⟩ := relativeProjectiveO1_chart Base e ⟨⊤, isAffineOpen_top Base⟩
  haveI : IsOpenImmersion
      (colimit.ι (projectiveBundleGluingData E).functor ⟨⊤, isAffineOpen_top Base⟩) :=
    (projectiveBundleGluingData E).cover.map_prop _
  let topι := colimit.ι (projectiveBundleGluingData E).functor ⟨⊤, isAffineOpen_top Base⟩
  let eMv := SymmetricAlgebra.equivMvPolynomial bJ
  have hcoverM : ⨆ i, Proj.basicOpen
        (SymmetricAlgebra.grading Γ(Base, ⊤) Γ(E, ⊤))
        (SymmetricAlgebra.ι _ _ (bJ i)) = ⊤ := by
    let idG : TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Base, ⊤) Γ(E, ⊤) →+*ᵍ
        SymmetricAlgebra.grading Γ(Base, ⊤) Γ(E, ⊤) :=
      ⟨RingHom.id _, fun h => h⟩
    have hfId : HomogeneousIdeal.irrelevant
          (SymmetricAlgebra.grading Γ(Base, ⊤) Γ(E, ⊤)) ≤
        HomogeneousIdeal.map idG
          (HomogeneousIdeal.irrelevant
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Base, ⊤) Γ(E, ⊤))) :=
      HomogeneousIdeal.irrelevant_le_map_of_surjective idG (fun y => ⟨y, rfl⟩)
    have hTau := TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top
      Γ(Base, ⊤) Γ(E, ⊤) bJ bJ.span_eq
    apply eq_top_iff.mpr
    intro x _
    rw [TopologicalSpace.Opens.mem_iSup]
    have hxTau : (Proj.map idG hfId) x ∈ ⨆ i, Proj.basicOpen
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Base, ⊤) Γ(E, ⊤))
        (SymmetricAlgebra.ι Γ(Base, ⊤) Γ(E, ⊤) (bJ i)) := by
      rw [hTau]
      trivial
    rw [TopologicalSpace.Opens.mem_iSup] at hxTau
    obtain ⟨i, hi⟩ := hxTau
    refine ⟨i, ?_⟩
    have hi' : x ∈ (Proj.map idG hfId) ⁻¹ᵁ Proj.basicOpen
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Base, ⊤) Γ(E, ⊤))
        (SymmetricAlgebra.ι Γ(Base, ⊤) Γ(E, ⊤) (bJ i)) := hi
    rwa [Proj.map_preimage_basicOpen] at hi'
  letI gradingTau : GradedRing
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Base, ⊤) Γ(E, ⊤)) :=
    (inferInstance : GradedRing (SymmetricAlgebra.grading Γ(Base, ⊤) Γ(E, ⊤)))
  let f : TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Base, ⊤) Γ(E, ⊤) →+*ᵍ
      MvPolynomial.homogeneousSubmodule J Γ(Base, ⊤) :=
    { toRingHom := eMv.toRingEquiv.toRingHom
      map_mem := fun {n x} hx =>
        (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff Γ(Base, ⊤) Γ(E, ⊤) bJ n x).2 hx }
  have hf : HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule J Γ(Base, ⊤)) ≤
      HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Base, ⊤) Γ(E, ⊤))) :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective f eMv.surjective
  have ha : ∀ i, SymmetricAlgebra.ι Γ(Base, ⊤) Γ(E, ⊤) (bJ i) ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Base, ⊤) Γ(E, ⊤) 1 :=
    fun i => TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule _ _ (bJ i)
  have hcover : ⨆ i, Proj.basicOpen
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Base, ⊤) Γ(E, ⊤))
        (SymmetricAlgebra.ι _ _ (bJ i)) = ⊤ := hcoverM
  let step1 := (Scheme.Modules.pullbackCongr
      (HodgeAtoms.affineBundleBasisComparison_hom_eq E J bJ)).app
      (relativeProjectiveO1 Base e).obj ≪≫
    (Scheme.Modules.pullbackComp _ topι).symm.app (relativeProjectiveO1 Base e).obj
  let step2 : (Scheme.Modules.pullback topι).obj (relativeProjectiveO1 Base e).obj ≅
      Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Base, ⊤) Γ(E, ⊤)) 1 :=
    ((Scheme.Modules.restrictFunctorIsoPullback topι).app _).symm ≪≫ hchart
  let step3 : (Scheme.Modules.pullback
        (HodgeAtoms.basisProjComparison.{0, 0} Γ(Base, ⊤) Γ(E, ⊤) J
          (gradedRing := gradingTau) bJ).hom).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Base, ⊤) Γ(E, ⊤)) 1) ≅
      (Scheme.Modules.pullback (Proj.map f hf)).obj
        (Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Base, ⊤) Γ(E, ⊤)) 1) :=
    (Scheme.Modules.pullbackCongr (Proj.mapIso_hom _ _ _ _)).app _
  let step4 : (Scheme.Modules.pullback (Proj.map f hf)).obj
        (Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Base, ⊤) Γ(E, ⊤)) 1) ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule J Γ(Base, ⊤)) 1 :=
    Proj.pullbackTwistingSheafIso f hf
      (fun i => SymmetricAlgebra.ι _ _ (bJ i)) ha hcover 1
  refine ⟨step1 ≪≫ (Scheme.Modules.pullback _).mapIso step2 ≪≫ step3 ≪≫ step4⟩

/-- The affine basis-comparison chart of the free sheaf on `Spec ℂ`, followed by the structure
morphism of relative projective space, is the coefficient projection of the polynomial `Proj`
composed with the canonical identification of `Spec ℂ` with the spectrum of its global sections. -/
theorem relativeProjectiveO1_chart_hom_comp_projectiveBundleπ (e : ℕ) (J : Type 0)
    (bJ : Module.Basis J Γ(Base, ⊤) Γ(relativeProjectiveCarrier Base e, ⊤)) :
    let E := relativeProjectiveCarrier Base e
    letI : E.IsQuasicoherent := (QuasicoherentSheaf.free Base (ULift.{0} (Fin (e + 1)))).property
    let chart := affineBundleBasisComparison Base E J bJ
    let grading := MvPolynomial.homogeneousSubmodule J Γ(Base, ⊤)
    chart.hom ≫ (relativeProjectiveE Base e).hom =
      Proj.toSpecCoeff grading ≫ Spec.map (Scheme.ΓSpecIso (.of ℂ)).inv := by
  intro E chart grading
  have hid : (affineOpens_isAffineOpen
        (⟨⊤, isAffineOpen_top Base⟩ : (Spec (CommRingCat.of ℂ)).affineOpens)).isoSpec.inv ≫
      (⊤ : (Spec (CommRingCat.of ℂ)).Opens).ι = Spec.map (Scheme.ΓSpecIso (.of ℂ)).inv := by
    rw [← Scheme.isoSpec_Spec_inv]
    apply (cancel_mono (Scheme.isoSpec Base).hom).mp
    calc ((affineOpens_isAffineOpen
            (⟨⊤, isAffineOpen_top Base⟩ : (Spec (CommRingCat.of ℂ)).affineOpens)).isoSpec.inv ≫
          (⊤ : (Spec (CommRingCat.of ℂ)).Opens).ι) ≫ (Scheme.isoSpec Base).hom
        = (affineOpens_isAffineOpen
            (⟨⊤, isAffineOpen_top Base⟩ : (Spec (CommRingCat.of ℂ)).affineOpens)).isoSpec.inv ≫
          ((⊤ : (Spec (CommRingCat.of ℂ)).Opens).ι ≫ (Scheme.isoSpec Base).hom) :=
          Category.assoc _ _ _
      _ = (affineOpens_isAffineOpen
            (⟨⊤, isAffineOpen_top Base⟩ : (Spec (CommRingCat.of ℂ)).affineOpens)).isoSpec.inv ≫
          (affineOpens_isAffineOpen
            (⟨⊤, isAffineOpen_top Base⟩ : (Spec (CommRingCat.of ℂ)).affineOpens)).isoSpec.hom := by
          congr 1
          rw [Scheme.isoSpec_hom, ← Scheme.Opens.toSpecΓ_top, ← IsAffineOpen.isoSpec_hom]
      _ = 𝟙 _ := Iso.inv_hom_id _
      _ = (Scheme.isoSpec Base).inv ≫ (Scheme.isoSpec Base).hom := (Iso.inv_hom_id _).symm
  have h := HodgeAtoms.affineBundleBasisComparison_hom_comp_projectiveBundleπ E J bJ
  rw [hid] at h
  exact h

end HodgeAtoms.HilbertGraph

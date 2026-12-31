module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.RingTheory.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.basis_proj_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.top_chart_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.graded_symmetric_algebra_sections_equiv_symm_of_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.tautological_o1_chart_relProj_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.free_bundle_fibre_iso.section_transport

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open ProjectiveBundles.projectiveBundle

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The pullback-twisting isomorphism along `Proj.map f` sends the pullback of the
degree-one twisting section of a degree-one element `x` to the twisting section of `f x`. -/
theorem pullbackTwistingSheafIso_hom_app_toTwistingSheaf_top {A B σ τ : Type u}
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant 𝒜))
    {ι : Type*} (a : ι → A) (ha : ∀ i, a i ∈ 𝒜 1)
    (hcover : ⨆ i, Proj.basicOpen 𝒜 (a i) = ⊤) (x : 𝒜 1) :
    (Proj.pullbackTwistingSheafIso f hf a ha hcover 1).hom.app ⊤
        ((Proj.map f hf).pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (by simp)
          (Proj.toTwistingSheaf 𝒜 rfl ⊤ x)) =
      Proj.toTwistingSheaf ℬ rfl ⊤ ⟨f x, Graded.map_mem f x.property⟩ := by
  rw [Proj.pullbackTwistingSheafIso_hom, Scheme.Hom.pullbackSectionsLE_apply,
    Scheme.Modules.Hom.naturality_apply, Proj.pullbackTwistingSheafMap_app_pullbackSections]
  erw [Proj.comap_toTwistingSheaf, Proj.res_toTwistingSheaf]
  · exact Nat.cast_one
  · exact homOfLE le_rfl

/-- The inverse of the pullback-twisting isomorphism along `Proj.map f` sends the
degree-one twisting section of `f x` to the pullback of the twisting section of `x`. -/
theorem pullbackTwistingSheafIso_inv_hom_app_toTwistingSheaf_top {A B σ τ : Type u}
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant 𝒜))
    {ι : Type*} (a : ι → A) (ha : ∀ i, a i ∈ 𝒜 1)
    (hcover : ⨆ i, Proj.basicOpen 𝒜 (a i) = ⊤) (x : 𝒜 1) :
    (Proj.pullbackTwistingSheafIso f hf a ha hcover 1).symm.hom.app ⊤
        (Proj.toTwistingSheaf ℬ rfl ⊤ ⟨f x, Graded.map_mem f x.property⟩) =
      (Proj.map f hf).pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (by simp)
        (Proj.toTwistingSheaf 𝒜 rfl ⊤ x) := by
  have h := pullbackTwistingSheafIso_hom_app_toTwistingSheaf_top f hf a ha hcover x
  apply (ConcreteCategory.bijective_of_isIso
    ((Proj.pullbackTwistingSheafIso f hf a ha hcover 1).hom.app ⊤)).injective
  rw [h]
  have key := congrArg
    (fun φ : Proj.twistingSheaf ℬ 1 ⟶ Proj.twistingSheaf ℬ 1 =>
      (ConcreteCategory.hom (φ.app ⊤))
        (Proj.toTwistingSheaf ℬ rfl ⊤ ⟨f x, Graded.map_mem f x.property⟩))
    (Proj.pullbackTwistingSheafIso f hf a ha hcover 1).inv_hom_id
  simpa [Scheme.Modules.Hom.comp_app] using key

/-- The universal quotient sends the pullback of a global section to its image under the
degree-one relative twisting section map of the symmetric algebra. -/
theorem universalQuotient_app_pullbackSectionsLE_top {T : Scheme.{u}} (F : T.Modules)
    [F.IsQuasicoherent] (e : Γ(F, ⊤)) :
    (universalQuotient T F).app ⊤
        ((projection T F).pullbackSectionsLE F ⊤ ⊤ (by simp) e) =
      (((gradedSymmetricAlgebra T).obj ⟨F, inferInstance⟩).obj.relativeProjToTwistingSheaf
        Nat.cast_one).app ⊤
        ((gradedSymmetricAlgebraXOneIso ⟨F, inferInstance⟩).inv.app ⊤ e) := by
  rw [Scheme.Hom.pullbackSectionsLE_top]
  exact universalQuotient_app_pullbackSections T F ⊤ e

/-- The polynomial-step isomorphism (pullback congruence along `cmpHom = Proj.map f`
followed by the pullback-twisting isomorphism) sends the pulled-back twisting section of
the basis element `b a` to the coordinate section `X a`, assuming `f` sends each basis
generator to its coordinate. -/
theorem polyStep_section_formula {R M ι : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [GradedRing (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)]
    (b : Module.Basis ι R M)
    (f : TauCeti.SymmetricAlgebra.homogeneousSubmodule R M →+*ᵍ
      MvPolynomial.homogeneousSubmodule ι R)
    (hf : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι R) ≤
      HomogeneousIdeal.map f
        (HomogeneousIdeal.irrelevant (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)))
    (hfX : ∀ a, f (SymmetricAlgebra.ι R M (b a)) = MvPolynomial.X a)
    (ha : ∀ i, SymmetricAlgebra.ι R M (b i) ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule R M 1)
    (hcover : ⨆ i, Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
      (SymmetricAlgebra.ι R M (b i)) = ⊤)
    (cmpHom : Proj (MvPolynomial.homogeneousSubmodule ι R) ⟶
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M))
    (hcmp : cmpHom = Proj.map f hf) (a : ι) :
    (((Scheme.Modules.pullbackCongr hcmp).app _
        ≪≫ Proj.pullbackTwistingSheafIso f hf
          (fun i => SymmetricAlgebra.ι R M (b i)) ha hcover 1).hom).app ⊤
        (cmpHom.pullbackSectionsLE
          (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) 1)
          ⊤ ⊤ (by simp)
          (Proj.toTwistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) rfl ⊤
            ⟨SymmetricAlgebra.ι R M (b a), ha a⟩)) =
      Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule ι R) rfl ⊤
        ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩ := by
  simp only [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Iso.app_hom]
  rw [Scheme.Hom.pullbackSectionsLE_congr]
  exact (pullbackTwistingSheafIso_hom_app_toTwistingSheaf_top f hf
      (fun i => SymmetricAlgebra.ι R M (b i)) ha hcover
      ⟨SymmetricAlgebra.ι R M (b a), ha a⟩).trans
    (congrArg (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule ι R) rfl ⊤)
      (Subtype.ext (hfX a)))

/-- For a graded homomorphism `g` and a morphism `c : Proj ℬ ⟶ Proj 𝒜` equal to `Proj.map g`,
the pullback-twisting isomorphism along `Proj.map g` exists over `c` and sends the pulled-back
twisting section of each degree-one element `a i` to the twisting section of `g (a i)`. -/
theorem exists_pullbackTwistingSheaf_iso_section {A B σ τ : Type u}
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (g : 𝒜 →+*ᵍ ℬ)
    (hg : HomogeneousIdeal.irrelevant ℬ ≤ HomogeneousIdeal.map g (HomogeneousIdeal.irrelevant 𝒜))
    (c : Proj ℬ ⟶ Proj 𝒜) (hc : c = Proj.map g hg) {ι : Type*} (a : ι → A)
    (ha : ∀ i, a i ∈ 𝒜 1) (hcover : ⨆ i, Proj.basicOpen 𝒜 (a i) = ⊤) (y : ι → B)
    (hy : ∀ i, y i ∈ ℬ 1) (hgy : ∀ i, g (a i) = y i) :
    ∃ α : (Scheme.Modules.pullback c).obj (Proj.twistingSheaf 𝒜 1) ≅ Proj.twistingSheaf ℬ 1,
      ∀ i, α.hom.app ⊤ (c.pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ c.preimage_top.ge
        (Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨a i, ha i⟩)) =
          Proj.toTwistingSheaf ℬ rfl ⊤ ⟨y i, hy i⟩ := by
  subst hc
  exact ⟨Proj.pullbackTwistingSheafIso g hg a ha hcover 1, fun i =>
    (pullbackTwistingSheafIso_hom_app_toTwistingSheaf_top g hg a ha hcover ⟨a i, ha i⟩).trans
    (congrArg (Proj.toTwistingSheaf ℬ rfl ⊤) (Subtype.ext (hgy i)))⟩

/-- If degree-one elements `a i` cover `Proj 𝒜`, then their images under a graded homomorphism
`f` cover `Proj ℬ`. -/
theorem iSup_basicOpen_map_eq_top {A B σ τ : Type u}
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant 𝒜))
    {ι : Type*} (a : ι → A)
    (h : ⨆ i, Proj.basicOpen 𝒜 (a i) = ⊤) :
    ⨆ i, Proj.basicOpen ℬ (f (a i)) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  rw [TopologicalSpace.Opens.mem_iSup]
  have hx : (Proj.map f hf) x ∈ ⨆ i, Proj.basicOpen 𝒜 (a i) := by
    rw [h]
    trivial
  rw [TopologicalSpace.Opens.mem_iSup] at hx
  obtain ⟨i, hi⟩ := hx
  refine ⟨i, ?_⟩
  have hi' : x ∈ (Proj.map f hf) ⁻¹ᵁ Proj.basicOpen 𝒜 (a i) := hi
  rwa [Proj.map_preimage_basicOpen] at hi'

/-- The chart step of the affine comparison: there is an isomorphism from the pullback along
the chart morphism of the degree-one twisting sheaf of the graded sections to the degree-one
twisting sheaf of the symmetric algebra, sending the pulled-back twisting section of the
degree-one direct-sum element of a basis element to the twisting section of that basis
element. -/
theorem affineChartTwistIso_section {T : Scheme.{u}} [IsAffine T] (F : T.Modules)
    [F.IsQuasicoherent] {ι : Type u}
    [instG : GradedRing (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(T, ⊤) Γ(F, ⊤))]
    (b : Module.Basis ι Γ(T, ⊤) Γ(F, ⊤))
    (hinst : instG =
      (SymmetricAlgebra.gradedAlgebra Γ(T, ⊤) Γ(F, ⊤))) :
    ∃ α : (Scheme.Modules.pullback
        (HodgeAtoms.Stack.projectiveBundleChartToRelProj
          (⟨F, inferInstance⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf T)
          ⟨⊤, isAffineOpen_top T⟩)).obj
        (Proj.twistingSheaf
          (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra T).obj
            (⟨F, inferInstance⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf T)).obj.gradedSectionsGrading ⊤) 1) ≅
      Proj.twistingSheaf (SymmetricAlgebra.grading Γ(T, ⊤) Γ(F, ⊤)) 1,
    ∀ a : ι, α.hom.app ⊤
        ((HodgeAtoms.Stack.projectiveBundleChartToRelProj
            (⟨F, inferInstance⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf T)
            ⟨⊤, isAffineOpen_top T⟩).pullbackSectionsLE
          (Proj.twistingSheaf
            (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra T).obj
              (⟨F, inferInstance⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf T)).obj.gradedSectionsGrading ⊤) 1)
          ⊤ ⊤ (by simp)
          (Proj.toTwistingSheaf
            (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra T).obj
              (⟨F, inferInstance⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf T)).obj.gradedSectionsGrading ⊤)
            rfl ⊤
            ⟨DirectSum.of _ 1
              ((gradedSymmetricAlgebraXOneIso ⟨F, inferInstance⟩).inv.app ⊤ (b a)),
              (((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra T).obj
                (⟨F, inferInstance⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf T)).obj.of_mem_gradedSectionsGrading 1 _)⟩)) =
      Proj.toTwistingSheaf (SymmetricAlgebra.grading Γ(T, ⊤) Γ(F, ⊤)) rfl ⊤
        ⟨SymmetricAlgebra.ι Γ(T, ⊤) Γ(F, ⊤) (b a),
          by simp [SymmetricAlgebra.grading]⟩ := by
  subst hinst
  set fwd := HodgeAtoms.Stack.symmetricAlgebraSectionsGradedHom ⟨F, inferInstance⟩ ⊤
    (isAffineOpen_top T) with hfwd_def
  set invG := HodgeAtoms.Stack.symmetricAlgebraSectionsGradedHomInv ⟨F, inferInstance⟩ ⊤
    (isAffineOpen_top T) with hinvG_def
  have hfwdIrrel := HodgeAtoms.Stack.symmetricAlgebraSectionsGradedHom_irrelevant
    ⟨F, inferInstance⟩ ⊤ (isAffineOpen_top T)
  have hinvIrrel := HodgeAtoms.Stack.symmetricAlgebraSectionsGradedHomInv_irrelevant
    ⟨F, inferInstance⟩ ⊤ (isAffineOpen_top T)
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
  have hcoverG := iSup_basicOpen_map_eq_top fwd hfwdIrrel
    (fun i => SymmetricAlgebra.ι Γ(T, ⊤) Γ(F, ⊤) (b i)) hcoverH
  set eC := Proj.mapIso fwd invG
    (fun x => (gradedSymmetricAlgebraSectionsEquiv ⟨F, inferInstance⟩
      (isAffineOpen_top T)).apply_symm_apply x)
    (fun x => (gradedSymmetricAlgebraSectionsEquiv ⟨F, inferInstance⟩
      (isAffineOpen_top T)).symm_apply_apply x) with heC_def
  set chartToRel := HodgeAtoms.Stack.projectiveBundleChartToRelProj
    ⟨F, inferInstance⟩ ⟨⊤, isAffineOpen_top T⟩ with hchartToRel_def
  have heCinv : eC.inv = chartToRel := Proj.mapIso_inv fwd invG _ _
  have hc : chartToRel = Proj.map invG hinvIrrel :=
    heCinv.symm.trans (Proj.mapIso_inv fwd invG _ _)
  have hι : ∀ t : Γ(F, ⊤), fwd (SymmetricAlgebra.ι Γ(T, ⊤) Γ(F, ⊤) t) =
      DirectSum.of _ 1 ((gradedSymmetricAlgebraXOneIso ⟨F, inferInstance⟩).inv.app ⊤ t) := by
    intro t
    have h := HodgeAtoms.Stack.gradedSymmetricAlgebraSectionsEquiv_symm_of_one
      ⟨F, inferInstance⟩ ⟨⊤, isAffineOpen_top T⟩ t
    have h2 := congrArg
      (gradedSymmetricAlgebraSectionsEquiv ⟨F, inferInstance⟩ (isAffineOpen_top T)) h
    rw [AlgEquiv.apply_symm_apply] at h2
    exact h2.symm
  have hgy : ∀ i, invG (fwd (SymmetricAlgebra.ι Γ(T, ⊤) Γ(F, ⊤) (b i))) =
      SymmetricAlgebra.ι Γ(T, ⊤) Γ(F, ⊤) (b i) := by
    intro i
    show (gradedSymmetricAlgebraSectionsEquiv ⟨F, inferInstance⟩ (isAffineOpen_top T)).symm
        ((gradedSymmetricAlgebraSectionsEquiv ⟨F, inferInstance⟩ (isAffineOpen_top T))
          (SymmetricAlgebra.ι Γ(T, ⊤) Γ(F, ⊤) (b i))) =
        SymmetricAlgebra.ι Γ(T, ⊤) Γ(F, ⊤) (b i)
    exact AlgEquiv.symm_apply_apply _ _
  obtain ⟨α, hα⟩ := exists_pullbackTwistingSheaf_iso_section invG hinvIrrel chartToRel hc
    (fun i => fwd (SymmetricAlgebra.ι Γ(T, ⊤) Γ(F, ⊤) (b i)))
    (fun i => Graded.map_mem fwd (haH i)) hcoverG
    (fun i => SymmetricAlgebra.ι Γ(T, ⊤) Γ(F, ⊤) (b i)) haH hgy
  refine ⟨α, fun a => ?_⟩
  exact (congrArg (fun s ↦ α.hom.app ⊤
      (chartToRel.pullbackSectionsLE _ ⊤ ⊤ chartToRel.preimage_top.ge s))
    (congrArg (Proj.toTwistingSheaf _ rfl ⊤) (Subtype.ext (hι (b a)))).symm).trans (hα a)

/-- The affine basis-coordinate comparison identifies the tautological invertible sheaf on the
projective bundle with the degree-one twisting sheaf on the polynomial `Proj`, and the
identification sends the universal-quotient section of each basis element to the corresponding
coordinate section. -/
@[blueprint "affine_bundle_o1_section_formula"]
theorem affineBundleBasisComparison_o1_section {T : Scheme.{u}} [IsAffine T] (F : T.Modules)
    [F.IsQuasicoherent] (ι : Type u) (b : Module.Basis ι Γ(T, ⊤) Γ(F, ⊤)) :
    ∃ α : (Scheme.Modules.pullback
        (HodgeAtoms.affineBundleBasisComparison T F ι b).hom).obj
        (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι Γ(T, ⊤)) 1,
      ∀ a : ι, α.hom.app ⊤
          ((HodgeAtoms.affineBundleBasisComparison T F ι b).hom.pullbackSectionsLE
            (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj ⊤ ⊤ (by simp)
            ((eqToHom (show
                (Scheme.Modules.pullback
                    (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj
                      ⟨F, inferInstance⟩).hom).obj
                    (twistingSheaf T F 1).obj =
                  (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj from
                (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj _ _).symm)).app ⊤
              ((HodgeAtoms.Stack.projectiveBundleIsoRelativeProj
                  ⟨F, inferInstance⟩).hom.pullbackSectionsLE
                (twistingSheaf T F 1).obj ⊤ ⊤ (by simp)
                ((universalQuotient T F).app ⊤
                  ((projection T F).pullbackSectionsLE F ⊤ ⊤ (by simp) (b a)))))) =
        Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule ι Γ(T, ⊤)) rfl ⊤
          ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩ := by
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
  obtain ⟨iRel, hiRel⟩ := HodgeAtoms.tautologicalO1_chart_relProj_twist
    (⟨F, inferInstance⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf T)
    ⟨⊤, isAffineOpen_top T⟩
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
  let grading : GradedRing (SymmetricAlgebra.grading Γ(T, ⊤) Γ(F, ⊤)) :=
    inferInstance
  letI gradingTau : GradedRing
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(T, ⊤) Γ(F, ⊤)) := grading
  obtain ⟨symStep, hsymG⟩ := affineChartTwistIso_section F b rfl
  let topStep : (Scheme.Modules.pullback topChart).obj
        (HodgeAtoms.Stack.schemeTautologicalO1
          (⟨F, inferInstance⟩ : TauCeti.AlgebraicGeometry.QuasicoherentSheaf T)).obj ≅
      Proj.twistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(T, ⊤) Γ(F, ⊤)) 1 :=
    (Scheme.Modules.pullback topChart).mapIso (eqToIso hO1obj) ≪≫
      (Scheme.Modules.pullbackComp topChart isoRel.hom).app _ ≪≫
      (Scheme.Modules.pullbackCongr hcomp1).app _ ≪≫
      (Scheme.Modules.pullbackComp chartToRel ιrel).symm.app _ ≪≫
      (Scheme.Modules.pullback chartToRel).mapIso iRel ≪≫
      symStep
  let cmp := HodgeAtoms.basisProjComparison.{0, u} Γ(T, ⊤) Γ(F, ⊤) ι
    (gradedRing := gradingTau) b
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
  let polyStep : (Scheme.Modules.pullback cmp.hom).obj
        (Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(T, ⊤) Γ(F, ⊤)) 1) ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι Γ(T, ⊤)) 1 :=
    (Scheme.Modules.pullbackCongr hcmp).app _ ≪≫
      Proj.pullbackTwistingSheafIso f hf
        (fun i => SymmetricAlgebra.ι Γ(T, ⊤) Γ(F, ⊤) (b i)) haH hcoverH 1
  have hfX : ∀ a, f (SymmetricAlgebra.ι Γ(T, ⊤) Γ(F, ⊤) (b a)) = MvPolynomial.X a := by
    intro a
    show (SymmetricAlgebra.equivMvPolynomial b)
        (SymmetricAlgebra.ι Γ(T, ⊤) Γ(F, ⊤) (b a)) = MvPolynomial.X a
    exact SymmetricAlgebra.equivMvPolynomial_ι_apply b a
  have hpoly : ∀ a : ι, polyStep.hom.app ⊤
      (cmp.hom.pullbackSectionsLE
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(T, ⊤) Γ(F, ⊤)) 1)
        ⊤ ⊤ (by simp)
        (Proj.toTwistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(T, ⊤) Γ(F, ⊤)) rfl ⊤
          ⟨SymmetricAlgebra.ι Γ(T, ⊤) Γ(F, ⊤) (b a), haH a⟩)) =
      Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule ι Γ(T, ⊤)) rfl ⊤
        ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩ := fun a => polyStep_section_formula b f hf hfX haH hcoverH cmp.hom hcmp a
  have hsym : ∀ a : ι, symStep.hom.app ⊤
      (chartToRel.pullbackSectionsLE (Proj.twistingSheaf (Ac.gradedSectionsGrading ⊤) 1)
        ⊤ ⊤ (by simp)
        (Proj.toTwistingSheaf (Ac.gradedSectionsGrading ⊤) rfl ⊤
          ⟨DirectSum.of _ 1
            ((gradedSymmetricAlgebraXOneIso ⟨F, inferInstance⟩).inv.app ⊤ (b a)),
            Ac.of_mem_gradedSectionsGrading 1 _⟩)) =
      Proj.toTwistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(T, ⊤) Γ(F, ⊤)) rfl ⊤
        ⟨SymmetricAlgebra.ι Γ(T, ⊤) Γ(F, ⊤) (b a), haH a⟩ :=
    fun a => hsymG a
  have htop : ∀ a : ι, topStep.hom.app ⊤
      (topChart.pullbackSectionsLE
        (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj ⊤ ⊤ (by simp)
        ((eqToHom (show
            (Scheme.Modules.pullback
                (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj
                  ⟨F, inferInstance⟩).hom).obj
                (twistingSheaf T F 1).obj =
              (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj from
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj _ _).symm)).app ⊤
          ((HodgeAtoms.Stack.projectiveBundleIsoRelativeProj
              ⟨F, inferInstance⟩).hom.pullbackSectionsLE
            (twistingSheaf T F 1).obj ⊤ ⊤ (by simp)
            ((universalQuotient T F).app ⊤
              ((projection T F).pullbackSectionsLE F ⊤ ⊤ (by simp) (b a)))))) =
      Proj.toTwistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(T, ⊤) Γ(F, ⊤)) rfl ⊤
        ⟨SymmetricAlgebra.ι Γ(T, ⊤) Γ(F, ⊤) (b a), haH a⟩ := by
    intro a
    have hU := universalQuotient_app_pullbackSectionsLE_top F (b a)
    have hI := hiRel ((gradedSymmetricAlgebraXOneIso ⟨F, inferInstance⟩).inv.app ⊤ (b a))
    have hiRel' : iRel.hom.app ⊤
        (ιrel.pullbackSectionsLE (Ac.relativeProjTwistingSheaf 1) ⊤ ⊤ (by simp)
          ((universalQuotient T F).app ⊤
            ((projection T F).pullbackSectionsLE F ⊤ ⊤ (by simp) (b a)))) =
        Proj.toTwistingSheaf (Ac.gradedSectionsGrading ⊤) rfl ⊤
          ⟨DirectSum.of _ 1
            ((gradedSymmetricAlgebraXOneIso ⟨F, inferInstance⟩).inv.app ⊤ (b a)),
            Ac.of_mem_gradedSectionsGrading 1 _⟩ :=
      (congrArg (fun s ↦ iRel.hom.app ⊤
        (ιrel.pullbackSectionsLE _ ⊤ ⊤ (by simp) s)) hU).trans hI
    exact (topStep_section topChart isoRel.hom chartToRel ιrel hcomp1 hO1obj iRel.hom
      symStep.hom _).trans
      ((congrArg (fun s ↦ symStep.hom.app ⊤
        (chartToRel.pullbackSectionsLE _ ⊤ ⊤ (by simp) s)) hiRel').trans (hsym a))
  have haff : (HodgeAtoms.affineBundleBasisComparison T F ι b).hom =
      cmp.hom ≫ topChart :=
    HodgeAtoms.affineBundleBasisComparison_hom_eq F ι b
  refine ⟨(Scheme.Modules.pullbackCongr haff).app _ ≪≫
    (Scheme.Modules.pullbackComp cmp.hom topChart).symm.app _ ≪≫
    (Scheme.Modules.pullback cmp.hom).mapIso topStep ≪≫
    polyStep, fun a => ?_⟩
  set s0 := ((eqToHom (show
                (Scheme.Modules.pullback
                    (HodgeAtoms.Stack.projectiveBundleIsoRelativeProj
                      ⟨F, inferInstance⟩).hom).obj
                    (twistingSheaf T F 1).obj =
                  (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj from
                (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj _ _).symm)).app ⊤
              ((HodgeAtoms.Stack.projectiveBundleIsoRelativeProj
                  ⟨F, inferInstance⟩).hom.pullbackSectionsLE
                (twistingSheaf T F 1).obj ⊤ ⊤ (by simp)
                ((universalQuotient T F).app ⊤
                  ((projection T F).pullbackSectionsLE F ⊤ ⊤ (by simp) (b a))))) with hs0def
  have hcompStep : ((Scheme.Modules.pullbackComp cmp.hom topChart).inv.app
        (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj).app ⊤
      (Scheme.Hom.pullbackSectionsLE (cmp.hom ≫ topChart)
        (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj ⊤ ⊤ (by simp)
        s0) =
      Scheme.Hom.pullbackSectionsLE cmp.hom
        ((Scheme.Modules.pullback topChart).obj (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj) ⊤ ⊤ (by simp)
        (Scheme.Hom.pullbackSectionsLE topChart
          (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj ⊤ ⊤ (by simp) s0) :=
    Scheme.Hom.pullbackSectionsLE_comp topChart (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj ⊤ cmp.hom ⊤
      (by simp) (by simp) s0
  simp only [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Iso.symm_hom, Iso.app_inv, Iso.app_hom, Scheme.Hom.pullbackSectionsLE_congr, hcompStep,
    Functor.mapIso_hom]
  have hnatStep : ((Scheme.Modules.pullback cmp.hom).map topStep.hom).app ⊤
        (Scheme.Hom.pullbackSectionsLE cmp.hom
          ((Scheme.Modules.pullback topChart).obj (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj) ⊤ ⊤ (by simp) (Scheme.Hom.pullbackSectionsLE topChart (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj ⊤ ⊤ (by simp) s0)) =
      Scheme.Hom.pullbackSectionsLE cmp.hom
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(T, ⊤) Γ(F, ⊤)) 1)
        ⊤ ⊤ (by simp) (topStep.hom.app ⊤ (Scheme.Hom.pullbackSectionsLE topChart (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj ⊤ ⊤ (by simp) s0)) :=
    Scheme.Hom.pullbackSectionsLE_naturality cmp.hom ((Scheme.Modules.pullback topChart).obj (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj) ⊤ ⊤ (by simp) topStep.hom (Scheme.Hom.pullbackSectionsLE topChart (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj ⊤ ⊤ (by simp) s0)
  have hnatStep2 : ((Scheme.Modules.pullback cmp.hom).mapIso topStep).hom.app ⊤ (Scheme.Hom.pullbackSectionsLE cmp.hom ((Scheme.Modules.pullback topChart).obj (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj) ⊤ ⊤ (by simp) (Scheme.Hom.pullbackSectionsLE topChart (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj ⊤ ⊤ (by simp) s0)) =
      Scheme.Hom.pullbackSectionsLE cmp.hom (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(T, ⊤) Γ(F, ⊤)) 1) ⊤ ⊤ (by simp) (topStep.hom.app ⊤ (Scheme.Hom.pullbackSectionsLE topChart (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj ⊤ ⊤ (by simp) s0)) :=
    hnatStep
  calc _ = polyStep.hom.app ⊤
        (((Scheme.Modules.pullback cmp.hom).mapIso topStep).hom.app ⊤ (Scheme.Hom.pullbackSectionsLE cmp.hom ((Scheme.Modules.pullback topChart).obj (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj) ⊤ ⊤ (by simp) (Scheme.Hom.pullbackSectionsLE topChart (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj ⊤ ⊤ (by simp) s0))) :=
      ConcreteCategory.comp_apply _ _ _
    _ = polyStep.hom.app ⊤
        (Scheme.Hom.pullbackSectionsLE cmp.hom (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(T, ⊤) Γ(F, ⊤)) 1) ⊤ ⊤ (by simp)
          (topStep.hom.app ⊤ (Scheme.Hom.pullbackSectionsLE topChart (HodgeAtoms.Stack.schemeTautologicalO1 ⟨F, inferInstance⟩).obj ⊤ ⊤ (by simp) s0))) :=
      congrArg (fun s => polyStep.hom.app ⊤ s) hnatStep2
    _ = polyStep.hom.app ⊤
        (Scheme.Hom.pullbackSectionsLE cmp.hom (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(T, ⊤) Γ(F, ⊤)) 1) ⊤ ⊤ (by simp)
          (Proj.toTwistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(T, ⊤) Γ(F, ⊤)) rfl ⊤
            ⟨SymmetricAlgebra.ι Γ(T, ⊤) Γ(F, ⊤) (b a), haH a⟩)) :=
      congrArg (fun s => polyStep.hom.app ⊤ (Scheme.Hom.pullbackSectionsLE cmp.hom (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(T, ⊤) Γ(F, ⊤)) 1) ⊤ ⊤ (by simp) s)) (htop a)
    _ = Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule ι Γ(T, ⊤)) rfl ⊤
          ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩ :=
        hpoly a

end HodgeAtoms

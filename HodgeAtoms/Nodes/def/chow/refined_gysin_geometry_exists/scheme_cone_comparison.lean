module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
import HodgeAtoms.Nodes.«def».chow.deformation_space.api
import HodgeAtoms.Nodes.«def».chow.deformation_space.comparison_symbol
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.canonical_special_fibre
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.flat_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.geometric_chain_left_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_chart_law
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_degree_one_injective.associated_graded_degree_one_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.pullback_transport_apply
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.conormal_square_section_formula
import StacksFrontier.AlgebraicGeometry.Descent.SectionsPullbackComparison.GeneratingFamily

/-!
# Scheme-level normal cone comparison from a deformation-space comparison

For an arbitrary Cartesian square `(h, r)` of closed immersions `i_Z : U_Z ⟶ T_Z` and
`i_Y : U_Y ⟶ T_Y` (with no flatness assumption on `r`), any parameter-preserving morphism
`m : D(i_Z) ⟶ D(i_Y)` of deformation spaces over `r` restricts on the canonical special fibres
to a morphism `p : C(i_Z) ⟶ C(i_Y)` over `h` whose induced linear form on `I_Y / I_Y²` agrees
with `conormalCartesianMap sq` followed by the canonical linear form of `C(i_Z)`.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms.Stack

universe u

private theorem schemeCone_spec_associatedGraded_hom_ext {R : CommRingCat.{u}} (I : Ideal R)
    {Q : Scheme.{u}} (χ₁ χ₂ : Q ⟶ Spec (CommRingCat.of I.AssociatedGraded))
    (h : χ₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap R I.AssociatedGraded)) =
      χ₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap R I.AssociatedGraded)))
    (h1 : ∀ x : ↥(I ^ 1), χ₁.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk I 1 x)) =
      χ₂.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk I 1 x))) : χ₁ = χ₂ := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of I.AssociatedGraded)).inv]
  apply CommRingCat.hom_ext
  refine associatedGradedDegreeOneExt I (fun x => ?_) h1
  have h2 := congrArg (fun f => (Scheme.ΓSpecIso R).inv ≫ f.appTop) h
  simp only [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality] at h2
  simp only [Category.assoc] at h2
  have h3 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h2) x.1
  have hx : Ideal.AssociatedGraded.mk I 0 x = algebraMap R I.AssociatedGraded x.1 :=
    Ideal.AssociatedGraded.mk_zero x
  rw [hx]
  exact h3

private theorem schemeCone_exists_chart_factor {X : Scheme.{u}}
    {F : X.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u}}
    {α : (Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ X.presheaf ⟶ F}
    (H : NatTrans.Coequifibered α) (W : X.AffineZariskiSite) {Q : Scheme.{u}}
    (c : Q ⟶ (Scheme.AffineZariskiSite.relativeGluingData H).glued) (b : Q ⟶ W.1.toScheme)
    (h : c ≫ (Scheme.AffineZariskiSite.relativeGluingData H).toBase = b ≫ W.1.ι) :
    ∃ χ : Q ⟶ Spec (F.obj (op W)),
      c = χ ≫ (Scheme.AffineZariskiSite.relativeGluingData H).cover.f W ∧
      χ ≫ Spec.map (α.app (op W)) = b ≫ W.2.isoSpec.hom := by
  have hp := Scheme.AffineZariskiSite.isPullback_relativeGluingData_cover H W
  refine ⟨hp.lift b c h.symm, (hp.lift_snd _ _ _).symm, ?_⟩
  refine (cancel_mono W.2.isoSpec.inv).1
    ((Category.assoc _ _ _).trans ((hp.lift_fst _ _ _).trans ?_))
  exact ((Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (Iso.hom_inv_id _)).trans
    (Category.comp_id _))).symm

private theorem schemeCone_ambientComparison_mono_and_over {U T : Scheme.{u}} (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i] :
    Mono (HodgeAtoms.normalConeAmbientComparison i) ∧
      HodgeAtoms.normalConeAmbientComparison i ≫ (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).toBase = i.normalConeToBase ≫ i := by
  let G := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
  let e := (Over.forget U).mapIso (HodgeAtoms.normalConeAmbientGluingIso i)
  have he : HodgeAtoms.normalConeAmbientComparison i = e.hom ≫ pullback.fst G.toBase i :=
    (HodgeAtoms.normalConeAmbientGluingIso_spec i).symm
  have hw : e.hom ≫ pullback.snd G.toBase i = i.normalConeToBase :=
    Over.w (HodgeAtoms.normalConeAmbientGluingIso i).hom
  constructor
  · rw [he]; infer_instance
  · rw [he, Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ i) hw

private theorem schemeCone_appLE_mem_ker {U U' T T' : Scheme.{u}} {i : U ⟶ T} {i' : U' ⟶ T'}
    {g : U' ⟶ U} {r : T' ⟶ T}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i']
    (w : i' ≫ r = g ≫ i) (W : T.affineOpens) (V : T'.affineOpens) (hVW : V.1 ≤ r ⁻¹ᵁ W.1)
    (x : Γ(T, W.1)) (hx : x ∈ i.ker.ideal W) : r.appLE W.1 V.1 hVW x ∈ i'.ker.ideal V := by
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at hx ⊢
  have h₀ : i' ⁻¹ᵁ V.1 ≤ (g ≫ i) ⁻¹ᵁ W.1 := by rw [← w]; exact i'.preimage_mono hVW
  have hg : i' ⁻¹ᵁ V.1 ≤ g ⁻¹ᵁ (i ⁻¹ᵁ W.1) := h₀
  have h₁ : r.appLE W.1 V.1 hVW ≫ i'.app V.1 =
      i.app W.1 ≫ g.appLE (i ⁻¹ᵁ W.1) (i' ⁻¹ᵁ V.1) hg := by
    have e₁ : r.appLE W.1 V.1 hVW ≫ i'.app V.1 =
        (i' ≫ r).appLE W.1 (i' ⁻¹ᵁ V.1) (i'.preimage_mono hVW) := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    have e₂ : i.app W.1 ≫ g.appLE (i ⁻¹ᵁ W.1) (i' ⁻¹ᵁ V.1) hg =
        (g ≫ i).appLE W.1 (i' ⁻¹ᵁ V.1) h₀ := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    have e₃ : ∀ (k k' : U' ⟶ T) (_ : k = k') (h : i' ⁻¹ᵁ V.1 ≤ k ⁻¹ᵁ W.1)
        (h' : i' ⁻¹ᵁ V.1 ≤ k' ⁻¹ᵁ W.1), k.appLE W.1 (i' ⁻¹ᵁ V.1) h =
          k'.appLE W.1 (i' ⁻¹ᵁ V.1) h' := fun k k' hk _ _ => by subst hk; rfl
    exact e₁.trans ((e₃ _ _ w _ _).trans e₂.symm)
  have h₂ := congrArg (fun k => k.hom x) h₁
  exact h₂.trans ((congrArg (g.appLE (i ⁻¹ᵁ W.1) (i' ⁻¹ᵁ V.1) hg).hom hx).trans (map_zero _))

private theorem schemeCone_zeroSection_map {T T' : Scheme.{u}} (r : T' ⟶ T) :
    (AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 T') fun _ => 0) ≫
        AffineSpace.map PUnit.{u + 1} r =
      r ≫ AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 T) fun _ => 0 := by
  refine AffineSpace.hom_ext ?_ fun k => ?_
  · rw [Category.assoc, Category.assoc, AffineSpace.map_over, AffineSpace.homOfVector_over,
      AffineSpace.homOfVector_over_assoc, Category.id_comp, Category.comp_id]
  · rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply, AffineSpace.map_appTop_coord, AffineSpace.homOfVector_appTop_coord,
      AffineSpace.homOfVector_appTop_coord, map_zero]

/-- Any morphism `s` from the normal cone of `i : U ⟶ T` to the deformation space of `i.ker`
satisfying `IsCanonicalDeformationSpecialFibre i s` is uniquely determined and therefore forms a
Cartesian square with the zero section of `𝔸¹_T`. -/
theorem isPullback_of_isCanonicalDeformationSpecialFibre {U T : Scheme.{u}} (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i]
    {s : (Over.mk i.normalConeToBase).left ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left}
    (hs : IsCanonicalDeformationSpecialFibre i s) :
    IsPullback s (i.normalConeToBase ≫ i) (Scheme.IdealSheafData.deformationSpace i.ker).hom
      (AffineSpace.homOfVector (𝟙 T) fun _ => 0) := by
  obtain ⟨s₀, hs₀, hsp₀⟩ := exists_isCanonicalDeformationSpecialFibre i
  obtain ⟨hsb, hsc⟩ := (isCanonicalDeformationSpecialFibre_iff i s).1 hs
  obtain ⟨hsb₀, hsc₀⟩ := (isCanonicalDeformationSpecialFibre_iff i s₀).1 hs₀
  obtain ⟨hκ, hκb⟩ := schemeCone_ambientComparison_mono_and_over i
  let κ := HodgeAtoms.normalConeAmbientComparison i
  let π := i.normalConeToBase
  let D := Scheme.IdealSheafData.deformationSpace i.ker
  let p' : (Over.mk i.normalConeToBase).left ⟶ (Over.mk i.normalConeToBase).left :=
    hsp₀.lift s (π ≫ i) (hsb.trans (Category.assoc _ _ _).symm)
  have h₁ : p' ≫ s₀ = s := hsp₀.lift_fst _ _ _
  have h₂ : p' ≫ π ≫ i = π ≫ i := hsp₀.lift_snd _ _ _
  suffices hpp : p' = 𝟙 _ by
    have hss : s = s₀ := h₁.symm.trans ((congrArg (· ≫ s₀) hpp).trans (Category.id_comp s₀))
    exact hss.symm ▸ hsp₀
  let b : (Over.mk i.normalConeToBase).left ⟶ T := π ≫ i
  have hcov : TopologicalSpace.IsOpenCover (fun W : T.affineOpens => b ⁻¹ᵁ W.1) := by
    refine TopologicalSpace.IsOpenCover.mk (eq_top_iff.2 fun y _ => ?_)
    obtain ⟨W, hW, hyW, -⟩ := exists_isAffineOpen_mem_and_subset (x := b y) (U := ⊤) trivial
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨W, hW⟩, hyW⟩
  refine Scheme.Cover.hom_ext (Scheme.openCoverOfIsOpenCover _ _ hcov) _ _ fun W => ?_
  let N := b ⁻¹ᵁ W.1
  let j := N.ι
  change j ≫ p' = j ≫ 𝟙 _
  let W₀ : T.AffineZariskiSite := ⟨W.1, W.2⟩
  let bW : N.toScheme ⟶ W.1.toScheme := b ∣_ W.1
  have hbW : bW ≫ W.1.ι = j ≫ b := morphismRestrict_ι b W.1
  let HG := gradedStructureMap_coequifibered i.ker
  let HE := Scheme.IdealSheafData.extReesStructureMap_coequifibered i.ker
  obtain ⟨χ₁, hχ₁, hχ₁b⟩ := schemeCone_exists_chart_factor HG W₀ ((j ≫ p') ≫ κ) bW
    ((Category.assoc _ _ _).trans ((congrArg ((j ≫ p') ≫ ·) hκb).trans
      ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) h₂).trans hbW.symm))))
  obtain ⟨χ₂, hχ₂, hχ₂b⟩ := schemeCone_exists_chart_factor HG W₀ (j ≫ κ) bW
    ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hκb).trans hbW.symm))
  have hDb : D.hom ≫ (𝔸(PUnit.{u + 1}; T) ↘ T) =
      (Scheme.AffineZariskiSite.relativeGluingData HE).toBase :=
    Scheme.IdealSheafData.deformationSpace_base i.ker
  have hsT : s ≫ (Scheme.AffineZariskiSite.relativeGluingData HE).toBase = b := by
    rw [← hDb, ← Category.assoc]
    refine (congrArg (· ≫ (𝔸(PUnit.{u + 1}; T) ↘ T)) hsb).trans ?_
    rw [Category.assoc, Category.assoc, AffineSpace.homOfVector_over, Category.comp_id]
    rfl
  obtain ⟨ξ, hξ, -⟩ := schemeCone_exists_chart_factor HE W₀ (j ≫ s) bW
    ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hsT).trans hbW.symm))
  have hξ₀ : (j ≫ p') ≫ s₀ = ξ ≫ (Scheme.AffineZariskiSite.relativeGluingData HE).cover.f W₀ :=
    (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) h₁).trans hξ)
  have hχ : χ₁ = χ₂ :=
    schemeCone_spec_associatedGraded_hom_ext (R := Γ(T, W.1)) (i.ker.ideal W) χ₁ χ₂
      (hχ₁b.trans hχ₂b.symm) fun x =>
        (hsc₀ W₀ N.toScheme (j ≫ p') χ₁ ξ hχ₁ hξ₀ x).symm.trans (hsc W₀ N.toScheme j χ₂ ξ hχ₂ hξ x)
  refine (cancel_mono κ).1 ?_
  rw [Category.comp_id]
  exact hχ₁.trans ((congrArg (· ≫ (Scheme.AffineZariskiSite.relativeGluingData HG).cover.f W₀)
    hχ).trans hχ₂.symm)

/-- Evaluating the linear form of a point of a normal cone on a chart over an affine open `W` gives
the pullback of the degree-one class of `x`. -/
private theorem schemeCone_linearForm_conormalClass {U T : Scheme.{u}} (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i] (S : Over U) (c : S ⟶ Over.mk i.normalConeToBase)
    (W : T.affineOpens) (hS : (⊤ : S.left.Opens) ≤ S.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1))
    (χ : S.left ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded))
    (hχ : c.left ≫ HodgeAtoms.normalConeAmbientComparison i =
      χ ≫ (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).cover.f W)
    (x : ↥(i.ker.ideal W ^ 1)) (hx : (x : Γ(T, W.1)) ∈ i.ker.sections W.1) :
    (relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal S
        (c ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver)).app ⊤
      (S.hom.pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ W.1) ⊤ hS
        (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ W.1)
          (i.pullbackSections i.ker.sheaf W.1 (i.ker.sectionMk x hx)))) =
      χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x)) := by
  let ℓ := relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal S
    (c ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver)
  have hc : c.left ≫ (HodgeAtoms.normalConeAmbientGluingIso i).hom.left ≫
      pullback.fst (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).toBase i =
      χ ≫ (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).cover.f W :=
    (congrArg (c.left ≫ ·) (HodgeAtoms.normalConeAmbientGluingIso_spec i)).trans hχ
  have h := (isNormalConeDegreeOneEmbedding_canonical i).chart_eval S c W χ hc x
  dsimp only at h
  have hm : (normalConeCanonicalDegreeOne i).app (op S) c ≫
      (Scheme.Modules.pullbackObjUnitIso S.hom).hom = ℓ := by
    refine (congrArg (· ≫ (Scheme.Modules.pullbackObjUnitIso S.hom).hom)
      (normalConeCanonicalDegreeOne_app i S c)).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (ℓ ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id _))
  let F : ((Scheme.Modules.pullback S.hom).obj i.conormal.obj ⟶ 𝟙_ S.left.Modules) →
      Γ(S.left, S.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1)) := fun k =>
    ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
      (i.conormalObjIsoPullbackKer.inv ≫
        (Scheme.Modules.pullbackPushforwardAdjunction S.hom).homEquiv _ _ k)).app W.1
      (i.ker.sectionMk x hx)
  have h₁ : F ℓ = S.left.presheaf.map (S.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op
      (χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x))) :=
    (congrArg F hm).symm.trans h
  have h₂ : F ℓ = ℓ.app (S.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1)) (S.hom.pullbackSections i.conormal.obj (i ⁻¹ᵁ W.1)
      (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ W.1)
        (i.pullbackSections i.ker.sheaf W.1 (i.ker.sectionMk x hx)))) :=
    (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply i _ W.1 _).trans
      (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply S.hom ℓ (i ⁻¹ᵁ W.1) _)
  have h' := h₂.symm.trans h₁
  have h'' := congrArg (S.left.presheaf.map (homOfLE hS).op) h'
  have hr : S.left.presheaf.map (homOfLE hS).op
      (S.left.presheaf.map (S.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op
        (χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x)))) =
      χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x)) := by
    rw [← CommRingCat.comp_apply, ← S.left.presheaf.map_comp,
      Subsingleton.elim ((S.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op ≫ (homOfLE hS).op) (𝟙 (op ⊤)),
      S.left.presheaf.map_id]
    rfl
  refine Eq.trans ?_ (h''.trans hr)
  refine (congrArg (fun z => Scheme.Modules.Hom.app ℓ ⊤ z)
    (Scheme.Hom.pullbackSectionsLE_apply (g := S.hom) (M := i.conormal.obj)
      (U := i ⁻¹ᵁ W.1) (V := ⊤) (hV := hS) _)).trans ?_
  exact congrArg (fun k => k (S.hom.pullbackSections i.conormal.obj (i ⁻¹ᵁ W.1)
    (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ W.1)
      (i.pullbackSections i.ker.sheaf W.1 (i.ker.sectionMk x hx)))))
    (ℓ.mapPresheaf.naturality (homOfLE hS).op)

/-- Pulling a linear functional `ℓ : f^* M ⟶ 𝒪_X` back along an open immersion `j = N.ι` evaluates
on a pulled-back section at `⊤` to `N.topIso.inv` applied to `ℓ.app N`. -/
private theorem schemeCone_openRestrict_linearForm_apply {X U : Scheme.{u}} (f : X ⟶ U)
    (M : U.Modules) (ℓ : (Scheme.Modules.pullback f).obj M ⟶ 𝟙_ X.Modules)
    (O : U.Opens) (N : X.Opens) (hNO : N ≤ f ⁻¹ᵁ O) (σ : Γ(M, O)) :
    have htop : (⊤ : N.toScheme.Opens) ≤ N.ι ⁻¹ᵁ N := fun y _ => y.2
    have htopO : (⊤ : N.toScheme.Opens) ≤ (N.ι ≫ f) ⁻¹ᵁ O :=
      htop.trans (N.ι.preimage_mono hNO)
    (N.topIso.inv).hom (ℓ.app N (f.pullbackSectionsLE M O N hNO σ)) =
      (((Scheme.Modules.pullbackComp N.ι f).inv.app M ≫ (Scheme.Modules.pullback N.ι).map ℓ ≫
          (Scheme.Modules.pullbackObjUnitIso N.ι).hom).app ⊤)
        ((N.ι ≫ f).pullbackSectionsLE M O ⊤ htopO σ) := by
  intro htop htopO
  have h1 := Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE f M O N.ι N hNO ℓ
    (W := ⊤) htop σ
  have h2 : (((Scheme.Modules.pullbackComp N.ι f).inv.app M ≫ (Scheme.Modules.pullback N.ι).map ℓ ≫
      (Scheme.Modules.pullbackObjUnitIso N.ι).hom).app ⊤)
      ((N.ι ≫ f).pullbackSectionsLE M O ⊤ htopO σ) =
      ((Scheme.Modules.pullbackObjUnitIso N.ι).hom.app ⊤)
        (N.ι.pullbackSectionsLE (𝟙_ X.Modules) N ⊤ htop (ℓ.app N (f.pullbackSectionsLE M O N hNO σ))) := by
    rw [← Category.assoc]
    exact congrArg ((Scheme.Modules.pullbackObjUnitIso N.ι).hom.app ⊤) h1
  rw [h2]
  have h3 : (N.ι ⁻¹ᵁ N) = ⊤ := eq_top_iff.2 htop
  have h4 : N.ι.pullbackSectionsLE (𝟙_ X.Modules) N ⊤ htop
      (ℓ.app N (f.pullbackSectionsLE M O N hNO σ)) =
      ((Scheme.Modules.pullback N.ι).obj (𝟙_ X.Modules)).presheaf.map (eqToHom h3.symm).op
        (N.ι.pullbackSections (𝟙_ X.Modules) N (ℓ.app N (f.pullbackSectionsLE M O N hNO σ))) := by
    rw [Scheme.Hom.pullbackSectionsLE_apply]
    rfl
  rw [h4]
  have hnat := congrArg (fun k => k (N.ι.pullbackSections (𝟙_ X.Modules) N
      (ℓ.app N (f.pullbackSectionsLE M O N hNO σ))))
    ((Scheme.Modules.pullbackObjUnitIso N.ι).hom.mapPresheaf.naturality (eqToHom h3.symm).op)
  refine Eq.trans ?_ hnat.symm
  change (N.topIso.inv).hom (ℓ.app N (f.pullbackSectionsLE M O N hNO σ)) =
    N.toScheme.presheaf.map (eqToHom h3.symm).op
      (((Scheme.Modules.pullbackObjUnitIso N.ι).hom.app (N.ι ⁻¹ᵁ N))
        (N.ι.pullbackSections (𝟙_ X.Modules) N (ℓ.app N (f.pullbackSectionsLE M O N hNO σ))))
  have hpu : ((Scheme.Modules.pullbackObjUnitIso N.ι).hom.app (N.ι ⁻¹ᵁ N))
      (N.ι.pullbackSections (𝟙_ X.Modules) N (ℓ.app N (f.pullbackSectionsLE M O N hNO σ))) =
      (N.ι.appLE N (N.ι ⁻¹ᵁ N) le_rfl).hom (ℓ.app N (f.pullbackSectionsLE M O N hNO σ)) :=
    HodgeAtoms.pullbackObjUnitIso_hom_app_pullbackSections N.ι N
      (ℓ.app N (f.pullbackSectionsLE M O N hNO σ))
  have h5 : (N.ι.appLE N (N.ι ⁻¹ᵁ N) le_rfl ≫ N.toScheme.presheaf.map (eqToHom h3.symm).op) =
      N.ι.appLE N ⊤ htop := by
    rw [Scheme.Hom.appLE_map]
  have h6 := congrArg (fun k => k.hom (ℓ.app N (f.pullbackSectionsLE M O N hNO σ)))
    (h5.trans (Stacks.AlgebraicGeometry.Scheme.Opens.ι_appLE_top N htop))
  exact h6.symm.trans (congrArg (N.toScheme.presheaf.map (eqToHom h3.symm).op) hpu).symm

/-- **Scheme-level normal cone linear form from deformation comparison.**
For any commuting square `sq : i_Z ≫ r = h ≫ i_Y` of closed immersions of schemes (with `r`
arbitrary, not assumed flat), if `m : D(i_Z) ⟶ D(i_Y)` is a parameter-preserving morphism of
deformation spaces over `r` and `p : C(i_Z) ⟶ C(i_Y)` over `h` satisfies `p.left ≫ s_Y = s_Z ≫ m`
for canonical special-fibre inclusions `s_Y` and `s_Z`, then the linear form on `I_Y / I_Y²`
pulled back along `p` equals `conormalSquareMap sq` followed by the canonical linear form of
`C(i_Z)`. -/
theorem scheme_normalCone_linearForm_of_square
    {U_Y U_Z T_Y T_Z : Scheme.{u}}
    {i_Y : U_Y ⟶ T_Y} {i_Z : U_Z ⟶ T_Z}
    [AlgebraicGeometry.IsClosedImmersion i_Y] [AlgebraicGeometry.IsClosedImmersion i_Z]
    {h : U_Z ⟶ U_Y} {r : T_Z ⟶ T_Y} (sq : i_Z ≫ r = h ≫ i_Y)
    (m : (Scheme.IdealSheafData.deformationSpace i_Z.ker).left ⟶
      (Scheme.IdealSheafData.deformationSpace i_Y.ker).left)
    (hm : m ≫ (Scheme.IdealSheafData.deformationSpace i_Y.ker).hom =
      (Scheme.IdealSheafData.deformationSpace i_Z.ker).hom ≫ AffineSpace.map PUnit.{u + 1} r)
    (s_Y : (Over.mk i_Y.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace i_Y.ker).left)
    (hs_Y : IsCanonicalDeformationSpecialFibre i_Y s_Y)
    (s_Z : (Over.mk i_Z.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace i_Z.ker).left)
    (hs_Z : IsCanonicalDeformationSpecialFibre i_Z s_Z)
    (p : (Over.map h).obj (Over.mk i_Z.normalConeToBase) ⟶ Over.mk i_Y.normalConeToBase)
    (hp : p.left ≫ s_Y = s_Z ≫ m) :
    relativeSpecSymmetricAlgebraPullbackHomEquiv i_Y.conormal
        ((Over.map h).obj (Over.mk i_Z.normalConeToBase))
        (p ≫ (MorphismProperty.Over.forget _ _ U_Y).map i_Y.normalConeToNormalSheafOver) =
      (Scheme.Modules.pullbackComp i_Z.normalConeToBase h).inv.app i_Y.conormal.obj ≫
        (Scheme.Modules.pullback i_Z.normalConeToBase).map (conormalSquareMap sq) ≫
          relativeSpecSymmetricAlgebraPullbackHomEquiv i_Z.conormal (Over.mk i_Z.normalConeToBase)
            ((MorphismProperty.Over.forget _ _ U_Z).map i_Z.normalConeToNormalSheafOver) := by
  obtain ⟨hsb_Y, hsc_Y⟩ := (isCanonicalDeformationSpecialFibre_iff i_Y s_Y).1 hs_Y
  obtain ⟨hsb_Z, hsc_Z⟩ := (isCanonicalDeformationSpecialFibre_iff i_Z s_Z).1 hs_Z
  obtain ⟨-, hκb_Y⟩ := schemeCone_ambientComparison_mono_and_over i_Y
  obtain ⟨-, hκb_Z⟩ := schemeCone_ambientComparison_mono_and_over i_Z
  let C_Z : Over U_Z := Over.mk i_Z.normalConeToBase
  let f : C_Z.left ⟶ U_Y := i_Z.normalConeToBase ≫ h
  let ε_Y := (MorphismProperty.Over.forget _ _ U_Y).map i_Y.normalConeToNormalSheafOver
  let ε_Z := (MorphismProperty.Over.forget _ _ U_Z).map i_Z.normalConeToNormalSheafOver
  let LHS : (Scheme.Modules.pullback f).obj i_Y.conormal.obj ⟶ 𝟙_ C_Z.left.Modules :=
    relativeSpecSymmetricAlgebraPullbackHomEquiv i_Y.conormal ((Over.map h).obj C_Z) (p ≫ ε_Y)
  let ℓ_Z : (Scheme.Modules.pullback i_Z.normalConeToBase).obj i_Z.conormal.obj ⟶
      𝟙_ C_Z.left.Modules :=
    relativeSpecSymmetricAlgebraPullbackHomEquiv i_Z.conormal C_Z ε_Z
  let RHS : (Scheme.Modules.pullback f).obj i_Y.conormal.obj ⟶ 𝟙_ C_Z.left.Modules :=
    (Scheme.Modules.pullbackComp i_Z.normalConeToBase h).inv.app i_Y.conormal.obj ≫
      (Scheme.Modules.pullback i_Z.normalConeToBase).map (conormalSquareMap sq) ≫ ℓ_Z
  change LHS = RHS
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  apply (Iso.cancel_iso_hom_left i_Y.conormalObjIsoPullbackKer.symm _ _).1
  apply ((Scheme.Modules.pullbackPushforwardAdjunction i_Y).homEquiv _ _).injective
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  let adj : ((Scheme.Modules.pullback f).obj i_Y.conormal.obj ⟶ 𝟙_ C_Z.left.Modules) →
      (i_Y.ker.sheaf ⟶ (Scheme.Modules.pushforward i_Y).obj
        ((Scheme.Modules.pushforward f).obj (𝟙_ C_Z.left.Modules))) := fun ℓ =>
    (Scheme.Modules.pullbackPushforwardAdjunction i_Y).homEquiv _ _
      (i_Y.conormalObjIsoPullbackKer.inv ≫
        (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ ℓ)
  change (adj LHS).app U s = (adj RHS).app U s
  refine TopCat.Presheaf.IsSheaf.section_ext C_Z.left.sheaf.property fun y hy => ?_
  have hfi : f ≫ i_Y = i_Z.normalConeToBase ≫ i_Z ≫ r :=
    (Category.assoc _ _ _).trans (congrArg (i_Z.normalConeToBase ≫ ·) sq.symm)
  have hyU : r (i_Z (i_Z.normalConeToBase y)) ∈ U := by
    have hy' : y ∈ (f ≫ i_Y) ⁻¹ᵁ U := by rwa [Scheme.Hom.comp_preimage]
    rw [hfi] at hy'
    exact hy'
  obtain ⟨W, hW, hyW, hWU⟩ := exists_isAffineOpen_mem_and_subset hyU
  obtain ⟨V, hV, hyV, hVW⟩ := exists_isAffineOpen_mem_and_subset (U := r ⁻¹ᵁ W) hyW
  let Wa : T_Y.affineOpens := ⟨W, hW⟩
  let Va : T_Z.affineOpens := ⟨V, hV⟩
  let b_Z : C_Z.left ⟶ T_Z := i_Z.normalConeToBase ≫ i_Z
  let N : C_Z.left.Opens := b_Z ⁻¹ᵁ V
  have hNW : N ≤ f ⁻¹ᵁ (i_Y ⁻¹ᵁ W) := by
    intro z hz
    change (f ≫ i_Y) z ∈ W
    rw [hfi]
    exact hVW hz
  have hNU : N ≤ f ⁻¹ᵁ (i_Y ⁻¹ᵁ U) := hNW.trans (f.preimage_mono (i_Y.preimage_mono hWU))
  refine ⟨N, hNU, hyV, ?_⟩
  let sW : Γ(i_Y.ker.sheaf, W) := i_Y.ker.sheaf.presheaf.map (homOfLE hWU).op s
  have hadj_res : ∀ ℓ, C_Z.left.presheaf.map (homOfLE hNU).op ((adj ℓ).app U s) =
      ℓ.app N (f.pullbackSectionsLE i_Y.conormal.obj (i_Y ⁻¹ᵁ W) N hNW
        (Scheme.Modules.Hom.app i_Y.conormalObjIsoPullbackKer.inv (i_Y ⁻¹ᵁ W)
          (i_Y.pullbackSections i_Y.ker.sheaf W sW))) := by
    intro ℓ
    have hnatW := congrArg (fun k => k s) ((adj ℓ).mapPresheaf.naturality (homOfLE hWU).op)
    have hsplit : C_Z.left.presheaf.map (homOfLE hNU).op ((adj ℓ).app U s) =
        C_Z.left.presheaf.map (homOfLE hNW).op ((adj ℓ).app W sW) := by
      have hcomp : C_Z.left.presheaf.map (homOfLE hNW).op
          (C_Z.left.presheaf.map (homOfLE (f.preimage_mono (i_Y.preimage_mono hWU))).op
            ((adj ℓ).app U s)) =
          C_Z.left.presheaf.map (homOfLE hNU).op ((adj ℓ).app U s) := by
        have hmap : C_Z.left.presheaf.map (homOfLE (f.preimage_mono (i_Y.preimage_mono hWU))).op ≫
            C_Z.left.presheaf.map (homOfLE hNW).op = C_Z.left.presheaf.map (homOfLE hNU).op :=
          (C_Z.left.presheaf.map_comp _ _).symm
        exact congrArg (fun k => k ((adj ℓ).app U s)) hmap
      exact hcomp.symm.trans (congrArg (C_Z.left.presheaf.map (homOfLE hNW).op) hnatW.symm)
    rw [hsplit]
    have heval : (adj ℓ).app W sW =
        ℓ.app (f ⁻¹ᵁ (i_Y ⁻¹ᵁ W)) (f.pullbackSections i_Y.conormal.obj (i_Y ⁻¹ᵁ W)
          (Scheme.Modules.Hom.app i_Y.conormalObjIsoPullbackKer.inv (i_Y ⁻¹ᵁ W)
            (i_Y.pullbackSections i_Y.ker.sheaf W sW))) :=
      (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply i_Y _ W sW).trans
        (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply f ℓ (i_Y ⁻¹ᵁ W) _)
    rw [heval]
    have hnatℓ := congrArg (fun k => k (f.pullbackSections i_Y.conormal.obj (i_Y ⁻¹ᵁ W)
        (Scheme.Modules.Hom.app i_Y.conormalObjIsoPullbackKer.inv (i_Y ⁻¹ᵁ W)
          (i_Y.pullbackSections i_Y.ker.sheaf W sW))))
      (ℓ.mapPresheaf.naturality (homOfLE hNW).op)
    exact hnatℓ.symm.trans (congrArg (ℓ.app N)
      (Scheme.Hom.pullbackSectionsLE_apply (g := f) (M := i_Y.conormal.obj)
        (U := i_Y ⁻¹ᵁ W) (V := N) (hV := hNW) _).symm)
  change C_Z.left.presheaf.map (homOfLE hNU).op ((adj LHS).app U s) =
    C_Z.left.presheaf.map (homOfLE hNU).op ((adj RHS).app U s)
  rw [hadj_res LHS, hadj_res RHS]
  apply (ConcreteCategory.bijective_of_isIso N.topIso.inv).1
  rw [schemeCone_openRestrict_linearForm_apply f i_Y.conormal.obj LHS (i_Y ⁻¹ᵁ W) N hNW _,
    schemeCone_openRestrict_linearForm_apply f i_Y.conormal.obj RHS (i_Y ⁻¹ᵁ W) N hNW _]
  -- Now work on the open subscheme `N.toScheme`, which maps into `Va` and `Wa`.
  let j : N.toScheme ⟶ C_Z.left := N.ι
  let S_Z : Over U_Z := Over.mk (j ≫ i_Z.normalConeToBase)
  let c_Z : S_Z ⟶ C_Z := Over.homMk j rfl
  let xval : Γ(T_Y, W) := (i_Y.ker.sheafι.app W) sW
  have hxmem : xval ∈ i_Y.ker.sections W := i_Y.ker.sheafι_app_mem W sW
  have hxideal : xval ∈ i_Y.ker.ideal Wa ^ 1 := by
    simpa only [pow_one, ← Scheme.IdealSheafData.sections_eq_ideal] using hxmem
  let x : ↥(i_Y.ker.ideal Wa ^ 1) := ⟨xval, hxideal⟩
  have hsW_eq : sW = i_Y.ker.sectionMk x hxmem := (i_Y.ker.sectionMk_sheafι_app sW).symm
  let x' : ↥(i_Z.ker.ideal Va ^ 1) := ⟨r.appLE W V hVW x.1, by
    have hx' : x.1 ∈ i_Y.ker.ideal Wa := by simpa only [pow_one] using x.2
    simpa only [pow_one] using schemeCone_appLE_mem_ker sq Wa Va hVW x.1 hx'⟩
  have hx'mem : (x' : Γ(T_Z, V)) ∈ i_Z.ker.sections V := by
    change (x' : Γ(T_Z, Va.1)) ∈ i_Z.ker.sections Va.1
    rw [Scheme.IdealSheafData.sections_eq_ideal]
    simpa only [pow_one] using x'.property
  let W₀ : T_Y.AffineZariskiSite := ⟨W, hW⟩
  let V₀ : T_Z.AffineZariskiSite := ⟨V, hV⟩
  let bV : N.toScheme ⟶ V.toScheme := b_Z ∣_ V
  have hbV : bV ≫ V.ι = j ≫ b_Z := morphismRestrict_ι b_Z V
  let bW : N.toScheme ⟶ W.toScheme := bV ≫ r.resLE W V hVW
  have hbW : bW ≫ W.ι = j ≫ i_Z.normalConeToBase ≫ h ≫ i_Y := by
    have hrι : r.resLE W V hVW ≫ W.ι = V.ι ≫ r := Scheme.Hom.resLE_comp_ι r hVW
    exact (Category.assoc _ _ _).trans ((congrArg (bV ≫ ·) hrι).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) hbV).trans
        ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·)
          ((Category.assoc _ _ _).trans (congrArg (i_Z.normalConeToBase ≫ ·) sq))).trans
            (Category.assoc _ _ _).symm)))))
  have hp_base : p.left ≫ i_Y.normalConeToBase ≫ i_Y = i_Z.normalConeToBase ≫ h ≫ i_Y :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i_Y) (Over.w p)).trans (Category.assoc _ _ _))
  let HG_Y := gradedStructureMap_coequifibered i_Y.ker
  let HG_Z := gradedStructureMap_coequifibered i_Z.ker
  let HE_Y := Scheme.IdealSheafData.extReesStructureMap_coequifibered i_Y.ker
  let HE_Z := Scheme.IdealSheafData.extReesStructureMap_coequifibered i_Z.ker
  obtain ⟨χ_Y, hχ_Y, -⟩ := schemeCone_exists_chart_factor HG_Y W₀
    ((j ≫ p.left) ≫ HodgeAtoms.normalConeAmbientComparison i_Y) bW
    ((Category.assoc _ _ _).trans ((congrArg ((j ≫ p.left) ≫ ·) hκb_Y).trans
      ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hp_base).trans hbW.symm))))
  obtain ⟨χ_Z, hχ_Z, -⟩ := schemeCone_exists_chart_factor HG_Z V₀
    (j ≫ HodgeAtoms.normalConeAmbientComparison i_Z) bV
    ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hκb_Z).trans hbV.symm))
  have hsT_Y : s_Y ≫ (Scheme.AffineZariskiSite.relativeGluingData HE_Y).toBase =
      i_Y.normalConeToBase ≫ i_Y := by
    rw [← Scheme.IdealSheafData.deformationSpace_base i_Y.ker, ← Category.assoc]
    refine (congrArg (· ≫ (𝔸(PUnit.{u + 1}; T_Y) ↘ T_Y)) hsb_Y).trans ?_
    rw [Category.assoc, Category.assoc, AffineSpace.homOfVector_over, Category.comp_id]
    rfl
  have hsT_Z : s_Z ≫ (Scheme.AffineZariskiSite.relativeGluingData HE_Z).toBase = b_Z := by
    rw [← Scheme.IdealSheafData.deformationSpace_base i_Z.ker, ← Category.assoc]
    refine (congrArg (· ≫ (𝔸(PUnit.{u + 1}; T_Z) ↘ T_Z)) hsb_Z).trans ?_
    rw [Category.assoc, Category.assoc, AffineSpace.homOfVector_over, Category.comp_id]
    rfl
  obtain ⟨ξ_Y, hξ_Y, -⟩ := schemeCone_exists_chart_factor HE_Y W₀ ((j ≫ p.left) ≫ s_Y) bW
    ((Category.assoc _ _ _).trans ((congrArg ((j ≫ p.left) ≫ ·) hsT_Y).trans
      ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hp_base).trans hbW.symm))))
  obtain ⟨ξ_Z, hξ_Z, -⟩ := schemeCone_exists_chart_factor HE_Z V₀ (j ≫ s_Z) bV
    ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hsT_Z).trans hbV.symm))
  -- Step 1: Identify LHS restricted to `N.toScheme` with `χ_Y.appTop [x]`.
  have htop : (⊤ : N.toScheme.Opens) ≤ j ⁻¹ᵁ N := fun z _ => z.2
  have htopW : (⊤ : N.toScheme.Opens) ≤ (j ≫ f) ⁻¹ᵁ (i_Y ⁻¹ᵁ W) := htop.trans (j.preimage_mono hNW)
  have htopW' : (⊤ : N.toScheme.Opens) ≤ ((Over.map h).obj S_Z).hom ⁻¹ᵁ (i_Y ⁻¹ᵁ W) := by
    change (⊤ : N.toScheme.Opens) ≤ ((j ≫ i_Z.normalConeToBase) ≫ h) ⁻¹ᵁ (i_Y ⁻¹ᵁ W)
    simpa only [Category.assoc] using htopW
  have hLHS_eq :
      (((Scheme.Modules.pullbackComp j f).inv.app i_Y.conormal.obj ≫
          (Scheme.Modules.pullback j).map LHS ≫ (Scheme.Modules.pullbackObjUnitIso j).hom).app ⊤)
        ((j ≫ f).pullbackSectionsLE i_Y.conormal.obj (i_Y ⁻¹ᵁ W) ⊤ htopW
          (Scheme.Modules.Hom.app i_Y.conormalObjIsoPullbackKer.inv (i_Y ⁻¹ᵁ W)
            (i_Y.pullbackSections i_Y.ker.sheaf W sW))) =
      χ_Y.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x)) := by
    have hcomp := relativeSpecSymmetricAlgebraPullbackHomEquiv_comp i_Y.conormal
      ((Over.map h).map c_Z) (p ≫ ε_Y)
    have hw_eq : ((Over.map h).obj S_Z).hom = j ≫ f := Category.assoc j i_Z.normalConeToBase h
    rw [hsW_eq]
    have hcongr := HodgeAtoms.Stack.pullbackCongr_inv_app_pullbackSectionsLE hw_eq.symm
      i_Y.conormal.obj (i_Y ⁻¹ᵁ W) ⊤ htopW' htopW
      (Scheme.Modules.Hom.app i_Y.conormalObjIsoPullbackKer.inv (i_Y ⁻¹ᵁ W)
        (i_Y.pullbackSections i_Y.ker.sheaf W (i_Y.ker.sectionMk x hxmem)))
    have hlin := schemeCone_linearForm_conormalClass i_Y ((Over.map h).obj S_Z)
      ((Over.map h).map c_Z ≫ p) Wa htopW' χ_Y hχ_Y x hxmem
    have hstep :
        (relativeSpecSymmetricAlgebraPullbackHomEquiv i_Y.conormal ((Over.map h).obj S_Z)
          (((Over.map h).map c_Z ≫ p) ≫ ε_Y)).app ⊤
          (((Over.map h).obj S_Z).hom.pullbackSectionsLE i_Y.conormal.obj (i_Y ⁻¹ᵁ W) ⊤ htopW'
            (Scheme.Modules.Hom.app i_Y.conormalObjIsoPullbackKer.inv (i_Y ⁻¹ᵁ W)
              (i_Y.pullbackSections i_Y.ker.sheaf W (i_Y.ker.sectionMk x hxmem)))) =
        (((Scheme.Modules.pullbackComp j f).inv.app i_Y.conormal.obj ≫
            (Scheme.Modules.pullback j).map LHS ≫ (Scheme.Modules.pullbackObjUnitIso j).hom).app ⊤)
          ((j ≫ f).pullbackSectionsLE i_Y.conormal.obj (i_Y ⁻¹ᵁ W) ⊤ htopW
            (Scheme.Modules.Hom.app i_Y.conormalObjIsoPullbackKer.inv (i_Y ⁻¹ᵁ W)
              (i_Y.pullbackSections i_Y.ker.sheaf W (i_Y.ker.sectionMk x hxmem)))) := by
      have h1 :
          relativeSpecSymmetricAlgebraPullbackHomEquiv i_Y.conormal ((Over.map h).obj S_Z)
            (((Over.map h).map c_Z ≫ p) ≫ ε_Y) =
          (Scheme.Modules.pullbackCongr (Over.w ((Over.map h).map c_Z))).inv.app i_Y.conormal.obj ≫
            (Scheme.Modules.pullbackComp j f).inv.app i_Y.conormal.obj ≫
              (Scheme.Modules.pullback j).map LHS ≫ (Scheme.Modules.pullbackObjUnitIso j).hom :=
        (congrArg (relativeSpecSymmetricAlgebraPullbackHomEquiv i_Y.conormal ((Over.map h).obj S_Z))
          (Category.assoc ((Over.map h).map c_Z) p ε_Y)).trans hcomp
      refine (congrArg
        (fun φ : (Scheme.Modules.pullback ((Over.map h).obj S_Z).hom).obj i_Y.conormal.obj ⟶
            𝟙_ N.toScheme.Modules =>
          φ.app ⊤ (((Over.map h).obj S_Z).hom.pullbackSectionsLE i_Y.conormal.obj (i_Y ⁻¹ᵁ W) ⊤
            htopW' (Scheme.Modules.Hom.app i_Y.conormalObjIsoPullbackKer.inv (i_Y ⁻¹ᵁ W)
              (i_Y.pullbackSections i_Y.ker.sheaf W (i_Y.ker.sectionMk x hxmem))))) h1).trans ?_
      exact congrArg _ hcongr
    exact hstep.symm.trans hlin
  -- Step 2: Identify RHS restricted to `N.toScheme` with `χ_Z.appTop [x']`.
  have hO : i_Z ⁻¹ᵁ V ≤ h ⁻¹ᵁ (i_Y ⁻¹ᵁ W) := by
    have h1 : i_Z ⁻¹ᵁ V ≤ i_Z ⁻¹ᵁ (r ⁻¹ᵁ W) := i_Z.preimage_mono hVW
    have h2 : i_Z ⁻¹ᵁ (r ⁻¹ᵁ W) = h ⁻¹ᵁ (i_Y ⁻¹ᵁ W) := by
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, sq]
    exact h1.trans h2.le
  have htopV : (⊤ : N.toScheme.Opens) ≤ S_Z.hom ⁻¹ᵁ (i_Z ⁻¹ᵁ V) := htop
  have hRHS_eq :
      (((Scheme.Modules.pullbackComp j f).inv.app i_Y.conormal.obj ≫
          (Scheme.Modules.pullback j).map RHS ≫ (Scheme.Modules.pullbackObjUnitIso j).hom).app ⊤)
        ((j ≫ f).pullbackSectionsLE i_Y.conormal.obj (i_Y ⁻¹ᵁ W) ⊤ htopW
          (Scheme.Modules.Hom.app i_Y.conormalObjIsoPullbackKer.inv (i_Y ⁻¹ᵁ W)
            (i_Y.pullbackSections i_Y.ker.sheaf W sW))) =
      χ_Z.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x')) := by
    rw [hsW_eq]
    let σ := Scheme.Modules.Hom.app i_Y.conormalObjIsoPullbackKer.inv (i_Y ⁻¹ᵁ W)
      (i_Y.pullbackSections i_Y.ker.sheaf W (i_Y.ker.sectionMk x hxmem))
    let σ' := Scheme.Modules.Hom.app i_Z.conormalObjIsoPullbackKer.inv (i_Z ⁻¹ᵁ V)
      (i_Z.pullbackSections i_Z.ker.sheaf V (i_Z.ker.sectionMk x' hx'mem))
    have hcon_eq : (conormalSquareMap sq).app (i_Z ⁻¹ᵁ V)
        (h.pullbackSectionsLE i_Y.conormal.obj (i_Y ⁻¹ᵁ W) (i_Z ⁻¹ᵁ V) hO σ) = σ' := by
      refine (HodgeAtoms.conormalSquareMap_app_pullbackSectionsLE sq W V hVW
        (i_Y.ker.sectionMk x hxmem) (i_Z.ker.sectionMk x' hx'mem) ?_ (i_Z ⁻¹ᵁ V) hO le_rfl).trans ?_
      · exact (i_Z.ker.sheafι_app_sectionMk _ hx'mem).trans
          (congrArg (r.appLE W V hVW) (i_Y.ker.sheafι_app_sectionMk _ hxmem).symm)
      · exact congrArg _ (Scheme.Hom.pullbackSectionsLE_self i_Z i_Z.ker.sheaf V _)
    have hstep1 := Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE f
      i_Y.conormal.obj (i_Y ⁻¹ᵁ W) j N hNW RHS (W := ⊤) htop σ
    have hstep2 := Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE h
      i_Y.conormal.obj (i_Y ⁻¹ᵁ W) i_Z.normalConeToBase (i_Z ⁻¹ᵁ V) hO (conormalSquareMap sq)
      (W := N) le_rfl σ
    have hRHS_N : RHS.app N (f.pullbackSectionsLE i_Y.conormal.obj (i_Y ⁻¹ᵁ W) N hNW σ) =
        ℓ_Z.app N (i_Z.normalConeToBase.pullbackSectionsLE i_Z.conormal.obj (i_Z ⁻¹ᵁ V) N le_rfl σ') := by
      change ℓ_Z.app N ((((Scheme.Modules.pullbackComp i_Z.normalConeToBase h).inv.app
          i_Y.conormal.obj ≫
        (Scheme.Modules.pullback i_Z.normalConeToBase).map (conormalSquareMap sq)).app N)
          (f.pullbackSectionsLE i_Y.conormal.obj (i_Y ⁻¹ᵁ W) N hNW σ)) = _
      rw [hstep2, hcon_eq]
    have hcompZ := relativeSpecSymmetricAlgebraPullbackHomEquiv_comp i_Z.conormal c_Z ε_Z
    have hlinZ := schemeCone_linearForm_conormalClass i_Z S_Z c_Z Va htopV χ_Z hχ_Z x' hx'mem
    have hstepZ := Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE
      i_Z.normalConeToBase i_Z.conormal.obj (i_Z ⁻¹ᵁ V) j N le_rfl ℓ_Z (W := ⊤) htop σ'
    have htop_eval :
        (((Scheme.Modules.pullbackComp j f).inv.app i_Y.conormal.obj ≫
            (Scheme.Modules.pullback j).map RHS ≫ (Scheme.Modules.pullbackObjUnitIso j).hom).app ⊤)
          ((j ≫ f).pullbackSectionsLE i_Y.conormal.obj (i_Y ⁻¹ᵁ W) ⊤ htopW σ) =
        ((Scheme.Modules.pullbackObjUnitIso j).hom.app ⊤)
          ((((Scheme.Modules.pullbackComp j f).inv.app i_Y.conormal.obj ≫
              (Scheme.Modules.pullback j).map RHS).app ⊤)
            ((j ≫ f).pullbackSectionsLE i_Y.conormal.obj (i_Y ⁻¹ᵁ W) ⊤ htopW σ)) := by
      rw [← Category.assoc ((Scheme.Modules.pullbackComp j f).inv.app i_Y.conormal.obj)]
      rfl
    rw [htop_eval, hstep1, hRHS_N, ← hstepZ]
    have hcongrZ := HodgeAtoms.Stack.pullbackCongr_inv_app_pullbackSectionsLE (Over.w c_Z)
      i_Z.conormal.obj (i_Z ⁻¹ᵁ V) ⊤ htopV htopV σ'
    refine Eq.trans ?_ hlinZ
    refine Eq.trans ?_ (congrArg
      (fun φ : (Scheme.Modules.pullback S_Z.hom).obj i_Z.conormal.obj ⟶ 𝟙_ N.toScheme.Modules =>
        φ.app ⊤ (S_Z.hom.pullbackSectionsLE i_Z.conormal.obj (i_Z ⁻¹ᵁ V) ⊤ htopV σ')) hcompZ.symm)
    exact congrArg
      (((Scheme.Modules.pullbackComp j i_Z.normalConeToBase).inv.app i_Z.conormal.obj ≫
        (Scheme.Modules.pullback j).map ℓ_Z ≫ (Scheme.Modules.pullbackObjUnitIso j).hom).app ⊤)
      hcongrZ.symm
  -- Step 3: Compare `χ_Y.appTop [x]` and `χ_Z.appTop [x']` via the deformation space comparison `m`.
  have hξm : (j ≫ s_Z) ≫ m = ξ_Y ≫ (Scheme.AffineZariskiSite.relativeGluingData HE_Y).cover.f W₀ :=
    (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hp.symm).trans
      ((Category.assoc _ _ _).symm.trans hξ_Y))
  let xtInv_Y : extendedReesAlgebra (i_Y.ker.ideal ⟨W₀.1, W₀.2⟩) :=
    ⟨AddMonoidAlgebra.single (-1) x.1, fun m => by
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with hm
      · subst hm; simpa using x.2
      · exact Ideal.zero_mem _⟩
  let xtInv_Z : extendedReesAlgebra (i_Z.ker.ideal ⟨V₀.1, V₀.2⟩) :=
    ⟨AddMonoidAlgebra.single (-1) x'.1, fun m => by
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with hm
      · subst hm; simpa using x'.2
      · exact Ideal.zero_mem _⟩
  have e_Y := hsc_Y W₀ N.toScheme (j ≫ p.left) χ_Y ξ_Y hχ_Y hξ_Y x
  have e_Z := hsc_Z V₀ N.toScheme j χ_Z ξ_Z hχ_Z hξ_Z x'
  have e_m := Scheme.IdealSheafData.appTop_single_of_comparison r i_Y.ker i_Z.ker m hm W₀ V₀ hVW
    (j ≫ s_Z) ξ_Y ξ_Z hξm hξ_Z x x' rfl xtInv_Y rfl xtInv_Z rfl
  exact hLHS_eq.trans (e_Y.symm.trans (e_m.trans (e_Z.trans hRHS_eq.symm)))

/-- **Scheme-level normal cone linear form from deformation comparison.**
For any pullback square `sq : IsPullback i_Z h r i_Y` of closed immersions of schemes (with `r`
arbitrary, not assumed flat), if `m : D(i_Z) ⟶ D(i_Y)` is a parameter-preserving morphism of
deformation spaces over `r` and `p : C(i_Z) ⟶ C(i_Y)` over `h` satisfies `p.left ≫ s_Y = s_Z ≫ m`
for canonical special-fibre inclusions `s_Y` and `s_Z`, then the linear form on `I_Y / I_Y²`
pulled back along `p` equals `conormalCartesianMap sq` followed by the canonical linear form of
`C(i_Z)`. -/
theorem scheme_normalCone_linearForm_of_deformationComparison
    {U_Y U_Z T_Y T_Z : Scheme.{u}}
    {i_Y : U_Y ⟶ T_Y} {i_Z : U_Z ⟶ T_Z}
    [AlgebraicGeometry.IsClosedImmersion i_Y] [AlgebraicGeometry.IsClosedImmersion i_Z]
    {h : U_Z ⟶ U_Y} {r : T_Z ⟶ T_Y} (sq : IsPullback i_Z h r i_Y)
    (m : (Scheme.IdealSheafData.deformationSpace i_Z.ker).left ⟶
      (Scheme.IdealSheafData.deformationSpace i_Y.ker).left)
    (hm : m ≫ (Scheme.IdealSheafData.deformationSpace i_Y.ker).hom =
      (Scheme.IdealSheafData.deformationSpace i_Z.ker).hom ≫ AffineSpace.map PUnit.{u + 1} r)
    (s_Y : (Over.mk i_Y.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace i_Y.ker).left)
    (hs_Y : IsCanonicalDeformationSpecialFibre i_Y s_Y)
    (s_Z : (Over.mk i_Z.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace i_Z.ker).left)
    (hs_Z : IsCanonicalDeformationSpecialFibre i_Z s_Z)
    (p : (Over.map h).obj (Over.mk i_Z.normalConeToBase) ⟶ Over.mk i_Y.normalConeToBase)
    (hp : p.left ≫ s_Y = s_Z ≫ m) :
    relativeSpecSymmetricAlgebraPullbackHomEquiv i_Y.conormal
        ((Over.map h).obj (Over.mk i_Z.normalConeToBase))
        (p ≫ (MorphismProperty.Over.forget _ _ U_Y).map i_Y.normalConeToNormalSheafOver) =
      (Scheme.Modules.pullbackComp i_Z.normalConeToBase h).inv.app i_Y.conormal.obj ≫
        (Scheme.Modules.pullback i_Z.normalConeToBase).map (conormalCartesianMap sq) ≫
          relativeSpecSymmetricAlgebraPullbackHomEquiv i_Z.conormal (Over.mk i_Z.normalConeToBase)
            ((MorphismProperty.Over.forget _ _ U_Z).map i_Z.normalConeToNormalSheafOver) := by
  rw [conormalCartesianMap_eq_conormalSquareMap sq]
  exact scheme_normalCone_linearForm_of_square sq.w m hm s_Y hs_Y s_Z hs_Z p hp

/-- **Scheme-level normal cone lift and bundle comparison.**
For any Cartesian square `sq : IsPullback i_Z h r i_Y` of closed immersions of schemes, any
parameter-preserving morphism `m : D(i_Z) ⟶ D(i_Y)` over `r`, and canonical special-fibre
inclusions `s_Y`, `s_Z`, there is a unique morphism `p : C(i_Z) ⟶ C(i_Y)` over `h` with
`p.left ≫ s_Y = s_Z ≫ m`, and for any finite locally free sheaves `E_Y` on `U_Y`, `E_Z` on `U_Z`
with `τ : h^* E_Y ≅ E_Z` and `q_Y : E_Y^∨ ⟶ i_Y.conormal`, the induced bundle-chart diagram
commutes. -/
theorem scheme_normalCone_exists_lift_of_deformationComparison
    {U_Y U_Z T_Y T_Z : Scheme.{u}}
    {i_Y : U_Y ⟶ T_Y} {i_Z : U_Z ⟶ T_Z}
    [AlgebraicGeometry.IsClosedImmersion i_Y] [AlgebraicGeometry.IsClosedImmersion i_Z]
    {h : U_Z ⟶ U_Y} {r : T_Z ⟶ T_Y} (sq : IsPullback i_Z h r i_Y)
    (m : (Scheme.IdealSheafData.deformationSpace i_Z.ker).left ⟶
      (Scheme.IdealSheafData.deformationSpace i_Y.ker).left)
    (hm : m ≫ (Scheme.IdealSheafData.deformationSpace i_Y.ker).hom =
      (Scheme.IdealSheafData.deformationSpace i_Z.ker).hom ≫ AffineSpace.map PUnit.{u + 1} r)
    (s_Y : (Over.mk i_Y.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace i_Y.ker).left)
    (hs_Y : IsCanonicalDeformationSpecialFibre i_Y s_Y)
    (s_Z : (Over.mk i_Z.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace i_Z.ker).left)
    (hs_Z : IsCanonicalDeformationSpecialFibre i_Z s_Z) :
    ∃ p : (Over.map h).obj (Over.mk i_Z.normalConeToBase) ⟶ Over.mk i_Y.normalConeToBase,
      p.left ≫ s_Y = s_Z ≫ m ∧
      ∀ (E_Y : FiniteLocallyFreeSheaf U_Y) (E_Z : FiniteLocallyFreeSheaf U_Z)
        (τ : (FiniteLocallyFreeSheaf.pullback h).obj E_Y ≅ E_Z)
        (q_Y : E_Y.dual.obj ⟶ i_Y.conormal.obj),
        (Over.map h).map (normalConeToTotalSpace i_Z E_Z ((dualPullbackIsoOfIso h E_Y E_Z τ).inv ≫
            (Scheme.Modules.pullback h).map q_Y ≫ conormalCartesianMap sq)) ≫
          (Over.map h).map ((MorphismProperty.Over.forget _ _ U_Z).map
            ((totalSpaceScheme U_Z).map τ.inv)) ≫ totalSpacePullbackFst h E_Y =
          p ≫ normalConeToTotalSpace i_Y E_Y q_Y := by
  have hsp_Y := isPullback_of_isCanonicalDeformationSpecialFibre i_Y hs_Y
  obtain ⟨hsb_Z, -⟩ := (isCanonicalDeformationSpecialFibre_iff i_Z s_Z).1 hs_Z
  have hw : (s_Z ≫ m) ≫ (Scheme.IdealSheafData.deformationSpace i_Y.ker).hom =
      (i_Z.normalConeToBase ≫ h ≫ i_Y) ≫ AffineSpace.homOfVector (𝟙 T_Y) fun _ => 0 := by
    have h₁ : (s_Z ≫ m) ≫ (Scheme.IdealSheafData.deformationSpace i_Y.ker).hom =
        (s_Z ≫ (Scheme.IdealSheafData.deformationSpace i_Z.ker).hom) ≫
          AffineSpace.map PUnit.{u + 1} r :=
      (Category.assoc _ _ _).trans ((congrArg (s_Z ≫ ·) hm).trans (Category.assoc _ _ _).symm)
    have h₂ : (s_Z ≫ (Scheme.IdealSheafData.deformationSpace i_Z.ker).hom) ≫
          AffineSpace.map PUnit.{u + 1} r =
        (i_Z.normalConeToBase ≫ i_Z ≫ AffineSpace.homOfVector (𝟙 T_Z) fun _ => 0) ≫
          AffineSpace.map PUnit.{u + 1} r :=
      congrArg (· ≫ AffineSpace.map PUnit.{u + 1} r) hsb_Z
    refine h₁.trans (h₂.trans ?_)
    rw [Category.assoc, Category.assoc, schemeCone_zeroSection_map, ← Category.assoc i_Z, sq.w,
      Category.assoc, Category.assoc, Category.assoc]
  let p_left : (Over.mk i_Z.normalConeToBase).left ⟶ (Over.mk i_Y.normalConeToBase).left :=
    hsp_Y.lift (s_Z ≫ m) (i_Z.normalConeToBase ≫ h ≫ i_Y) hw
  have hp_s : p_left ≫ s_Y = s_Z ≫ m := hsp_Y.lift_fst _ _ hw
  have hp_base : p_left ≫ i_Y.normalConeToBase = i_Z.normalConeToBase ≫ h :=
    (cancel_mono i_Y).1 ((Category.assoc _ _ _).trans
      ((hsp_Y.lift_snd _ _ hw).trans (Category.assoc _ _ _).symm))
  let p : (Over.map h).obj (Over.mk i_Z.normalConeToBase) ⟶ Over.mk i_Y.normalConeToBase :=
    Over.homMk p_left hp_base
  have hlin := scheme_normalCone_linearForm_of_deformationComparison sq m hm s_Y hs_Y s_Z hs_Z p hp_s
  exact ⟨p, hp_s, fun E_Y E_Z τ q_Y =>
    normalConeToTotalSpace_flat_base_change sq p hlin E_Y E_Z τ q_Y⟩

end HodgeAtoms.Stack

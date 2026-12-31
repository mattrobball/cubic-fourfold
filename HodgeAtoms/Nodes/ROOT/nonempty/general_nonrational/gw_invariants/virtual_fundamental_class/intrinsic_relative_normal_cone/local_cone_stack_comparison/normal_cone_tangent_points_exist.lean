module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_differential_on_smooth_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_conormal_differential
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.InternalHom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_degree_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_tangent_points_flat_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_chart_law
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.affine_normal_cone_tangent_translation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_zero_atlas_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.cone_scheme_map_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_map_smooth_of_is_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_flat_cartesian_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_chart_fppf
import TauCeti.CategoryTheory.Sites.Over.Basic
import StacksFrontier.AlgebraicGeometry.Descent.FpqcHomSheafRefinement
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionCriteria.MittagLefflerCriterion
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Sites.Fpqc

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "Total" F:arg =>
  Functor.obj (MorphismProperty.Over.forget _ _ _) (Functor.obj (totalSpaceScheme _) F)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O
local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)

set_option quotPrecheck false in
local notation "Form" i:arg T:arg c:arg =>
  (show (PB T).obj (Scheme.Hom.conormal i).obj ⟶ (PB T).obj (𝟙_ (Scheme.Modules _)) from
    NatTrans.app (normalConeCanonicalDegreeOne i) (op T) c)
set_option quotPrecheck false in
local notation "Tan" W:arg d:arg T:arg v:arg =>
  ((PB T).map d ≫ totalSpaceDualHomEquiv W T v ≫ (Scheme.Modules.pullbackObjUnitIso (Over.hom T)).inv)


set_option quotPrecheck false in
local notation "IT" j:arg => (Scheme.IdealSheafData.ideal (Scheme.Hom.ker j) ⟨⊤, isAffineOpen_top _⟩)

/-- The section of the ideal sheaf given by an element of the ideal of global functions. -/
private def secI {Z Q : Scheme.{0}} [IsAffine Q] (j : Z ⟶ Q) (x : ↥((IT j) ^ 1)) :
    Γ(j.ker.sheaf, ⊤) :=
  j.ker.sectionMk (x : Γ(Q, ⊤))
    ((Scheme.IdealSheafData.sections_eq_ideal j.ker ⟨⊤, isAffineOpen_top Q⟩).ge
      ((pow_one (IT j)).le x.property))

private theorem secI_ι {Z Q : Scheme.{0}} [IsAffine Q] (j : Z ⟶ Q) (x : ↥((IT j) ^ 1)) :
    j.ker.sheafι.app ⊤ (secI j x) = (x : Γ(Q, ⊤)) :=
  Scheme.IdealSheafData.sheafι_app_sectionMk _ _ _

private theorem secI_surjective {Z Q : Scheme.{0}} [IsAffine Q] (j : Z ⟶ Q)
    (s : Γ(j.ker.sheaf, ⊤)) : ∃ x, secI j x = s := by
  have h : j.ker.sheafι.app ⊤ s ∈ IT j :=
    (Scheme.IdealSheafData.sections_eq_ideal j.ker ⟨⊤, isAffineOpen_top Q⟩).le
      (j.ker.sheafι_app_mem ⊤ s)
  refine ⟨⟨j.ker.sheafι.app ⊤ s, by rw [pow_one]; exact h⟩, ?_⟩
  exact j.ker.sheafι_app_injective ⊤ (secI_ι j _)

/-- The values on global sections of the ideal of a linear form on the pulled-back conormal sheaf. -/
private def topForm {Z Q : Scheme.{0}} (j : Z ⟶ Q) [IsClosedImmersion j] (T : Over Z)
    (m : (PB T).obj j.conormal.obj ⟶ (PB T).obj (UnitModule Z)) (x : Γ(j.ker.sheaf, ⊤)) :
    Γ(T.left, ⊤) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
    (j.conormalObjIsoPullbackKer.inv ≫
      (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _
        (m ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom))).app ⊤ x

private theorem topForm_injective {Z Q : Scheme.{0}} [IsAffine Q] (j : Z ⟶ Q)
    [IsClosedImmersion j] (T : Over Z)
    {m m' : (PB T).obj j.conormal.obj ⟶ (PB T).obj (UnitModule Z)}
    (h : ∀ x, topForm j T m (secI j x) = topForm j T m' (secI j x)) : m = m' := by
  have h1 := Stacks.Algebraization.hom_ext_of_app_top Q.isoSpec.hom
    ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
      (j.conormalObjIsoPullbackKer.inv ≫
        (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _
          (m ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom)))
    ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
      (j.conormalObjIsoPullbackKer.inv ≫
        (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _
          (m' ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom)))
    (by ext s; obtain ⟨x, rfl⟩ := secI_surjective j s; exact h x)
  have h2 := (Iso.cancel_iso_inv_left _ _ _).1 (Equiv.injective _ h1)
  exact (Iso.cancel_iso_hom_right _ _ _).1 (Equiv.injective _ h2)

private theorem topForm_add {Z Q : Scheme.{0}} (j : Z ⟶ Q) [IsClosedImmersion j] (T : Over Z)
    (m m' : (PB T).obj j.conormal.obj ⟶ (PB T).obj (UnitModule Z)) (x : Γ(j.ker.sheaf, ⊤)) :
    topForm j T (m + m') x = topForm j T m x + topForm j T m' x := by
  simp only [topForm, Preadditive.add_comp, Adjunction.homEquiv_unit]
  rfl

/-- Global functions along the chart over all of an affine scheme. -/
private theorem coneChart_toBase {Z Q : Scheme.{0}} [IsAffine Q] (j : Z ⟶ Q)
    {X : Scheme.{0}} (χ : X ⟶ Spec (CommRingCat.of (IT j).AssociatedGraded)) (b : Γ(Q, ⊤)) :
    ((χ ≫ (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered j.ker)).cover.f ⟨⊤, isAffineOpen_top Q⟩) ≫
      (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered j.ker)).toBase).appTop b =
      χ.appTop ((Scheme.ΓSpecIso _).inv
        (algebraMap Γ(Q, ⊤) (IT j).AssociatedGraded b)) := by
  let α : Γ(Q, ⊤) ⟶ CommRingCat.of (IT j).AssociatedGraded :=
    CommRingCat.ofHom (algebraMap Γ(Q, ⊤) (IT j).AssociatedGraded)
  have h1 : (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered j.ker)).cover.f ⟨⊤, isAffineOpen_top Q⟩ ≫
      (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered j.ker)).toBase = Spec.map α ≫ Q.isoSpec.inv := by
    rw [← IsAffineOpen.fromSpec_top]
    exact Scheme.AffineZariskiSite.relativeGluingData_cover_f_toBase
      (gradedStructureMap_coequifibered j.ker) ⟨⊤, isAffineOpen_top Q⟩
  have h5 : (Spec.map α ≫ Q.isoSpec.inv).appTop = α ≫ (Scheme.ΓSpecIso _).inv := by
    rw [Scheme.Hom.comp_appTop, Scheme.isoSpec_inv_appTop]
    exact (Scheme.ΓSpecIso_inv_naturality α).symm
  have h3 := (Category.assoc _ _ _).trans (congrArg (fun f => χ ≫ f) h1)
  refine (congrArg (fun f => f.appTop b) h3).trans ?_
  have h6 : (χ ≫ Spec.map α ≫ Q.isoSpec.inv).appTop =
      (α ≫ (Scheme.ΓSpecIso _).inv) ≫ χ.appTop := by
    rw [Scheme.Hom.comp_appTop, h5]
  exact ConcreteCategory.congr_hom h6 b

/-- The chart over all of an affine scheme is an isomorphism. -/
private theorem coneChart_isIso {Z Q : Scheme.{0}} [IsAffine Q] (j : Z ⟶ Q) :
    IsIso ((Scheme.AffineZariskiSite.relativeGluingData
      (gradedStructureMap_coequifibered j.ker)).cover.f ⟨⊤, isAffineOpen_top Q⟩) := by
  have h : IsIso (⊤ : Q.Opens).ι := by
    rw [← Scheme.topIso_hom]
    infer_instance
  exact (Scheme.AffineZariskiSite.isPullback_relativeGluingData_cover
    (gradedStructureMap_coequifibered j.ker) ⟨⊤, isAffineOpen_top Q⟩).isIso_snd_of_isIso

/-- Every point of the cone over an affine scheme factors through that chart. -/
private theorem coneChart_factor {Z Q : Scheme.{0}} [IsAffine Q] (j : Z ⟶ Q)
    [IsClosedImmersion j] (T : Over Z) (c : T ⟶ Over.mk j.normalConeToBase) :
    ∃ χ : T.left ⟶ Spec (CommRingCat.of (IT j).AssociatedGraded),
      c.left ≫ (HodgeAtoms.normalConeAmbientGluingIso j).hom.left ≫
        pullback.fst (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered j.ker)).toBase j =
      χ ≫ (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered j.ker)).cover.f ⟨⊤, isAffineOpen_top Q⟩ := by
  obtain ⟨κ, -, hκ⟩ := (coneChart_isIso j).out
  exact ⟨_ ≫ κ, ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hκ).trans
    (Category.comp_id _))).symm⟩

/-- Points of the affine cone give ring maps out of the associated graded ring. -/
private theorem ringHomOfConePoint {Z Q : Scheme.{0}} [IsAffine Q] (j : Z ⟶ Q)
    [IsClosedImmersion j] (T : Over Z) (c : T ⟶ Over.mk j.normalConeToBase) :
    ∃ ρ : (IT j).AssociatedGraded →+* Γ(T.left, ⊤),
      (∀ b : Γ(Q, ⊤), ρ (algebraMap _ _ b) = (T.hom ≫ j).appTop b) ∧
      ∀ x, topForm j T (Form j T c) (secI j x) = ρ (Ideal.AssociatedGraded.mk _ 1 x) := by
  obtain ⟨χ, hχ⟩ := coneChart_factor j T c
  have hb : (χ ≫ (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered j.ker)).cover.f ⟨⊤, isAffineOpen_top Q⟩) ≫
      (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered j.ker)).toBase = T.hom ≫ j := by
    have h1 : (HodgeAtoms.normalConeAmbientGluingIso j).hom.left ≫ pullback.snd _ j =
      j.normalConeToBase := Over.w (HodgeAtoms.normalConeAmbientGluingIso j).hom
    have h2 : c.left ≫ j.normalConeToBase = T.hom := Over.w c
    refine (congrArg (· ≫ _) hχ.symm).trans ?_
    have h3 : ((HodgeAtoms.normalConeAmbientGluingIso j).hom.left ≫ pullback.fst _ j) ≫
        (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered j.ker)).toBase = j.normalConeToBase ≫ j :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) h1)))
    exact (Category.assoc _ _ _).trans ((congrArg (c.left ≫ ·) h3).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) h2)))
  refine ⟨((Scheme.ΓSpecIso _).inv ≫ χ.appTop).hom, fun b => ?_, fun x => ?_⟩
  · refine (coneChart_toBase j χ b).symm.trans ?_
    exact congrArg (fun f => f.appTop b) hb
  · have h := (isNormalConeDegreeOneEmbedding_canonical j).chart_eval T c
      ⟨⊤, isAffineOpen_top Q⟩ χ hχ x
    refine h.trans ?_
    exact ConcreteCategory.congr_hom (T.left.presheaf.map_id (op ⊤)) _

private theorem conePointOfRingHom {Z Q : Scheme.{0}} [IsAffine Q] (j : Z ⟶ Q)
    [IsClosedImmersion j] (T : Over Z) (ρ : (IT j).AssociatedGraded →+* Γ(T.left, ⊤))
    (hρ : ∀ b : Γ(Q, ⊤), ρ (algebraMap _ _ b) = (T.hom ≫ j).appTop b) :
    ∃ c : T ⟶ Over.mk j.normalConeToBase,
      ∀ x, topForm j T (Form j T c) (secI j x) = ρ (Ideal.AssociatedGraded.mk _ 1 x) := by
  let D := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered j.ker)
  let W : Q.AffineZariskiSite := ⟨⊤, isAffineOpen_top Q⟩
  let χ : T.left ⟶ Spec (CommRingCat.of (IT j).AssociatedGraded) :=
    T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ)
  have hχρ : ∀ y, χ.appTop ((Scheme.ΓSpecIso _).inv y) = ρ y := by
    intro y
    have h : (Scheme.ΓSpecIso _).inv ≫ χ.appTop = CommRingCat.ofHom ρ := by
      rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
        Category.assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]
    exact ConcreteCategory.congr_hom h y
  have hχ : (χ ≫ D.cover.f W) ≫ D.toBase = T.hom ≫ j := by
    apply ext_of_isAffine
    ext b
    exact (coneChart_toBase j χ b).trans ((hχρ _).trans (hρ b))
  let c₀ : T ⟶ Over.mk (pullback.snd D.toBase j) :=
    Over.homMk (pullback.lift (χ ≫ D.cover.f W) T.hom hχ) (pullback.lift_snd _ _ _)
  let e := HodgeAtoms.normalConeAmbientGluingIso j
  have hc : (c₀ ≫ e.inv) ≫ e.hom = c₀ :=
    (Category.assoc _ _ _).trans ((congrArg (c₀ ≫ ·) e.inv_hom_id).trans (Category.comp_id _))
  have hc' : (c₀ ≫ e.inv).left ≫ e.hom.left ≫ pullback.fst D.toBase j = χ ≫ D.cover.f W :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun f => f.left ≫ pullback.fst D.toBase j)
      hc).trans (pullback.lift_fst _ _ _))
  refine ⟨c₀ ≫ e.inv, fun x => ?_⟩
  have h := (isNormalConeDegreeOneEmbedding_canonical j).chart_eval T (c₀ ≫ e.inv)
    ⟨⊤, isAffineOpen_top Q⟩ χ hc' x
  refine h.trans ?_
  exact (ConcreteCategory.congr_hom (T.left.presheaf.map_id (op ⊤)) _).trans (hχρ _)

/-- The derivation on global functions of a linear form on pulled-back differentials. -/
private def tangentDerivation (R : CommRingCat.{0}) {Z Q : Scheme.{0}} [Q.Over (Spec R)] (j : Z ⟶ Q)
    (T : Over Z)
    (φ : (PB T).obj ((Scheme.Modules.pullback j).obj (Q.relativeDifferentials R)) ⟶
      𝟙_ T.left.Modules) :
    { δ : Γ(Q, ⊤) → Γ(T.left, ⊤) //
      (∀ a b, δ (a + b) = δ a + δ b) ∧
      (∀ a b, δ (a * b) = (T.hom ≫ j).appTop a * δ b + (T.hom ≫ j).appTop b * δ a) ∧
      ∀ r : R, δ ((Q.baseRingToStructurePresheaf R).app (op ⊤) r) = 0 } :=
  let θ := (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
    ((Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _ φ)
  let δ := Q.relativeDifferentialsHomEquiv R _ θ
  ⟨fun a => δ.d (X := op ⊤) a, fun a b => map_add _ a b, fun a b => δ.d_mul a b, fun r => δ.d_app r⟩

private theorem topForm_tan (R : CommRingCat.{0}) {Z Q : Scheme.{0}} [Q.Over (Spec R)] (j : Z ⟶ Q)
    [IsClosedImmersion j] (T : Over Z)
    (φ : (PB T).obj ((Scheme.Modules.pullback j).obj (Q.relativeDifferentials R)) ⟶
      𝟙_ T.left.Modules) (x : Γ(j.ker.sheaf, ⊤)) :
    topForm j T ((PB T).map
      (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R) j)).choose ≫ φ ≫
        (Scheme.Modules.pullbackObjUnitIso T.hom).inv) x =
      (tangentDerivation R j T φ).1 (j.ker.sheafι.app ⊤ x) := by
  have hd := (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R) j)).choose_spec ⊤ x
  set d := (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R) j)).choose
  have h : (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
      (j.conormalObjIsoPullbackKer.inv ≫
        (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _
          (((PB T).map d ≫ φ ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv) ≫
            (Scheme.Modules.pullbackObjUnitIso T.hom).hom)) =
      (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
          (j.conormalObjIsoPullbackKer.inv ≫ d) ≫
        (Scheme.Modules.pushforward j).map
          ((Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _ φ) := by
    have h0 : ((PB T).map d ≫ φ ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv) ≫
        (Scheme.Modules.pullbackObjUnitIso T.hom).hom = (PB T).map d ≫ φ := by
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h1 := (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv_naturality_left d φ
    have h2 := (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv_naturality_right
      (j.conormalObjIsoPullbackKer.inv ≫ d)
      ((Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _ φ)
    refine (congrArg (fun z => (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
      (j.conormalObjIsoPullbackKer.inv ≫ z)) ((congrArg _ h0).trans h1)).trans ?_
    exact (congrArg _ (Category.assoc _ _ _).symm).trans h2
  refine (congrArg (fun f => Scheme.Modules.Hom.app f ⊤ x) h).trans ?_
  refine (congrArg (fun y => Scheme.Modules.Hom.app ((Scheme.Modules.pushforward j).map
    ((Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _ φ)) ⊤ y) hd).trans ?_
  have h4 : (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
      ((Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _ φ) =
      (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app (Q.relativeDifferentials R) ≫
        (Scheme.Modules.pushforward j).map
          ((Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _ φ) := by
    rw [Adjunction.homEquiv_unit]
  have h3 := congrArg (fun f => Scheme.Modules.Hom.app f ⊤
    ((Q.universalDerivation R).d (j.ker.sheafι.app ⊤ x))) h4
  refine h3.symm.trans ?_
  simp only [tangentDerivation, Scheme.relativeDifferentialsHomEquiv_apply]
  rfl

private theorem ringHomTranslate (R : CommRingCat.{0}) {Z Q : Scheme.{0}} [IsAffine Q]
    [Q.Over (Spec R)] [Smooth (Q ↘ Spec R)] (j : Z ⟶ Q) [IsClosedImmersion j] (T : Over Z)
    (ρ : (IT j).AssociatedGraded →+* Γ(T.left, ⊤))
    (hρ : ∀ b : Γ(Q, ⊤), ρ (algebraMap _ _ b) = (T.hom ≫ j).appTop b)
    (δ : Γ(Q, ⊤) → Γ(T.left, ⊤))
    (hδ : (∀ a b, δ (a + b) = δ a + δ b) ∧
      (∀ a b, δ (a * b) = (T.hom ≫ j).appTop a * δ b + (T.hom ≫ j).appTop b * δ a) ∧
      ∀ r : R, δ ((Q.baseRingToStructurePresheaf R).app (op ⊤) r) = 0) :
    ∃ ρ' : (IT j).AssociatedGraded →+* Γ(T.left, ⊤),
      (∀ b : Γ(Q, ⊤), ρ' (algebraMap _ _ b) = (T.hom ≫ j).appTop b) ∧
      ∀ x, ρ' (Ideal.AssociatedGraded.mk _ 1 x) =
        ρ (Ideal.AssociatedGraded.mk _ 1 x) + δ (x : Γ(Q, ⊤)) := by
  let : Algebra R Γ(Q, ⊤) := ((Q.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let : Algebra Γ(Q, ⊤) Γ(T.left, ⊤) := (T.hom ≫ j).appTop.hom.toAlgebra
  let : Algebra R Γ(T.left, ⊤) :=
    ((T.hom ≫ j).appTop.hom.comp ((Q.baseRingToStructurePresheaf R).app (op ⊤)).hom).toAlgebra
  have : IsScalarTower R Γ(Q, ⊤) Γ(T.left, ⊤) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Smooth R Γ(Q, ⊤) := RingHom.smooth_algebraMap.mp
    (smooth_baseRingToStructurePresheaf_app R (isAffineOpen_top Q))
  let D : Derivation R Γ(Q, ⊤) Γ(T.left, ⊤) := Derivation.mk'
    { toFun := δ
      map_add' := hδ.1
      map_smul' := fun r a => by
        have h0 := hδ.2.2 r
        rw [Algebra.smul_def, hδ.2.1]
        erw [h0]
        rw [mul_zero, add_zero]
        rfl }
    (fun a b => hδ.2.1 a b)
  obtain ⟨c', hc', -⟩ := affineNormalConeTangentTranslation (A := R) _
    ({ ρ with commutes' := hρ } : (IT j).AssociatedGraded →ₐ[Γ(Q, ⊤)] Γ(T.left, ⊤)) D
  exact ⟨c'.toRingHom, fun b => c'.commutes b, hc'⟩

/-- Translated points exist on an affine chart smooth over a ring, for the ordinary conormal
differential. -/
private theorem affineChartTangentPointsExist (R : CommRingCat.{0}) {Z Q : Scheme.{0}} [IsAffine Q]
    [Q.Over (Spec R)] [Smooth (Q ↘ Spec R)] (j : Z ⟶ Q) [IsClosedImmersion j]
    (hW : Scheme.Modules.isFiniteLocallyFree Z
      ((Scheme.Modules.pullback j).obj (Q.relativeDifferentials R)))
    (T : Over Z)
    (v : T ⟶ Total (FiniteLocallyFreeSheaf.dual
      ⟨(Scheme.Modules.pullback j).obj (Q.relativeDifferentials R), hW⟩))
    (c : T ⟶ Over.mk j.normalConeToBase) :
    ∃ c₁ : T ⟶ Over.mk j.normalConeToBase,
      Form j T c₁ = Tan ⟨(Scheme.Modules.pullback j).obj (Q.relativeDifferentials R), hW⟩
        (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R) j)).choose T v +
        Form j T c := by
  obtain ⟨ρ, hρ, hρc⟩ := ringHomOfConePoint j T c
  let D := tangentDerivation R j T
    (totalSpaceDualHomEquiv ⟨(Scheme.Modules.pullback j).obj (Q.relativeDifferentials R), hW⟩ T v)
  obtain ⟨ρ', hρ', hadd⟩ := ringHomTranslate R j T ρ hρ _ D.2
  obtain ⟨c₁, hc₁⟩ := conePointOfRingHom j T ρ' hρ'
  refine ⟨c₁, topForm_injective j T fun x => ?_⟩
  rw [topForm_add, hc₁, hadd, hρc, add_comm]
  refine congrArg (· + _) (Eq.symm ((topForm_tan R j T _ _).trans ?_))
  rw [secI_ι]

/-- The tangent functional of a point of the dual bundle is natural in the test scheme. -/
private theorem tvNaturality {U P : Scheme.{0}} (i : U ⟶ P) [IsClosedImmersion i]
    (W : FiniteLocallyFreeSheaf U) (d : i.conormal.obj ⟶ W.obj) {S S' : Over U} (w : S' ⟶ S)
    (u : S ⟶ Total (FiniteLocallyFreeSheaf.dual W)) :
    ((PB S').map d ≫ totalSpaceDualHomEquiv W S' (w ≫ u) ≫
      (Scheme.Modules.pullbackObjUnitIso S'.hom).inv) =
    (LinearForms i.conormal.obj (UnitModule U)).map w.op
      ((PB S).map d ≫ totalSpaceDualHomEquiv W S u ≫
        (Scheme.Modules.pullbackObjUnitIso S.hom).inv) := by
  let tv := fun (Y : Over U) (x : Y ⟶ Total (FiniteLocallyFreeSheaf.dual W)) =>
    show (PB Y).obj i.conormal.obj ⟶ (PB Y).obj (UnitModule U) from
      ((PB Y).map d ≫ totalSpaceDualHomEquiv W Y x ≫
        (Scheme.Modules.pullbackObjUnitIso Y.hom).inv)
  show tv S' (w ≫ u) = (LinearForms i.conormal.obj (UnitModule U)).map w.op (tv S u)
  let M' := (FiniteLocallyFreeSheaf.toQuasicoherent U).obj
    (FiniteLocallyFreeSheaf.dual (FiniteLocallyFreeSheaf.dual W))
  let m : i.conormal.obj ⟶ M'.obj := d ≫ (FiniteLocallyFreeSheaf.evalIso W).hom.hom
  have hform : ∀ (Y : Over U) (x : Y ⟶ Total (FiniteLocallyFreeSheaf.dual W)),
      tv Y x = (PB Y).map m ≫ (relativeSpecSymmetricAlgebraPullbackHomEquiv M' Y x ≫
        (Scheme.Modules.pullbackObjUnitIso Y.hom).inv) := by
    intro Y x
    simp only [tv]
    rw [totalSpaceDualHomEquiv_eq_pullback_map_evalIso_hom_comp]
    refine Eq.trans ?_ (congrArg (· ≫ (relativeSpecSymmetricAlgebraPullbackHomEquiv M' Y x ≫
      (Scheme.Modules.pullbackObjUnitIso Y.hom).inv))
      ((PB Y).map_comp d (FiniteLocallyFreeSheaf.evalIso W).hom.hom)).symm
    exact (congrArg ((PB Y).map d ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
  rw [hform, hform]
  refine Eq.trans ?_ (modulePresheafHom_map_precomp (UnitModule U) m w _).symm
  exact congrArg ((PB S').map m ≫ ·) (relativeSpecLinearForm_comp M' w u rfl)

/-- Naturality of the degree-one form of a cone point in the test scheme. -/
private theorem degreeOneForm_comp {U P : Scheme.{0}} (i : U ⟶ P) [IsClosedImmersion i]
    {S S' : Over U} (w : S' ⟶ S) (x : S ⟶ Over.mk i.normalConeToBase) :
    (show (PB S').obj i.conormal.obj ⟶ (PB S').obj (UnitModule U) from
      (normalConeCanonicalDegreeOne i).app (op S') (w ≫ x)) =
    (LinearForms i.conormal.obj (UnitModule U)).map w.op
      (show (PB S).obj i.conormal.obj ⟶ (PB S).obj (UnitModule U) from
        (normalConeCanonicalDegreeOne i).app (op S) x) :=
  ConcreteCategory.congr_hom ((normalConeCanonicalDegreeOne i).naturality w.op) x


/-- A point of a representable sheaf inside a separated presheaf is local on covering families. -/
private theorem existsAppEqOfCover {C : Type*} [Category.{0} C] (J : GrothendieckTopology C)
    {X : C} (hX : Presieve.IsSheaf J (yoneda.obj X)) {F : Cᵒᵖ ⥤ Type}
    (hF : Presieve.IsSeparated J F) (j : yoneda.obj X ⟶ F)
    (hj : ∀ T, Function.Injective (j.app (op T))) {T : C} (y : F.obj (op T))
    {ι : Type*} {Z : ι → C} (f : ∀ k, Z k ⟶ T) (hS : Sieve.ofArrows Z f ∈ J T)
    (h : ∀ k, ∃ c : Z k ⟶ X, j.app (op (Z k)) c = F.map (f k).op y) :
    ∃ c : T ⟶ X, j.app (op T) c = y := by
  have hnat : ∀ {A B : C} (w : B ⟶ A) (x : A ⟶ X),
      j.app (op B) (w ≫ x) = F.map w.op (j.app (op A) x) :=
    fun w x => ConcreteCategory.congr_hom (j.naturality w.op) x
  have hmap : ∀ {A B D : C} (w : B ⟶ A) (w' : D ⟶ B) (x : F.obj (op A)),
      F.map w'.op (F.map w.op x) = F.map (w' ≫ w).op x := fun w w' x =>
    (ConcreteCategory.congr_hom (F.map_comp w.op w'.op) x).symm
  have h' : ∀ ⦃Y : C⦄ (a : Y ⟶ T), Sieve.ofArrows Z f a →
      ∃ c : Y ⟶ X, j.app (op Y) c = F.map a.op y := by
    intro Y a ha
    obtain ⟨c, hc⟩ := h (Sieve.ofArrows.i ha)
    refine ⟨Sieve.ofArrows.h ha ≫ c, (hnat _ _).trans ?_⟩
    rw [hc, hmap, Sieve.ofArrows.fac ha]
  choose c hc using h'
  have hcomp : Presieve.FamilyOfElements.Compatible
      (P := yoneda.obj X) (R := (Sieve.ofArrows Z f).arrows) (fun Y a ha => c a ha) := by
    intro Y₁ Y₂ D g₁ g₂ f₁ f₂ h₁ h₂ hh
    apply hj
    refine (hnat g₁ _).trans (Eq.trans ?_ (hnat g₂ _).symm)
    rw [hc, hc, hmap, hmap, hh]
  obtain ⟨c0, hc0, -⟩ := hX _ hS _ hcomp
  refine ⟨c0, (hF _ hS).ext fun Y a ha => ?_⟩
  exact (hnat a c0).symm.trans ((congrArg (j.app (op Y)) (hc0 a ha)).trans (hc a ha))

private theorem existsTangentPointOfFppfLocal {U P : Scheme.{0}} (i : U ⟶ P) [IsClosedImmersion i]
    (W : FiniteLocallyFreeSheaf U) (d : i.conormal.obj ⟶ W.obj)
    (T : Over U) (v : T ⟶ Total (FiniteLocallyFreeSheaf.dual W))
    (c : T ⟶ Over.mk i.normalConeToBase)
    {ι : Type} (X : ι → Over U) (f : ∀ k, X k ⟶ T)
    (hf : Sieve.ofArrows X f ∈ (Scheme.fppfTopology.over U) T)
    (hex : ∀ k, ∃ c' : X k ⟶ Over.mk i.normalConeToBase,
      Form i (X k) c' = Tan W d (X k) (f k ≫ v) + Form i (X k) (f k ≫ c)) :
    ∃ c' : T ⟶ Over.mk i.normalConeToBase, Form i T c' = Tan W d T v + Form i T c := by
  have hB : Presieve.IsSheaf (Scheme.fppfTopology.over U)
      (LinearForms i.conormal.obj (UnitModule U)) := by
    have hcq : i.conormal.obj.IsQuasicoherent := i.conormal.property
    have h := Stacks.AlgebraicGeometry.isSheaf_presheafHom' i.conormal.obj (UnitModule U)
    rw [isSheaf_iff_isSheaf_of_type] at h
    exact Presieve.isSheaf_of_le _ (GrothendieckTopology.over_mono
      Scheme.fppfTopology_le_fpqcTopology U) h
  refine existsAppEqOfCover (Scheme.fppfTopology.over U)
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _) hB.isSeparated
    (normalConeCanonicalDegreeOne i) (fun T => normalConeCanonicalDegreeOne_injective i T)
    _ f hf fun k => ?_
  obtain ⟨c', hc'⟩ := hex k
  refine ⟨c', hc'.trans (Eq.trans ?_ (modulePresheafHom_map_add _ _ (f k) _ _).symm)⟩
  exact congrArg₂ (· + ·) (tvNaturality i W d (f k) v) (degreeOneForm_comp i (f k) c)

/-- Translated points go down a flat cartesian square. -/
private theorem existsTangentPointOfFlatSquare {U P U' P' : Scheme.{0}} {i : U ⟶ P} {i' : U' ⟶ P'}
    {g : U' ⟶ U} {r : P' ⟶ P} [IsClosedImmersion i] [IsClosedImmersion i'] [Flat r]
    (sq : IsPullback i' g r i) {W : FiniteLocallyFreeSheaf U} {W' : FiniteLocallyFreeSheaf U'}
    {d : i.conormal.obj ⟶ W.obj} {d' : i'.conormal.obj ⟶ W'.obj}
    (β : (Scheme.Modules.pullback g).obj W.obj ≅ W'.obj)
    (hsquare : (Scheme.Modules.pullback g).map d ≫ β.hom = conormalCartesianMap sq ≫ d')
    (hpts : ∀ (T : Over U') (v' : T ⟶ Total (FiniteLocallyFreeSheaf.dual W'))
      (c : T ⟶ Over.mk i'.normalConeToBase), ∃ c₁ : T ⟶ Over.mk i'.normalConeToBase,
        Form i' T c₁ = Tan W' d' T v' + Form i' T c)
    (T : Over U') (v : (Over.map g).obj T ⟶ Total (FiniteLocallyFreeSheaf.dual W))
    (c : (Over.map g).obj T ⟶ Over.mk i.normalConeToBase) :
    ∃ c₁ : (Over.map g).obj T ⟶ Over.mk i.normalConeToBase,
      Form i ((Over.map g).obj T) c₁ = Tan W d ((Over.map g).obj T) v +
        Form i ((Over.map g).obj T) c := by
  obtain ⟨-, q, hpb, hq⟩ := normalConeFlatCartesianComparison sq
  let c₀ : T ⟶ Over.mk i'.normalConeToBase :=
    Over.homMk (hpb.lift c.left T.hom (Over.w c)) (hpb.lift_snd _ _ _)
  have hc₀ : (Over.map g).map c₀ ≫ q = c := Over.OverMorphism.ext (hpb.lift_fst _ _ _)
  let v' := (totalSpaceDualHomEquiv W' T).symm ((PB T).map β.inv ≫
    (Scheme.Modules.pullbackComp T.hom g).hom.app W.obj ≫
      totalSpaceDualHomEquiv W ((Over.map g).obj T) v)
  have hv : totalSpaceDualHomEquiv W ((Over.map g).obj T) v =
      (Scheme.Modules.pullbackComp T.hom g).inv.app W.obj ≫
        (PB T).map β.hom ≫ totalSpaceDualHomEquiv W' T v' := by
    have h1 : totalSpaceDualHomEquiv W' T v' = _ := Equiv.apply_symm_apply _ _
    have h2 : (PB T).map β.hom ≫ (PB T).map β.inv = 𝟙 _ :=
      ((PB T).map_comp β.hom β.inv).symm.trans
        ((congrArg (PB T).map β.hom_inv_id).trans ((PB T).map_id _))
    rw [h1, reassoc_of% h2]
    exact (Iso.inv_hom_id_app_assoc (Scheme.Modules.pullbackComp T.hom g) W.obj _).symm
  obtain ⟨c₁, hc₁⟩ := hpts T v' c₀
  refine ⟨(Over.map g).map c₁ ≫ q, ?_⟩
  have h := (normalConeTangentTranslation_flat_iff sq β hsquare q hq T v v' hv c₀ c₁).1 hc₁
  rw [hc₀] at h
  exact h

/-- Every point of the normal cone of a closed immersion into a smooth chart of an algebraic
stack can be translated by every tangent vector, as measured by the degree-one linear forms. -/
theorem normalConeTangentPointsExist
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {P U : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (smooth : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp : IsRepresentableWith (fun _ _ _ => True) p)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (i : U ⟶ P) [IsClosedImmersion i] (Ω : P.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree U ((Scheme.Modules.pullback i).obj Ω))
    (d : i.conormal.obj ⟶ (Scheme.Modules.pullback i).obj Ω)
    (hchart : ∀ (R : CommRingCat.{0}) (V : Scheme.{0}) (eV : V ≅ Spec R)
      (v : StackInGroupoids.Hom (schemeStack V) S)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) v)
      (Q : Scheme.{0}) [IsAffine Q]
      (chart : StackInGroupoids.Hom (schemeStack Q) (twoFibreProductStack p v))
      (_ : IsRepresentableWith (HoldsViaSome @Etale) chart)
      (r : Q ⟶ P) (s : Q ⟶ V)
      (er : chart ≫ (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p v) ≅ schemeStackMap r)
      (es : chart ≫ (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p v) ≅ schemeStackMap s),
      let j := pullback.fst r i
      let g := pullback.snd r i
      let sq := IsPullback.of_hasPullback r i
      letI : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
      let D := Q.relativeDifferentials R
      let d' := (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R) j)).choose
      ∃ (hr : Flat r) (e : (Scheme.Modules.pullback r).obj Ω ≅ D),
        (Scheme.Modules.pullback g).map d ≫
          (Scheme.Modules.pullbackComp g i).hom.app Ω ≫
          (Scheme.Modules.pullbackCongr sq.w.symm).hom.app Ω ≫
          (Scheme.Modules.pullbackComp j r).inv.app Ω ≫
          (Scheme.Modules.pullback j).map e.hom =
        conormalCartesianMap sq ≫ d') :
    ∀ (T : Over U) (v : T ⟶ Total (FiniteLocallyFreeSheaf.dual
          ⟨(Scheme.Modules.pullback i).obj Ω, hV⟩))
      (c : T ⟶ Over.mk i.normalConeToBase), ∃ c' : T ⟶ Over.mk i.normalConeToBase,
        (show (Scheme.Modules.pullback T.hom).obj i.conormal.obj ⟶
            (Scheme.Modules.pullback T.hom).obj (UnitModule U) from
          (normalConeCanonicalDegreeOne i).app (op T) c') =
          ((Scheme.Modules.pullback T.hom).map d ≫
            totalSpaceDualHomEquiv ⟨(Scheme.Modules.pullback i).obj Ω, hV⟩ T v ≫
            (Scheme.Modules.pullbackObjUnitIso T.hom).inv) +
          (show (Scheme.Modules.pullback T.hom).obj i.conormal.obj ⟶
              (Scheme.Modules.pullback T.hom).obj (UnitModule U) from
            (normalConeCanonicalDegreeOne i).app (op T) c) := by
  let W : FiniteLocallyFreeSheaf U := ⟨(Scheme.Modules.pullback i).obj Ω, hV⟩
  have key : ∀ z : U, ∃ (Q : Scheme.{0}) (r : Q ⟶ P), z ∈ Set.range (pullback.snd r i) ∧
      Flat (pullback.snd r i) ∧ LocallyOfFinitePresentation (pullback.snd r i) ∧
      ∀ (T : Over (pullback r i))
        (v : (Over.map (pullback.snd r i)).obj T ⟶ Total (FiniteLocallyFreeSheaf.dual W))
        (c : (Over.map (pullback.snd r i)).obj T ⟶ Over.mk i.normalConeToBase),
        ∃ c₁ : (Over.map (pullback.snd r i)).obj T ⟶ Over.mk i.normalConeToBase,
          Form i ((Over.map (pullback.snd r i)).obj T) c₁ =
            Tan W d ((Over.map (pullback.snd r i)).obj T) v +
              Form i ((Over.map (pullback.snd r i)).obj T) c := by
    intro z
    let cell : (show (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor from
        (HodgeAtoms.schemeStackMap (𝟙 P)).vcomp p) ≅ p :=
      Bicategory.whiskerRightIso (coneSchemeMapId P) p ≪≫
        Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p
    obtain ⟨R, V, eV, k, hk, v, ev, hv, Q, Q', hQ, hQ', x, x', hx, hx', r, s, er, es, r', er',
      f₀, f₁, hf₀, hf₁, hV', hj, hsq, z', hz'⟩ :=
      (relativeAmbientDifferenceZeroAtlasCover a (𝟙 P) cell
        (show i ≫ 𝟙 P = 𝟙 U ≫ i by simp)).exists_chart z
    obtain ⟨-, hfl, hfp⟩ := relativeAmbientDifferenceChartFppf (i' := i) v hv x hx r er
    have hs : Smooth s := schemeMap_smooth_of_isRepresentableSmooth s
      (isRepresentableWith_of_iso es (compositionRepresentableEtaleSmooth x
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p v) hx
        (twoFibreProductSnd_isRepresentableWith p v (P := HoldsViaSome @Smooth) smooth)))
    let : Q.Over (Spec R) := ⟨s ≫ eV.hom⟩
    have : Smooth (Q ↘ Spec R) := inferInstanceAs (Smooth (s ≫ eV.hom))
    obtain ⟨hr, e, he⟩ := hchart R V eV v hv Q x hx r s er es
    refine ⟨Q, r, ?_, hfl, hfp, ?_⟩
    · refine ⟨pullback.lift (pullback.fst r' i ≫ f₀) (pullback.snd r' i ≫ 𝟙 U) hsq.symm z', ?_⟩
      rw [← Scheme.Hom.comp_apply, pullback.lift_snd, Category.comp_id]
      exact hz'
    · let j := pullback.fst r i
      let g := pullback.snd r i
      let sq := IsPullback.of_hasPullback r i
      have hD := isFiniteLocallyFree_relativeDifferentials R Q
      have hW' : Scheme.Modules.isFiniteLocallyFree (pullback r i)
          ((Scheme.Modules.pullback j).obj (Q.relativeDifferentials R)) :=
        have := hD.1
        have := hD.2
        ⟨Scheme.Modules.isLocallyFree_pullback j _,
          Scheme.Modules.isFinitePresentation_pullback j _⟩
      let W' : FiniteLocallyFreeSheaf (pullback r i) :=
        ⟨(Scheme.Modules.pullback j).obj (Q.relativeDifferentials R), hW'⟩
      let β : (Scheme.Modules.pullback g).obj W.obj ≅ W'.obj :=
        (Scheme.Modules.pullbackComp g i).app Ω ≪≫
          (Scheme.Modules.pullbackCongr sq.w.symm).app Ω ≪≫
          (Scheme.Modules.pullbackComp j r).symm.app Ω ≪≫ (Scheme.Modules.pullback j).mapIso e
      exact existsTangentPointOfFlatSquare (W := W) (W' := W') sq β he
        (fun T v' c => affineChartTangentPointsExist R j hW' T v' c)
  choose Q r hz hfl hfp hpts using key
  intro T v c
  let X : U → Over U := fun z => (Over.map (pullback.snd (r z) i)).obj
    (Over.mk (pullback.snd T.hom (pullback.snd (r z) i)))
  let f : ∀ z, X z ⟶ T := fun z => Over.homMk (pullback.fst T.hom (pullback.snd (r z) i))
    pullback.condition
  refine existsTangentPointOfFppfLocal i W d T v c X f ?_ fun z =>
    hpts z (Over.mk (pullback.snd T.hom (pullback.snd (r z) i))) (f z ≫ v) (f z ≫ c)
  rw [GrothendieckTopology.ofArrows_mem_over_iff]
  apply Precoverage.generate_mem_toGrothendieck (J := Scheme.fppfPrecoverage)
  change Presieve.ofArrows _ _ ∈
    Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) T.left
  rw [Scheme.ofArrows_mem_precoverage_iff]
  refine ⟨fun t => ?_, fun z => ?_⟩
  · obtain ⟨w, hw⟩ := hz (T.hom t)
    have ht : t ∈ Set.range (pullback.fst T.hom (pullback.snd (r (T.hom t)) i)) := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨w, hw⟩
    exact ⟨T.hom t, ht⟩
  · have := hfl z
    have := hfp z
    exact ⟨inferInstanceAs (Flat (pullback.fst T.hom (pullback.snd (r z) i))),
      inferInstanceAs (LocallyOfFinitePresentation (pullback.fst T.hom (pullback.snd (r z) i)))⟩

end HodgeAtoms.Stack

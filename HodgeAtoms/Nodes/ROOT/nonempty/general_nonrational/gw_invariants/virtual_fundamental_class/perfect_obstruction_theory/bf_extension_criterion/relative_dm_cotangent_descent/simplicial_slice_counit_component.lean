module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.ringed_direct_image_precomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1

import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_ringed_site_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareGenerators
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeTrivialisationSections
import StacksFrontier.CategoryTheory.Sites.Hypercovering.Map
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.underlying_presheaf_overlap_pullback

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.pullback_restriction_unit_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_slice_face_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeInclusionCocontinuous
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import StacksFrontier.CategoryTheory.Sites.SlicePost.IntoSlice
import StacksFrontier.CategoryTheory.Sites.Localization.SlicePostContinuous

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Level" X:arg => StackInGroupoids.toSchPseudofunctor (ofAlgSpace X)
local notation "Chart" X:arg => AlgebraicSpaceEtaleObject (Level X)
local notation "Ring" X:arg => structureSheafCommRing (Level X)
local notation "Incl" D:arg n:arg => SimplicialSpaceEtaleSite.degreeInclusion D n
local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)
local notation "EtMap" X:arg Y:arg f:arg =>
  inducedEtaleRingedToposMorphism (SpaceMap f)
    (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford X)

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion on slices induces a ringed morphism with the expected right adjoint. -/
private theorem simplicialSlice_adjunction
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) (n : SemiSimplexCategoryᵒᵖ)
    (V : Chart (D.obj n)) :
      let ι := SimplicialSpaceEtaleSite.degreeInclusion D n
      let J := (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor).over V
      let K := (SimplicialSpaceEtaleSite.topology D).over (ι.obj V)
      let R := (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor).over V
      let S := (SimplicialSpaceEtaleSite.structureSheaf D).over (ι.obj V)
      let j := Over.post (X := V) ι
      ∀ hc : j.IsContinuous J K,
        letI := hc
        let α : R ⟶ (j.sheafPushforwardContinuous CommRingCat.{u + 1} J K).obj S :=
          ⟨Functor.whiskerLeft (Over.forget V).op
            (simplicialDegreeStructureSheafIso (X := D) n).hom⟩
        let ρ := SheafOfModules.pushforward.{u + 1} (F := j) (J := J) (K := K)
          ((sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map α)
        ∃ p : RingedToposMorphism R S, Nonempty (CategoryTheory.Adjunction (modulePullback R S p) ρ) := by
  dsimp only
  intro hc
  let ι := SimplicialSpaceEtaleSite.degreeInclusion D n
  let J := (etaleTopology (Level (D.obj n))).over V
  let K := (SimplicialSpaceEtaleSite.topology D).over (ι.obj V)
  let R := (Ring (D.obj n)).over V
  let S := (SimplicialSpaceEtaleSite.structureSheaf D).over (ι.obj V)
  let j := Over.post (X := V) ι
  let : j.IsContinuous J K := hc
  let α : R ⟶ (j.sheafPushforwardContinuous CommRingCat.{u + 1} J K).obj S :=
    ⟨Functor.whiskerLeft (Over.forget V).op
      (simplicialDegreeStructureSheafIso (X := D) n).hom⟩
  let ρ := SheafOfModules.pushforward.{u + 1} (F := j) (J := J) (K := K)
    (S := ringCatSheaf R) (R := ringCatSheaf S)
    ((sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map α)
  let : CategoryTheory.Limits.HasPullbacks (Chart (D.obj n)) :=
    etaleSite_hasPullbacks (Level (D.obj n))
  let : CategoryTheory.Limits.PreservesLimitsOfShape
      CategoryTheory.Limits.WalkingCospan ι := by
    apply CategoryTheory.Limits.preservesLimitsOfShape_walkingCospan_of_forall_isPullback
    intro A B W f g _
    obtain ⟨P, p₁, p₂, h, hlim, hpb⟩ :=
      underlyingPresheafOverlapPullback (Level (D.obj n)) A B W f g
    refine ⟨P, p₁, p₂, IsPullback.of_isLimit hlim, ?_⟩
    refine IsPullback.mk' ?_ ?_ ?_
    · rw [← ι.map_comp, ← ι.map_comp, h]
    · intro T a b ha hb
      apply InducedCategory.hom_ext
      apply CommaMorphism.ext
      · apply InducedCategory.hom_ext
        apply hpb.hom_ext
        · have hm : ((ι.map p₁).hom.left.hom) = p₁.φ.hom :=
            eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_presheaf n p₁)
          have hx := congrArg (fun z => z.hom.left.hom) ha
          change a.hom.left.hom ≫ (ι.map p₁).hom.left.hom =
            b.hom.left.hom ≫ (ι.map p₁).hom.left.hom at hx
          simpa only [hm] using hx
        · have hm : ((ι.map p₂).hom.left.hom) = p₂.φ.hom :=
            eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_presheaf n p₂)
          have hx := congrArg (fun z => z.hom.left.hom) hb
          change a.hom.left.hom ≫ (ι.map p₂).hom.left.hom =
            b.hom.left.hom ≫ (ι.map p₂).hom.left.hom at hx
          simpa only [hm] using hx
      · have hid : ((ι.map p₁).hom.right) = 𝟙 n :=
          eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_degree n p₁)
        have hi := congrArg (fun x => x.hom.right) ha
        change a.hom.right ≫ (ι.map p₁).hom.right =
          b.hom.right ≫ (ι.map p₁).hom.right at hi
        rw [hid] at hi
        exact (Category.comp_id a.hom.right).symm.trans (hi.trans (Category.comp_id b.hom.right))
    · intro T a b hab
      have hf : ((ι.map f).hom.left.hom) = f.φ.hom :=
        eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_presheaf n f)
      have hg : ((ι.map g).hom.left.hom) = g.φ.hom :=
        eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_presheaf n g)
      have hleft : a.hom.left.hom ≫ f.φ.hom = b.hom.left.hom ≫ g.φ.hom := by
        have hx := congrArg (fun z => z.hom.left.hom) hab
        change a.hom.left.hom ≫ (ι.map f).hom.left.hom =
          b.hom.left.hom ≫ (ι.map g).hom.left.hom at hx
        simpa only [hf, hg] using hx
      have hright : a.hom.right = b.hom.right := by
        have hfi : ((ι.map f).hom.right) = 𝟙 n :=
          eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_degree n f)
        have hgi : ((ι.map g).hom.right) = 𝟙 n :=
          eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_degree n g)
        have hx := congrArg (fun z => z.hom.right) hab
        change a.hom.right ≫ (ι.map f).hom.right =
          b.hom.right ≫ (ι.map g).hom.right at hx
        rw [hfi, hgi] at hx
        exact (Category.comp_id a.hom.right).symm.trans (hx.trans (Category.comp_id b.hom.right))
      let ψ : T.obj.left ⟶ P.V := ⟨hpb.lift a.hom.left.hom b.hom.left.hom hleft⟩
      have hp₁ : ψ ≫ (ι.map p₁).hom.left = a.hom.left := by
        apply InducedCategory.hom_ext
        change hpb.lift a.hom.left.hom b.hom.left.hom hleft ≫
          (ι.map p₁).hom.left.hom = a.hom.left.hom
        rw [eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_presheaf n p₁)]
        exact hpb.lift_fst _ _ _
      have hp₂ : ψ ≫ (ι.map p₂).hom.left = b.hom.left := by
        apply InducedCategory.hom_ext
        change hpb.lift a.hom.left.hom b.hom.left.hom hleft ≫
          (ι.map p₂).hom.left.hom = b.hom.left.hom
        rw [eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_presheaf n p₂)]
        exact hpb.lift_snd _ _ _
      have hp₁i : (ι.map p₁).hom.right = 𝟙 n :=
        eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_degree n p₁)
      have hp₂i : (ι.map p₂).hom.right = 𝟙 n :=
        eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_degree n p₂)
      have hs : (ι.map p₁).hom.left ≫ (ι.obj A).obj.hom = (ι.obj P).obj.hom := by
        have hh := (ι.map p₁).hom.w
        change (ι.map p₁).hom.left ≫ (ι.obj A).obj.hom =
          (ι.obj P).obj.hom ≫ D.map (ι.map p₁).hom.right at hh
        rw [hp₁i] at hh
        have hmap : D.map (𝟙 n) = 𝟙 (D.obj n) := D.map_id n
        exact hh.trans ((congrArg (fun t => (ι.obj P).obj.hom ≫ t) hmap).trans
          (Category.comp_id _))
      have hstruct : ψ ≫ (ι.obj P).obj.hom = T.obj.hom ≫ D.map a.hom.right := by
        rw [← hs, ← Category.assoc, hp₁]
        exact a.hom.w
      let c : T ⟶ ι.obj P := ObjectProperty.homMk ⟨ψ, a.hom.right, hstruct⟩
      refine ⟨c, ?_, ?_⟩
      · apply InducedCategory.hom_ext
        apply CommaMorphism.ext
        · change ψ ≫ (ι.map p₁).hom.left = a.hom.left
          exact hp₁
        · change a.hom.right ≫ (ι.map p₁).hom.right = a.hom.right
          rw [hp₁i]
          exact Category.comp_id _
      · apply InducedCategory.hom_ext
        apply CommaMorphism.ext
        · change ψ ≫ (ι.map p₂).hom.left = b.hom.left
          exact hp₂
        · change a.hom.right ≫ (ι.map p₂).hom.right = b.hom.right
          rw [hp₂i]
          exact (Category.comp_id _).trans hright
  let : CategoryTheory.Limits.HasFiniteLimits (Over V) :=
    CategoryTheory.Limits.hasFiniteLimits_of_hasTerminal_and_pullbacks
  let : CategoryTheory.Limits.PreservesFiniteLimits j :=
    Stacks.CategoryTheory.Over.preservesFiniteLimitsPost ι V
  let : RepresentablyFlat j := CategoryTheory.flat_of_preservesFiniteLimits j
  let g : GeometricMorphism J K := {
    L := Functor.sheafPullbackConstruction.sheafPullback j (Type (u + 1)) J K
    R := j.sheafPushforwardContinuous (Type (u + 1)) J K
    adj := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous j (Type (u + 1)) J K }
  obtain ⟨e, he⟩ := ringedDirectImage_precomposition j g rfl
  let p : RingedToposMorphism R S := ⟨g,
    ((RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv R S).symm
      (α ≫ e.hom.app S)⟩
  have he : moduleDirectImage p ≅ ρ := by
    let hR : g.R ≅ j.sheafPushforwardContinuous (Type (u + 1)) J K := Iso.refl _
    let isoDir := (e.app S).symm
    have hsec : ∀ (U : (Over V)ᵒᵖ)
        (s : ((ringedDirectImage g).obj S).obj.obj U),
        (((sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map isoDir.hom).hom.app U) s =
          (hR.hom.app ((sheafCompose K (forget CommRingCat.{u + 1})).obj S)).hom.app U s := by
      intro U s
      have hB := he S
      have hU := NatTrans.congr_app (congrArg InducedCategory.Hom.hom hB) U
      have hf : ∀ x, (e.hom.app S).hom.app U x = x := by
        intro x
        exact (ConcreteCategory.congr_hom (CC := fun X ↦ X) hU x).trans (by rfl)
      have hi := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (e.app S).inv_hom_id) U) s
      change (e.inv.app S).hom.app U s = s
      exact (hf _).symm.trans hi
    have hmap : moduleDirectImageRingMap p ≫
        (sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map isoDir.hom =
        (sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map α := by
      rw [moduleDirectImageRingMap_def]
      dsimp only [p, isoDir]
      simp only [Equiv.apply_symm_apply]
      change (sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map
          (α ≫ e.hom.app S) ≫
          (sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map (e.inv.app S) = _
      rw [← Functor.map_comp, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    change moduleDirectImage p ≅ SheafOfModules.pushforward.{u + 1} (F := j) (J := J) (K := K)
      (S := ringCatSheaf R) (R := ringCatSheaf S)
      ((sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map α)
    rw [← hmap]
    exact moduleDirectImageIsoPushforward j p hR isoDir hsec
  let a := (modulePullbackDirectImageAdjunction R S p).ofNatIsoRight he
  exact ⟨p, ⟨a⟩⟩

universe w

set_option backward.isDefEq.respectTransparency false in
/-- If a comparison carries the unit generators to the expected restrictions,
its composite is the restricted counit. -/
private theorem isIso_restrictedCounit_of_unit
    {C D E : Type*} [Category C] [Category D] [Category E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
    [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {i : C ⥤ D} [i.IsContinuous J K] {r : E ⥤ D} [r.IsContinuous H K] [r.IsCocontinuous H K]
    {R : Sheaf J RingCat.{w}} {S : Sheaf K RingCat.{w}} {B : Sheaf H RingCat.{w}}
    (α : R ⟶ (i.sheafPushforwardContinuous RingCat.{w} J K).obj S)
    (β : B ⟶ (r.sheafPushforwardContinuous RingCat.{w} H K).obj S)
    (hβ : ∀ Y : E, Function.Surjective (β.hom.app (op Y)))
    {L : SheafOfModules.{w} R ⥤ SheafOfModules.{w} S}
    (a : CategoryTheory.Adjunction L (SheafOfModules.pushforward α))
    (M : SheafOfModules.{w} S) {N : SheafOfModules.{w} R}
    (v : (SheafOfModules.pushforward α).obj M ≅ N)
    {Q : SheafOfModules.{w} B}
    (γ : (SheafOfModules.pushforward β).obj (L.obj N) ≅ Q)
    (e : Q ≅ (SheafOfModules.pushforward β).obj M)
    (h : ∀ (Y : E) (W : C) (f : r.obj Y ⟶ i.obj W) (x : M.val.obj (op (i.obj W))),
      let y := (a.unit.app N).val.app (op W) (v.hom.val.app (op W) x)
      e.hom.val.app (op Y) (γ.hom.val.app (op Y) ((L.obj N).val.map f.op y)) =
        M.val.map f.op x) :
    IsIso ((SheafOfModules.pushforward β).map (a.counit.app M)) := by
  let ρ := SheafOfModules.pushforward.{w} α
  let κ := SheafOfModules.pushforward.{w} β
  let z := a.counit.app M
  let b := κ.mapIso (L.mapIso v) ≪≫ γ ≪≫ e
  have hb : κ.map z = b.hom := by
    apply pullbackRestriction_unit_ext α β hβ a (ρ.obj M)
    intro Y W f x
    let y := (a.unit.app (ρ.obj M)).val.app (op W) x
    have hz : z.val.app (op (i.obj W)) y = x :=
      congrArg (fun l : ρ.obj M ⟶ ρ.obj M => l.val.app (op W) x) (a.right_triangle_components M)
    have hv : (L.map v.hom).val.app (op (i.obj W)) y =
        (a.unit.app N).val.app (op W) (v.hom.val.app (op W) x) :=
      congrArg (fun l : ρ.obj M ⟶ ρ.obj (L.obj N) => l.val.app (op W) x)
        (a.unit.naturality v.hom).symm
    change z.val.app (op (r.obj Y)) ((L.obj (ρ.obj M)).val.map f.op y) =
      e.hom.val.app (op Y) (γ.hom.val.app (op Y)
        ((L.map v.hom).val.app (op (r.obj Y)) ((L.obj (ρ.obj M)).val.map f.op y)))
    have hleft := (PresheafOfModules.naturality_apply z.val f.op y).trans
      (congrArg (fun t => M.val.map f.op t) hz)
    have hright := (PresheafOfModules.naturality_apply (L.map v.hom).val f.op y).trans
      (congrArg (fun t => (L.obj N).val.map f.op t) hv)
    exact hleft.trans ((h Y W f x).symm.trans (congrArg
      (fun t => e.hom.val.app (op Y) (γ.hom.val.app (op Y) t)) hright.symm))
  exact hb.symm ▸ (inferInstance : IsIso b.hom)

attribute [local irreducible] modulePullback evaluateDirectImageSection

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the mate of a module map amounts to applying the map to the
evaluated unit section. -/
private theorem evaluate_mate_section
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (g : RingedToposMorphism R S) (N : SheafOfModules.{w} (ringCatSheaf R))
    (M : SheafOfModules.{w} (ringCatSheaf S)) (e : (modulePullback R S g).obj N ⟶ M)
    {W : C} {Y : D}
    (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op Y))
    (x : N.val.obj (op W)) :
    let F := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    e.val.app (op Y) (evaluateDirectImageSection (F := F.obj ((modulePullback R S g).obj N))
      g.geometric p ((modulePullbackUnitOnTypes g N).hom.app (op W) x)) =
      evaluateDirectImageSection (F := F.obj M) g.geometric p
        ((modulePullbackMateOnTypes g N M e).hom.app (op W) x) := by
  intro F
  have ht := modulePullbackMateOnTypes_section g N M e (op W) x
  have hm := evaluateDirectImageSection_map g.geometric (F.map e)
    (V := W) (U := Y) p ((modulePullbackUnitOnTypes g N).hom.app (op W) x)
  exact ((congrArg (evaluateDirectImageSection (F := F.obj M) (U := Y) (V := W)
    g.geometric p) ht).trans hm).symm

set_option backward.isDefEq.respectTransparency false in
/-- One component of the sliced adjunction counit only requires cartesianness
along the index of that component. The adjunction is independent of the module. -/
@[blueprint "simplicial_slice_counit_component"]
theorem simplicialSlice_counit_component
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) (n : SemiSimplexCategoryᵒᵖ)
    (V : Chart (D.obj n)) :
      let ι := SimplicialSpaceEtaleSite.degreeInclusion D n
      let J := (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor).over V
      let K := (SimplicialSpaceEtaleSite.topology D).over (ι.obj V)
      let R := (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor).over V
      let S := (SimplicialSpaceEtaleSite.structureSheaf D).over (ι.obj V)
      let j := Over.post (X := V) ι
      ∀ hc : j.IsContinuous J K,
        letI := hc
        let α : R ⟶ (j.sheafPushforwardContinuous CommRingCat.{u + 1} J K).obj S :=
          ⟨Functor.whiskerLeft (Over.forget V).op
            (simplicialDegreeStructureSheafIso (X := D) n).hom⟩
        let ρ := SheafOfModules.pushforward.{u + 1} (F := j) (J := J) (K := K)
          ((sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map α)
        ∃ (p : RingedToposMorphism R S) (a : CategoryTheory.Adjunction (modulePullback R S p) ρ),
          ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
            (T : Over (ι.obj V)),
            let k := T.left.obj.right
            let φ : k ⟶ n := T.hom.hom.right
            (let g := EtMap (D.obj k) (D.obj n) (D.map φ)
            let Mn := (SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M
            let Mk := (SimplicialSpaceEtaleSite.degreeModuleRestriction D k).obj M
            ∃ e : (modulePullback (Ring (D.obj n)) (Ring (D.obj k)) g).obj Mn ≅ Mk,
              let t := modulePullbackMateOnTypes g Mn Mk e.hom
              let en := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app M
              let ek := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D k)).app M
              ∀ (W : Chart (D.obj n)) (U : Chart (D.obj k))
                (f : (Incl D k).obj U ⟶ (Incl D n).obj W) (_ : f.hom.right = φ)
                (q : ((sectionPairFunctor (SpaceMap (D.map φ))
                  (algebraicSpace_isDeligneMumford (D.obj n))
                  (algebraicSpace_isDeligneMumford (D.obj k))).obj W).obj.obj (op U))
                (_ : f.hom.left = q.1),
              let p := (sectionPairsToEtaleInverseImage
                (algebraicSpace_isDeligneMumford (D.obj n))
                (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W).hom.app (op U) q
              ∀ x : M.val.obj (op ((Incl D n).obj W)),
                let F := SheafOfModules.toSheaf (ringCatSheaf (Ring (D.obj k))) ⋙
                  sheafCompose (etaleTopology (Level (D.obj k))) (forget AddCommGrpCat.{u + 1})
                ek.hom.val.app (op U) (evaluateDirectImageSection (F := F.obj Mk) g.geometric p
                  (t.hom.app (op W) (en.inv.val.app (op W) x))) = M.val.map f.op x) →
            IsIso ((a.counit.app (M.over (ι.obj V))).val.app (op T)) := by
  dsimp only
  intro hc
  let ι := SimplicialSpaceEtaleSite.degreeInclusion D n
  let J := (etaleTopology (Level (D.obj n))).over V
  let K := (SimplicialSpaceEtaleSite.topology D).over (ι.obj V)
  let R := (Ring (D.obj n)).over V
  let S := (SimplicialSpaceEtaleSite.structureSheaf D).over (ι.obj V)
  let j := Over.post (X := V) ι
  let : j.IsContinuous J K := hc
  let α : R ⟶ (j.sheafPushforwardContinuous CommRingCat.{u + 1} J K).obj S :=
    ⟨Functor.whiskerLeft (Over.forget V).op
      (simplicialDegreeStructureSheafIso (X := D) n).hom⟩
  let ρ := SheafOfModules.pushforward.{u + 1} (F := j) (J := J) (K := K)
    (S := ringCatSheaf R) (R := ringCatSheaf S)
    ((sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map α)
  obtain ⟨p, ⟨a⟩⟩ := simplicialSlice_adjunction D n V hc
  refine ⟨p, a, ?_⟩
  let L := modulePullback R S p
  intro M T
  -- Present the source of the slice arrow as a degree chart before introducing
  -- the cartesianness hypothesis, which depends on its index.
  rcases T with ⟨X, ⟨⟨⟩⟩, t⟩
  obtain ⟨k, U, rfl⟩ : ∃ (k : SemiSimplexCategoryᵒᵖ) (U : Chart (D.obj k)),
      X = (Incl D k).obj U :=
    ⟨X.obj.right, ⟨X.obj.left, ofPresheafHom X.obj.hom.hom,
      (isEtaleSpaceHom_iff _).1 X.property⟩,
      (SimplicialSpaceEtaleSite.degreeInclusion_obj_of_total X).symm⟩
  change (Incl D k).obj U ⟶ ι.obj V at t
  rintro ⟨e, hsec⟩
  let φ : k ⟶ n := t.hom.right
  let g := EtMap (D.obj k) (D.obj n) (D.map φ)
  let Mn := (SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M
  let Mk := (SimplicialSpaceEtaleSite.degreeModuleRestriction D k).obj M
  let en := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app M
  let ek := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D k)).app M
  change (modulePullback (Ring (D.obj n)) (Ring (D.obj k)) g).obj Mn ≅ Mk at e
  let H := (etaleTopology (Level (D.obj k))).over U
  let r := Over.post (X := U) (Incl D k) ⋙ Over.map t
  have hr : r.IsContinuous H K := by
    have : (Incl D k).IsContinuous (etaleTopology (Level (D.obj k)))
        (SimplicialSpaceEtaleSite.topology D) :=
      ⟨fun G => (isSheaf_iff_isSheaf_of_type _ _).1
        (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf D k G)⟩
    have := Stacks.CategoryTheory.Functor.isContinuous_overPost
      (etaleTopology (Level (D.obj k))) (SimplicialSpaceEtaleSite.topology D) (Incl D k) U
    have hmap : (Over.map t).IsContinuous
        ((SimplicialSpaceEtaleSite.topology D).over ((Incl D k).obj U)) K :=
      Functor.isContinuous_of_coverPreserving
        ((SimplicialSpaceEtaleSite.topology D).over_map_compatiblePreserving t)
        ((SimplicialSpaceEtaleSite.topology D).over_map_coverPreserving t)
    exact Functor.isContinuous_comp (Over.post (X := U) (Incl D k)) (Over.map t) H
      ((SimplicialSpaceEtaleSite.topology D).over ((Incl D k).obj U)) K
  have hrc : r.IsCocontinuous H K := by
    have := degreeInclusion_isCocontinuous D k
    apply Stacks.CategoryTheory.Functor.isCocontinuous_of_comp_overForget
    exact isCocontinuous_comp (Over.forget U) (Incl D k) H
      (etaleTopology (Level (D.obj k)))
  let B := (Ring (D.obj k)).over U
  let β : B ⟶ (r.sheafPushforwardContinuous CommRingCat.{u + 1} H K).obj S :=
    ⟨Functor.whiskerLeft (Over.forget U).op (simplicialDegreeStructureSheafIso (X := D) k).hom⟩
  let β' : ringCatSheaf B ⟶ (r.sheafPushforwardContinuous RingCat.{u + 1} H K).obj
      (ringCatSheaf S) :=
    (sheafCompose H (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map β
  let κ := SheafOfModules.pushforward.{u + 1} (F := r) (J := H) (K := K) β'
  have hβ : ∀ Y : Over U, Function.Surjective (β'.hom.app (op Y)) := by
    intro Y y
    let d := simplicialDegreeStructureSheafIso (X := D) k
    exact ⟨d.inv.app (op Y.left) y, ConcreteCategory.congr_hom (d.inv_hom_id_app (op Y.left)) y⟩
  have hrep : ∀ W : Chart (D.obj n), IsIso (sectionPairsToEtaleInverseImage
      (algebraicSpace_isDeligneMumford (D.obj n))
      (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W) :=
    fun W => relativeCechSquareAugmentation_sectionPairs_isIso
      (algebraicSpace_isDeligneMumford (D.obj n))
      (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W
  let P := sectionPairFunctor (SpaceMap (D.map φ))
    (algebraicSpace_isDeligneMumford (D.obj n)) (algebraicSpace_isDeligneMumford (D.obj k))
  have hpair : ∀ (W : Chart (D.obj n)) (Z : Chart (D.obj k))
      (q : (P.obj W).obj.obj (op Z)),
      ∃ f : (Incl D k).obj Z ⟶ ι.obj W, f.hom.right = φ ∧ f.hom.left = q.1 := by
    intro W Z q
    refine ⟨ObjectProperty.homMk ⟨q.1, φ, ?_⟩, rfl, rfl⟩
    apply InducedCategory.hom_ext
    ext A x
    exact Discrete.eq_of_hom ((q.2.hom.as.app (.mk A)).toNatTrans.app ⟨⟨x⟩⟩)
  obtain ⟨γ, hγ⟩ := simplicialSlice_face_unit D V U t hrep hpair hc hr L a Mn
  let M' := M.over (ι.obj V)
  let N := ρ.obj M'
  let v : N ≅ Mn.over V := (SheafOfModules.overFunctor _ V).mapIso en.symm
  let w : Mk.over U ≅ κ.obj M' := (SheafOfModules.overFunctor _ U).mapIso ek
  let z : L.obj N ⟶ M' := a.counit.app M'
  let d : ((modulePullback (Ring (D.obj n)) (Ring (D.obj k)) g).obj Mn).over U ≅
      κ.obj M' := (SheafOfModules.overFunctor _ U).mapIso e ≪≫ w
  have hi : IsIso (κ.map z) := by
    refine isIso_restrictedCounit_of_unit (i := j) (r := r) (J := J) (K := K) (H := H)
      (R := ringCatSheaf R) (S := ringCatSheaf S) (B := ringCatSheaf B)
      ((sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map α) β' hβ a M' v γ d ?_
    intro Y W f x
    -- The triangle in the slice forces the index of f to be exactly φ.
    have hf : f.left.hom.right = φ := by
      have hw := congrArg (fun l => l.hom.right) (Over.w f)
      change f.left.hom.right ≫ (ι.map W.hom).hom.right =
        ((Incl D k).map Y.hom).hom.right ≫ φ at hw
      rw [eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_degree n W.hom),
        eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_degree k Y.hom)] at hw
      exact (Category.comp_id f.left.hom.right).symm.trans (hw.trans (Category.id_comp φ))
    have hq : ∃ q : (P.obj W.left).obj.obj (op Y.left), f.left.hom.left = q.1 := by
      let l := (SpaceMap f.left.hom.left) ≫ W.left.v
      let m := Y.left.v ≫ (SpaceMap (D.map φ))
      have hl : homOfStrongTrans l = homOfStrongTrans m := by
        have hw := f.left.hom.w
        change f.left.hom.left ≫ (ι.obj W.left).obj.hom =
          ((Incl D k).obj Y.left).obj.hom ≫ D.map f.left.hom.right at hw
        rw [hf] at hw
        exact congrArg InducedCategory.Hom.hom hw
      refine ⟨⟨f.left.hom.left, (mapNatTransHomOfStrongTransIso l).symm ≪≫
        ?_ ≪≫ mapNatTransHomOfStrongTransIso m⟩, rfl⟩
      exact eqToIso (congrArg (fun a => Pseudofunctor.ofPresheafMap a) hl)
    obtain ⟨q, hq⟩ := hq
    let p := (sectionPairsToEtaleInverseImage (algebraicSpace_isDeligneMumford (D.obj n))
      (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W.left).hom.app
        (op Y.left) q
    let x' : Mn.val.obj (op W.left) := en.inv.val.app (op W.left) x
    have hs := hsec W.left Y.left f.left hf q hq x
    have he := evaluate_mate_section g Mn Mk e.hom (W := W.left) (Y := Y.left) p x'
    have h₁ := hγ Y W f q hq x'
    have h₂ := congrArg (fun s => d.hom.val.app (op Y) s) h₁
    have h₃ := congrArg (fun s => ek.hom.val.app (op Y.left) s) he
    refine h₂.trans ?_
    refine h₃.trans ?_
    exact hs
  let Y := Over.mk (𝟙 U)
  have hY : r.obj Y = Over.mk t := by
    change Over.mk ((Incl D k).map (𝟙 U) ≫ t) = _
    exact congrArg (fun l : (Incl D k).obj U ⟶ ι.obj V => Over.mk l)
      ((congrArg (fun l => l ≫ t) ((Incl D k).map_id U)).trans (Category.id_comp t))
  change IsIso (z.val.app (op (Over.mk t)))
  rw [← hY]
  apply (ConcreteCategory.isIso_iff_bijective _).2
  exact Stacks.SheafOfModules.bijective_val_app_of_isIso (κ.map z) (op Y)

end HodgeAtoms.Stack

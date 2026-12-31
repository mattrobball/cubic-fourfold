module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map

import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.pullback_restriction_unit_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.smul_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.sectionPairRingEvaluation

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeInclusionCocontinuous
import StacksFrontier.CategoryTheory.Sites.SlicePost.IntoSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.binary_product_preservation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.structurePresheaf.api

import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.Tensor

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

universe w

set_option backward.isDefEq.respectTransparency false in
/-- Extend compatible linear values on all restrictions of the unit by
transposing into the module of compatible families. -/
private theorem faceRestrictionLift
    {C D E : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
    {i : C ⥤ D} [i.IsContinuous J K] {r : E ⥤ D} [r.IsContinuous H K] [r.IsCocontinuous H K]
    {R : Sheaf J RingCat.{w}} {S : Sheaf K RingCat.{w}} {B : Sheaf H RingCat.{w}}
    (α : R ⟶ (i.sheafPushforwardContinuous RingCat.{w} J K).obj S)
    (β : B ⟶ (r.sheafPushforwardContinuous RingCat.{w} H K).obj S)
    (δ : (r.sheafPushforwardContinuous RingCat.{w} H K).obj S ⟶ B)
    (hδ : ∀ (Y : E) (b : B.obj.obj (op Y)), δ.hom.app (op Y) (β.hom.app (op Y) b) = b)
    {L : SheafOfModules.{w} R ⥤ SheafOfModules.{w} S}
    (a : L ⊣ SheafOfModules.pushforward α)
    (N : SheafOfModules.{w} R) (M : SheafOfModules.{w} B)
    (s : ∀ (Y : E) (W : C), (r.obj Y ⟶ i.obj W) → N.val.obj (op W) → M.val.obj (op Y))
    (ha : ∀ Y W f x y, s Y W f (x + y) = s Y W f x + s Y W f y)
    (hs : ∀ Y W f (b : R.obj.obj (op W)) x, s Y W f (b • x) =
      δ.hom.app (op Y) (S.obj.map f.op (α.hom.app (op W) b)) • s Y W f x)
    (hy : ∀ {Y Y' : E} (l : Y' ⟶ Y) W f x,
      M.val.map l.op (s Y W f x) = s Y' W (r.map l ≫ f) x)
    (hw : ∀ Y {W W' : C} (l : W' ⟶ W) f x,
      s Y W' f (N.val.map l.op x) = s Y W (f ≫ i.map l) x) :
    ∃ b : (SheafOfModules.pushforward β).obj (L.obj N) ⟶ M,
      ∀ Y W (f : r.obj Y ⟶ i.obj W) x,
        b.val.app (op Y) ((L.obj N).val.map f.op
          ((a.unit.app N).val.app (op W) x)) = s Y W f x := by
  let M' := (SheafOfModules.restrictScalars δ).obj M
  let T := (Stacks.SheafOfModules.directImage.{w, w} r H K S).obj M'
  let A := (SheafOfModules.pushforward α).obj T
  let v (W : Cᵒᵖ) (x : N.val.obj W) : Stacks.PresheafOfModules.directImageSections
      r S.obj M'.val (i.op.obj W) :=
    ⟨fun j => s j.right.unop W.unop j.hom.unop x, by
      intro j k l
      have e : r.map l.right.unop ≫ j.hom.unop = k.hom.unop :=
        congrArg Quiver.Hom.unop (StructuredArrow.w l)
      exact (hy l.right.unop W.unop j.hom.unop x).trans
        (congrArg (fun f => s k.right.unop W.unop f x) e)⟩
  let h : N ⟶ A := ⟨{
    app := fun W => ModuleCat.ofHom (X := N.val.obj W) (Y := A.val.obj W)
      { toFun := v W
        map_add' := fun x y => Subtype.ext (funext fun j =>
          ha j.right.unop W.unop j.hom.unop x y)
        map_smul' := fun b x => Subtype.ext (funext fun j =>
          hs j.right.unop W.unop j.hom.unop b x) }
    naturality := by
      intro W W' l
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact Subtype.ext (funext fun j => hw j.right.unop l.unop j.hom.unop x) }⟩
  let u := (a.homEquiv N T).symm h
  let κ := SheafOfModules.pushforward β
  let e := (Stacks.PresheafOfModules.directImageModuleCounit.{w, w} r S.obj).app M'.val
  let c : κ.obj T ⟶ M := ⟨{
    app := fun Y => ModuleCat.ofHom (X := (κ.obj T).val.obj Y) (Y := M.val.obj Y)
      { toFun := e.app Y
        map_add' := (e.app Y).hom.map_add
        map_smul' := by
          intro b x
          exact ((e.app Y).hom.map_smul (β.hom.app Y b) x).trans
            (congrArg (fun z : B.obj.obj Y => z • (show M.val.obj Y from e.app Y x))
              (hδ Y.unop b)) }
    naturality := by
      intro Y Y' l
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact fun x => PresheafOfModules.naturality_apply e l x }⟩
  refine ⟨κ.map u ≫ c, ?_⟩
  intro Y W f x
  let z := (a.unit.app N).val.app (op W) x
  have hu : u.val.app (op (i.obj W)) z = v (op W) x := by
    have hh : a.homEquiv N T u = h := Equiv.apply_symm_apply _ _
    rw [Adjunction.homEquiv_apply] at hh
    exact congrArg (fun m : N ⟶ A => m.val.app (op W) x) hh
  have hn : u.val.app (op (r.obj Y)) ((L.obj N).val.map f.op z) =
      T.val.map f.op (v (op W) x) :=
    (PresheafOfModules.naturality_apply u.val f.op z).trans
      (congrArg (fun y => T.val.map f.op y) hu)
  exact (congrArg (fun y => c.val.app (op Y) y) hn).trans
    (Stacks.PresheafOfModules.directImageCounit_apply r S.obj M'.val _
      (StructuredArrow.mk (Y := op Y) f.op) (v (op W) x))

section

open MonoidalCategory CartesianMonoidalCategory Limits
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable {C E : Type w} [SmallCategory C] [SmallCategory E]
  {J : GrothendieckTopology C} {H : GrothendieckTopology E}
  {R : Sheaf J CommRingCat.{w}} {B : Sheaf H CommRingCat.{w}}

set_option quotPrecheck false
local notation "TypesOf" B:arg =>
  (SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose _ (forget AddCommGrpCat))
local notation "Rep" J:arg W:arg =>
  (presheafToSheaf J (Type _)).obj (yoneda.obj W)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at a point of an inverse image preserves addition and
transports scalars by the ring map of that point. -/
private theorem faceEvaluationLinear (g : RingedToposMorphism R B)
    (M : SheafOfModules.{w} (ringCatSheaf B)) {W : C} {Z : E}
    (p : (g.geometric.L.obj (Rep J W)).obj.obj (op Z)) :
    let T := (moduleDirectImage g).obj M
    let ev : T.val.obj (op W) → M.val.obj (op Z) :=
      fun x => evaluateDirectImageSection (F := (TypesOf B).obj M) g.geometric p x
    (∀ x y, ev (x + y) = ev x + ev y) ∧
    ∀ (b : (ringCatSheaf R).obj.obj (op W)) x, ev (b • x) =
      (show (ringCatSheaf B).obj.obj (op Z) from
        cotangentPulledBackRingSections g.geometric g.structureMap p b) • ev x := by
  intro T ev
  let f := g.geometric
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf H (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
  let : PreservesFiniteProducts f.R := inferInstance
  let : f.R.Braided := Functor.Braided.ofChosenFiniteProducts f.R
  let X := (TypesOf B).obj M
  let A := (sheafCompose H (forget CommRingCat.{w})).obj B
  have binary (Y : Sheaf H (Type w)) (m : Y ⊗ X ⟶ X)
      (a : (f.R.obj Y).obj.obj (op W)) (x : (f.R.obj X).obj.obj (op W)) :
      evaluateDirectImageSection (F := X) f p
          ((Functor.LaxMonoidal.μ f.R Y X ≫ f.R.map m).hom.app (op W) (a, x)) =
        m.hom.app (op Z) (evaluateDirectImageSection (F := Y) f p a,
          evaluateDirectImageSection (F := X) f p x) := by
    let z := (Functor.LaxMonoidal.μ f.R Y X).hom.app (op W) (a, x)
    have h₁ : (f.R.map (fst Y X)).hom.app (op W) z = a :=
      congrArg (fun l : f.R.obj Y ⊗ f.R.obj X ⟶ f.R.obj Y => l.hom.app (op W) (a, x))
        (Functor.Monoidal.μ_fst f.R Y X)
    have h₂ : (f.R.map (snd Y X)).hom.app (op W) z = x :=
      congrArg (fun l : f.R.obj Y ⊗ f.R.obj X ⟶ f.R.obj X => l.hom.app (op W) (a, x))
        (Functor.Monoidal.μ_snd f.R Y X)
    refine (evaluateDirectImageSection_map f m p z).trans ?_
    apply congrArg (fun t => m.hom.app (op Z) t)
    apply Prod.ext
    · exact (evaluateDirectImageSection_map f (fst Y X) p z).symm.trans
        (congrArg (evaluateDirectImageSection (F := Y) f p) h₁)
    · exact (evaluateDirectImageSection_map f (snd Y X) p z).symm.trans
        (congrArg (evaluateDirectImageSection (F := X) f p) h₂)
  constructor
  · intro x y
    refine (congrArg ev (moduleDirectImage_add_app g M (op W) inferInstance x y)).trans ?_
    exact (binary X (moduleSheafAdditiveObject B M).toAddMonObj.add x y).trans
      (moduleSheafAdditiveObject_add_hom_app_pair B M (op Z) (ev x) (ev y))
  · intro b x
    let t := (RingedToposMorphism.ringedInverseDirectAdjunction f).homEquiv R B g.structureMap
    let a : (ringCatSheaf ((ringedDirectImage f).obj B)).obj.obj (op W) := t.hom.app (op W) b
    refine (congrArg ev (moduleDirectImage_smul_app g M (op W) b x)).trans ?_
    refine (congrArg ev (moduleDirectImageOverDirectImageRing_smul_app g M (op W) a x)).trans ?_
    refine (binary A (moduleSheafScalarAction B M) a x).trans ?_
    have hb : evaluateDirectImageSection (F := A) f p a =
        cotangentPulledBackRingSections f g.structureMap p b :=
      evaluateDirectImageSection_ring f g.structureMap p b
    rw [hb]
    exact moduleSheafScalarAction_hom_app_pair B M (op Z) _ (ev x)

set_option backward.isDefEq.respectTransparency false in
/-- The sheafified Yoneda equivalence followed by geometric transposition,
expressed using any natural presentation of the inverse images. -/
private theorem facePairEquiv (g : GeometricMorphism J H)
    (P : C ⥤ Sheaf H (Type w)) (σ : ∀ W, P.obj W ⟶ g.L.obj (Rep J W))
    [∀ W, IsIso (σ W)]
    (hσ : ∀ {W W' : C} (l : W' ⟶ W), P.map l ≫ σ W =
      σ W' ≫ g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map l)))
    (F : Sheaf H (Type w)) :
    ∃ e : ∀ W, (g.R.obj F).obj.obj (op W) ≃ (P.obj W ⟶ F),
      (∀ W Z q x, (e W x).hom.app (op Z) q =
        evaluateDirectImageSection (F := F) g ((σ W).hom.app (op Z) q) x) ∧
      ∀ {W W' : C} (l : W' ⟶ W) x, e W' ((g.R.obj F).obj.map l.op x) =
        P.map l ≫ e W x := by
  let A := sheafificationAdjunction J (Type w)
  let e (W : C) : (g.R.obj F).obj.obj (op W) ≃ (P.obj W ⟶ F) :=
    (yonedaEquiv (X := W) (F := (g.R.obj F).obj)).symm.trans
      (((A.homEquiv (yoneda.obj W) (g.R.obj F)).symm.trans
        (g.adj.homEquiv (Rep J W) F).symm).trans (asIso (σ W)).symm.homFromEquiv)
  let c (W : C) (x : (g.R.obj F).obj.obj (op W)) :=
    (A.homEquiv (yoneda.obj W) (g.R.obj F)).symm (yonedaEquiv.symm x)
  have he (W : C) (x : (g.R.obj F).obj.obj (op W)) :
      e W x = σ W ≫ (g.adj.homEquiv (Rep J W) F).symm (c W x) := by
    exact Iso.homFromEquiv_apply (asIso (σ W)).symm _
  refine ⟨e, ?_, ?_⟩
  · intro W Z q x
    rw [he, g.adj.homEquiv_counit]
    have h := evaluateDirectImageSection_transpose g (g.adj.counit.app F)
      ((σ W).hom.app (op Z) q) x
    rw [Adjunction.homEquiv_apply, g.adj.right_triangle_components] at h
    exact h.symm
  · intro W W' l x
    have hc : c W' ((g.R.obj F).obj.map l.op x) =
        (presheafToSheaf J (Type w)).map (yoneda.map l) ≫ c W x := by
      dsimp only [c]
      exact (congrArg (A.homEquiv (yoneda.obj W') (g.R.obj F)).symm
        (CategoryTheory.yonedaEquiv_symm_naturality_left l (g.R.obj F).obj x).symm).trans
          (A.homEquiv_naturality_left_symm _ _)
    rw [he, he, hc, Adjunction.homEquiv_naturality_left_symm,
      ← Category.assoc, ← hσ, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- A compatible family of semilinear values defines a map to the module direct image. -/
private theorem facePairHom
    (g : RingedToposMorphism R B)
    (P : C ⥤ Sheaf H (Type w)) (σ : ∀ W, P.obj W ⟶ g.geometric.L.obj (Rep J W))
    [∀ W, IsIso (σ W)]
    (hσ : ∀ {W W' : C} (l : W' ⟶ W), P.map l ≫ σ W =
      σ W' ≫ g.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map l)))
    (N : SheafOfModules.{w} (ringCatSheaf R)) :
    let d := fun (Z : E) (W : C) (q : (P.obj W).obj.obj (op Z)) (b : (ringCatSheaf R).obj.obj (op W)) =>
      (show (ringCatSheaf B).obj.obj (op Z) from cotangentPulledBackRingSections g.geometric
        g.structureMap ((σ W).hom.app (op Z) q) b)
    ∀ (M : SheafOfModules.{w} (ringCatSheaf B))
      (s : ∀ (Z : E) (W : C), (P.obj W).obj.obj (op Z) → N.val.obj (op W) → M.val.obj (op Z)),
      (∀ Z W q x y, s Z W q (x + y) = s Z W q x + s Z W q y) →
      (∀ Z W q (b : (ringCatSheaf R).obj.obj (op W)) x, s Z W q (b • x) = d Z W q b • s Z W q x) →
      (∀ {Z Z' : E} (l : Z' ⟶ Z) W q x, M.val.map l.op (s Z W q x) =
        s Z' W ((P.obj W).obj.map l.op q) x) →
      (∀ Z {W W' : C} (l : W' ⟶ W) q x, s Z W' q (N.val.map l.op x) =
        s Z W ((P.map l).hom.app (op Z) q) x) →
      ∃ m : N ⟶ (moduleDirectImage g).obj M, ∀ Z W q x,
        evaluateDirectImageSection (F := (TypesOf B).obj M) g.geometric
          ((σ W).hom.app (op Z) q) (m.val.app (op W) x) = s Z W q x := by
  intro d M s ha hs hy hw
  let T := moduleDirectImage g
  let F := TypesOf B
  obtain ⟨i, hi, hin⟩ := facePairEquiv g.geometric P σ hσ (F.obj M)
  let z (W : C) (x : N.val.obj (op W)) : P.obj W ⟶ F.obj M :=
    ⟨{ app := fun Z => ↾fun q => s Z.unop W q x
       naturality := by
         intro Z Z' l
         exact ConcreteCategory.hom_ext _ _ fun q => (hy l.unop W q x).symm }⟩
  let t (W : C) (x : N.val.obj (op W)) : (T.obj M).val.obj (op W) := (i W).symm (z W x)
  have ht (W : C) (x : N.val.obj (op W)) : i W (t W x) = z W x := Equiv.apply_symm_apply _ _
  have hval (Z : E) (W : C) (q : (P.obj W).obj.obj (op Z)) (x : N.val.obj (op W)) :
      evaluateDirectImageSection (F := F.obj M) g.geometric
        ((σ W).hom.app (op Z) q) (t W x) = s Z W q x := by
    rw [← hi, ht]
    rfl
  let m : N ⟶ T.obj M := ⟨{
    app := fun W => ModuleCat.ofHom (X := N.val.obj W) (Y := (T.obj M).val.obj W)
      { toFun := t W.unop
        map_add' := by
          intro x y
          apply (i W.unop).injective
          apply Sheaf.hom_ext
          ext Z q
          refine (hi W.unop Z.unop q (t W.unop (x + y))).trans ?_
          refine Eq.trans ?_ (hi W.unop Z.unop q (t W.unop x + t W.unop y)).symm
          refine (hval Z.unop W.unop q (x + y)).trans ?_
          refine (ha _ _ _ _ _).trans ?_
          rw [← hval, ← hval]
          exact ((faceEvaluationLinear g M ((σ W.unop).hom.app Z q)).1 _ _).symm
        map_smul' := by
          intro b x
          apply (i W.unop).injective
          apply Sheaf.hom_ext
          ext Z q
          refine (hi W.unop Z.unop q (t W.unop (b • x))).trans ?_
          refine Eq.trans ?_ (hi W.unop Z.unop q (b • t W.unop x)).symm
          refine (hval Z.unop W.unop q (b • x)).trans ?_
          refine (hs _ _ _ _ _).trans ?_
          rw [← hval]
          exact ((faceEvaluationLinear g M ((σ W.unop).hom.app Z q)).2 b _).symm }
    naturality := by
      intro W W' l
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply (i W'.unop).injective
      refine (ht W'.unop (N.val.map l x)).trans ?_
      refine Eq.trans ?_ (hin l.unop (t W.unop x)).symm
      rw [ht]
      apply Sheaf.hom_ext
      ext Z q
      exact hw Z.unop l.unop q x }⟩
  exact ⟨m, hval⟩

set_option backward.isDefEq.respectTransparency false in
/-- The canonical identification used to forget the module structure
in the unit acts on sections by the underlying identification. -/
private theorem faceUnderlyingUnit (g : RingedToposMorphism R B)
    (M : SheafOfModules.{w} (ringCatSheaf B)) (W : C)
    (x : ((moduleDirectImage g).obj M).val.obj (op W)) :
    ((eqToIso (moduleDirectImage_comp_underlying g)).hom.app M).hom.app (op W) x = x := by
  have eq (F G : SheafOfModules.{w} (ringCatSheaf B) ⥤ Sheaf J (Type w))
      (h : F = G) (y : (F.obj M).obj.obj (op W)) :
      HEq (((eqToIso h).hom.app M).hom.app (op W) y) y := by
    subst G
    rfl
  exact eq_of_heq (eq _ _ (moduleDirectImage_comp_underlying g) x)

attribute [local irreducible] modulePullbackDirectImageAdjunction modulePullback

set_option backward.isDefEq.respectTransparency false in
/-- Universal property of the pullback in terms of values on sections of
the chosen presentations of the inverse images of representables. -/
private theorem faceUnitUniversal
    (g : RingedToposMorphism R B)
    (P : C ⥤ Sheaf H (Type w)) (σ : ∀ W, P.obj W ⟶ g.geometric.L.obj (Rep J W))
    [∀ W, IsIso (σ W)]
    (hσ : ∀ {W W' : C} (l : W' ⟶ W), P.map l ≫ σ W =
      σ W' ≫ g.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map l)))
    (N : SheafOfModules.{w} (ringCatSheaf R)) :
    let Q := (modulePullback R B g).obj N
    let d := fun (Z : E) (W : C) (q : (P.obj W).obj.obj (op Z)) (b : (ringCatSheaf R).obj.obj (op W)) =>
      (show (ringCatSheaf B).obj.obj (op Z) from cotangentPulledBackRingSections g.geometric
        g.structureMap ((σ W).hom.app (op Z) q) b)
    let v := fun (Z : E) (W : C) (q : (P.obj W).obj.obj (op Z)) (x : N.val.obj (op W)) =>
      (show Q.val.obj (op Z) from evaluateDirectImageSection (F := (TypesOf B).obj Q)
        g.geometric ((σ W).hom.app (op Z) q) ((modulePullbackUnitOnTypes g N).hom.app (op W) x))
    (∀ Z W q x y, v Z W q (x + y) = v Z W q x + v Z W q y) ∧
    (∀ Z W q (b : (ringCatSheaf R).obj.obj (op W)) x, v Z W q (b • x) = d Z W q b • v Z W q x) ∧
    (∀ {Z Z' : E} (l : Z' ⟶ Z) W q x, Q.val.map l.op (v Z W q x) =
      v Z' W ((P.obj W).obj.map l.op q) x) ∧
    (∀ Z {W W' : C} (l : W' ⟶ W) q x, v Z W' q (N.val.map l.op x) =
      v Z W ((P.map l).hom.app (op Z) q) x) ∧
    ∀ (M : SheafOfModules.{w} (ringCatSheaf B))
      (s : ∀ (Z : E) (W : C), (P.obj W).obj.obj (op Z) → N.val.obj (op W) → M.val.obj (op Z)),
      (∀ Z W q x y, s Z W q (x + y) = s Z W q x + s Z W q y) →
      (∀ Z W q (b : (ringCatSheaf R).obj.obj (op W)) x, s Z W q (b • x) = d Z W q b • s Z W q x) →
      (∀ {Z Z' : E} (l : Z' ⟶ Z) W q x, M.val.map l.op (s Z W q x) =
        s Z' W ((P.obj W).obj.map l.op q) x) →
      (∀ Z {W W' : C} (l : W' ⟶ W) q x, s Z W' q (N.val.map l.op x) =
        s Z W ((P.map l).hom.app (op Z) q) x) →
      (∃ c : Q ⟶ M, ∀ Z W q x, c.val.app (op Z) (v Z W q x) = s Z W q x) ∧
      ∀ b c : Q ⟶ M, (∀ Z W q x, b.val.app (op Z) (v Z W q x) =
        c.val.app (op Z) (v Z W q x)) → b = c := by
  intro Q d v
  let a := modulePullbackDirectImageAdjunction R B g
  let η := a.unit.app N
  let F := TypesOf B
  have unit (W : C) (x : N.val.obj (op W)) :
      (modulePullbackUnitOnTypes g N).hom.app (op W) x = η.val.app (op W) x := by
    have hu := congrArg (fun m : (TypesOf R).obj N ⟶ g.geometric.R.obj (F.obj Q) =>
      m.hom.app (op W) x) (modulePullbackUnitOnTypes_apply g N)
    exact hu.trans (faceUnderlyingUnit g Q W (η.val.app (op W) x))
  obtain ⟨e, he, hn⟩ := facePairEquiv g.geometric P σ hσ (F.obj Q)
  have hv (Z : E) (W : C) (q : (P.obj W).obj.obj (op Z)) (x : N.val.obj (op W)) :
      v Z W q x = (e W ((modulePullbackUnitOnTypes g N).hom.app (op W) x)).hom.app (op Z) q :=
    (he W Z q _).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Z W q x y
    dsimp only [v]
    rw [unit, unit, unit, map_add]
    exact (faceEvaluationLinear g Q ((σ W).hom.app (op Z) q)).1 _ _
  · intro Z W q b x
    dsimp only [v]
    rw [unit, unit, map_smul]
    exact (faceEvaluationLinear g Q ((σ W).hom.app (op Z) q)).2 b _
  · intro Z Z' l W q x
    rw [hv, hv]
    exact ((e W ((modulePullbackUnitOnTypes g N).hom.app (op W) x)).hom.naturality_apply l.op q).symm
  · intro Z W W' l q x
    rw [hv, hv]
    refine (congrArg (fun z => (e W' z).hom.app (op Z) q)
      ((modulePullbackUnitOnTypes g N).hom.naturality_apply l.op x)).trans ?_
    exact congrArg (fun m : P.obj W' ⟶ F.obj Q => m.hom.app (op Z) q)
      (hn l ((modulePullbackUnitOnTypes g N).hom.app (op W) x))
  intro M s ha hs hy hw
  obtain ⟨i, hi, _⟩ := facePairEquiv g.geometric P σ hσ (F.obj M)
  have mate (c : Q ⟶ M) (Z : E) (W : C) (q : (P.obj W).obj.obj (op Z)) (x : N.val.obj (op W)) :
      (i W ((a.homEquiv N M c).val.app (op W) x)).hom.app (op Z) q =
        c.val.app (op Z) (v Z W q x) := by
    rw [hi]
    let z := (a.homEquiv N M c).val.app (op W) x
    let y := (modulePullbackUnitOnTypes g N).hom.app (op W) x
    have e₁ := faceUnderlyingUnit g M W z
    have e₂ := congrArg (fun m : (TypesOf R).obj N ⟶ g.geometric.R.obj (F.obj M) =>
      m.hom.app (op W) x) (modulePullbackUnitOnTypes_mate g N M c)
    have h : (show (g.geometric.R.obj (F.obj M)).obj.obj (op W) from z) =
        (g.geometric.R.map (F.map c)).hom.app (op W) y := e₁.symm.trans e₂
    exact (congrArg (evaluateDirectImageSection (F := F.obj M) g.geometric
      ((σ W).hom.app (op Z) q)) h).trans
      (evaluateDirectImageSection_map g.geometric (F.map c) _ y)
  constructor
  · obtain ⟨m, hm⟩ := facePairHom g P σ hσ N M s ha hs hy hw
    refine ⟨(a.homEquiv N M).symm m, ?_⟩
    intro Z W q x
    rw [← mate, Equiv.apply_symm_apply, hi]
    exact hm Z W q x
  · intro b c h
    apply (a.homEquiv N M).injective
    ext W x
    apply (i W.unop).injective
    apply Sheaf.hom_ext
    ext Z q
    exact (mate b Z.unop W.unop q x).trans
      ((h Z.unop W.unop q x).trans (mate c Z.unop W.unop q x).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Pass the sectionwise universal property to the slice via the adjunction
between forgetting a map to U and taking a product with U. -/
private theorem faceUnitOnSlice [HasBinaryProducts E]
    (g : RingedToposMorphism R B)
    (P : C ⥤ Sheaf H (Type w)) (σ : ∀ W, P.obj W ⟶ g.geometric.L.obj (Rep J W))
    [∀ W, IsIso (σ W)]
    (hσ : ∀ {W W' : C} (l : W' ⟶ W), P.map l ≫ σ W =
      σ W' ≫ g.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map l)))
    (N : SheafOfModules.{w} (ringCatSheaf R)) (U : E) :
    let Q := (modulePullback R B g).obj N
    let d := fun (Z : E) (W : C) (q : (P.obj W).obj.obj (op Z)) (b : (ringCatSheaf R).obj.obj (op W)) =>
      (show (ringCatSheaf B).obj.obj (op Z) from cotangentPulledBackRingSections g.geometric
        g.structureMap ((σ W).hom.app (op Z) q) b)
    let v := fun (Z : E) (W : C) (q : (P.obj W).obj.obj (op Z)) (x : N.val.obj (op W)) =>
      (show Q.val.obj (op Z) from evaluateDirectImageSection (F := (TypesOf B).obj Q)
        g.geometric ((σ W).hom.app (op Z) q) ((modulePullbackUnitOnTypes g N).hom.app (op W) x))
    (∀ Z W q x y, v Z W q (x + y) = v Z W q x + v Z W q y) ∧
    (∀ Z W q (b : (ringCatSheaf R).obj.obj (op W)) x, v Z W q (b • x) = d Z W q b • v Z W q x) ∧
    (∀ {Z Z' : E} (l : Z' ⟶ Z) W q x, Q.val.map l.op (v Z W q x) =
      v Z' W ((P.obj W).obj.map l.op q) x) ∧
    (∀ Z {W W' : C} (l : W' ⟶ W) q x, v Z W' q (N.val.map l.op x) =
      v Z W ((P.map l).hom.app (op Z) q) x) ∧
    ∀ (M : SheafOfModules.{w} ((ringCatSheaf B).over U))
      (s : ∀ (Z : Over U) (W : C), (P.obj W).obj.obj (op Z.left) → N.val.obj (op W) → M.val.obj (op Z)),
      (∀ Z W q x y, s Z W q (x + y) = s Z W q x + s Z W q y) →
      (∀ Z W q (b : (ringCatSheaf R).obj.obj (op W)) x, s Z W q (b • x) = d Z.left W q b • s Z W q x) →
      (∀ {Z Z' : Over U} (l : Z' ⟶ Z) W q x, M.val.map l.op (s Z W q x) =
        s Z' W ((P.obj W).obj.map l.left.op q) x) →
      (∀ Z {W W' : C} (l : W' ⟶ W) q x, s Z W' q (N.val.map l.op x) =
        s Z W ((P.map l).hom.app (op Z.left) q) x) →
      (∃ c : Q.over U ⟶ M, ∀ Z W q x, c.val.app (op Z) (v Z.left W q x) = s Z W q x) ∧
      ∀ b c : Q.over U ⟶ M, (∀ Z W q x, b.val.app (op Z) (v Z.left W q x) =
        c.val.app (op Z) (v Z.left W q x)) → b = c := by
  intro Q d v
  obtain ⟨ha, hs, hy, hw, lift⟩ := faceUnitUniversal g P σ hσ N
  refine ⟨ha, hs, hy, hw, ?_⟩
  intro M s sa ss sy sw
  let D := ringCatSheaf B
  let T := (SheafOfModules.pushforward.{w} (SheafOfModules.pushforwardOver (R := D) U)).obj M
  let a := SheafOfModules.overPushforwardOverAdj.{w} (R := D) U
  let p (Z : E) : ((Over.star U).obj Z).left ⟶ Z := prod.snd
  let t (Z : E) (W : C) (q : (P.obj W).obj.obj (op Z)) (x : N.val.obj (op W)) :
      T.val.obj (op Z) := s ((Over.star U).obj Z) W ((P.obj W).obj.map (p Z).op q) x
  have hd (Z : E) (W : C) (q : (P.obj W).obj.obj (op Z)) (b : R.obj.obj (op W)) :
      d ((Over.star U).obj Z).left W ((P.obj W).obj.map (p Z).op q) b =
        D.obj.map (p Z).op (d Z W q b) := by
    let A := (sheafCompose H (forget CommRingCat.{w})).obj B
    let r := (RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv R B g.structureMap
    obtain ⟨e, he, _⟩ := facePairEquiv g.geometric P σ hσ A
    let h := e W (r.hom.app (op W) b)
    have hh (Y : E) (z : (P.obj W).obj.obj (op Y)) : h.hom.app (op Y) z = d Y W z b :=
      (he W Y z _).trans (evaluateDirectImageSection_ring g.geometric g.structureMap _ b)
    exact (hh _ _).symm.trans ((h.hom.naturality_apply (p Z).op q).trans
      (congrArg (fun z => A.obj.map (p Z).op z) (hh Z q)))
  have ts (Z : E) (W : C) (q : (P.obj W).obj.obj (op Z))
      (b : (ringCatSheaf R).obj.obj (op W)) (x : N.val.obj (op W)) :
      t Z W q (b • x) = d Z W q b • t Z W q x := by
    dsimp only [t]
    rw [ss, hd]
    rfl
  have ty {Z Z' : E} (l : Z' ⟶ Z) (W : C) (q : (P.obj W).obj.obj (op Z)) (x : N.val.obj (op W)) :
      T.val.map l.op (t Z W q x) = t Z' W ((P.obj W).obj.map l.op q) x := by
    refine (sy ((Over.star U).map l) W _ x).trans ?_
    refine congrArg (fun z => s ((Over.star U).obj Z') W z x) ?_
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
    exact congrArg (fun f => (P.obj W).obj.map f.op q) (prod.map_snd (𝟙 U) l)
  have tw (Z : E) {W W' : C} (l : W' ⟶ W) (q : (P.obj W').obj.obj (op Z)) (x : N.val.obj (op W)) :
      t Z W' q (N.val.map l.op x) = t Z W ((P.map l).hom.app (op Z) q) x := by
    refine (sw _ l _ x).trans ?_
    exact congrArg (fun z => s ((Over.star U).obj Z) W z x)
      ((P.map l).hom.naturality_apply (p Z).op q)
  obtain ⟨⟨m, hm⟩, ext'⟩ := lift T t (fun Z W q x y => sa _ _ _ x y) ts ty tw
  have mate (c : Q.over U ⟶ M) (Z : E) (W : C) (q : (P.obj W).obj.obj (op Z))
      (x : N.val.obj (op W)) :
      (a.homEquiv Q M c).val.app (op Z) (v Z W q x) =
        c.val.app (op ((Over.star U).obj Z))
          (v ((Over.star U).obj Z).left W ((P.obj W).obj.map (p Z).op q) x) := by
    rw [Adjunction.homEquiv_apply]
    have e : (a.unit.app Q).val.app (op Z) (v Z W q x) =
        Q.val.map (p Z).op (v Z W q x) :=
      congrArg (fun l : ((Over.star U).obj Z).left ⟶ Z => Q.val.map l.op (v Z W q x))
        (Over.forgetAdjStar_counit_app U Z)
    exact congrArg (fun y => c.val.app (op ((Over.star U).obj Z)) y) (e.trans (hy (p Z) W q x))
  constructor
  · let c := (a.homEquiv Q M).symm m
    refine ⟨c, ?_⟩
    intro Y W q x
    let l : Y ⟶ (Over.star U).obj Y.left :=
      Over.homMk (prod.lift Y.hom (𝟙 _))
        ((congrArg (fun t => prod.lift Y.hom (𝟙 Y.left) ≫ t)
          (Over.star_obj_hom U Y.left)).trans (prod.lift_fst _ _))
    let z := (P.obj W).obj.map (p Y.left).op q
    have hz : (P.obj W).obj.map l.left.op z = q := by
      dsimp only [z]
      have he : l.left ≫ p Y.left = 𝟙 _ := prod.lift_snd _ _
      refine (ConcreteCategory.congr_hom ((P.obj W).obj.map_comp (p Y.left).op l.left.op) q).symm.trans ?_
      rw [← op_comp, he, op_id]
      exact ConcreteCategory.congr_hom ((P.obj W).obj.map_id _) q
    have h := (mate c Y.left W q x).symm
    dsimp only [c] at h
    rw [Equiv.apply_symm_apply, hm] at h
    have hh := (PresheafOfModules.naturality_apply c.val l.op
      (v ((Over.star U).obj Y.left).left W z x)).trans
        ((congrArg (fun y => M.val.map l.op y) h).trans (sy l W z x))
    have hq : (Q.over U).val.map l.op (v ((Over.star U).obj Y.left).left W z x) =
        v Y.left W q x := (hy l.left W z x).trans (congrArg (fun z => v Y.left W z x) hz)
    exact (congrArg (fun t => c.val.app (op Y) t) hq.symm).trans
      (hh.trans (congrArg (fun t => s Y W t x) hz))
  · intro b c h
    apply (a.homEquiv Q M).injective
    apply ext'
    intro Z W q x
    exact (mate b Z W q x).trans ((h _ _ _ _).trans (mate c Z W q x).symm)

end

open CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false in
/-- A section of the image of a binary product is specified uniquely by
its two projections whenever the sheaf-valued functor preserves that product. -/
private theorem facePairProduct {C E : Type w} [SmallCategory C] [SmallCategory E]
    [HasBinaryProducts C] {H : GrothendieckTopology E} (P : C ⥤ Sheaf H (Type w))
    [PreservesLimitsOfShape (Discrete WalkingPair) P] (V W : C) (Z : E)
    (p : (P.obj V).obj.obj (op Z)) (q : (P.obj W).obj.obj (op Z)) :
    ∃! z : (P.obj (V ⨯ W)).obj.obj (op Z),
      (P.map prod.fst).hom.app (op Z) z = p ∧ (P.map prod.snd).hom.app (op Z) z = q := by
  let Y := (presheafToSheaf H (Type w)).obj (yoneda.obj Z)
  let e (A : Sheaf H (Type w)) : A.obj.obj (op Z) ≃ (Y ⟶ A) :=
    (yonedaEquiv (X := Z) (F := A.obj)).symm.trans
      ((sheafificationAdjunction H (Type w)).homEquiv (yoneda.obj Z) A).symm
  have hn {A A' : Sheaf H (Type w)} (m : A ⟶ A') (z : A.obj.obj (op Z)) :
      e A' (m.hom.app (op Z) z) = e A z ≫ m := by
    dsimp only [e, Equiv.trans_apply]
    exact (congrArg ((sheafificationAdjunction H (Type w)).homEquiv (yoneda.obj Z) A').symm
      (yonedaEquiv_symm_naturality_right Z m.hom z).symm).trans
        ((sheafificationAdjunction H _).homEquiv_naturality_right_symm _ _)
  let h := isLimitOfHasBinaryProductOfPreservesLimit P V W
  obtain ⟨m, h₁, h₂⟩ := BinaryFan.IsLimit.lift' h (e _ p) (e _ q)
  refine ⟨(e _).symm m, ⟨?_, ?_⟩, ?_⟩
  · apply (e _).injective
    rw [hn, Equiv.apply_symm_apply]
    exact h₁
  · apply (e _).injective
    rw [hn, Equiv.apply_symm_apply]
    exact h₂
  · rintro z ⟨hz, hz'⟩
    apply (e _).injective
    rw [Equiv.apply_symm_apply]
    apply BinaryFan.IsLimit.hom_ext h
    · exact (hn _ z).symm.trans ((congrArg (e _) hz).trans h₁.symm)
    · exact (hn _ z).symm.trans ((congrArg (e _) hz').trans h₂.symm)

set_option backward.isDefEq.respectTransparency false in
/-- Classify arrows of the total slice by section pairs. For a product
chart over V, projection onto its second factor gives all pairs uniquely. -/
private theorem faceSliceIndex
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) {n k : SemiSimplexCategoryᵒᵖ}
    (V : Chart (D.obj n)) (U : Chart (D.obj k))
    (t : (Incl D k).obj U ⟶ (Incl D n).obj V) [HasBinaryProducts (Chart (D.obj n))] :
    let φ := t.hom.right
    let P := sectionPairFunctor (SpaceMap (D.map φ))
      (algebraicSpace_isDeligneMumford (D.obj n)) (algebraicSpace_isDeligneMumford (D.obj k))
    let j := Over.post (X := V) (Incl D n)
    let r := Over.post (X := U) (Incl D k) ⋙ Over.map t
    (∀ (W : Chart (D.obj n)) (Z : Chart (D.obj k)) (q : (P.obj W).obj.obj (op Z)),
      ∃ f : (Incl D k).obj Z ⟶ (Incl D n).obj W, f.hom.right = φ ∧ f.hom.left = q.1) →
    ∃ π : ∀ (Y : Over U) (W : Over V), (r.obj Y ⟶ j.obj W) → (P.obj W.left).obj.obj (op Y.left),
      (∀ Y W (f : r.obj Y ⟶ j.obj W) (q : (P.obj W.left).obj.obj (op Y.left)), f.left.hom.left = q.1 ↔ π Y W f = q) ∧
      (∀ {Y Y' : Over U} (l : Y' ⟶ Y) W f, π Y' W (r.map l ≫ f) =
        (P.obj W.left).obj.map l.left.op (π Y W f)) ∧
      (∀ Y {W W' : Over V} (l : W' ⟶ W) f, π Y W (f ≫ j.map l) =
        (P.map l.left).hom.app (op Y.left) (π Y W' f)) ∧
      ∀ (Y : Over U) (W : Chart (D.obj n)) (q : (P.obj W).obj.obj (op Y.left)),
        ∃! f : r.obj Y ⟶ j.obj ((Over.star V).obj W),
          (P.map (prod.snd : V ⨯ W ⟶ W)).hom.app (op Y.left) (π Y _ f) = q := by
  intro φ P j r lift
  let i := Incl D n
  let b := Incl D k
  let h := SpaceMap (D.map φ)
  let hn := algebraicSpace_isDeligneMumford (D.obj n)
  let hk := algebraicSpace_isDeligneMumford (D.obj k)
  have hprod : PreservesLimitsOfShape (Discrete WalkingPair) P :=
    sectionPairFunctor_preservesBinaryProducts (X := ofAlgSpace (D.obj n))
      (X' := ofAlgSpace (D.obj k)) h hn hk
  have pair (W : Chart (D.obj n)) (Z : Chart (D.obj k)) (f : b.obj Z ⟶ i.obj W)
      (hf : f.hom.right = φ) :
      ∃ q : (P.obj W).obj.obj (op Z), f.hom.left = q.1 := by
    let l := (SpaceMap f.hom.left) ≫ W.v
    let m := Z.v ≫ (SpaceMap (D.map φ))
    have hl : homOfStrongTrans l = homOfStrongTrans m := by
      have hw := f.hom.w
      change f.hom.left ≫ (i.obj W).obj.hom = (b.obj Z).obj.hom ≫ D.map f.hom.right at hw
      rw [hf] at hw
      exact congrArg InducedCategory.Hom.hom hw
    refine ⟨⟨f.hom.left, (mapNatTransHomOfStrongTransIso l).symm ≪≫
      ?_ ≪≫ mapNatTransHomOfStrongTransIso m⟩, rfl⟩
    exact eqToIso (congrArg (fun a => Pseudofunctor.ofPresheafMap a) hl)
  have deg (Y : Over U) (W : Over V) (f : r.obj Y ⟶ j.obj W) : f.left.hom.right = φ := by
    have hw := congrArg (fun l => l.hom.right) (Over.w f)
    change f.left.hom.right ≫ (i.map W.hom).hom.right =
      (b.map Y.hom).hom.right ≫ φ at hw
    rw [eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_degree n W.hom),
      eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_degree k Y.hom)] at hw
    exact (Category.comp_id f.left.hom.right).symm.trans (hw.trans (Category.id_comp φ))
  choose π hπ using fun (Y : Over U) (W : Over V) (f : r.obj Y ⟶ j.obj W) =>
    pair W.left Y.left f.left (deg Y W f)
  have iffπ (Y : Over U) (W : Over V) (f : r.obj Y ⟶ j.obj W)
      (q : (P.obj W.left).obj.obj (op Y.left)) : f.left.hom.left = q.1 ↔ π Y W f = q :=
    ⟨fun e => spSectionPair_ext h W.left Y.left ((hπ Y W f).symm.trans e),
      fun e => (hπ Y W f).trans (congrArg (fun z => z.1) e)⟩
  have post {W W' : Chart (D.obj n)} (l : W' ⟶ W) (Z : Chart (D.obj k))
      (q : (P.obj W').obj.obj (op Z)) :
      ((P.map l).hom.app (op Z) q).1 = q.1 ≫ (i.map l).hom.left :=
    sectionPairFunctor_map_fst (X := ofAlgSpace (D.obj n)) (X' := ofAlgSpace (D.obj k)) h hn hk l Z q
  refine ⟨π, iffπ, ?_, ?_, ?_⟩
  · intro Y Y' l W f
    apply (iffπ _ _ _ _).mp
    have e := sectionPairPresheaf_map_fst (X := ofAlgSpace (D.obj n))
      (X' := ofAlgSpace (D.obj k)) h hn hk W.left l.left (π Y W f)
    exact (congrArg (fun z => (b.map l.left).hom.left ≫ z) (hπ Y W f)).trans e.symm
  · intro Y W W' l f
    apply (iffπ _ _ _ _).mp
    exact (congrArg (fun z => z ≫ (i.map l.left).hom.left) (hπ Y W' f)).trans
      (post l.left Y.left _).symm
  intro Y W q
  let T := (Over.star V).obj W
  have dr : (r.obj Y).hom.hom.right = φ := by
    change (b.map Y.hom).hom.right ≫ φ = φ
    rw [eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_degree k Y.hom)]
    exact Category.id_comp φ
  obtain ⟨p, hp⟩ := pair V Y.left (r.obj Y).hom dr
  obtain ⟨z, ⟨hz, hz'⟩, hu⟩ := facePairProduct P V W Y.left p q
  obtain ⟨f, hf, he⟩ := lift (V ⨯ W) Y.left z
  have ht : T.hom = (prod.fst : V ⨯ W ⟶ V) := Over.star_obj_hom V W
  have w : f ≫ i.map T.hom = (r.obj Y).hom := by
    apply ObjectProperty.hom_ext
    apply CommaMorphism.ext
    · refine (congrArg (fun x => x ≫ (i.map T.hom).hom.left) he).trans ?_
      rw [ht]
      exact (post prod.fst Y.left z).symm.trans ((congrArg (fun x => x.1) hz).trans hp.symm)
    · change f.hom.right ≫ (i.map T.hom).hom.right = _
      rw [hf, eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_degree n T.hom)]
      exact (Category.comp_id φ).trans dr.symm
  let m : r.obj Y ⟶ j.obj T := Over.homMk f w
  have hm : π Y T m = z := (iffπ Y T m z).mp he
  refine ⟨m, ?_, ?_⟩
  · exact (congrArg (fun x => (P.map (prod.snd : V ⨯ W ⟶ W)).hom.app (op Y.left) x) hm).trans hz'
  · intro m' hm'
    have hf' : (P.map T.hom).hom.app (op Y.left) (π Y T m') = p := by
      apply spSectionPair_ext h V Y.left
      refine (post T.hom Y.left _).trans ?_
      refine (congrArg (fun x => x ≫ (i.map T.hom).hom.left) (hπ Y T m').symm).trans ?_
      exact (congrArg (fun x => x.hom.left) (Over.w m')).trans hp
    rw [ht] at hf'
    have eq := (hu (π Y T m') ⟨hf', hm'⟩).trans hm.symm
    apply Over.OverMorphism.ext
    apply ObjectProperty.hom_ext
    exact CommaMorphism.ext (((iffπ Y T m' _).mpr eq).trans (hπ Y T m).symm)
      ((deg Y T m').trans (deg Y T m).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Transport of arbitrary degree scalars along a total arrow agrees with
the structure map at its section pair, since the total presheaf is a sheaf. -/
private theorem faceSliceScalar
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) {n k : SemiSimplexCategoryᵒᵖ}
    (φ : k ⟶ n) (W : Chart (D.obj n)) (Z : Chart (D.obj k))
    (f : (Incl D k).obj Z ⟶ (Incl D n).obj W) :
    let g := EtMap (D.obj k) (D.obj n) (D.map φ)
    let P := sectionPairFunctor (SpaceMap (D.map φ))
      (algebraicSpace_isDeligneMumford (D.obj n)) (algebraicSpace_isDeligneMumford (D.obj k))
    let σ := sectionPairsToEtaleInverseImage (algebraicSpace_isDeligneMumford (D.obj n))
      (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ))
    ∀ (q : (P.obj W).obj.obj (op Z)), f.hom.left = q.1 →
      let point := (σ W).hom.app (op Z) q
      ∀ b : (Ring (D.obj n)).obj.obj (op W),
        cotangentPulledBackRingSections (V := W) (U := Z) g.geometric g.structureMap point b =
          (simplicialDegreeStructureSheafIso (X := D) k).inv.app (op Z)
            ((SimplicialSpaceEtaleSite.structureSheaf D).obj.map f.op
              ((simplicialDegreeStructureSheafIso (X := D) n).hom.app (op W) b)) := by
  intro g P σ q hq point b
  let a := simplicialDegreeStructureSheafIso (X := D) n
  let c := simplicialDegreeStructureSheafIso (X := D) k
  let e := isoSheafify (SimplicialSpaceEtaleSite.topology D)
    (simplicialSpaceEtaleSite_structurePresheaf_isSheaf D)
  let x := e.inv.app (op ((Incl D n).obj W)) (a.hom.app (op W) b)
  have hx : e.hom.app (op ((Incl D n).obj W)) x = a.hom.app (op W) b :=
    Iso.inv_hom_id_app_apply e _ _
  have hb : (toSheafify (etaleTopology (Level (D.obj n))) (structurePresheaf (Level (D.obj n)))).app
      (op W) x.down = b :=
    (simplicialDegreeStructureSheafIso_inv_toSheafify D n W x.down).symm.trans
      ((congrArg (fun z => a.inv.app (op W) z) hx).trans (Iso.hom_inv_id_app_apply a _ b))
  let r := cotangentPulledBackRingSections (V := W) (U := Z) g.geometric g.structureMap point
  refine (congrArg r hb.symm).trans ?_
  refine ((sectionPairRingEvaluation (X := ofAlgSpace (D.obj n)) (X' := ofAlgSpace (D.obj k))
    (SpaceMap (D.map φ)) (algebraicSpace_isDeligneMumford (D.obj n))
    (algebraicSpace_isDeligneMumford (D.obj k))).2 W Z q x.down).trans ?_
  let res := fun l : Z.V ⟶ W.V =>
    (toSheafify (etaleTopology (Level (D.obj k))) (structurePresheaf (Level (D.obj k)))).app
      (op Z) (globalFunctionsMap l.hom x.down)
  refine (congrArg res hq.symm).trans ?_
  refine (simplicialDegreeStructureSheafIso_inv_toSheafify D k Z
    (globalFunctionsMap f.hom.left.hom x.down)).symm.trans ?_
  refine congrArg (fun z => c.inv.app (op Z) z) ?_
  refine (congrArg (fun z => e.hom.app (op ((Incl D k).obj Z)) z)
    (SimplicialSpaceEtaleSite.structurePresheaf_lift_map_apply D f x.down).symm).trans ?_
  exact (e.hom.naturality_apply f.op x).trans
    (congrArg (fun z => (SimplicialSpaceEtaleSite.structureSheaf D).obj.map f.op z) hx)

set_option backward.isDefEq.respectTransparency false in
/-- Assign values to all pairs by lifting them to product charts over V.
The graph of each chart over V recovers the original values. -/
private theorem faceExtendGenerators
    {C D E : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    [HasBinaryProducts C]
    {J : GrothendieckTopology C} {H : GrothendieckTopology E}
    {R : Sheaf J CommRingCat.{w}} {B : Sheaf H CommRingCat.{w}}
    {V : C} {U : E} {j : Over V ⥤ D} {r : Over U ⥤ D}
    (P : C ⥤ Sheaf H (Type w))
    (π : ∀ (Y : Over U) (W : Over V), (r.obj Y ⟶ j.obj W) → (P.obj W.left).obj.obj (op Y.left))
    (πy : ∀ {Y Y' : Over U} (l : Y' ⟶ Y) W f, π Y' W (r.map l ≫ f) =
        (P.obj W.left).obj.map l.left.op (π Y W f))
    (πw : ∀ Y {W W' : Over V} (l : W' ⟶ W) f, π Y W (f ≫ j.map l) =
        (P.map l.left).hom.app (op Y.left) (π Y W' f))
    (hprod : ∀ (Y : Over U) (W : C) (q : (P.obj W).obj.obj (op Y.left)),
        ∃! f : r.obj Y ⟶ j.obj ((Over.star V).obj W),
          (P.map (prod.snd : V ⨯ W ⟶ W)).hom.app (op Y.left) (π Y _ f) = q)
    (N : SheafOfModules.{w} (ringCatSheaf R))
    (M : SheafOfModules.{w} ((ringCatSheaf B).over U))
    (d : ∀ (Z : E) (W : C), (P.obj W).obj.obj (op Z) →
      (ringCatSheaf R).obj.obj (op W) → (ringCatSheaf B).obj.obj (op Z))
    (hd : ∀ Z {W W' : C} (l : W' ⟶ W) q b, d Z W' q ((ringCatSheaf R).obj.map l.op b) =
      d Z W ((P.map l).hom.app (op Z) q) b)
    (v : ∀ (Y : Over U) (W : Over V), (r.obj Y ⟶ j.obj W) → N.val.obj (op W.left) → M.val.obj (op Y))
    (ha : ∀ Y W f x y, v Y W f (x + y) = v Y W f x + v Y W f y)
    (hs : ∀ (Y : Over U) (W : Over V) f (b : (ringCatSheaf R).obj.obj (op W.left)) x, v Y W f (b • x) =
      d Y.left W.left (π Y W f) b • v Y W f x)
    (hy : ∀ {Y Y' : Over U} (l : Y' ⟶ Y) W f x, M.val.map l.op (v Y W f x) =
      v Y' W (r.map l ≫ f) x)
    (hw : ∀ Y {W W' : Over V} (l : W' ⟶ W) f x, v Y W' f (N.val.map l.left.op x) =
      v Y W (f ≫ j.map l) x) :
    ∃ s : ∀ (Y : Over U) (W : C), (P.obj W).obj.obj (op Y.left) → N.val.obj (op W) → M.val.obj (op Y),
      (∀ Y W q x y, s Y W q (x + y) = s Y W q x + s Y W q y) ∧
      (∀ Y W q (b : (ringCatSheaf R).obj.obj (op W)) x, s Y W q (b • x) =
        d Y.left W q b • s Y W q x) ∧
      (∀ {Y Y' : Over U} (l : Y' ⟶ Y) W q x, M.val.map l.op (s Y W q x) =
        s Y' W ((P.obj W).obj.map l.left.op q) x) ∧
      (∀ Y {W W' : C} (l : W' ⟶ W) q x, s Y W' q (N.val.map l.op x) =
        s Y W ((P.map l).hom.app (op Y.left) q) x) ∧
      (∀ Y (W : Over V) f x, s Y W.left (π Y W f) x = v Y W f x) ∧
      ∀ Y W q x, ∃ (f : r.obj Y ⟶ j.obj ((Over.star V).obj W)),
        (P.map (prod.snd : V ⨯ W ⟶ W)).hom.app (op Y.left) (π Y _ f) = q ∧
        s Y W q x = v Y _ f (N.val.map (prod.snd : V ⨯ W ⟶ W).op x) := by
  let T := Over.star V
  let p (W : C) : (T.obj W).left ⟶ W := prod.snd
  choose a ha' using fun Y W q => (hprod Y W q).exists
  let s (Y : Over U) (W : C) (q : (P.obj W).obj.obj (op Y.left)) (x : N.val.obj (op W)) :=
    v Y (T.obj W) (a Y W q) (N.val.map (p W).op x)
  have proj (Y : Over U) (W : C) (q : (P.obj W).obj.obj (op Y.left)) :
      (P.map (p W)).hom.app (op Y.left) (π Y _ (a Y W q)) = q := ha' Y W q
  have graph (Y : Over U) (W : Over V) (W' : C) (l : W ⟶ T.obj W')
      (f : r.obj Y ⟶ j.obj W) :
      (P.map (p W')).hom.app (op Y.left) (π Y _ (f ≫ j.map l)) =
        (P.map (l.left ≫ p W')).hom.app (op Y.left) (π Y W f) := by
    rw [πw, P.map_comp]
    rfl
  refine ⟨s, ?_, ?_, ?_, ?_, ?_, fun Y W q x => ⟨a Y W q, proj Y W q, rfl⟩⟩
  · intro Y W q x y
    dsimp only [s]
    rw [map_add, ha]
  · intro Y W q b x
    dsimp only [s]
    rw [N.val.map_smul, hs, hd, proj]
  · intro Y Y' l W q x
    have he : r.map l ≫ a Y W q = a Y' W ((P.obj W).obj.map l.left.op q) := by
      refine (hprod Y' W _).unique ?_ (proj _ _ _)
      rw [πy]
      exact ((P.map (p W)).hom.naturality_apply l.left.op (π Y _ (a Y W q))).trans
        (congrArg (fun z => (P.obj W).obj.map l.left.op z) (proj Y W q))
    dsimp only [s]
    rw [hy, he]
  · intro Y W W' l q x
    have e : (T.map l).left ≫ p W = p W' ≫ l :=
      (congrArg (fun t => t ≫ p W) (Over.star_map_left V l)).trans
        (prod.map_snd (𝟙 V) l)
    have he : a Y W' q ≫ j.map (T.map l) = a Y W ((P.map l).hom.app (op Y.left) q) := by
      refine (hprod Y W _).unique ((graph Y _ W _ _).trans ?_) (proj _ _ _)
      rw [e, P.map_comp]
      exact congrArg (fun z => (P.map l).hom.app (op Y.left) z) (proj Y W' q)
    have hx : N.val.map (p W').op (N.val.map l.op x) =
        N.val.map (T.map l).left.op (N.val.map (p W).op x) := by
      rw [← N.val.map_comp_apply, ← N.val.map_comp_apply, ← op_comp, ← op_comp, e]
    dsimp only [s]
    rw [hx, hw, he]
  · intro Y W f x
    let l : W ⟶ T.obj W.left := Over.homMk (prod.lift W.hom (𝟙 _))
      ((congrArg (fun t => prod.lift W.hom (𝟙 W.left) ≫ t)
        (Over.star_obj_hom V W.left)).trans (prod.lift_fst _ _))
    have e : l.left ≫ p W.left = 𝟙 _ := prod.lift_snd _ _
    have he : f ≫ j.map l = a Y W.left (π Y W f) := by
      refine (hprod Y W.left _).unique ((graph Y W _ l f).trans ?_) (proj _ _ _)
      rw [e, P.map_id]
      rfl
    have hx : N.val.map l.left.op (N.val.map (p W.left).op x) = x := by
      rw [← N.val.map_comp_apply, ← op_comp, e, op_id]
      exact Stacks.PresheafOfModules.map_id_apply N.val _ _
    dsimp only [s]
    rw [← he, ← hw, hx]

set_option backward.isDefEq.respectTransparency false in
/-- Compare the restricted induction and the pullback on the common indexed
families of generators. Both composites fix the respective generators. -/
private theorem faceSliceAssembly
    {C D E : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    [HasBinaryProducts C]
    {J : GrothendieckTopology C} {H : GrothendieckTopology E}
    {R : Sheaf J CommRingCat.{w}} {B : Sheaf H CommRingCat.{w}}
    {V : C} {U : E} {j : Over V ⥤ D} {r : Over U ⥤ D}
    (P : C ⥤ Sheaf H (Type w))
    (π : ∀ (Y : Over U) (W : Over V), (r.obj Y ⟶ j.obj W) → (P.obj W.left).obj.obj (op Y.left))
    (πy : ∀ {Y Y' : Over U} (l : Y' ⟶ Y) W f, π Y' W (r.map l ≫ f) =
        (P.obj W.left).obj.map l.left.op (π Y W f))
    (πw : ∀ Y {W W' : Over V} (l : W' ⟶ W) f, π Y W (f ≫ j.map l) =
        (P.map l.left).hom.app (op Y.left) (π Y W' f))
    (hprod : ∀ (Y : Over U) (W : C) (q : (P.obj W).obj.obj (op Y.left)),
        ∃! f : r.obj Y ⟶ j.obj ((Over.star V).obj W),
          (P.map (prod.snd : V ⨯ W ⟶ W)).hom.app (op Y.left) (π Y _ f) = q)
    [HasBinaryProducts E] {K : GrothendieckTopology D}
    [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [j.IsContinuous (J.over V) K] [r.IsContinuous (H.over U) K] [r.IsCocontinuous (H.over U) K]
    {S : Sheaf K RingCat.{w}}
    (α : (ringCatSheaf R).over V ⟶ (j.sheafPushforwardContinuous RingCat.{w} (J.over V) K).obj S)
    (β : (ringCatSheaf B).over U ⟶ (r.sheafPushforwardContinuous RingCat.{w} (H.over U) K).obj S)
    (δ : (r.sheafPushforwardContinuous RingCat.{w} (H.over U) K).obj S ⟶ (ringCatSheaf B).over U)
    (hδ : ∀ (Y : Over U) (b : (ringCatSheaf B).obj.obj (op Y.left)),
      δ.hom.app (op Y) (β.hom.app (op Y) b) = b)
    (hβ : ∀ (Y : Over U) (b : S.obj.obj (op (r.obj Y))),
      β.hom.app (op Y) (δ.hom.app (op Y) b) = b)
    {L : SheafOfModules.{w} ((ringCatSheaf R).over V) ⥤ SheafOfModules.{w} S}
    (a : L ⊣ SheafOfModules.pushforward α)
    (g : RingedToposMorphism R B)
    (σ : ∀ W, P.obj W ⟶ g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W)))
    [∀ W, IsIso (σ W)]
    (hσ : ∀ {W W' : C} (l : W' ⟶ W), P.map l ≫ σ W =
      σ W' ≫ g.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map l)))
    (N : SheafOfModules.{w} (ringCatSheaf R)) :
    let Q := (modulePullback R B g).obj N
    let d := fun (Z : E) (W : C) (q : (P.obj W).obj.obj (op Z)) (b : (ringCatSheaf R).obj.obj (op W)) =>
      (show (ringCatSheaf B).obj.obj (op Z) from cotangentPulledBackRingSections g.geometric
        g.structureMap ((σ W).hom.app (op Z) q) b)
    let v := fun (Z : E) (W : C) (q : (P.obj W).obj.obj (op Z)) (x : N.val.obj (op W)) =>
      (show Q.val.obj (op Z) from evaluateDirectImageSection (F := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose H (forget AddCommGrpCat.{w})).obj Q)
        g.geometric ((σ W).hom.app (op Z) q) ((modulePullbackUnitOnTypes g N).hom.app (op W) x))
    (∀ (Y : Over U) (W : Over V) (f : r.obj Y ⟶ j.obj W) b,
      d Y.left W.left (π Y W f) b = δ.hom.app (op Y) (S.obj.map f.op (α.hom.app (op W) b))) →
    ∃ e : (SheafOfModules.pushforward β).obj (L.obj (N.over V)) ≅ Q.over U,
      ∀ Y W (f : r.obj Y ⟶ j.obj W) x,
        e.hom.val.app (op Y) ((L.obj (N.over V)).val.map f.op
          ((a.unit.app (N.over V)).val.app (op W) x)) = v Y.left W.left (π Y W f) x := by
  intro Q d v hd
  let A := (SheafOfModules.pushforward β).obj (L.obj (N.over V))
  let M := L.obj (N.over V)
  let η := a.unit.app (N.over V)
  let gen (Y : Over U) (W : Over V) (f : r.obj Y ⟶ j.obj W) (x : N.val.obj (op W.left)) :
      A.val.obj (op Y) := M.val.map f.op (η.val.app (op W) x)
  obtain ⟨va, vs, vy, vw, lift⟩ := faceUnitOnSlice g P σ hσ N U
  have hb : ∃ b : A ⟶ Q.over U, ∀ Y W f x,
      b.val.app (op Y) (gen Y W f x) = v Y.left W.left (π Y W f) x := by
    refine faceRestrictionLift (i := j) (r := r) (J := J.over V) (H := H.over U) (K := K)
      α β δ hδ a (N.over V) (Q.over U) (fun Y W f x => v Y.left W.left (π Y W f) x)
      (fun Y W f x y => va _ _ _ x y) ?_ ?_ ?_
    · intro Y W f b x
      exact (vs _ _ _ b x).trans (congrArg
        (fun t : (ringCatSheaf B).obj.obj (op Y.left) => t • v Y.left W.left (π Y W f) x) (hd Y W f b))
    · intro Y Y' l W f x
      exact (vy l.left W.left (π Y W f) x).trans
        (congrArg (fun z => v Y'.left W.left z x) (πy l W f).symm)
    · intro Y W W' l f x
      exact (vw Y.left l.left (π Y W' f) x).trans
        (congrArg (fun z => v Y.left W.left z x) (πw Y l f).symm)
  obtain ⟨b, hb⟩ := hb
  have dn (Z : E) {W W' : C} (l : W' ⟶ W) (q : (P.obj W').obj.obj (op Z)) (t : R.obj.obj (op W)) :
      d Z W' q ((ringCatSheaf R).obj.map l.op t) = d Z W ((P.map l).hom.app (op Z) q) t := by
    let X := (sheafCompose H (forget CommRingCat.{w})).obj B
    let m := (RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv R B g.structureMap
    obtain ⟨e, he, hn⟩ := facePairEquiv g.geometric P σ hσ X
    have eq (W : C) (q : (P.obj W).obj.obj (op Z)) (t : R.obj.obj (op W)) :
        (e W (m.hom.app (op W) t)).hom.app (op Z) q = d Z W q t :=
      (he W Z q _).trans (evaluateDirectImageSection_ring g.geometric g.structureMap _ t)
    refine (eq W' q _).symm.trans ?_
    refine (congrArg (fun z => (e W' z).hom.app (op Z) q) (m.hom.naturality_apply l.op t)).trans ?_
    exact (congrArg (fun z : P.obj W' ⟶ X => z.hom.app (op Z) q)
      (hn l (m.hom.app (op W) t))).trans (eq W _ t)
  have ga (Y : Over U) (W : Over V) f x y :
      gen Y W f (x + y) = gen Y W f x + gen Y W f y := by
    dsimp only [gen]
    rw [map_add, map_add]
  have gs (Y : Over U) (W : Over V) f (t : (ringCatSheaf R).obj.obj (op W.left)) x :
      gen Y W f (t • x) = d Y.left W.left (π Y W f) t • gen Y W f x := by
    let u := η.val.app (op W) x
    let z := S.obj.map f.op (α.hom.app (op W) t)
    have e : β.hom.app (op Y) (d Y.left W.left (π Y W f) t) = z :=
      (congrArg (fun y => β.hom.app (op Y) y) (hd Y W f t)).trans (hβ Y z)
    refine (congrArg (fun y => M.val.map f.op y) ((η.val.app (op W)).hom.map_smul t x)).trans ?_
    exact (M.val.map_smul f.op (α.hom.app (op W) t) u).trans
      (congrArg (fun z : S.obj.obj (op (r.obj Y)) => z • M.val.map f.op u) e.symm)
  have gy {Y Y' : Over U} (l : Y' ⟶ Y) (W : Over V) f x :
      A.val.map l.op (gen Y W f x) = gen Y' W (r.map l ≫ f) x :=
    (M.val.map_comp_apply f.op (r.map l).op (η.val.app (op W) x)).symm
  have gw (Y : Over U) {W W' : Over V} (l : W' ⟶ W) (f : r.obj Y ⟶ j.obj W') x :
      gen Y W' f (N.val.map l.left.op x) = gen Y W (f ≫ j.map l) x :=
    (congrArg (fun z => M.val.map f.op z) (PresheafOfModules.naturality_apply η.val l.op x)).trans
      (M.val.map_comp_apply (j.map l).op f.op (η.val.app (op W) x)).symm
  obtain ⟨s, sa, ss, sy, sw, sg, sp⟩ :=
    faceExtendGenerators P π πy πw hprod N A d dn gen ga gs gy gw
  obtain ⟨⟨c, hc⟩, _⟩ := lift A s sa ss sy sw
  have hbc : b ≫ c = 𝟙 A := by
    refine pullbackRestriction_unit_ext (i := j) (r := r) (J := J.over V) (H := H.over U) (K := K)
      α β (fun Y t => ⟨δ.hom.app (op Y) t, hβ Y t⟩) a (N.over V) _ _ ?_
    intro Y W f x
    exact (congrArg (fun z => c.val.app (op Y) z) (hb Y W f x)).trans
      ((hc Y W.left (π Y W f) x).trans (sg Y W f x))
  have hcb : c ≫ b = 𝟙 (Q.over U) := by
    have ext' := (lift (Q.over U) (fun Y W q x => v Y.left W q x)
      (fun Y => va Y.left) (fun Y => vs Y.left) (fun l => vy l.left) (fun Y => vw Y.left)).2
    apply ext'
    intro Y W q x
    obtain ⟨f, hf, he⟩ := sp Y W q x
    refine (congrArg (fun z => b.val.app (op Y) z) ((hc Y W q x).trans he)).trans ?_
    refine (hb Y _ f _).trans ?_
    exact (vw Y.left (prod.snd : V ⨯ W ⟶ W) (π Y _ f) x).trans
      (congrArg (fun z => v Y.left W z x) hf)
  exact ⟨⟨b, c, hbc, hcb⟩, hb⟩

set_option backward.isDefEq.respectTransparency false in
/-- Compute the pullback of a degree module on the part of the slice lying
over one face, keeping track of the unit on generators. -/
@[blueprint "simplicial_slice_face_unit"]
theorem simplicialSlice_face_unit
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) {n k : SemiSimplexCategoryᵒᵖ}
    (V : Chart (D.obj n)) (U : Chart (D.obj k))
    (t : (Incl D k).obj U ⟶ (Incl D n).obj V) :
    let φ : k ⟶ n := t.hom.right
    let g := EtMap (D.obj k) (D.obj n) (D.map φ)
    let P := sectionPairFunctor (SpaceMap (D.map φ))
      (algebraicSpace_isDeligneMumford (D.obj n)) (algebraicSpace_isDeligneMumford (D.obj k))
    let σ := sectionPairsToEtaleInverseImage (algebraicSpace_isDeligneMumford (D.obj n))
      (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ))
    (∀ W, IsIso (σ W)) →
    (∀ (W : Chart (D.obj n)) (Z : Chart (D.obj k)) (q : (P.obj W).obj.obj (op Z)),
      ∃ f : (Incl D k).obj Z ⟶ (Incl D n).obj W, f.hom.right = φ ∧ f.hom.left = q.1) →
    let J := (etaleTopology (Level (D.obj n))).over V
    let K := (SimplicialSpaceEtaleSite.topology D).over ((Incl D n).obj V)
    let H := (etaleTopology (Level (D.obj k))).over U
    let j := Over.post (X := V) (Incl D n)
    let r := Over.post (X := U) (Incl D k) ⋙ Over.map t
    let R := (Ring (D.obj n)).over V
    let S := (SimplicialSpaceEtaleSite.structureSheaf D).over ((Incl D n).obj V)
    let B := (Ring (D.obj k)).over U
    ∀ (hc : j.IsContinuous J K) (hr : r.IsContinuous H K),
      letI := hc
      letI := hr
      let α : R ⟶ (j.sheafPushforwardContinuous CommRingCat.{u + 1} J K).obj S :=
        ⟨Functor.whiskerLeft (Over.forget V).op (simplicialDegreeStructureSheafIso (X := D) n).hom⟩
      let β : B ⟶ (r.sheafPushforwardContinuous CommRingCat.{u + 1} H K).obj S :=
        ⟨Functor.whiskerLeft (Over.forget U).op (simplicialDegreeStructureSheafIso (X := D) k).hom⟩
      let ρ : SheafOfModules.{u + 1} (ringCatSheaf S) ⥤ SheafOfModules.{u + 1} (ringCatSheaf R) :=
        SheafOfModules.pushforward.{u + 1} (F := j) (J := J) (K := K)
          ((sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map α)
      let κ : SheafOfModules.{u + 1} (ringCatSheaf S) ⥤ SheafOfModules.{u + 1} (ringCatSheaf B) :=
        SheafOfModules.pushforward.{u + 1} (F := r) (J := H) (K := K)
          ((sheafCompose H (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map β)
      ∀ (L : SheafOfModules.{u + 1} (ringCatSheaf R) ⥤ SheafOfModules.{u + 1} (ringCatSheaf S))
        (a : CategoryTheory.Adjunction L ρ) (N : SheafOfModules.{u + 1} (ringCatSheaf (Ring (D.obj n)))),
        let Q := (modulePullback (Ring (D.obj n)) (Ring (D.obj k)) g).obj N
        let F := SheafOfModules.toSheaf (ringCatSheaf (Ring (D.obj k))) ⋙
          sheafCompose (etaleTopology (Level (D.obj k))) (forget AddCommGrpCat.{u + 1})
        ∃ γ : κ.obj (L.obj (N.over V)) ≅ Q.over U,
          ∀ (Y : Over U) (W : Over V) (f : r.obj Y ⟶ j.obj W)
            (q : (P.obj W.left).obj.obj (op Y.left)) (_ : f.left.hom.left = q.1)
            (x : N.val.obj (op W.left)),
            let point := (σ W.left).hom.app (op Y.left) q
            let unitSection := (modulePullbackUnitOnTypes g N).hom.app (op W.left) x
            γ.hom.val.app (op Y) ((L.obj (N.over V)).val.map f.op
              ((a.unit.app (N.over V)).val.app (op W) x)) =
            evaluateDirectImageSection (V := W.left) (U := Y.left) (F := F.obj Q)
              g.geometric point unitSection := by
  intro φ g P σ hiso hlift J K H j r R S B hc hr α β ρ κ L a N Q F
  have hrc : r.IsCocontinuous H K := by
    have := degreeInclusion_isCocontinuous D k
    apply Stacks.CategoryTheory.Functor.isCocontinuous_of_comp_overForget
    exact isCocontinuous_comp (Over.forget U) (Incl D k) H
      (etaleTopology (Level (D.obj k)))
  let β' := (sheafCompose H (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map β
  let δ₀ : (r.sheafPushforwardContinuous CommRingCat.{u + 1} H K).obj S ⟶ B :=
    ⟨Functor.whiskerLeft (Over.forget U).op (simplicialDegreeStructureSheafIso (X := D) k).inv⟩
  let δ := (sheafCompose H (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map δ₀
  have hδ : ∀ (Y : Over U) (b : (ringCatSheaf B).obj.obj (op Y)),
      δ.hom.app (op Y) (β'.hom.app (op Y) b) = b :=
    fun Y b => Iso.hom_inv_id_app_apply (simplicialDegreeStructureSheafIso (X := D) k) (op Y.left) b
  have hβ : ∀ (Y : Over U) (b : (ringCatSheaf S).obj.obj (op (r.obj Y))),
      β'.hom.app (op Y) (δ.hom.app (op Y) b) = b :=
    fun Y b => Iso.inv_hom_id_app_apply (simplicialDegreeStructureSheafIso (X := D) k) (op Y.left) b
  have hp : HasBinaryProducts (Chart (D.obj n)) :=
    etaleSite_hasBinaryProducts (ofAlgSpace (D.obj n)) (algebraicSpace_isDeligneMumford (D.obj n))
  have hp' : HasBinaryProducts (Chart (D.obj k)) :=
    etaleSite_hasBinaryProducts (ofAlgSpace (D.obj k)) (algebraicSpace_isDeligneMumford (D.obj k))
  obtain ⟨π, hπ, πy, πw, hprod⟩ := faceSliceIndex D V U t hlift
  let α' := (sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map α
  obtain ⟨nat, _⟩ := sectionPairRingEvaluation (X := ofAlgSpace (D.obj n)) (X' := ofAlgSpace (D.obj k))
    (SpaceMap (D.map φ)) (algebraicSpace_isDeligneMumford (D.obj n))
    (algebraicSpace_isDeligneMumford (D.obj k))
  have lift := faceSliceAssembly (V := V) (U := U) (j := j) (r := r) (K := K)
    (J := etaleTopology (Level (D.obj n))) (H := etaleTopology (Level (D.obj k)))
    (R := Ring (D.obj n)) (B := Ring (D.obj k)) (S := ringCatSheaf S)
    P π πy πw hprod α' β' δ hδ hβ (L := L) a g σ nat N
  obtain ⟨e, he⟩ := lift (fun Y W f b =>
    faceSliceScalar D φ W.left Y.left f.left (π Y W f) ((hπ Y W f _).mpr rfl) b)
  refine ⟨e, ?_⟩
  intro Y W f q hq x
  have eq := (hπ Y W f q).mp hq
  subst q
  exact he Y W f x

end HodgeAtoms.Stack

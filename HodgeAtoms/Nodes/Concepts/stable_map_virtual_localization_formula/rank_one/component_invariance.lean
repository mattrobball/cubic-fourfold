module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_substack
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_group_presheaf_action
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_point_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres.sliceExtension_mk_pull_iso
import TauCeti.AlgebraicGeometry.Descent.Affine
import StacksFrontier.Topology.Noetherian.LocallyConnected
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial

public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.extract_loops
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.split_torus_connected_fibres
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.conormal_atlas_helpers

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite Limits
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ}

/-- The fibres of a coherent action are the fibres of the pseudofunctor acted on. -/
theorem coherentAction_obj_eq {C : Type*} [Category* C] {G : Cᵒᵖ ⥤ GrpCat.{0}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}} (A : CoherentGroupPresheafAction G F) (a) :
    A.action.obj a = F.obj ⟨a.as.base⟩ := by
  obtain ⟨⟨b, x⟩⟩ := a
  exact congrArg (fun H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat => H.obj ⟨b⟩) A.restrict

/-- A stack point of an object over a scheme of fields is the class of its restriction
to the spectrum of the residue field. -/
theorem stackPoints_ofObj_eq_mk {Y : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hS : IsSpecOfField S) (x : Y.toSchPseudofunctor.obj (.mk (op S))) (s : S) :
    Stack.StackPoints.ofObj x s = Stack.StackPoints.mk ⟨S, hS, x⟩ := by
  rw [Stack.StackPoints.ofObj_eq_quot_mk]
  let L : Scheme.{0} := Spec (S.residueField s)
  let hL : IsSpecOfField L := ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
  let i : L ⟶ S := S.fromSpecResidueField s
  let y : Y.toSchPseudofunctor.obj (.mk (op L)) :=
    (Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj x
  change (Quot.mk _ ⟨L, hL, y⟩ : Stack.StackPoints Y) =
    Quot.mk _ ⟨S, hS, x⟩
  refine Quot.sound ⟨L, hL, 𝟙 L, i, ⟨?_⟩⟩
  exact (CategoryTheory.Cat.Hom.toNatIso
    (Y.toSchPseudofunctor.mapId (.mk (op L)))).app y

local notation "S" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The connected component of a stack point of an object over a connected scheme does
not depend on the point. -/
theorem cc_mk_ofObj_eq_of_connected {Y : StackInGroupoids.{0}} {T : Scheme.{0}}
    [Finite (ConnectedComponents (Stack.StackPoints Y))] [ConnectedSpace T]
    (y : Y.toSchPseudofunctor.obj ⟨op T⟩) (s₁ s₂ : T) :
    ConnectedComponents.mk (Stack.StackPoints.ofObj y s₁) =
      ConnectedComponents.mk (Stack.StackPoints.ofObj y s₂) := by
  let : TopologicalSpace (dmFiniteTypeProperStacks.points Y) :=
    dmFiniteTypeProperStacks.pointsTopology Y
  have hloc : IsLocallyConstant
      (fun s : T => ConnectedComponents.mk (Stack.StackPoints.ofObj y s)) := by
    intro d
    have hpre : (fun s : T => ConnectedComponents.mk (Stack.StackPoints.ofObj y s)) ⁻¹' d =
        ⋃ c ∈ d, Stack.StackPoints.ofObj y ⁻¹' {z : Stack.StackPoints Y |
          ConnectedComponents.mk z = c} := by
      ext s
      simp [Set.mem_iUnion]
    rw [hpre]
    apply isOpen_biUnion
    intro c _
    obtain ⟨x0, rfl⟩ := ConnectedComponents.surjective_coe c
    have hset : {z : Stack.StackPoints Y | ConnectedComponents.mk z =
        ConnectedComponents.mk x0} = connectedComponent x0 := by
      ext z
      rw [Set.mem_ofPred_eq, ConnectedComponents.coe_eq_coe']
    have hclopen : IsClopen {z : Stack.StackPoints Y | ConnectedComponents.mk z =
        ConnectedComponents.mk x0} := by
      rw [hset]
      exact Stacks.TopologicalSpace.isClopen_connectedComponent_of_finite_connectedComponents x0
    exact hclopen.isOpen.preimage (Stack.ofObj_continuous y)
  exact hloc.apply_eq_of_preconnectedSpace s₁ s₂

local notation "Pgrp" => yonedaGrp.obj Tgrp
local notation "J" => (Pgrp).singleObjSection.toFunctor
local notation "AObj" U:max => (⟨(J).obj (op U)⟩ : LocallyDiscrete (Grothendieck
  (Pgrp ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)))
local notation "Sec" f:max => ((J).map (Quiver.Hom.op f)).toLoc
local notation "Lab" U:max g:max => (singleObjSectionLabel (P := Pgrp) (op U) g).toLoc
local notation "toSlice" A:max U:max x:max => cast (congrArg (fun C : Cat.{0, 1} => ↥C)
  (show (A).action.obj (AObj U) = _ from coherentAction_obj_eq A _)) x

/-- Passage from the labelled category to the slice commutes with arrows on the identity section. -/
theorem coherentActionSlicePull {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (A : CoherentGroupPresheafAction Pgrp F) {U V : Over S} (f : V ⟶ U)
    (x : A.action.obj (AObj U)) :
    (toSlice A V ((A.action.map (Sec f)).toFunctor.obj x) : F.obj ⟨op V⟩) =
      (F.map f.op.toLoc).toFunctor.obj (toSlice A U x) := by
  rcases A with ⟨A, h⟩
  subst F
  rfl

/-- Evaluating a labelled arrow before restriction gives the same stack point as the composite arrow. -/
theorem coherentActionPointMap (X : AffineEquivariantDMStack k r) {U V W : Over S}
    (x : X.action.action.obj (AObj U)) (β : AObj U ⟶ AObj W) (f : V ⟶ W) (s : V.left) :
    StackPoints.ofObj (X := X.toStackOver.X) (SliceExtension.mk W.hom
      (toSlice X.action W ((X.action.action.map β).toFunctor.obj x))) (f.left s) =
    StackPoints.ofObj (X := X.toStackOver.X) (SliceExtension.mk V.hom
      (toSlice X.action V ((X.action.action.map (β ≫ Sec f)).toFunctor.obj x))) s := by
  rw [← Stack.ofObj_map f.left]
  apply stackPoints_ofObj_eq_of_iso
  refine (isoP (F := X.stack.val) (w₁ := W.hom) f
    (toSlice X.action W ((X.action.action.map β).toFunctor.obj x))).symm ≪≫ ?_
  apply sliceExtension_mk_iso
  rw [← coherentActionSlicePull X.action f ((X.action.action.map β).toFunctor.obj x)]
  have castIso : ∀ {C D : Cat.{0,1}} (h : C = D) {a b : C}, (a ≅ b) →
      ((cast (congrArg (fun E : Cat.{0,1} => ↥E) h) a : D) ≅
        cast (congrArg (fun E : Cat.{0,1} => ↥E) h) b) := by
    intro C D h a b i
    subst D
    exact i
  exact castIso (coherentAction_obj_eq X.action _) ((Cat.Hom.toNatIso
    (X.action.action.mapComp β (Sec f))).app x).symm

/-- A section of the pulled back group recovers its label in the Grothendieck category. -/
theorem coherentActionSectionTriangle {U V W : Over S}
    (p : W ⟶ U) (g : W ⟶ (Tgrp).X) (f : V ⟶ W) (i : V ⟶ U)
    (a : U ⟶ (Tgrp).X) (hp : f ≫ p = i) (hg : f ≫ g = i ≫ a) :
    (Sec p ≫ Lab W g) ≫ Sec f = Lab U a ≫ Sec i := by
  apply Discrete.ext
  change ((J).map p.op ≫ singleObjSectionLabel (P := Pgrp) (op W) g) ≫ (J).map f.op =
    singleObjSectionLabel (P := Pgrp) (op U) a ≫ (J).map i.op
  rw [Category.assoc, singleObjSectionLabel_naturality, singleObjSectionLabel_naturality i.op,
    ← Category.assoc, ← Functor.map_comp, ← op_comp, hp]
  exact congrArg (fun z : V ⟶ (Tgrp).X => (J).map i.op ≫
    singleObjSectionLabel (P := Pgrp) (op V) z) hg

/-- The action of a split-torus point on an object of a coherent action does not change
the connected component of any of its stack points. -/
theorem component_inv_coherent (X : AffineEquivariantDMStack k r)
    (c : ConnectedComponents (Stack.StackPoints X.toStackOver.X))
    (U : Over S)
    (α : (⟨(yonedaGrp.obj Tgrp).singleObjSection.toFunctor.obj (op U)⟩ :
        LocallyDiscrete (Grothendieck (yonedaGrp.obj Tgrp ⋙ forget₂ GrpCat MonCat ⋙
          MonCat.toCat))) ⟶
      ⟨(yonedaGrp.obj Tgrp).singleObjSection.toFunctor.obj (op U)⟩)
    (hα : α.as.base = 𝟙 (op U))
    (x : X.action.action.obj ⟨(yonedaGrp.obj Tgrp).singleObjSection.toFunctor.obj (op U)⟩)
    (hx : ∀ t : U.left, ConnectedComponents.mk
      (Stack.StackPoints.ofObj (SliceExtension.mk U.hom
        (cast (congrArg (fun C : Cat.{0, 1} => ↥C) (show X.action.action.obj ⟨(yonedaGrp.obj Tgrp).singleObjSection.toFunctor.obj (op U)⟩ = X.stack.val.obj ⟨op (Over.mk U.hom)⟩ from by rw [coherentAction_obj_eq]; rfl)) x)) t) = c) (t : U.left) :
    ConnectedComponents.mk (Stack.StackPoints.ofObj (SliceExtension.mk U.hom
      (cast (congrArg (fun C : Cat.{0, 1} => ↥C) (show X.action.action.obj ⟨(yonedaGrp.obj Tgrp).singleObjSection.toFunctor.obj (op U)⟩ = X.stack.val.obj ⟨op (Over.mk U.hom)⟩ from by rw [coherentAction_obj_eq]; rfl)) ((X.action.action.map α).toFunctor.obj x))) t) = c := by
  classical
  let B := U.left.residueField t
  let V := Over.mk (U.left.fromSpecResidueField t ≫ U.hom)
  let i : V ⟶ U := Over.homMk (U.left.fromSpecResidueField t) rfl
  let W := Over.mk (pullback.snd (Tgrp).X.hom V.hom ≫ V.hom)
  let p : W ⟶ U := Over.homMk (pullback.snd (Tgrp).X.hom V.hom) rfl ≫ i
  let g : W ⟶ (Tgrp).X := Over.homMk (pullback.fst (Tgrp).X.hom V.hom) pullback.condition
  have : GeometricallyConnected (Tgrp).X.hom :=
    isSplitTorusOver_geometricallyConnected ⟨ULift (Fin r), inferInstance,
      ⟨(splitTorusOverSpecIso k (ULift (Fin r))).symm⟩⟩
  have : ConnectedSpace W.left :=
    GeometricallyConnected.geometrically_connectedSpace (f := (Tgrp).X.hom)
      (K := ↥B) V.hom _ _ (.of_hasPullback _ _)
  have := finite_connectedComponents_equivariant X
  let s : V.left := Classical.arbitrary (Spec (U.left.residueField t))
  have hit : i.left s = t := U.left.fromSpecResidueField_apply t s
  let β : AObj U ⟶ AObj W := Sec p ≫ Lab W g
  have eval : ∀ a : U ⟶ (Tgrp).X, ∃ w : W.left,
      StackPoints.ofObj (X := X.toStackOver.X) (SliceExtension.mk W.hom
        (toSlice X.action W ((X.action.action.map β).toFunctor.obj x))) w =
      StackPoints.ofObj (X := X.toStackOver.X) (SliceExtension.mk U.hom
        (toSlice X.action U ((X.action.action.map (Lab U a)).toFunctor.obj x))) t := by
    intro a
    let f : V ⟶ W := Over.homMk (pullback.lift (i ≫ a).left (𝟙 V.left)
      ((Over.w (i ≫ a)).trans (Category.id_comp _).symm)) (by
        simp only [W, Over.mk_hom, ← Category.assoc, pullback.lift_snd, Category.id_comp])
    have hp : f ≫ p = i := by
      apply Over.OverMorphism.ext
      simp only [f, p, Over.comp_left, Over.homMk_left, ← Category.assoc, pullback.lift_snd, Category.id_comp]
    have hg : f ≫ g = i ≫ a := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
    refine ⟨f.left s, (coherentActionPointMap X x β f s).trans ?_⟩
    rw [show β ≫ Sec f = Lab U a ≫ Sec i from coherentActionSectionTriangle p g f i a hp hg,
      ← coherentActionPointMap X x (Lab U a) i s, hit]
  let a : U ⟶ (Tgrp).X := (Pgrp).singleObjFiber α.as
  have ha : α = Lab U a := by
    apply Discrete.ext
    exact Grothendieck.ext _ _ hα (by rw [eqToHom_refl, Category.id_comp]; exact ((Pgrp).singleObjFiber_def α.as).symm)
  obtain ⟨w, hw⟩ := eval a
  obtain ⟨w₀, hw₀⟩ := eval (1 : (Pgrp).obj (op U))
  have he := cc_mk_ofObj_eq_of_connected (Y := X.toStackOver.X)
    (SliceExtension.mk W.hom (toSlice X.action W ((X.action.action.map β).toFunctor.obj x))) w w₀
  rw [hw, hw₀, singleObjSectionLabel_one] at he
  rw [ha]
  refine he.trans (Eq.trans (congrArg ConnectedComponents.mk (stackPoints_ofObj_eq_of_iso
    (Y := X.toStackOver.X) ?_ t)) (hx t))
  apply sliceExtension_mk_iso
  have castIso : ∀ {C D : Cat.{0,1}} (h : C = D) {a b : C}, (a ≅ b) →
      ((cast (congrArg (fun E : Cat.{0,1} => ↥E) h) a : D) ≅
        cast (congrArg (fun E : Cat.{0,1} => ↥E) h) b) := by
    intro C D h a b i
    subst D
    exact i
  exact castIso (coherentAction_obj_eq X.action _) ((Cat.Hom.toNatIso
    (X.action.action.mapId (AObj U))).app x)

end HodgeAtoms

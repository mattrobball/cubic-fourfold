module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public import Mathlib.CategoryTheory.Monoidal.Mod
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapCoherentAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapStrictSliceAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.restrictMarkedMapStrictSliceAction
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.restrictMarkedMapCoherentAction
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act.api
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.ofModObj
public import HodgeAtoms.Nodes.Concepts.torus_postcomp_preserves_fibre_degree.target_action_first_projection
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction
public import HodgeAtoms.Nodes.def.stack_layer.coherent_action_morphism.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import all HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapCoherentAction
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapStrictSliceAction
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.restrictMarkedMapStrictSliceAction
import all HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.restrictMarkedMapCoherentAction
import all HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act
import all HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.ofModObj
import all HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction
import all HodgeAtoms.Nodes.def.stack_layer.coherent_action_morphism
import all HodgeAtoms.Nodes.def.stack_layer.coherent_action_morphism.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import all HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act.api
import all TauCeti.CategoryTheory.Grothendieck.SingleObj

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms HodgeAtoms.Stack
open CategoryTheory Opposite Limits
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z r u₂ v₂

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- Under scalar restriction along a group homomorphism, the two induced target presheaf
actions act by the same automorphism. -/
lemma TargetPresheafAction.ofModObj_act_scalarRestriction_hom {S : Scheme.{u}}
    (T T' : Grp (Over S)) (ρ : T' ⟶ T) (Y : Over S)
    [ModObj T.X Y] :
    letI : ModObj T'.X Y := Mod.scalarRestriction ρ.hom.hom Y
    ∀ (U : Over S) (g : (yonedaGrp.obj T').obj (op U)),
      ((TargetPresheafAction.ofModObj T' Y).act U g).hom =
        ((TargetPresheafAction.ofModObj T Y).act U
          ((yonedaGrp.map ρ).app (op U) g)).hom := by
  letI : ModObj T'.X Y := Mod.scalarRestriction ρ.hom.hom Y
  intro U g
  apply pullback.hom_ext
  · let P : Over S := Over.mk (pullback.snd Y.hom U.hom ≫ U.hom)
    let q : P ⟶ U := Over.homMk (pullback.snd Y.hom U.hom)
    let y : P ⟶ Y := Over.homMk (pullback.fst Y.hom U.hom) pullback.condition
    have hg : (((yonedaGrp.map ρ).app (op U) g : (yonedaGrp.obj T).obj (op U)) : U ⟶ T.X) =
        (g : U ⟶ T'.X) ≫ ρ.hom.hom := by
      rw [yonedaGrp_map_app]
      change (IsMonHom.monoidHom ρ.hom.hom U) g = g ≫ ρ.hom.hom
      rw [IsMonHom.monoidHom_apply]
    rw [ofModObj_act_fst T' Y U (g : U ⟶ T'.X)]
    rw [ofModObj_act_fst T Y U (((yonedaGrp.map ρ).app (op U) g : (yonedaGrp.obj T).obj (op U)) : U ⟶ T.X)]
    rw [hg]
    change ((q ≫ (g : U ⟶ T'.X)) • y).left =
      ((q ≫ ((g : U ⟶ T'.X) ≫ ρ.hom.hom)) • y).left
    apply congrArg Over.Hom.left
    simp only [Hom.smul_def, Mod.scalarRestriction_smul]
    rw [← Category.assoc]
    congr 1
    ext; simp [q]
  · simp [TargetPresheafAction.act_snd]

lemma markedMapPostcompAct_ofModObj_scalarRestriction {S : Scheme.{u}}
    (T T' : Grp (Over S)) (ρ : T' ⟶ T) (Y : Over S)
    [ModObj T.X Y] (n : ℕ) :
    letI : ModObj T'.X Y := Mod.scalarRestriction ρ.hom.hom Y
    ∀ (U : Over S) (g : (yonedaGrp.obj T').obj (op U)),
      markedMapPostcompAct (TargetPresheafAction.ofModObj T' Y) n U g =
        markedMapPostcompAct (TargetPresheafAction.ofModObj T Y) n U
          ((yonedaGrp.map ρ).app (op U) g) := by
  letI : ModObj T'.X Y := Mod.scalarRestriction ρ.hom.hom Y
  intro U g
  unfold markedMapPostcompAct
  have h := TargetPresheafAction.ofModObj_act_scalarRestriction_hom T T' ρ Y U g
  simp only [h]


lemma markedMapPostcompAct_eq_of_hom {S : Scheme.{u}} {Y : Over S}
    (G H : (Over S)ᵒᵖ ⥤ GrpCat.{r})
    (A_G : TargetPresheafAction Y.hom G) (A_H : TargetPresheafAction Y.hom H) (n : ℕ)
    (U : Over S) (g : H.obj (op U)) (g' : G.obj (op U))
    (h : (A_H.act U g).hom = (A_G.act U g').hom) :
    markedMapPostcompAct A_H n U g = markedMapPostcompAct A_G n U g' := by
  unfold markedMapPostcompAct
  simp only [h]

lemma markedMapActPull_of_hom {S : Scheme.{u}} {Y : Over S}
    (G H : (Over S)ᵒᵖ ⥤ GrpCat.{r}) (ρ : H ⟶ G)
    (A_G : TargetPresheafAction Y.hom G) (A_H : TargetPresheafAction Y.hom H) (n : ℕ)
    (hact : ∀ (U : Over S) (g : H.obj (op U)),
      (A_H.act U g).hom = (A_G.act U (ρ.app (op U) g)).hom)
    {a b : Grothendieck (H ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)}
    (f : a ⟶ b) :
    markedMapActPull A_H n f =
      markedMapActPull A_G n
        ((Grothendieck.map (Functor.whiskerRight ρ
          (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map f) := by
  rw [markedMapActPull_eq, markedMapActPull_eq]
  have hfib := CategoryTheory.Functor.singleObjFiber_map_whiskerRight
    (F := H) (F' := G) (G := 𝟭 (Over S)ᵒᵖ) (φ := ρ) f
  rw [hfib]
  rw [markedMapPostcompAct_eq_of_hom G H A_G A_H n (b.base.unop) (H.singleObjFiber f)
    ((ConcreteCategory.hom (ρ.app b.base)) (H.singleObjFiber f)) (hact (b.base.unop) (H.singleObjFiber f))]
  rfl


lemma markedMapActPull_ofModObj_scalarRestriction {S : Scheme.{u}}
    (T T' : Grp (Over S)) (ρ : T' ⟶ T) (Y : Over S)
    [ModObj T.X Y] (n : ℕ) :
    letI : ModObj T'.X Y := Mod.scalarRestriction ρ.hom.hom Y
    ∀ {a b : Grothendieck (yonedaGrp.obj T' ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)}
      (f : a ⟶ b),
      markedMapActPull (TargetPresheafAction.ofModObj T' Y) n f =
        markedMapActPull (TargetPresheafAction.ofModObj T Y) n
          ((Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
            (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map f) := by
  letI : ModObj T'.X Y := Mod.scalarRestriction ρ.hom.hom Y
  intro a b f
  exact markedMapActPull_of_hom (yonedaGrp.obj T) (yonedaGrp.obj T') (yonedaGrp.map ρ)
    (TargetPresheafAction.ofModObj T Y) (TargetPresheafAction.ofModObj T' Y) n
    (fun U g => TargetPresheafAction.ofModObj_act_scalarRestriction_hom T T' ρ Y U g) f


lemma degreeStableMapProperty_markedActionPact_closed
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T)
    [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let A := TargetPresheafAction.ofModObj T Y.over
    let P_act : (markedMapActionPseudofunctor A n).ObjectProperty :=
      { prop := fun a => (degreeStableMapProperty Y n β).prop { as := a.as.base } }
    P_act.IsClosedUnderMapObj := by
  letI := degreeStableMapProperty_isClosed Y n β
  let A := TargetPresheafAction.ofModObj T Y.over
  let P_act : (markedMapActionPseudofunctor A n).ObjectProperty :=
    { prop := fun a => (degreeStableMapProperty Y n β).prop { as := a.as.base } }
  have hP : ∀ (U : Over (Spec (CommRingCat.of ℂ)))
      (g : (yonedaGrp.obj T).obj (op U))
      (X : MarkedMapObject Y.structureMap U.hom n),
      (degreeStableMapProperty Y n β).prop ⟨op U⟩ X →
      (degreeStableMapProperty Y n β).prop ⟨op U⟩
        ((markedMapPostcompAct A n U g).obj X) := by
    intro U g X hX
    exact degreeStableMapProperty_intro (Y := Y) (n := n) (β := β)
      (torus_postcomp_preserves_degree Y T hT n β U g X
        (degreeStableMapProperty_degree (Y := Y) (n := n) (β := β) hX))
      ((isStableMap_postcomp_iff X.of.obj (A.act U g).hom (A.act_snd U g)).2
        (degreeStableMapProperty_stable (Y := Y) (n := n) (β := β) hX))
  exact
    { map_obj := fun {a b} X hX f => by
        have h1 : (degreeStableMapProperty Y n β).prop ⟨b.as.base⟩
            ((markedMapPull Y.structureMap n f.as.base.unop).obj X) :=
          Pseudofunctor.ObjectProperty.IsClosedUnderMapObj.map_obj
            (degreeStableMapProperty Y n β) hX f.as.base.toLoc
        exact hP b.as.base.unop ((yonedaGrp.obj T).singleObjFiber f.as) _ h1 }

end HodgeAtoms


namespace HodgeAtoms

theorem restrictActionObjEq_YX {S : Scheme.{u}} {G : Grp (Over S)}
    (Y : FppfSliceStack S) (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val) (U : Over S) :
    (B.action.obj ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)⟩ : Type (u + 1)) =
      (Y.val.obj ⟨op U⟩ : Type (u + 1)) :=
  congrArg (fun P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} =>
    (P.obj ⟨op U⟩ : Type (u + 1))) B.restrict

theorem coherentActionSliceApp_total_obj_YX {S : Scheme.{u}} {G : Grp (Over S)}
    (Y : FppfSliceStack S)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val) (V : Scheme.{u})
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice Y.val Y.property.1 Y.property.2)).X.toSchPseudofunctor.obj ⟨op V⟩) :
    let pr := groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice Y.val Y.property.1 Y.property.2)
    let y := (Pseudofunctor.CoGrothendieck.ι (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor V).obj
      ((pr.app ⟨op V⟩).toFunctor.obj z)
    let zY := (sliceExtensionTotalComparison Y.val).obj y
    let t := sliceExtensionActionGroupPoint Y.property.1 Y.property.2 V z
    let q := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op zY.base)
    ∃ b : B.action.obj ⟨q⟩, HEq b zY.fiber ∧
      (sliceExtensionTotalComparison Y.val).obj
        ((Pseudofunctor.CoGrothendieck.ι (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor V).obj
          ((coherentActionSliceApp Y.property.1 Y.property.2 B ⟨op V⟩).obj z)) =
        (⟨zY.base, cast (restrictActionObjEq_YX Y B zY.base)
          ((B.action.map ⟨(⟨𝟙 _, t⟩ : q ⟶ q)⟩).toFunctor.obj b)⟩ : Y.val.CoGrothendieck) := by
  obtain ⟨Yv, hGY, hSY⟩ := Y
  obtain ⟨Bact, hB⟩ := B
  cases hB
  exact coherentActionSliceApp_total_obj hGY hSY ⟨op V⟩ z

end HodgeAtoms

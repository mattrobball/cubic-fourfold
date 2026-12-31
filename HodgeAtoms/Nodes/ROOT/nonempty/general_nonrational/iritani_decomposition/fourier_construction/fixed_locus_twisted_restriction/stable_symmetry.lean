module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.ofModObj
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.stage_symmetries

public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

theorem stableMapFixed_of_symmetry
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    (hT : IsSplitTorusOver T) (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    ∀ (U : Over S) (x : X.stack.val.obj ⟨op U⟩) (i : TorusReparametrizations T),
    (∀ (W : Over S) (π : W ⟶ U) (g : i.presheaf.obj (op W)),
      let G := (markedMapPull Y.over.hom n π).obj x.obj
      ∃ e : G.of.obj.curve ≅ G.of.obj.curve,
        e.hom.hom ≫ G.of.obj.map = G.of.obj.map ≫
          ((TargetPresheafAction.ofModObj T Y.over).act W ((i.overTarget.app (op W)).hom g)).hom) →
    (HomotopyFixedFiber.evaluateToFiber i.overTarget X.action U).essImage x := by
  intro X U x i h
  apply torusFixedStage_of_symmetries X.stack X.isDM.1 X.isDM.2.1 X.action i U x
  intro W π g y
  let G := (markedMapPull Y.over.hom n π).obj x.obj
  let A := TargetPresheafAction.ofModObj T Y.over
  let s := (i.overTarget.app (op W)).hom g
  obtain ⟨e,he⟩ := h W π g
  let F := markedMapPostcompAct A n W s
  let v : F.obj G ⟶ G := (Core.isoMk (ObjectProperty.isoMk _ (PrestableMap.isoMk (F := (F.obj G).of.obj) (G := G.of.obj) e he))).hom
  let d := F.map ((markedMapPullId Y.structureMap n W).hom.app G) ≫ v
  let b := singleObjSectionLabel (P := yonedaGrp.obj T) (op W) s
  let q := (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op W)
  let ρ := yonedaGrp.map (𝟙 T)
  let b' := (Grothendieck.map
    (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map b
  let P := yonedaGrp.obj T
  have hb : P.singleObjFiber b' = s := by
    have hh := CategoryTheory.Functor.singleObjFiber_map_whiskerRight
      (F := P) (F' := P) (𝟭 (Over S)ᵒᵖ) (show (𝟭 (Over S)ᵒᵖ) ⋙ P ⟶ P from ρ) b
    refine hh.trans ?_
    change (ρ.app q.base).hom ((𝟭 (Over S)ᵒᵖ ⋙ P).singleObjFiber b) = s
    rw [show ρ = 𝟙 P from yonedaGrp.map_id _, CategoryTheory.Functor.singleObjFiber_def]
    rfl
  have d' : (markedMapPostcompAct A n W (P.singleObjFiber b')).obj
      ((markedMapPull Y.structureMap n (𝟙 W)).obj G) ⟶ G := by
    rw [hb]
    exact d
  let a : (X.action.action.map b.toLoc).toFunctor.obj y ⟶ y := ObjectProperty.homMk d'
  refine ⟨⟨b, a⟩, ?_⟩
  change b = 𝟙 q ≫ b ≫ 𝟙 q
  exact ((Category.id_comp (b ≫ 𝟙 q)).trans (Category.comp_id b)).symm
end HodgeAtoms

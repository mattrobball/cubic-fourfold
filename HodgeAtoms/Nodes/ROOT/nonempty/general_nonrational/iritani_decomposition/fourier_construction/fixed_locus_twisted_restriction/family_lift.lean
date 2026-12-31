module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.ofModObj

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the coherent fixing of a stable-map component over any test scheme.
The resulting source automorphism preserves the markings and intertwines the
actual family map with the given target action. -/
theorem bigJFixed_family_lift (r : ℕ) (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T(r)) [ModObj T(r).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let X := stableMapEquivariantChowStack Y T(r) hT n β (𝟙 T(r))
    ∀ {L : StackOver S} {ev : StackOver.Hom L X.toStackOver}
      {c : ConnectedComponents (StackPoints L.X)} (I : FixedComponentLocalizationInclusion X ev c)
      (U : Over S) (x : I.stack.val.obj ⟨op U⟩) (g : U ⟶ T(r).X),
    let q := (yonedaGrp.obj T(r)).singleObjSection.toFunctor.obj (op U)
    let f := ((I.equivariant.app ⟨q⟩).toFunctor.obj x).obj
    let F := f.of.obj
    ∃ e : F.curve ≅ F.curve,
      (∀ i, F.curve.marking i ≫ e.hom.hom = F.curve.marking i) ∧
      e.hom.hom ≫ F.map = F.map ≫ ((TargetPresheafAction.ofModObj T(r) Y.over).act U g).hom := by
  intro X L ev c I U x g q f F
  let b : q ⟶ q := ⟨𝟙 _, g⟩
  let α := I.equivariant
  let y := (α.app ⟨q⟩).toFunctor.obj x
  let a : (X.action.action.map b.toLoc).toFunctor.obj y ⟶ y :=
    (α.naturality b.toLoc).inv.toNatTrans.app x ≫
      (α.app ⟨q⟩).toFunctor.map ((I.stack.val.mapId ⟨op U⟩).hom.toNatTrans.app x)
  let A := TargetPresheafAction.ofModObj T(r) Y.over
  let G := yonedaGrp.obj T(r)
  let ρ := yonedaGrp.map (𝟙 T(r))
  let b' := (Grothendieck.map
    (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map b
  have hb : G.singleObjFiber b' = g := by
    have h := CategoryTheory.Functor.singleObjFiber_map_whiskerRight
      (F := G) (F' := G) (𝟭 (Over S)ᵒᵖ) (show (𝟭 (Over S)ᵒᵖ) ⋙ G ⟶ G from ρ) b
    refine h.trans ?_
    change (ρ.app q.base).hom ((𝟭 (Over S)ᵒᵖ ⋙ G).singleObjFiber b) = g
    rw [show ρ = 𝟙 G from yonedaGrp.map_id _, CategoryTheory.Functor.singleObjFiber_def]
    rfl
  have d : (markedMapPostcompAct A n U (G.singleObjFiber b')).obj
      ((Stack.markedMapPull Y.structureMap n (𝟙 U)).obj f) ⟶ f := a.hom
  rw [hb] at d
  let u := (Stack.markedMapPullId Y.structureMap n U).inv.app f
  let v : (markedMapPostcompAct A n U g).obj f ⟶ f := (markedMapPostcompAct A n U g).map u ≫ d
  let e₀ := PrestableMap.toCurve.mapIso ((ObjectProperty.ι _).mapIso v.iso)
  let e : F.curve ≅ F.curve := e₀
  exact ⟨e, e.hom.marking_comp_hom, v.iso.hom.hom.hom_comp_map⟩

end HodgeAtoms

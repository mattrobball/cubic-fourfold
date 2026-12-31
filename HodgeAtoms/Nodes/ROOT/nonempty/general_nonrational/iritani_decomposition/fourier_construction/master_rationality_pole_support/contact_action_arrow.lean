module

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)

set_option backward.isDefEq.respectTransparency false in
/-- An arrow between unit-labelled degree-component objects gives an isomorphism
of marked maps after base change and postcomposition by the indicated torus. -/
theorem stableMapAction_arrow (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T) :
    let X := stableMapEquivariantChowStack Y T hT n β ρ
    let R := actionSectionFunctor X.action X.stack.property.1
    ∀ z w : X.stack.val.CoGrothendieck, (R.obj (op z) ⟶ R.obj (op w)) →
      ∃ (a : w.base ⟶ z.base) (g : (yonedaGrp.obj T).obj (op w.base)),
        Nonempty (((markedMapPull Y.over.hom n a ⋙
          markedMapPostcompAct (TargetPresheafAction.ofModObj T Y.over) n w.base g).obj
            z.fiber.obj) ⟶ w.fiber.obj) := by
  intro X R z w f
  let G := yonedaGrp.obj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)))
  let J := G.singleObjSection.toFunctor
  let label (v : X.stack.val.CoGrothendieck) : X.action.action.Grothendieck :=
    ⟨J.obj (op v.base), v.fiber⟩
  have comp (v : X.stack.val.CoGrothendieck) : Nonempty (label v ≅ R.obj (op v)) := by
    obtain ⟨e, _⟩ := (nonempty_fiberIso_iff_actionSectionFunctor X.action X.stack.property.1
      (label v) v.base v.fiber rfl rfl).mp ⟨Iso.refl _⟩
    exact ⟨e⟩
  obtain ⟨i⟩ := comp z
  obtain ⟨j⟩ := comp w
  let b := i.hom ≫ f ≫ j.inv
  let H := Grothendieck.map
    (Functor.whiskerRight (yonedaGrp.map ρ) (forget₂ GrpCat MonCat ⋙ MonCat.toCat))
  exact ⟨b.base.base.unop, (yonedaGrp.obj T).singleObjFiber (H.map b.base), ⟨b.fiber.hom⟩⟩

end HodgeAtoms.Stack

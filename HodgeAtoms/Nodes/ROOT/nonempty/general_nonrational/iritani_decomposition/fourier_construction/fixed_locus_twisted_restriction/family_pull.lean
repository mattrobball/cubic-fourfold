module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_period
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_underlying
public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

set_option quotPrecheck false in
local notation "T(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a fixed object agrees with pullback of its underlying marked map. -/
theorem bigJFixed_family_pull (r : ℕ) (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T(r)) [ModObj T(r).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let X := stableMapEquivariantChowStack Y T(r) hT n β (𝟙 T(r))
    ∀ {L : StackOver S} {ev : StackOver.Hom L X.toStackOver}
      {c : ConnectedComponents (StackPoints L.X)} (I : FixedComponentLocalizationInclusion X ev c)
      {U V : Over S} (x : I.stack.val.obj ⟨op U⟩) (t : V ⟶ U),
    let q := fun W : Over S => (yonedaGrp.obj T(r)).singleObjSection.toFunctor.obj (op W)
    let f := ((I.equivariant.app ⟨q U⟩).toFunctor.obj x).obj
    let y := (I.stack.val.map t.op.toLoc).toFunctor.obj x
    let g := ((I.equivariant.app ⟨q V⟩).toFunctor.obj y).obj
    Nonempty (g ≅ (markedMapPull Y.over.hom n t).obj f) := by
  intro X L ev c I U V x t q
  let := degreeStableMapProperty_isClosed Y n β
  let B := trivialCoherentAction (yonedaGrp.obj T(r)) I.stack.val
  let J := (yonedaGrp.obj T(r)).singleObjSection.toFunctor.toPseudofunctor
  let y := (I.stack.val.map t.op.toLoc).toFunctor.obj x
  suffices ∀ (A : CoherentGroupPresheafAction (yonedaGrp.obj T(r)) X.stack.val)
      (a : B.action ⟶ A.action)
      (u : X.stack.val.obj ⟨op U⟩) (v : X.stack.val.obj ⟨op V⟩)
      (_ : HEq u ((a.app ⟨q U⟩).toFunctor.obj x))
      (_ : HEq v ((a.app ⟨q V⟩).toFunctor.obj y)),
      Nonempty (v.obj ≅ (markedMapPull Y.over.hom n t).obj u.obj) from
    this X.action I.equivariant _ _ HEq.rfl HEq.rfl
  intro A a u v hu hv
  let l : I.stack.val ⟶ X.stack.val := B.restrict ▸ A.restrict ▸ J.whiskerLeft a
  have hU : (l.app ⟨op U⟩).toFunctor.obj x = u :=
    coherentAction_restrict_obj T(r) B A a U x x HEq.rfl u hu
  have hV : (l.app ⟨op V⟩).toFunctor.obj y = v :=
    coherentAction_restrict_obj T(r) B A a V y y HEq.rfl v hv
  rw [← hU,← hV]
  let e := (Cat.Hom.toNatIso (l.naturality t.op.toLoc)).app x
  exact ⟨asIso e.hom.hom⟩
end HodgeAtoms

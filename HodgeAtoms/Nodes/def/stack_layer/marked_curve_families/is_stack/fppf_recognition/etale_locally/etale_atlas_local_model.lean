module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A scheme model of a base change of an algebraic space pulls an etale atlas back to
an etale surjective map of schemes. This is a comparison of actual cartesian squares,
not an assertion that an fppf covering admits an etale refinement. -/
@[blueprint "etale_atlas_local_model"]
theorem etaleAtlas_localModel {X : SchemePresheaf.{u}} {T A V P : Scheme.{u}}
    (π : X ⟶ yoneda.obj T) (q : yoneda.obj A ⟶ X) (hq : EtaleAtlas q)
    (r : A ⟶ T) (hr : q ≫ π = yoneda.map r)
    (g : V ⟶ T) (p : P ⟶ V) (b : yoneda.obj P ⟶ X)
    (hpb : IsPullback b (yoneda.map p) π (yoneda.map g)) :
    ∃ c : pullback r g ⟶ P,
      c ≫ p = pullback.snd r g ∧ Etale c ∧ Surjective c := by
  have hw : (yoneda.map (pullback.fst r g) ≫ q) ≫ π =
      yoneda.map (pullback.snd r g) ≫ yoneda.map g := by
    rw [Category.assoc, hr, ← yoneda.map_comp, ← yoneda.map_comp, pullback.condition]
  let l := hpb.lift (yoneda.map (pullback.fst r g) ≫ q)
    (yoneda.map (pullback.snd r g)) hw
  let c : pullback r g ⟶ P := yoneda.preimage l
  have hc : yoneda.map c = l := yoneda.map_preimage l
  have hc₁ : yoneda.map c ≫ b = yoneda.map (pullback.fst r g) ≫ q := by
    rw [hc]
    exact hpb.lift_fst _ _ _
  have hc₂ : yoneda.map c ≫ yoneda.map p = yoneda.map (pullback.snd r g) := by
    rw [hc]
    exact hpb.lift_snd _ _ _
  have hrect : IsPullback (yoneda.map (pullback.fst r g))
      (yoneda.map c ≫ yoneda.map p) (q ≫ π) (yoneda.map g) := by
    rw [hc₂, hr]
    exact (IsPullback.of_hasPullback r g).map yoneda
  have hsq : IsPullback (yoneda.map (pullback.fst r g)) (yoneda.map c) q b :=
    (hpb.paste_vert_iff hc₁.symm).mp hrect
  refine ⟨c, yoneda.map_injective ?_, hq.etale.property b _ c hsq,
    hq.surjective.property b _ c hsq⟩
  rw [yoneda.map_comp]
  exact hc₂

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.lift_principal

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open TauCeti.Stack.twoFiberProduct

namespace HodgeAtoms.Stack

universe u

/-- Compare two families over a common base after a change of source, using
a chart comparison for an explicit lift with compatible base projections. -/
theorem mixedPrincipalBaseIso {X B U Z : SchPseudofunctor.{u}} (m : X ⟶ B) (b : U ⟶ B)
    (p : Z ⟶ B) (f g : X ⟶ Z) (hf : Nonempty (f ≫ p ≅ m)) (hg : Nonempty (g ≫ p ≅ m))
    (τ : X ⟶ X) (hτ : τ ≫ m = m) :
    let z := fst.{u + 1, u} m b
    let r := snd.{u + 1, u} m b
    (∀ e : ((z ≫ τ) ≫ m) ≅ (r ≫ b),
      let L := lift.{u + 1, u} m b (z ≫ τ) r e
      (((L ≫ z ≫ f) ≫ p) ≅ ((z ≫ g) ≫ p)) → Nonempty ((L ≫ z ≫ f) ≅ z ≫ g)) →
    Nonempty (z ≫ g ≅ z ≫ (τ ≫ f)) := by
  intro z r compare
  obtain ⟨e, hl, -⟩ := mixedLiftPrincipal m b τ hτ
  let L := lift.{u + 1, u} m b (z ≫ τ) r e
  have hz : L ≫ z = z ≫ τ := hl
  let i : L ≫ z ≫ f ≅ z ≫ τ ≫ f :=
    (α_ L z f).symm ≪≫ eqToIso (congrArg (fun k => k ≫ f) hz) ≪≫ α_ z τ f
  obtain ⟨a⟩ := hf
  obtain ⟨d⟩ := hg
  let j : (τ ≫ f) ≫ p ≅ g ≫ p :=
    (α_ τ f p) ≪≫ Bicategory.whiskerLeftIso τ a ≪≫ eqToIso hτ ≪≫ d.symm
  let k : (L ≫ z ≫ f) ≫ p ≅ (z ≫ g) ≫ p :=
    Bicategory.whiskerRightIso i p ≪≫ (α_ z (τ ≫ f) p) ≪≫
      Bicategory.whiskerLeftIso z j ≪≫ (α_ z g p).symm
  obtain ⟨l⟩ := compare e k
  exact ⟨l.symm ≪≫ i⟩

end HodgeAtoms.Stack

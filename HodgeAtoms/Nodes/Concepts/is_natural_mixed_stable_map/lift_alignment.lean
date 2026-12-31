module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.twist

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open TauCeti.Stack.twoFiberProduct
open Pseudofunctor.CoGrothendieck (map ι)

namespace HodgeAtoms.Stack


/-- Pull a pointwise witness alignment to a chart along the explicit lift of
a change of source. Only the first projection affects the comparison. -/
theorem mixedPrincipalLiftAlignment {J B U C : SchPseudofunctor.{0}}
    (m : J ⟶ B) (b : U ⟶ B) (τ : J ⟶ J) (c₀ : J ⟶ C)
    {H : Type 1} [Category.{0} H] {F : LocallyDiscrete Hᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (R₀ : C.CoGrothendieck ⥤ F.CoGrothendieck) (t : H) :
    let c := Pseudofunctor.CoGrothendieck.map c₀
    let R := (c ⋙ R₀) ⋙ Pseudofunctor.CoGrothendieck.forget _
    let z₀ := fst.{1, 0} m b
    let z := Pseudofunctor.CoGrothendieck.map z₀
    ∀ (ρ σ : R ⟶ (Functor.const _).obj t),
      (∀ x, ∃ i : c.obj ((Pseudofunctor.CoGrothendieck.map τ).obj x) ≅ c.obj x,
        i.hom.base = 𝟙 x.base ∧ (R₀.map i.hom).base ≫ σ.app x =
          ρ.app ((Pseudofunctor.CoGrothendieck.map τ).obj x)) →
      ∀ e : ((z₀ ≫ τ) ≫ m) ≅ (snd.{1, 0} m b ≫ b),
      let L := lift.{1, 0} m b (z₀ ≫ τ) (snd.{1, 0} m b) e
      ∀ x, ∃ i : c.obj (z.obj ((Pseudofunctor.CoGrothendieck.map L).obj x)) ≅ c.obj (z.obj x),
        i.hom.base = 𝟙 x.base ∧ (R₀.map i.hom).base ≫ σ.app (z.obj x) =
          ρ.app (z.obj ((Pseudofunctor.CoGrothendieck.map L).obj x)) := by
  intro c R z₀ z ρ σ h e L x
  exact h (z.obj x)

end HodgeAtoms.Stack

module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor

/-- Strict commutation of the two projections and the sections supplies the pointwise pasting condition for specializing the fixing loop. -/
theorem bigJFixed_fixing_equality {Q W U P : SchPseudofunctor.{0}}
    (π : W ⟶ Q) (r : U ⟶ P) (l : W ⟶ U) (w : Q ⟶ P)
    (v : l ≫ r = π ≫ w)
    (s : Q ⟶ W) (t : P ⟶ U) (us : s ≫ π = 𝟙 Q) (ut : t ≫ r = 𝟙 P)
    (e : s ≫ l = w ≫ t) :
    ∀ V x, cellAt (eqToIso v).hom V (F(s,V).obj x) ≫ F(w,V).map (cellAt (eqToIso us).hom V x) =
      F(r,V).map (cellAt (eqToIso e).hom V x) ≫ cellAt (eqToIso ut).hom V (F(w,V).obj x) := by
  intro V x
  have ev : ∀ {A B : SchPseudofunctor.{0}} {a b : A ⟶ B} (h : a = b) (y : A.obj V),
      ∃ p, cellAt (eqToIso h).hom V y = eqToHom p := by
    intro A B a b h y
    subst b
    exact ⟨rfl,rfl⟩
  obtain ⟨_,hv⟩ := ev v (F(s,V).obj x)
  obtain ⟨_,hs⟩ := ev us x
  obtain ⟨_,he⟩ := ev e x
  obtain ⟨_,ht⟩ := ev ut (F(w,V).obj x)
  rw [hv,hs,he,ht]
  erw [eqToHom_map, eqToHom_map, eqToHom_trans, eqToHom_trans]
  rfl

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

public section

open CategoryTheory

namespace HodgeAtoms

/-- A coefficient selector defined by transposition transports through a
fully faithful change of presentation of the left adjoint. -/
theorem transportTransposeSelector
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {P : C ⥤ D} {R : D ⥤ C} (a : P ⊣ R)
    {Q : C ⥤ E} {S : E ⥤ C} (b : Q ⊣ S)
    (U : D ⥤ E) [U.Full] [U.Faithful] (e : P ⋙ U ≅ Q)
    {I : Type*} {X : C} (s : I → (P.obj X ⟶ P.obj X)) (t : I → (Q.obj X ⟶ Q.obj X))
    (h : ∀ i, U.map (s i) ≫ e.hom.app X = e.hom.app X ≫ t i)
    (r : R.obj (P.obj X) ⟶ X) :
    ∃ r' : S.obj (Q.obj X) ⟶ X, ∀ i,
      b.homEquiv _ _ (t i) ≫ r' = a.homEquiv _ _ (s i) ≫ r := by
  let T := S.obj (Q.obj X)
  let f : P.obj T ⟶ P.obj X :=
    U.preimage (e.hom.app T ≫ b.counit.app (Q.obj X) ≫ e.inv.app X)
  refine ⟨a.homEquiv _ _ f ≫ r, fun i => ?_⟩
  let g := b.homEquiv _ _ (t i)
  have hg : Q.map g ≫ b.counit.app (Q.obj X) = t i :=
    (b.homEquiv _ _).symm_apply_apply (t i)
  have hf : P.map g ≫ f = s i := by
    apply U.map_injective
    apply (cancel_mono (e.hom.app X)).mp
    have he : U.map (P.map g) ≫ e.hom.app T = e.hom.app X ≫ Q.map g :=
      e.hom.naturality g
    dsimp only [f]
    erw [U.map_comp, U.map_preimage, Category.assoc, Category.assoc, Category.assoc,
      Iso.inv_hom_id_app, Category.comp_id, reassoc_of% he, hg, h]
  rw [← Category.assoc, ← a.homEquiv_naturality_left, hf]

end HodgeAtoms

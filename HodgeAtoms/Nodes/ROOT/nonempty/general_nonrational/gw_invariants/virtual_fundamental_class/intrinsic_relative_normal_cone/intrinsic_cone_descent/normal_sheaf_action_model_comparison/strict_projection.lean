module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_projection

public section

open CategoryTheory
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Lift the projection isomorphism objectwise, then conjugate the total equivalence
to give strict commutation with the projection to the base stack. -/
theorem normalStrictSmallProjection {C B A : Type*} [Category* C] [Category* B] [Category* A]
    {G X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0, 1}}
    (hX : ∀ U : Cᵒᵖ, IsGroupoid (X.obj ⟨U⟩))
    (q : B ⥤ C) (E : X.CoGrothendieck ⥤ B) [E.IsEquivalence]
    (hE : E ⋙ q = Pseudofunctor.CoGrothendieck.forget X)
    (M : G.CoGrothendieck ⥤ A) [M.IsEquivalence] (Q : A ⥤ B)
    (hM : (M ⋙ Q) ⋙ q = Pseudofunctor.CoGrothendieck.forget G)
    (lift : ∀ (a : A) (b : B) (e : b ≅ Q.obj a),
      ∃ a' : A, ∃ h : Q.obj a' = b, ∃ j : a' ≅ a, Q.map j.hom = eqToHom h ≫ e.hom) :
    ∃ (π : G ⟶ X) (m : G.CoGrothendieck ≌ A), m.functor ⋙ Q = map π ⋙ E := by
  obtain ⟨π, ⟨i⟩⟩ := normalSmallProjection hX q E hE (M ⋙ Q) hM
  let P := map π ⋙ E
  choose a h j hj using fun x => lift (M.obj x) (P.obj x) (i.app x)
  let M' := M.copyObj a (fun x => (j x).symm)
  let k : M' ≅ M := (M.isoCopyObj a (fun x => (j x).symm)).symm
  have : M'.IsEquivalence := Functor.isEquivalence_of_iso k.symm
  refine ⟨π, M'.asEquivalence, Functor.ext h ?_⟩
  intro x y f
  change Q.map (M'.map f) = eqToHom (h x) ≫ P.map f ≫ eqToHom (h y).symm
  apply (cancel_mono (Q.map (j y).hom)).mp
  have nat : M'.map f ≫ (j y).hom = (j x).hom ≫ M.map f := k.hom.naturality f
  erw [← Q.map_comp, nat, Q.map_comp, hj x, hj y]
  have ni : P.map f ≫ i.hom.app y = i.hom.app x ≫ Q.map (M.map f) := i.hom.naturality f
  have square {a b u v t w : B} (ha : a = u) (hb : b = v)
      (l : u ⟶ t) (r : v ⟶ w) (f : u ⟶ v) (g : t ⟶ w) (hn : f ≫ r = l ≫ g) :
      (eqToHom ha ≫ l) ≫ g = (eqToHom ha ≫ f ≫ eqToHom hb.symm) ≫ eqToHom hb ≫ r := by
    subst a b
    simpa using hn.symm
  exact square (h x) (h y) (i.hom.app x) (i.hom.app y) (P.map f) (Q.map (M.map f)) ni

end HodgeAtoms.Stack

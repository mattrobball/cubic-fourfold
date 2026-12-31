module

public import Mathlib.AlgebraicGeometry.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.coordinate_equivalence

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Compare categories with a single regular-function coordinate over equivalent
categories of tests, keeping the projection to schemes strict. -/
theorem equivalence_of_section_coordinates_over {A B X Y : Type*}
    [Category* A] [Category* B] [Category* X] [Category* Y]
    (P : A ⥤ X) (Q : B ⥤ Y) [P.Faithful] [Q.Faithful]
    (T : X ⥤ Scheme.{0}) (U : Y ⥤ Scheme.{0})
    (E : X ⥤ Y) [E.IsEquivalence] (hE : E ⋙ U = T)
    (c : ∀ a, Γ(T.obj (P.obj a), ⊤)) (d : ∀ b, Γ(U.obj (Q.obj b), ⊤))
    (hc : ∀ {a a'} (f : P.obj a ⟶ P.obj a'),
      (T.map f).appTop (c a') = c a ↔ ∃ g : a ⟶ a', P.map g = f)
    (hd : ∀ {b b'} (f : Q.obj b ⟶ Q.obj b'),
      (U.map f).appTop (d b') = d b ↔ ∃ g : b ⟶ b', Q.map g = f)
    (ha : ∀ x (s : Γ(T.obj x, ⊤)), ∃ a, ∃ e : P.obj a = x,
      (T.map (eqToHom e)).appTop s = c a)
    (hb : ∀ y (s : Γ(U.obj y, ⊤)), ∃ b, ∃ e : Q.obj b = y,
      (U.map (eqToHom e)).appTop s = d b) :
    ∃ F : A ≌ B, F.functor ⋙ Q = P ⋙ E ∧
      ∀ a, ∃ e : U.obj (Q.obj (F.functor.obj a)) = T.obj (P.obj a),
        e ▸ d (F.functor.obj a) = c a := by
  subst T
  let R := U.op ⋙ Scheme.Γ ⋙ CategoryTheory.forget CommRingCat.{0}
  have hm : ∀ {a a'} (f : (P ⋙ E).obj a ⟶ (P ⋙ E).obj a'),
      R.map f.op (c a') = c a ↔ ∃ g : a ⟶ a', (P ⋙ E).map g = f := by
    intro a a' f
    obtain ⟨t, rfl⟩ := E.map_surjective f
    refine (hc t).trans ?_
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨g,rfl⟩
    · rintro ⟨g,hg⟩
      exact ⟨g, E.map_injective hg⟩
  have ho : ∀ y (s : R.obj (op y)), ∃ a, ∃ e : (P ⋙ E).obj a ≅ y,
      R.map e.hom.op s = c a := by
    intro y s
    let i := E.objObjPreimageIso y
    obtain ⟨a,e,he⟩ := ha _ ((U.map i.hom).appTop s)
    refine ⟨a, E.mapIso (eqToIso e) ≪≫ i, ?_⟩
    change (U.map (E.map (eqToHom e) ≫ i.hom)).appTop s = c a
    rw [U.map_comp, Scheme.Hom.comp_appTop]
    exact he
  obtain ⟨F,h,hh⟩ := equivalence_of_section_coordinates (P ⋙ E) Q R c d hm hd ho hb
  refine ⟨F,h,fun a => ?_⟩
  have k := hh a
  let e : Q.obj (F.functor.obj a) = E.obj (P.obj a) := congrArg (fun G => G.obj a) h
  refine ⟨congrArg U.obj e, ?_⟩
  have aux : ∀ {x y : Y} (p : x = y) (s : Γ(U.obj y, ⊤)),
      (congrArg U.obj p) ▸ (U.map (eqToHom p)).appTop s = s := by
    intro x y p s
    subst y
    rw [eqToHom_refl, U.map_id]
    rfl
  exact (congrArg (fun z : Γ(U.obj (Q.obj (F.functor.obj a)), ⊤) =>
    (congrArg U.obj e) ▸ z) k.symm).trans (aux e (c a))

end HodgeAtoms.Stack

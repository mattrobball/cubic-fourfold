module
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.NatIso

public section
open CategoryTheory

namespace HodgeAtoms.Stack.CotangentLocal

theorem chartForwardZeroFactor {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (P : C ⥤ D) (S : D ⥤ C) (hs : S ⋙ P = 𝟭 D)
    (F G : D ⥤ E) (a : ∀ x, F.obj (P.obj x) ≅ G.obj (P.obj x))
    (hn : ∀ {x y : C} (f : x ⟶ y),
      F.map (P.map f) ≫ (a y).hom = (a x).hom ≫ G.map (P.map f))
    (hf : ∀ x y : C, P.obj x = P.obj y → HEq (a x) (a y)) :
    ∃ δ : F ≅ G, ∀ x, δ.app (P.obj x) = a x := by
  have make (Q : D ⥤ D) (h : Q = 𝟭 D)
      (b : ∀ y, F.obj (Q.obj y) ≅ G.obj (Q.obj y))
      (hb : ∀ {y z} (f : y ⟶ z),
        F.map (Q.map f) ≫ (b z).hom = (b y).hom ≫ G.map (Q.map f)) :
      ∃ δ : F ≅ G, ∀ y, HEq (δ.app y) (b y) := by
    subst Q
    exact ⟨NatIso.ofComponents b (fun f => hb f), fun _ => HEq.rfl⟩
  obtain ⟨δ, hδ⟩ := make (S ⋙ P) hs (fun y => a (S.obj y)) (fun f => hn (S.map f))
  exact ⟨δ, fun x => eq_of_heq ((hδ (P.obj x)).trans
    (hf _ x (congrArg (fun Q : D ⥤ D => Q.obj (P.obj x)) hs)))⟩

end HodgeAtoms.Stack.CotangentLocal

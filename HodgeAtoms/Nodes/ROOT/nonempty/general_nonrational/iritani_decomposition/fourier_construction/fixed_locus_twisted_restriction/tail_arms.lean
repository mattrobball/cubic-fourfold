module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Iso

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- The seed and the arms as one family. Let a map `f₀` from an object `A₀` to the last member of
a family `W` and maps `f j` from objects `A j` to the other members be given. Then there are one
family `Z` with isomorphisms to `A₀` at the last place and to `A j` at the other places, and maps
`w` from `Z` to `W` that are `f₀` and `f j` through these isomorphisms. Under a functor `G`, squares
of `f₀` and of the `f j` with isomorphisms out of `G(A₀)` and `G(A j)` give isomorphisms out of
all `G(Z j)` and the same squares for all `w j`. -/
theorem bigJFixed_tail_arms {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D) {n : ℕ}
    {A₀ : C} {A : Fin n → C} {W : Fin (n+1) → C} (f₀ : A₀ ⟶ W (Fin.last n))
    (f : ∀ j : Fin n, A j ⟶ W j.castSucc) :
    ∃ (Z : Fin (n+1) → C) (z₀ : Z (Fin.last n) ≅ A₀) (z : ∀ j : Fin n, Z j.castSucc ≅ A j)
      (w : ∀ j, Z j ⟶ W j),
      w (Fin.last n) = z₀.hom ≫ f₀ ∧ (∀ j : Fin n, w j.castSucc = (z j).hom ≫ f j) ∧
      ∀ {Fs V : Fin (n+1) → D} (T : ∀ j, G.obj (W j) ⟶ V j) (S : ∀ j, Fs j ⟶ V j)
        (ρ₀ : G.obj A₀ ≅ Fs (Fin.last n)) (ρ : ∀ j : Fin n, G.obj (A j) ≅ Fs j.castSucc),
        G.map f₀ ≫ T (Fin.last n) = ρ₀.hom ≫ S (Fin.last n) →
        (∀ j : Fin n, G.map (f j) ≫ T j.castSucc = (ρ j).hom ≫ S j.castSucc) →
        ∃ ra : ∀ j, G.obj (Z j) ≅ Fs j, ∀ j, G.map (w j) ≫ T j = (ra j).hom ≫ S j := by
  obtain ⟨Z,h₀,hj⟩ : ∃ Z : Fin (n+1) → C, Z (Fin.last n) = A₀ ∧ ∀ j : Fin n, Z j.castSucc = A j :=
    ⟨Fin.lastCases A₀ A,Fin.lastCases_last,fun j => Fin.lastCases_castSucc j⟩
  refine ⟨Z,eqToIso h₀,fun j => eqToIso (hj j),
    Fin.lastCases (eqToHom h₀ ≫ f₀) (fun j => eqToHom (hj j) ≫ f j),
    Fin.lastCases_last,fun j => Fin.lastCases_castSucc j,?_⟩
  intro Fs V T S ρ₀ ρ e₀ e
  refine ⟨Fin.lastCases (G.mapIso (eqToIso h₀) ≪≫ ρ₀) (fun j => G.mapIso (eqToIso (hj j)) ≪≫ ρ j),
    ?_⟩
  refine Fin.lastCases ?_ fun j => ?_
  · simp only [Fin.lastCases_last, Functor.map_comp, Category.assoc, e₀, Iso.trans_hom,
      Functor.mapIso_hom, eqToIso.hom]
  · simp only [Fin.lastCases_castSucc, Functor.map_comp, Category.assoc, e j, Iso.trans_hom,
      Functor.mapIso_hom, eqToIso.hom]

end HodgeAtoms.Stack

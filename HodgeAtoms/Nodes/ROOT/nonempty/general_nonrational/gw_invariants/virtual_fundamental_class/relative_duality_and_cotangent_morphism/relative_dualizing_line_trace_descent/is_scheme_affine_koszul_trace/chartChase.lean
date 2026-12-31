module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.NatIso
import Mathlib.Tactic.CategoryTheory.Reassoc

public section

open CategoryTheory

namespace HodgeAtoms

/-- The trace equation has exactly one solution. -/
theorem existsUnique_chase {X : Type*} [Category* X] {S N Q T V : X} (n : S ⟶ N) (m : Q ⟶ N)
    (w : S ⟶ V) (p : T ⟶ V) (_ : IsIso n) (hm : IsIso m) (_ : IsIso p) :
    ∃! τ : Q ⟶ T, n ≫ inv m ≫ τ ≫ p = w := by
  refine ⟨m ≫ inv n ≫ w ≫ inv p, by simp, fun τ h => ?_⟩
  subst h
  simp

/-- The trace equation for maps on a chart is carried to a smaller chart by the comparisons of its
pieces. -/
theorem trace_chase_local {X X' P : Type*} [Category* X] [Category* X'] [Category* P]
    {La : P ⥤ X} {Lj : X ⥤ X'} {La' : P ⥤ X'} (c : La ⋙ Lj ≅ La')
    {S N V : X} {S' N' V' : X'} {Q T : P}
    {n : S ⟶ N} {m : La.obj Q ⟶ N} (hm₀ : IsIso m) {τ : La.obj Q ⟶ La.obj T}
    {τ' : La'.obj Q ⟶ La'.obj T} {p : La.obj T ⟶ V} {w : S ⟶ V}
    {n' : S' ⟶ N'} {m' : La'.obj Q ⟶ N'} {p' : La'.obj T ⟶ V'} {w' : S' ⟶ V'}
    {s : Lj.obj S ⟶ S'} {θ : Lj.obj N ⟶ N'} {v : Lj.obj V ⟶ V'} (hs : IsIso s) (hθ : IsIso θ)
    (h : n ≫ inv m ≫ τ ≫ p = w) (hτ : Lj.map τ ≫ c.hom.app T = c.hom.app Q ≫ τ')
    (h1 : Lj.map m ≫ θ = c.hom.app Q ≫ m') (h2 : Lj.map p ≫ v = c.hom.app T ≫ p')
    (h3 : Lj.map n ≫ θ = s ≫ n') (h4 : Lj.map w ≫ v = s ≫ w') :
    ∃ _ : IsIso m', n' ≫ inv m' ≫ τ' ≫ p' = w' := by
  have e : m' = c.inv.app Q ≫ Lj.map m ≫ θ := by
    rw [h1, ← Category.assoc, Iso.inv_hom_id_app]; exact (Category.id_comp _).symm
  have hm : IsIso m' := by rw [e]; exact IsIso.comp_isIso
  refine ⟨hm, ?_⟩
  have h5 : θ ≫ inv m' = Lj.map (inv m) ≫ c.hom.app Q := by
    rw [IsIso.comp_inv_eq, Category.assoc, ← h1, ← Category.assoc, ← Lj.map_comp,
      IsIso.inv_hom_id, Lj.map_id]
    exact (Category.id_comp _).symm
  rw [← cancel_epi s, ← h4, ← h, ← reassoc_of% h3, reassoc_of% h5, ← reassoc_of% hτ, ← h2]
  simp only [Functor.map_comp, Category.assoc]

end HodgeAtoms

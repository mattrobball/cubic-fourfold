module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trace_retract
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public section

open CategoryTheory
namespace HodgeAtoms.Stack

open Preadditive

/-- A global separating relative retract commutes after restriction with
the absolute projector on the chart, even if the latter is only local. -/
theorem bigJFixed_chart_projector {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (L : C ⥤ D) [L.Additive]
    {A B X : C} (Q : Retract B A) (d : A ⟶ A)
    (hi : Q.i ≫ d = 0) (hr : d ≫ Q.r = 0) (ht : IsIso (d + Q.r ≫ Q.i))
    (a : X ⟶ A) (t : X ⟶ X) (ha : t ≫ a = a ≫ d)
    {A' B' X' Y : D} (e : A' ≅ L.obj A) (f : B' ≅ L.obj B) (u : X' ≅ L.obj X)
    (o : X' ⟶ A') (ho : o ≫ e.hom = u.hom ≫ L.map a)
    (P : Retract Y X') (v : X' ⟶ X') (hv : v ≫ u.hom = u.hom ≫ L.map t)
    (h₁ : P.i ≫ v = 0) (h₂ : v ≫ P.r = 0) (h₃ : IsIso (v + P.r ≫ P.i)) :
    ∃ R : Retract B' A', R.r = e.hom ≫ L.map Q.r ≫ f.inv ∧
      o ≫ R.r ≫ R.i = P.r ≫ P.i ≫ o := by
  let b := e.hom ≫ L.map d ≫ e.inv
  have hb : b ≫ e.hom = e.hom ≫ L.map d := by simp [b]
  obtain ⟨R,hR,hi',hr',ht'⟩ := bigJFixed_trace_retract L Q.r Q.i Q.retract (d + 𝟙 A)
    (by rw [add_comp, hr, Category.id_comp, zero_add])
    (by rw [comp_add, hi, Category.comp_id, zero_add])
    (by rw [add_sub_cancel_right]; exact ht) e f (b + 𝟙 A')
    (by rw [add_comp, hb, Category.id_comp, L.map_add, L.map_id, comp_add, Category.comp_id])
  rw [add_sub_cancel_right] at hi' hr' ht'
  refine ⟨R,hR,bigJFixed_projector_compatibility P R v b h₁ h₂ hi' hr' h₃ ht' o ?_⟩
  apply (cancel_mono e.hom).mp
  rw [Category.assoc, ho, ← Category.assoc, hv, Category.assoc, ← L.map_comp, ha,
    L.map_comp, Category.assoc o, hb, ← Category.assoc o, ho, Category.assoc]
end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Abelian.Refinements

public section

open CategoryTheory Limits

universe u v

namespace HodgeAtoms.Stack

/-- In degree minus one the ordinary fiber is the kernel of the
ordinary boundary composite. The relative comparison and change of
base detect this kernel without comparing the two boundary targets. -/
theorem verticalFiberComparisonIso {C : Type u} [Category.{v} C] [Abelian C]
    {F G E D L M R T P : C}
    {q : F ⟶ G} {i : F ⟶ E} {j : G ⟶ D} {u : E ⟶ D}
    {r : E ⟶ R} {s : D ⟶ T} {a : L ⟶ R} {b : M ⟶ T} {t : R ⟶ P}
    {v : L ⟶ M} {m : R ⟶ T} {ψ : G ⟶ M}
    (hi : Mono i) (hj : Mono j) (hu : IsIso u) (hv : Epi v) (hm : Mono m)
    (z : i ≫ r ≫ t = 0) (ex : (ShortComplex.mk i (r ≫ t) z).Exact)
    (zero : a ≫ t = 0) (comm : q ≫ j = i ≫ u)
    (rel : u ≫ s = r ≫ m) (base : v ≫ b = a ≫ m) (mix : ψ ≫ b = j ≫ s) :
    IsIso q := by
  have h : Mono (q ≫ j) := by rw [comm]; infer_instance
  have : Mono q := mono_of_mono q j
  have : Epi q := by
    apply (epi_iff_surjective_up_to_refinements q).mpr
    intro A x
    obtain ⟨B, π, hπ, y, hy⟩ := (epi_iff_surjective_up_to_refinements v).mp hv (x ≫ ψ)
    let e := π ≫ x ≫ j ≫ inv u
    have he : e ≫ r = y ≫ a := by
      apply (cancel_mono m).mp
      simp only [e, Category.assoc, ← rel, IsIso.inv_hom_id_assoc, ← base,
        ← Category.assoc y v, ← hy, mix, Category.assoc]
    have hz : e ≫ r ≫ t = 0 := by rw [← Category.assoc, he, Category.assoc, zero, comp_zero]
    obtain ⟨B', σ, hσ, w, hw⟩ := ex.exact_up_to_refinements e hz
    refine ⟨B', σ ≫ π, inferInstance, w, ?_⟩
    change σ ≫ e = w ≫ i at hw
    apply (cancel_mono j).mp
    rw [Category.assoc w, comm, ← Category.assoc w, ← hw]
    simp [e]
  exact isIso_of_mono_of_epi _

end HodgeAtoms.Stack

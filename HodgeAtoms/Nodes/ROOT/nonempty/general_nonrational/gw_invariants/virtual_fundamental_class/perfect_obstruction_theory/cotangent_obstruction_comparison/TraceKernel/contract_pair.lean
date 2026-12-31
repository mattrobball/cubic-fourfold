module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_monoidal_trace_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_monoidal_trace_bijective.api

public section
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Functor.LaxMonoidal
namespace HodgeAtoms.Stack

open BraidedCategory
set_option quotPrecheck false in
local notation "Dual[" X "]" => (ihom X).obj (𝟙_ _)
set_option quotPrecheck false in
local notation "Eval[" X "]" => (β_ (Dual[X]) X).hom ≫ (ihom.ev X).app (𝟙_ _)

theorem traceKernel_contract_pair
    {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D] [MonoidalClosed D]
    (V H K : D) (t : 𝟙_ D ⟶ V ⊗ K) :
    (ρ_ (Dual[V] ⊗ H)).inv ≫ (Dual[V] ⊗ H) ◁ t ≫
      (α_ (Dual[V] ⊗ H) V K).inv ≫ traceEvalPair V H ▷ K =
    (β_ (Dual[V]) H).hom ≫ H ◁
      ((ρ_ (Dual[V])).inv ≫ Dual[V] ◁ t ≫ (α_ (Dual[V]) V K).inv ≫
        (Eval[V]) ▷ K ≫ (λ_ K).hom) := by
  let A := Dual[V]
  let e : A ⊗ V ⟶ 𝟙_ D := Eval[V]
  have he : e ▷ H ≫ (λ_ H).hom =
      (β_ (A ⊗ V) H).hom ≫ H ◁ e ≫ (ρ_ H).hom := by
    rw [← braiding_naturality_left_assoc, braiding_tensorUnit_left]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hp : traceEvalPair V H =
      (β_ A H).hom ▷ V ≫ (α_ H A V).hom ≫ H ◁ e ≫ (ρ_ H).hom := by
    rw [traceEvalPair_eq, braiding_tensor_left_hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc]
    change (α_ A H V).hom ≫ A ◁ (β_ H V).hom ≫ (α_ A V H).inv ≫
      e ▷ H ≫ (λ_ H).hom = _
    rw [he, braiding_tensor_left_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc]
  rw [hp]
  change (ρ_ (A ⊗ H)).inv ≫ (A ⊗ H) ◁ t ≫ (α_ (A ⊗ H) V K).inv ≫
      ((β_ A H).hom ▷ V ≫ (α_ H A V).hom ≫ H ◁ e ≫ (ρ_ H).hom) ▷ K =
    (β_ A H).hom ≫ H ◁ ((ρ_ A).inv ≫ A ◁ t ≫ (α_ A V K).inv ≫ e ▷ K ≫ (λ_ K).hom)
  rw [comp_whiskerRight, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
  monoidal

end HodgeAtoms.Stack

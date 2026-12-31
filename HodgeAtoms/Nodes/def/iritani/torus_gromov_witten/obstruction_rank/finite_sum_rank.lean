module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.chern.extension_rank

/-!
# The rank of a finite direct sum of modules
-/

public section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If a sheaf of modules is the direct sum of finitely many submodules of constant ranks, given by
inclusions and projections, then its rank is the sum of their ranks. -/
theorem etaleModuleHasRank_of_finite_sum {Y : SchPseudofunctor.{u}} {J : Type*}
    (I : J → SheafOfModules.{u + 1} (structureSheaf Y)) (r : J → ℕ)
    (hr : ∀ j, EtaleModuleHasRank (I j) (r j)) {s : Finset J} (hs : s.Nonempty)
    (M : SheafOfModules.{u + 1} (structureSheaf Y)) (i : ∀ j, I j ⟶ M) (p : ∀ j, M ⟶ I j)
    (hip : ∀ j, i j ≫ p j = 𝟙 _) (hne : ∀ j k, j ≠ k → i j ≫ p k = 0)
    (hsum : ∑ j ∈ s, p j ≫ i j = 𝟙 M) : EtaleModuleHasRank M (∑ j ∈ s, r j) := by
  classical
  suffices h : ∀ (M : SheafOfModules.{u + 1} (structureSheaf Y)) (i : ∀ j, I j ⟶ M)
      (p : ∀ j, M ⟶ I j), (∀ j ∈ s, i j ≫ p j = 𝟙 _) →
      (∀ j ∈ s, ∀ k ∈ s, j ≠ k → i j ≫ p k = 0) → ∑ j ∈ s, p j ≫ i j = 𝟙 M →
        EtaleModuleHasRank M (∑ j ∈ s, r j) from
    h M i p (fun j _ => hip j) (fun j _ k _ => hne j k) hsum
  clear hsum hne hip p i M
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    intro M i p hip _ hsum
    rw [Finset.sum_singleton] at hsum ⊢
    exact etaleModuleHasRank_of_iso
      ⟨i a, p a, hip a (Finset.mem_singleton_self a), hsum⟩ (hr a)
  | cons a s ha _ ih =>
    intro M i p hip hne hsum
    rw [Finset.sum_cons] at hsum ⊢
    have haa := hip a (Finset.mem_cons_self a s)
    have hz : ∀ j ∈ s, i j ≫ p a = 0 := fun j hj =>
      hne j (Finset.mem_cons_of_mem hj) a (Finset.mem_cons_self a s) (fun h => ha (h ▸ hj))
    let i' : ∀ j, I j ⟶ kernel (p a) := fun j =>
      if h : i j ≫ p a = 0 then kernel.lift (p a) (i j) h else 0
    have hi' : ∀ j ∈ s, i' j ≫ kernel.ι (p a) = i j := fun j hj => by
      simp only [i', dite_eq_left (hz j hj), kernel.lift_ι]
    have hK : EtaleModuleHasRank (kernel (p a)) (∑ j ∈ s, r j) := by
      refine ih _ i' (fun j => kernel.ι (p a) ≫ p j) (fun j hj => ?_) (fun j hj k hk hjk => ?_) ?_
      · rw [← Category.assoc, hi' j hj, hip j (Finset.mem_cons_of_mem hj)]
      · rw [← Category.assoc, hi' j hj,
          hne j (Finset.mem_cons_of_mem hj) k (Finset.mem_cons_of_mem hk) hjk]
      · rw [← cancel_mono (kernel.ι (p a)), Preadditive.sum_comp, Category.id_comp]
        have h1 : ∀ j ∈ s, ((kernel.ι (p a) ≫ p j) ≫ i' j) ≫ kernel.ι (p a) =
            kernel.ι (p a) ≫ p j ≫ i j := fun j hj => by
          rw [Category.assoc, hi' j hj, Category.assoc]
        rw [Finset.sum_congr rfl h1, ← Preadditive.comp_sum]
        have h2 : ∑ j ∈ s, p j ≫ i j = 𝟙 M - p a ≫ i a := eq_sub_of_add_eq' hsum
        rw [h2, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, kernel.condition,
          zero_comp, sub_zero]
    have hpa : Epi (p a) := (SplitEpi.mk (i a) haa).epi
    have hS : (ShortComplex.mk (kernel.ι (p a)) (p a) (kernel.condition _)).ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel (p a)) }
    rw [add_comm]
    exact etaleModuleHasRank_of_shortExact _ hS hK (hr a)

end HodgeAtoms.Stack

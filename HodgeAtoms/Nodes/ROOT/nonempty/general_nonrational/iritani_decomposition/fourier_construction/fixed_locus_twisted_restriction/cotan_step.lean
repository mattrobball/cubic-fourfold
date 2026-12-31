module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cotan_sum
public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms

/-- Glue the tail coproduct to its head through the composition isomorphisms. -/
theorem bigJFixed_cotan_step {C : Type*} [Category* C]
    {n : ℕ} {A B : C} {X : Fin (n+1) → C} {U : Fin n → C}
    (f : ∀ i, X i ⟶ B) (x : A ⟶ B) (g : ∀ i, U i ⟶ A)
    (h : ∀ i : Fin n, ∃ e : X i.succ ≅ U i, f i.succ = e.hom ≫ g i ≫ x)
    (G : C) (a : ∀ i, X i ⟶ G)
    (hu : ∀ b : ∀ i, U i ⟶ G, ∃! w : A ⟶ G, ∀ i, g i ≫ w = b i)
    (hb : ∀ u : A ⟶ G, ∃! w : B ⟶ G, x ≫ w = u ∧ f 0 ≫ w = a 0) :
    ∃! w : B ⟶ G, ∀ i, f i ≫ w = a i := by
  choose e he using h
  obtain ⟨u,hu,uniq⟩ := hu (fun i => (e i).inv ≫ a i.succ)
  obtain ⟨w,⟨hx,h0⟩,hw⟩ := hb u
  refine ⟨w,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact h0
    | succ i => rw [he,Category.assoc,Category.assoc,hx,hu,Iso.hom_inv_id_assoc]
  · intro v hv
    refine hw _ ⟨uniq _ (fun i => ?_),hv 0⟩
    rw [← hv i.succ,he,Category.assoc,Iso.inv_hom_id_assoc,Category.assoc]

end HodgeAtoms

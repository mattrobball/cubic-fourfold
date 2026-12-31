module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_endpoint
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Recover each arm projection, including the final seed, from the
successive binary products. Their simultaneous endpoint is smooth. -/
theorem bigJFixed_product_projections {S : Scheme.{0}} (F : Over S) {m : ℕ}
    (K : Fin m → Over S) (a : ∀ i, K i ⟶ F)
    (d : Fin m → ℕ) (h : ∀ i, SmoothOfRelativeDimension (d i) (a i).left)
    (K₀ : Over S) (a₀ : K₀ ⟶ F) (l : ℕ) (h₀ : SmoothOfRelativeDimension l a₀.left)
    (L : ∀ k, (Fin k → Fin m) → Over S)
    (b : ∀ e, L 0 e ⟶ K₀) (hb : ∀ e, IsIso (b e).left)
    (p : ∀ k (e : Fin (k+1) → Fin m), L (k+1) e ⟶ L k (fun i => e i.succ))
    (q : ∀ k (e : Fin (k+1) → Fin m), L (k+1) e ⟶ K (e 0))
    (sq : ∀ k e, IsPullback (p k e).left (q k e).left
      (L k (fun i => e i.succ)).hom (K (e 0)).hom) :
    ∃ (r : ∀ k e, (i : Fin k) → (L k e ⟶ K (e i))) (s : ∀ k e, L k e ⟶ K₀),
      (∀ e, s 0 e = b e) ∧
      (∀ k e, r (k+1) e 0 = q k e ∧
        (∀ i : Fin k, r (k+1) e i.succ = p k e ≫ r k (fun j => e j.succ) i) ∧
        s (k+1) e = p k e ≫ s k (fun j => e j.succ)) ∧
      ∀ k e, SmoothOfRelativeDimension (l + ∑ i, d (e i))
        (schemePowerLift F (k+1) (Fin.snoc (fun i => r k e i ≫ a (e i)) (s k e ≫ a₀))).left := by
  let r := Nat.rec (motive := fun k => ∀ e, (i : Fin k) → (L k e ⟶ K (e i)))
    (fun _ i => Fin.elim0 i)
    (fun k prev e => Fin.cons (α := fun i => L (k+1) e ⟶ K (e i)) (q k e)
      (fun i => p k e ≫ prev (fun j => e j.succ) i))
  let s := Nat.rec (motive := fun k => ∀ e, L k e ⟶ K₀) b
    (fun k prev e => p k e ≫ prev (fun j => e j.succ))
  have hr (k : ℕ) (e : Fin (k+1) → Fin m) (i : Fin k) :
      r (k+1) e i.succ = p k e ≫ r k (fun j => e j.succ) i := Fin.cons_succ _ _ _
  refine ⟨r,s,fun _ => rfl,fun k e => ⟨rfl,hr k e,rfl⟩,?_⟩
  let A := fun k e => Fin.snoc (α := fun _ : Fin (k+1) => L k e ⟶ F)
    (fun i => r k e i ≫ a (e i)) (s k e ≫ a₀)
  refine bigJFixed_product_endpoint F K a d h L A l ?_ ?_
  · intro e
    change SmoothOfRelativeDimension l ((b e).left ≫ a₀.left)
    have := hb e
    simpa only [zero_add] using smoothOfRelativeDimension_comp 0 l (b e).left a₀.left
  · intro k e
    refine ⟨p k e,q k e,sq k e,?_,?_⟩
    · unfold A
      rw [← Fin.castSucc_zero (n := k+1), Fin.snoc_castSucc]
      rfl
    · intro i
      cases i using Fin.lastCases with
      | last =>
        unfold A
        rw [Fin.succ_last,Fin.snoc_last,Fin.snoc_last,← Category.assoc]
      | cast i =>
        unfold A
        rw [← Fin.castSucc_succ,Fin.snoc_castSucc,Fin.snoc_castSucc,hr,Category.assoc]
end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.homogeneous_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.dual_degree
public section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

/-- Any nonzero ordered splitting has the required total degree, counting
both copies of the node and their complementary cohomology degrees. -/
theorem trr_split_nonzero_degree
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (s : ℕ) (k l m : ℕ) (p : Fin s → ℕ)
    (da db dc : ℕ) (d : Fin s → ℕ) :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let eQ : ∀ j, H j ≃ₗ[ℚ] AlgebraicTopology.Singular.Cohomology ℚ TY j := fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) TY))).toLinearEquiv
    let integral : (⨁ r : ℕ, H r) →ₗ[ℚ] ℚ :=
      (rationalIntegration N Y.over).comp (DirectSum.congrLinearEquiv eQ).toLinearMap
    let C := fun (n : ℕ) (pw : Fin n → ℕ) (β' : AlgebraicTopology.Singular.IntegralSingularHomology
        2 (ComplexPoint Y.over)) (x : Fin n → ⨁ r : ℕ, H r) =>
      (descendantCorrelators Y n pw).1 β' x
    ∀ (a : H da) (b : H db) (c : H dc) (γ : (i : Fin s) → H (d i))
      {ι : Type} [Fintype ι] [DecidableEq ι] (T : Module.Basis ι ℚ (⨁ r : ℕ, H r)) (Tdual : ι → ⨁ r : ℕ, H r),
      (∀ e, ∃ r, ∃ x : H r, T e = DirectSum.of H r x) →
      (∀ e f, integral (Tdual e * T f) = if e = f then 1 else 0) →
      let γH : Fin s → ⨁ r : ℕ, H r := fun i => DirectSum.of H (d i) (γ i)
      ∀ (β₁ : AlgebraicTopology.Singular.IntegralSingularHomology
          2 (ComplexPoint Y.over)) (I : Finset (Fin s)) (e : ι),
          let J := Iᶜ
          let eI := I.orderEmbOfFin rfl
          let eJ := J.orderEmbOfFin rfl
          C (I.card + 2)
            (Fin.snoc (α := fun _ => ℕ) (Fin.cons k (fun t => p (eI t))) 0) β₁
            (Fin.snoc (α := fun _ => ⨁ r : ℕ, H r)
              (Fin.cons (DirectSum.of H da a) (fun t => γH (eI t))) (T e)) ≠ 0 →
          C (J.card + 3)
            (Fin.cons 0 (Fin.cons l (Fin.cons m (fun t => p (eJ t))))) (β - β₁)
            (Fin.cons (Tdual e) (Fin.cons (DirectSum.of H db b)
              (Fin.cons (DirectSum.of H dc c) (fun t => γH (eJ t))))) ≠ 0 →
          ((da + db + dc + ∑ i, d i : ℕ) : ℤ) + 2 * N =
            2 * (descendantCycleDim Y (I.card + 2)
              (Fin.snoc (α := fun _ => ℕ) (Fin.cons k (fun t => p (eI t))) 0) β₁ +
              descendantCycleDim Y (J.card + 3)
                (Fin.cons 0 (Fin.cons l (Fin.cons m (fun t => p (eJ t))))) (β - β₁)) := by
  intro TY H N eQ integral C a b c γ ι _F _D T Tdual hT hdual γH β₁ I e J eI eJ h₁ h₂
  obtain ⟨r, r', x, y, hx, hy, hxy⟩ := leftDual_degree_add Y T Tdual hT hdual e
  rw [hx] at h₁
  rw [hy] at h₂
  have hγ (K : Finset (Fin s)) : ∀ i : Fin K.card,
      ∃ z : H (d (K.orderEmbOfFin rfl i)),
        γH (K.orderEmbOfFin rfl i) = DirectSum.of H (d (K.orderEmbOfFin rfl i)) z :=
    fun i => ⟨γ _, rfl⟩
  have hL := descendantCorrelators_one_degree_sum Y (I.card + 2)
    (Fin.snoc (α := fun _ => ℕ) (Fin.cons k (fun t => p (eI t))) 0) β₁ _ _
    (homogeneous_fin_snoc (homogeneous_fin_cons (H := H) (hγ I) a) x) h₁
  have hR := descendantCorrelators_one_degree_sum Y (J.card + 3)
    (Fin.cons 0 (Fin.cons l (Fin.cons m (fun t => p (eJ t))))) (β - β₁) _ _
    (homogeneous_fin_cons (homogeneous_fin_cons
      (homogeneous_fin_cons (H := H) (hγ J) c) b) y) h₂
  have hs (K : Finset (Fin s)) : (∑ i, d (K.orderEmbOfFin rfl i)) = ∑ i ∈ K, d i := by
    exact (Equiv.sum_comp (K.orderIsoOfFin rfl).toEquiv (fun i : K => d i)).trans
      (Finset.sum_attach K d)
  rw [Fin.sum_univ_castSucc] at hL
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.sum_univ_succ, Fin.cons_succ,
    Fin.cons_zero, hs] at hL hR
  have hsum : (∑ i ∈ I, d i) + ∑ i ∈ J, d i = ∑ i, d i := Finset.sum_add_sum_compl I d
  omega

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import TauCeti.RingTheory.Grassmannian.Chart.Basic
public import TauCeti.AlgebraicGeometry.Grassmannian.Points
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Tactic

public section

open CategoryTheory Opposite TensorProduct
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- On the standard Grassmannian chart at the four vertical basis vectors of a basis `b`
of `V`, ordered by `e : Fin 2 ⊕ Fin n ≃ Fin 6`, the universal submodule over any
`ℂ`-algebra `D` is free with basis the graphs of the four coordinate functionals: the
basis vector for the horizontal index `j` is `e(inl j)` plus the linear combination of
the vertical vectors with coefficients the negatives of the universal chart
coordinates of the horizontal vector. The dual basis evaluations are the horizontal
unit vectors and the negatives of those coordinates. -/
@[blueprint "chart_vertical_submodule_basis"]
theorem chart_vertical_submodule_basis
    {n : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V] (b : Module.Basis (Fin 6) ℂ V)
    {D : Type u} [CommRing D] [Algebra ℂ D]
    (e : Fin 2 ⊕ Fin n ≃ Fin 6)
    (g : Module.Grassmannian.ChartAlgebra ℂ (fun i : Fin n => b (e (Sum.inr i))) →ₐ[ℂ] D) :
    let x0 : Fin n → V := fun i => b (e (Sum.inr i))
    let N := (Module.Grassmannian.chartHomEquiv ℂ x0 D g).val
    ∃ w : Module.Basis (Fin 2) D N.toSubmodule,
      (∀ j : Fin 2, (w j : D ⊗[ℂ] V) =
        (1 : D) ⊗ₜ[ℂ] b (e (Sum.inl j)) +
          ∑ i : Fin n,
            (-(g (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ x0
              (b (e (Sum.inl j))) i))) • ((1 : D) ⊗ₜ[ℂ] b (e (Sum.inr i)))) ∧
      (∀ (k : Fin 2) (j : Fin 2),
        Module.Dual.baseChange D (b.dualBasis (e (Sum.inl k))) (w j : D ⊗[ℂ] V) =
          if j = k then 1 else 0) ∧
      (∀ (k : Fin n) (j : Fin 2),
        Module.Dual.baseChange D (b.dualBasis (e (Sum.inr k))) (w j : D ⊗[ℂ] V) =
          -(g (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ x0
            (b (e (Sum.inl j))) k))) := by
  classical
  dsimp only
  let x0 : Fin n → V := fun i => b (e (Sum.inr i))
  let A := Module.Grassmannian.ChartAlgebra ℂ x0
  let N := (Module.Grassmannian.chartHomEquiv ℂ x0 D g).val
  let u : V →ₗ[ℂ] (Fin n → A) :=
    Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ x0
  let φD : D ⊗[ℂ] V →ₗ[D] (Fin n → D) :=
    (g.toLinearMap.compLeft (Fin n) ∘ₗ u).liftBaseChange D
  have hker : N.toSubmodule = LinearMap.ker φD := by
    simpa only [N, φD, u, A] using
      (Module.Grassmannian.toSubmodule_chartHomEquiv_apply (R := ℂ) (M := V)
        (k := n) x0 (A := D) g)
  have hφ_tmul : ∀ (d : D) (v : V), φD (d ⊗ₜ[ℂ] v) = d • (fun i => g (u v i)) := by
    intro d v
    dsimp only [φD]
    rw [LinearMap.liftBaseChange_tmul]
    rfl
  have hu_self : ∀ i : Fin n, u (x0 i) = Pi.single i (1 : A) := fun i =>
    Module.Grassmannian.ChartAlgebra.universalLinearMap_apply_self ℂ x0 i
  let wvec : Fin 2 → D ⊗[ℂ] V := fun j =>
    (1 : D) ⊗ₜ[ℂ] b (e (Sum.inl j)) +
      ∑ i : Fin n,
        (-(g (u (b (e (Sum.inl j))) i))) • ((1 : D) ⊗ₜ[ℂ] b (e (Sum.inr i)))
  have hwmem : ∀ j : Fin 2, wvec j ∈ N.toSubmodule := by
    intro j
    rw [hker, LinearMap.mem_ker]
    funext i
    have hself (i' : Fin n) :
        g (u (b (e (Sum.inr i'))) i) = if i' = i then 1 else 0 := by
      change g (u (x0 i') i) = if i' = i then 1 else 0
      rw [hu_self i']
      have hval : (Pi.single i' (1 : A) : Fin n → A) i =
          if i' = i then (1 : A) else 0 := by
        by_cases h : i' = i
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [hval]
      split_ifs <;> simp
    have hsum :
        (∑ i' : Fin n,
          (-(g (u (b (e (Sum.inl j))) i'))) * g (u (b (e (Sum.inr i'))) i)) =
          -(g (u (b (e (Sum.inl j))) i)) := by
      rw [Finset.sum_eq_single i]
      · simp [hself i]
      · intro i' _ hne
        have hzero : g (u (b (e (Sum.inr i'))) i) = 0 := by
          rw [hself i']
          simp [hne]
        simp [hzero]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    simp only [wvec, map_add, map_sum, map_smul, hφ_tmul, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, one_smul, Pi.zero_apply]
    simp only [hsum]
    ring
  let wsub : Fin 2 → N.toSubmodule := fun j => ⟨wvec j, hwmem j⟩
  let bA : Module.Basis (Fin 6) D (D ⊗[ℂ] V) := Algebra.TensorProduct.basis D b
  have hrepr_b (i : Fin 6) :
      bA.repr ((1 : D) ⊗ₜ[ℂ] b i) = Finsupp.single i 1 := by
    have h := Module.Basis.repr_self bA i
    simpa [bA, Algebra.TensorProduct.basis_apply] using h
  have hrepr_w (j : Fin 2) (l : Fin 6) :
      bA.repr (wvec j) l =
        (if e (Sum.inl j) = l then 1 else 0) +
          ∑ i : Fin n,
            (-(g (u (b (e (Sum.inl j))) i))) *
              (if e (Sum.inr i) = l then 1 else 0) := by
    simp only [wvec, map_add, map_sum, map_smul, hrepr_b, Finsupp.add_apply,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  have hπw (j k : Fin 2) :
      bA.repr (wvec j) (e (Sum.inl k)) = if j = k then 1 else 0 := by
    rw [hrepr_w]
    have hne : ∀ i : Fin n, e (Sum.inr i) ≠ e (Sum.inl k) := by
      intro i h
      have := e.injective h
      exact Sum.inr_ne_inl this
    simp [hne, e.injective.eq_iff]
  let πH : N.toSubmodule →ₗ[D] (Fin 2 → D) :=
    { toFun := fun z j => bA.repr (z : D ⊗[ℂ] V) (e (Sum.inl j))
      map_add' := by
        intro x y
        funext j
        simp
      map_smul' := by
        intro c x
        funext j
        simp }
  let ιH : (Fin 2 → D) →ₗ[D] N.toSubmodule :=
    { toFun := fun c => ∑ j : Fin 2, c j • wsub j
      map_add' := by
        intro c d
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hπι : πH.comp ιH = LinearMap.id := by
    refine LinearMap.ext fun c => ?_
    funext k
    change πH (ιH c) k = c k
    have hval : (πH (ιH c)) k =
        ∑ j : Fin 2, c j * bA.repr (wvec j) (e (Sum.inl k)) := by
      simp [πH, ιH, wsub, map_sum, map_smul, Finset.sum_apply]
    rw [hval]
    simp only [hπw, mul_ite, mul_one, mul_zero]
    simp [Pi.single_apply]
  have hιπ : ιH.comp πH = LinearMap.id := by
    refine LinearMap.ext fun z => Subtype.ext ?_
    let zv : D ⊗[ℂ] V := z
    let c : Fin 6 → D := fun l => bA.repr zv l
    have hzrep : zv = ∑ l : Fin 6, c l • ((1 : D) ⊗ₜ[ℂ] b l) := by
      conv_lhs => rw [← bA.sum_repr zv]
      simp [bA, Algebra.TensorProduct.basis_apply, c]
    have hφz : φD zv = 0 := by
      have hz : zv ∈ LinearMap.ker φD := hker ▸ z.2
      exact hz
    have hcoeff_vert (k : Fin n) :
        c (e (Sum.inr k)) =
          - ∑ j : Fin 2, c (e (Sum.inl j)) * g (u (b (e (Sum.inl j))) k) := by
      have h0 : (φD zv) k = 0 := by rw [hφz]; rfl
      have hcalc : (φD zv) k =
          ∑ j : Fin 2, c (e (Sum.inl j)) * g (u (b (e (Sum.inl j))) k) +
            c (e (Sum.inr k)) := by
        conv_lhs => rw [hzrep]
        simp only [map_sum, map_smul, hφ_tmul, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
          one_smul, Finset.sum_apply]
        rw [← e.sum_comp, Fintype.sum_sum_type]
        congr 1
        rw [Finset.sum_eq_single k]
        · have hx0 : g (u (b (e (Sum.inr k))) k) = 1 := by
            change g (u (x0 k) k) = 1
            rw [hu_self k]
            simp
          simp [hx0]
        · intro i _ hik
          have hzero : g (u (b (e (Sum.inr i))) k) = 0 := by
            change g (u (x0 i) k) = 0
            rw [hu_self i]
            simp [hik]
          simp [hzero]
        · intro hk
          exact (hk (Finset.mem_univ k)).elim
      have hsumzero :
          (∑ j : Fin 2, c (e (Sum.inl j)) * g (u (b (e (Sum.inl j))) k)) +
            c (e (Sum.inr k)) = 0 := by
        rw [← hcalc]
        exact h0
      rw [eq_neg_iff_add_eq_zero]
      rw [add_comm]
      exact hsumzero
    calc
      (ιH (πH z) : D ⊗[ℂ] V)
          = ∑ j : Fin 2, c (e (Sum.inl j)) • wvec j := by
              simp [ιH, πH, wsub, c, zv]
      _ = ∑ j : Fin 2, c (e (Sum.inl j)) •
            ((1 : D) ⊗ₜ[ℂ] b (e (Sum.inl j)) +
              ∑ i : Fin n,
                (-(g (u (b (e (Sum.inl j))) i))) • ((1 : D) ⊗ₜ[ℂ] b (e (Sum.inr i)))) := rfl
      _ = (∑ j : Fin 2, c (e (Sum.inl j)) • ((1 : D) ⊗ₜ[ℂ] b (e (Sum.inl j)))) +
          ∑ j : Fin 2, c (e (Sum.inl j)) •
            (∑ i : Fin n,
              (-(g (u (b (e (Sum.inl j))) i))) • ((1 : D) ⊗ₜ[ℂ] b (e (Sum.inr i)))) := by
            simp [smul_add, Finset.sum_add_distrib]
      _ = (∑ j : Fin 2, c (e (Sum.inl j)) • ((1 : D) ⊗ₜ[ℂ] b (e (Sum.inl j)))) +
          ∑ i : Fin n, c (e (Sum.inr i)) • ((1 : D) ⊗ₜ[ℂ] b (e (Sum.inr i))) := by
            congr 1
            simp only [Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_smul]
            congr 1
            simp only [mul_neg, Finset.sum_neg_distrib]
            exact (hcoeff_vert i).symm
      _ = zv := by
            rw [hzrep]
            rw [← e.sum_comp, Fintype.sum_sum_type]
  let eW : (Fin 2 → D) ≃ₗ[D] N.toSubmodule :=
    LinearEquiv.ofLinearMap ιH πH hιπ hπι
  let wBasis : Module.Basis (Fin 2) D N.toSubmodule :=
    (Pi.basisFun D (Fin 2)).map eW
  have heW_apply (c : Fin 2 → D) : eW c = ιH c := rfl
  have hwBasis_apply (j : Fin 2) : (wBasis j : D ⊗[ℂ] V) = wvec j := by
    have h1 : wBasis j = eW (Pi.single j (1 : D)) := by
      simp [wBasis, Module.Basis.map_apply, Pi.basisFun_apply]
    rw [h1, heW_apply]
    have h2 : ιH (Pi.single j (1 : D)) = wsub j := by
      fin_cases j <;> simp [ιH]
    rw [h2]
  have hdual_w (l : Fin 6) (j : Fin 2) :
      Module.Dual.baseChange D (b.dualBasis l) (wBasis j : D ⊗[ℂ] V) =
        (if e (Sum.inl j) = l then 1 else 0) +
          ∑ i : Fin n,
            (-(g (u (b (e (Sum.inl j))) i))) *
              (if e (Sum.inr i) = l then 1 else 0) := by
    rw [hwBasis_apply]
    simp only [wvec, Module.Dual.baseChange_apply_tmul, Module.Basis.dualBasis_apply_self,
      smul_eq_mul, map_add, map_sum, map_smul]
    simp [wvec, Module.Dual.baseChange_apply_tmul, Module.Basis.dualBasis_apply_self,
      smul_eq_mul]
  refine ⟨wBasis, ?_, ?_, ?_⟩
  · intro j
    exact hwBasis_apply j
  · intro k j
    rw [hdual_w]
    have hne : ∀ i : Fin n, e (Sum.inr i) ≠ e (Sum.inl k) := by
      intro i h
      have := e.injective h
      exact Sum.inr_ne_inl this
    simp [hne, e.injective.eq_iff]
  · intro k j
    rw [hdual_w]
    have hne : e (Sum.inl j) ≠ e (Sum.inr k) := by
      intro h
      have := e.injective h
      exact Sum.inl_ne_inr this
    simp only [hne, ite_false, zero_add]
    rw [Finset.sum_eq_single k]
    · simp [u, x0]
    · intro i _ hik
      have hne' : e (Sum.inr i) ≠ e (Sum.inr k) := by
        intro h
        exact hik (Sum.inr.inj (e.injective h))
      simp [hne']
    · intro hk
      exact (hk (Finset.mem_univ k)).elim

end HodgeAtoms

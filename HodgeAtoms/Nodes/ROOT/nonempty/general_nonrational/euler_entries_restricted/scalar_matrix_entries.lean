module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.scalar_extension_matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section

open scoped TensorProduct DirectSum

namespace HodgeAtoms

/-- If a `k`-linear map `ψ : X → X ⊗ C` has all its matrix entries in a subring `R` of `C`
containing the scalars, with respect to one basis `e` of `X`, then for any linearly independent
family `v` on which `ψ` has a matrix `N`, every entry of `N` lies in `R`. -/
theorem scalarMatrixEntry_mem
    {k X C J ι : Type*} [Field k] [AddCommGroup X] [Module k X] [CommRing C] [Algebra k C]
    [Fintype J] [Fintype ι] (R : Subring C) (hR : ∀ a : k, algebraMap k C a ∈ R)
    (ψ : X →ₗ[k] X ⊗[k] C) (e : Module.Basis ι k X) (q : ι → ι → C)
    (hq : ∀ i, ψ (e i) = ∑ p, e p ⊗ₜ[k] q i p) (hqR : ∀ i p, q i p ∈ R)
    (v : J → X) (hv : LinearIndependent k v) (N : J → J → C)
    (hN : ∀ j, ψ (v j) = ∑ l, v l ⊗ₜ[k] N l j) (l j : J) : N l j ∈ R := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (Finsupp.linearCombination k v) (LinearMap.ker_eq_bot.mpr hv)
  let f : X →ₗ[k] k := Finsupp.lapply l ∘ₗ g
  have hf : ∀ l', f (v l') = if l' = l then 1 else 0 := by
    intro l'
    have h := LinearMap.congr_fun hg (Finsupp.single l' 1)
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      LinearMap.id_apply] at h
    simp [f, h, Finsupp.single_apply]
  let Φ : X ⊗[k] C →ₗ[k] C := (TensorProduct.lid k C).toLinearMap ∘ₗ LinearMap.rTensor C f
  have hΦ : ∀ x c, Φ (x ⊗ₜ[k] c) = f x • c := by intro x c; simp [Φ]
  have hsmul : ∀ (a : k) {r : C}, r ∈ R → a • r ∈ R := by
    intro a r hr
    rw [Algebra.smul_def]
    exact R.mul_mem (hR a) hr
  have hNl : N l j = Φ (ψ (v j)) := by
    rw [hN, map_sum]
    simp [hΦ, hf]
  rw [hNl, ← e.sum_repr (v j), map_sum, map_sum]
  refine R.sum_mem fun i _ => ?_
  rw [map_smul, map_smul, hq, map_sum]
  refine hsmul _ (R.sum_mem fun p _ => ?_)
  rw [hΦ]
  exact hsmul _ (hqR i p)

/-- In a finite-dimensional nonzero graded vector space, a linearly independent family of
homogeneous vectors extends to a homogeneous basis indexed by `Fin (L + 1)`, whose degrees
restrict to the given degrees. -/
theorem existsHomogeneousBasisExtending
    {k : Type*} [Field k] {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module k (H n)]
    [Module.Finite k (⨁ n, H n)] [Nontrivial (⨁ n, H n)]
    {J : Type*} (v : J → ⨁ n, H n) (hv : LinearIndependent k v) (dJ : J → ℕ)
    (hdJ : ∀ j, ∃ x : H (dJ j), v j = DirectSum.of H (dJ j) x) :
    ∃ (L : ℕ) (e : Module.Basis (Fin (L + 1)) k (⨁ n, H n)) (deg : Fin (L + 1) → ℕ)
      (f : J → Fin (L + 1)), Function.Injective f ∧
      (∀ i, ∃ x : H (deg i), e i = DirectSum.of H (deg i) x) ∧
      (∀ j, e (f j) = v j) ∧ ∀ j, deg (f j) = dJ j := by
  classical
  let t : Set (⨁ n, H n) := {x | ∃ (n : ℕ) (y : H n), x = DirectSum.of H n y}
  have hst : Set.range v ⊆ t := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨x, hx⟩ := hdJ j
    exact ⟨dJ j, x, hx⟩
  have hs : LinearIndepOn k id (Set.range v) := hv.linearIndepOn_id
  have htspan : ⊤ ≤ Submodule.span k t := by
    intro x _
    induction x using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | of n y => exact Submodule.subset_span ⟨n, y, rfl⟩
    | add a b ha hb => exact Submodule.add_mem _ (ha trivial) (hb trivial)
  let B : Set (⨁ n, H n) := hs.extend hst
  have hBli : LinearIndepOn k id B := hs.linearIndepOn_extend hst
  have hBt : B ⊆ t := hs.extend_subset hst
  have hsB : Set.range v ⊆ B := hs.subset_extend hst
  have hBspan : ⊤ ≤ Submodule.span k (Set.range ((↑) : B → ⨁ n, H n)) := by
    rw [Subtype.range_coe]
    exact htspan.trans (Submodule.span_le.mpr (hs.subset_span_extend hst))
  let b : Module.Basis B k (⨁ n, H n) := Module.Basis.mk hBli.linearIndependent hBspan
  have hb : ∀ x : B, b x = x := fun x => by simp [b]
  have : Finite B := Module.Finite.finite_basis b
  have : Nonempty B := b.index_nonempty
  let : Fintype B := Fintype.ofFinite B
  obtain ⟨L, hL⟩ : ∃ L, Fintype.card B = L + 1 :=
    ⟨Fintype.card B - 1, by have := Fintype.card_pos (α := B); omega⟩
  let σ : B ≃ Fin (L + 1) := Fintype.equivFinOfCardEq hL
  let e := b.reindex σ
  have he : ∀ i, e i = (σ.symm i : ⨁ n, H n) := fun i => by simp [e, hb]
  have hBhom : ∀ i : Fin (L + 1), ∃ (n : ℕ) (y : H n), e i = DirectSum.of H n y := fun i => by
    rw [he]; exact hBt (σ.symm i).2
  choose deg y hy using hBhom
  let f : J → Fin (L + 1) := fun j => σ ⟨v j, hsB ⟨j, rfl⟩⟩
  have hef : ∀ j, e (f j) = v j := fun j => by simp [he, f]
  refine ⟨L, e, deg, f, ?_, fun i => ⟨y i, hy i⟩, hef, ?_⟩
  · intro a c hac
    exact hv.injective (by rw [← hef a, ← hef c, hac])
  · intro j
    by_contra hne
    obtain ⟨x, hx⟩ := hdJ j
    have h0 : v j = 0 := by
      have h1 : DirectSum.of H (deg (f j)) (y (f j)) = DirectSum.of H (dJ j) x := by
        rw [← hy, hef, hx]
      have h2 : x = 0 := by
        have h3 := congrArg (fun z : ⨁ n, H n => z (dJ j)) h1
        simp only [DirectSum.of_eq_same] at h3
        rw [DirectSum.of_eq_of_ne (deg (f j)) (dJ j) (y (f j)) (Ne.symm hne)] at h3
        exact h3.symm
      rw [hx, h2, map_zero]
    exact hv.ne_zero j h0

/-- If every entry of a square matrix lies in a subring, so does every coefficient of its
characteristic polynomial. -/
theorem charpoly_coeff_mem_of_entries {C J : Type*} [CommRing C] [Fintype J] [DecidableEq J]
    (R : Subring C) (N : Matrix J J C) (h : ∀ l j, N l j ∈ R) (i : ℕ) :
    N.charpoly.coeff i ∈ R := by
  let N' : Matrix J J R := fun l j => ⟨N l j, h l j⟩
  have hN' : N = N'.map R.subtype := by
    ext l j
    rfl
  rw [hN', Matrix.charpoly_map, Polynomial.coeff_map]
  exact (N'.charpoly.coeff i).2

section NativeScalarExtension

variable {k X C ι : Type*} [Field k] [AddCommGroup X] [Module k X] [CommRing C] [Algebra k C]

/-- On the scalar extension `X ⊗ C` with `C` acting through the tensor swap, `c` multiplies the
right tensor factor. -/
theorem nativeSmul_tmul {k' X' C' : Type*} [CommSemiring k'] [AddCommMonoid X'] [Module k' X']
    [CommSemiring C'] [Algebra k' C'] (c d : C') (x : X') :
    letI : Module C' (X' ⊗[k'] C') := (TensorProduct.comm k' C' X').symm.toAddEquiv.module C'
    c • (x ⊗ₜ[k'] d) = x ⊗ₜ[k'] (c * d) := by
  let : Module C' (X' ⊗[k'] C') := (TensorProduct.comm k' C' X').symm.toAddEquiv.module C'
  change (TensorProduct.comm k' C' X') (c • (d ⊗ₜ[k'] x)) = _
  simp [TensorProduct.smul_tmul']

/-- A `C`-linear self-map of `X ⊗ C` restricts along `x ↦ x ⊗ 1` to a `k`-linear map. -/
theorem exists_linear_restrict_one
    (κ : letI : Module C (X ⊗[k] C) := (TensorProduct.comm k C X).symm.toAddEquiv.module C
      (X ⊗[k] C) →ₗ[C] (X ⊗[k] C)) :
    ∃ ψ : X →ₗ[k] X ⊗[k] C, ∀ x, ψ x = κ (x ⊗ₜ[k] (1 : C)) := by
  let : Module C (X ⊗[k] C) := (TensorProduct.comm k C X).symm.toAddEquiv.module C
  have hsmul : ∀ (a : k) (t : X ⊗[k] C), algebraMap k C a • t = a • t := by
    intro a t
    induction t using TensorProduct.inductionOn with
    | tmul x d =>
      rw [nativeSmul_tmul, ← Algebra.smul_def, TensorProduct.tmul_smul]
    | add t u ht hu => rw [smul_add, smul_add, ht, hu]
  refine ⟨{ toFun := fun x => κ (x ⊗ₜ[k] (1 : C))
            map_add' := fun x y => by rw [TensorProduct.add_tmul, map_add]
            map_smul' := fun a x => ?_ }, fun _ => rfl⟩
  have h : (a • x) ⊗ₜ[k] (1 : C) = algebraMap k C a • (x ⊗ₜ[k] (1 : C)) := by
    rw [nativeSmul_tmul, mul_one, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
  simp only [RingHom.id_apply]
  rw [h, map_smul, hsmul]

/-- The native base-changed basis sends `e a ⊗ c` to the coordinate vector `c` at `a`. -/
theorem nativeBaseChange_repr_tmul (e : Module.Basis ι k X) (a : ι) (c : C) :
    letI : Module C (X ⊗[k] C) := (TensorProduct.comm k C X).symm.toAddEquiv.module C
    let flip : (C ⊗[k] X) ≃ₗ[C] (X ⊗[k] C) :=
      (TensorProduct.comm k C X).symm.toAddEquiv.linearEquiv C |>.symm
    ((e.baseChange C).map flip).repr (e a ⊗ₜ[k] c) = Finsupp.single a c := by
  let : Module C (X ⊗[k] C) := (TensorProduct.comm k C X).symm.toAddEquiv.module C
  intro flip
  have h : e a ⊗ₜ[k] c = c • ((e.baseChange C).map flip) a := by
    simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply]
    change _ = c • (TensorProduct.comm k C X) ((1 : C) ⊗ₜ[k] e a)
    rw [TensorProduct.comm_tmul, nativeSmul_tmul, mul_one]
  rw [h, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Every element of `X ⊗ C` is the sum of the basis vectors tensored with its native
coordinates. -/
theorem nativeBaseChange_sum_repr {k' X' C' ι' : Type*} [CommSemiring k'] [AddCommMonoid X']
    [Module k' X'] [CommSemiring C'] [Algebra k' C'] [Fintype ι']
    (e : Module.Basis ι' k' X') (t : X' ⊗[k'] C') :
    letI : Module C' (X' ⊗[k'] C') := (TensorProduct.comm k' C' X').symm.toAddEquiv.module C'
    let flip : (C' ⊗[k'] X') ≃ₗ[C'] (X' ⊗[k'] C') :=
      (TensorProduct.comm k' C' X').symm.toAddEquiv.linearEquiv C' |>.symm
    t = ∑ j, e j ⊗ₜ[k'] ((e.baseChange C').map flip).repr t j := by
  let : Module C' (X' ⊗[k'] C') := (TensorProduct.comm k' C' X').symm.toAddEquiv.module C'
  intro flip
  conv_lhs => rw [← ((e.baseChange C').map flip).sum_repr t]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply]
  change _ • (TensorProduct.comm k' C' X') ((1 : C') ⊗ₜ[k'] e j) = _
  rw [TensorProduct.comm_tmul, nativeSmul_tmul, mul_one]

end NativeScalarExtension

/-- Assembly over a graded space. Suppose that in every homogeneous basis the coordinates of a
`C`-linear self-map `κ` of `X ⊗ C` lie in a subring `R` containing the scalars and satisfy a
predicate `P` at the degree shift. Then any matrix of `κ` on a linearly independent family has
entries in `R`, its characteristic polynomial has coefficients in `R`, and on a homogeneous family
its entries satisfy `P` at the degree shift. -/
theorem nativeMatrix_assembly {k C J : Type*} [Field k] {H : ℕ → Type*}
    [∀ n, AddCommGroup (H n)] [∀ n, Module k (H n)]
    [Module.Finite k (⨁ n, H n)] [Nontrivial (⨁ n, H n)]
    [CommRing C] [Algebra k C] [Fintype J] [DecidableEq J]
    (κ : letI : Module C ((⨁ n, H n) ⊗[k] C) :=
        (TensorProduct.comm k C (⨁ n, H n)).symm.toAddEquiv.module C
      ((⨁ n, H n) ⊗[k] C) →ₗ[C] ((⨁ n, H n) ⊗[k] C))
    (R : Subring C) (hR : ∀ a : k, algebraMap k C a ∈ R) (P : C → ℤ → Prop)
    (key : ∀ (L : ℕ) (e : Module.Basis (Fin (L + 1)) k (⨁ n, H n)) (deg : Fin (L + 1) → ℕ),
      (∀ i, ∃ x : H (deg i), e i = DirectSum.of H (deg i) x) → ∀ i p,
        letI : Module C ((⨁ n, H n) ⊗[k] C) :=
          (TensorProduct.comm k C (⨁ n, H n)).symm.toAddEquiv.module C
        let flip : (C ⊗[k] (⨁ n, H n)) ≃ₗ[C] ((⨁ n, H n) ⊗[k] C) :=
          (TensorProduct.comm k C (⨁ n, H n)).symm.toAddEquiv.linearEquiv C |>.symm
        ((e.baseChange C).map flip).repr (κ (e i ⊗ₜ[k] (1 : C))) p ∈ R ∧
          P (((e.baseChange C).map flip).repr (κ (e i ⊗ₜ[k] (1 : C))) p)
            ((deg i : ℤ) + 2 - deg p))
    (v : J → ⨁ n, H n) (hv : LinearIndependent k v) (N : Matrix J J C)
    (hN : IsScalarExtensionMatrix (k := k) κ v N) :
    (∀ l j, N l j ∈ R) ∧ (∀ i, N.charpoly.coeff i ∈ R) ∧
      ∀ dJ : J → ℕ, (∀ j, ∃ x : H (dJ j), v j = DirectSum.of H (dJ j) x) →
        ∀ l j, P (N l j) ((dJ j : ℤ) + 2 - dJ l) := by
  classical
  let : Module C ((⨁ n, H n) ⊗[k] C) :=
    (TensorProduct.comm k C (⨁ n, H n)).symm.toAddEquiv.module C
  let flip : (C ⊗[k] (⨁ n, H n)) ≃ₗ[C] ((⨁ n, H n) ⊗[k] C) :=
    (TensorProduct.comm k C (⨁ n, H n)).symm.toAddEquiv.linearEquiv C |>.symm
  obtain ⟨ψ, hψ⟩ := exists_linear_restrict_one (k := k) (X := ⨁ n, H n) (C := C) κ
  have hvN : ∀ j, ψ (v j) = ∑ l, v l ⊗ₜ[k] N l j := fun j => by
    rw [hψ]
    exact hN j
  have hentries : ∀ l j, N l j ∈ R := by
    obtain ⟨L₀, e₀, deg₀, f₀, -, hhom₀, -, -⟩ :=
      existsHomogeneousBasisExtending (k := k) (H := H)
        (J := Empty) Empty.elim linearIndependent_empty_type Empty.elim (fun j => j.elim)
    intro l j
    refine scalarMatrixEntry_mem R hR ψ e₀
      (fun i p => ((e₀.baseChange C).map flip).repr (κ (e₀ i ⊗ₜ[k] (1 : C))) p) ?_
      (fun i p => (key L₀ e₀ deg₀ hhom₀ i p).1) v hv N hvN l j
    intro i
    rw [hψ]
    exact nativeBaseChange_sum_repr e₀ _
  refine ⟨hentries, charpoly_coeff_mem_of_entries R N hentries, fun dJ hvd l j => ?_⟩
  obtain ⟨L₁, e₁, deg₁, f, hf, hhom₁, hef, hdeg₁⟩ :=
    existsHomogeneousBasisExtending (k := k) (H := H) v hv dJ hvd
  have hNq : N l j =
      ((e₁.baseChange C).map flip).repr (κ (e₁ (f j) ⊗ₜ[k] (1 : C))) (f l) := by
    have h : κ (e₁ (f j) ⊗ₜ[k] (1 : C)) = ∑ l', e₁ (f l') ⊗ₜ[k] N l' j := by
      simp only [hef]
      exact hN j
    rw [h, map_sum]
    simp only [show ∀ l', ((e₁.baseChange C).map flip).repr (e₁ (f l') ⊗ₜ[k] N l' j) =
      Finsupp.single (f l') (N l' j) from fun l' => nativeBaseChange_repr_tmul e₁ (f l') _]
    change _ = Finsupp.applyAddHom (f l) (∑ l', Finsupp.single (f l') (N l' j))
    rw [map_sum]
    simp [Finsupp.single_apply, hf.eq_iff]
  have h := (key L₁ e₁ deg₁ hhom₁ (f j) (f l)).2
  rw [hdeg₁, hdeg₁] at h
  rw [hNq]
  exact h

end HodgeAtoms

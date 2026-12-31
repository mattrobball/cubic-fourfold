module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

open scoped TensorProduct KaehlerDifferential

namespace HodgeAtoms

section

variable {K A A₀ κ : Type*} [Field K] [CommRing A] [Algebra K A] [CommRing A₀] [Algebra A₀ A]
  (𝒜 : ℤ → Submodule A₀ A) [GradedRing 𝒜] [Field κ] [Algebra A κ] [Algebra K κ]
  [IsScalarTower K A κ]

/-- The Euler derivation at a point: a homogeneous element of degree `d` goes to `d` times its
value. -/
private theorem exists_euler_derivation (hK : ∀ k : K, algebraMap K A k ∈ 𝒜 0) :
    ∃ ε : Derivation K A κ, ∀ d, ∀ a ∈ 𝒜 d, ε a = d • algebraMap A κ a := by
  classical
  let f : A →+ κ := (DirectSum.toAddMonoid fun d =>
    (d • (algebraMap A κ).toAddMonoidHom.comp (𝒜 d).subtype.toAddMonoidHom)).comp
      (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom
  have hf : ∀ d, ∀ a ∈ 𝒜 d, f a = d • algebraMap A κ a := by
    intro d a ha
    change DirectSum.toAddMonoid _ (DirectSum.decompose 𝒜 a) = _
    rw [DirectSum.decompose_of_mem 𝒜 ha, DirectSum.toAddMonoid_of]
    rfl
  have hleib : ∀ a b, f (a * b) = a • f b + b • f a := by
    intro a b
    refine DirectSum.Decomposition.inductionOn 𝒜 ?_ ?_ ?_ a
    · simp
    · intro i a
      refine DirectSum.Decomposition.inductionOn 𝒜 ?_ ?_ ?_ b
      · simp
      · intro j b
        rw [hf _ _ (SetLike.mul_mem_graded a.2 b.2), hf _ _ a.2, hf _ _ b.2, map_mul,
          zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, Algebra.smul_def, Algebra.smul_def]
        push_cast
        ring
      · intro b b' h h'
        rw [mul_add, map_add, h, h', map_add, smul_add, add_smul]
        abel
    · intro a a' h h'
      rw [add_mul, map_add, h, h', map_add, smul_add, add_smul]
      abel
  have hf0 : ∀ k : K, f (algebraMap K A k) = 0 := fun k => by rw [hf 0 _ (hK k), zero_smul]
  let g : A →ₗ[K] κ :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun k a => by
        rw [Algebra.smul_def, hleib, hf0, smul_zero, add_zero, RingHom.id_apply,
          algebraMap_smul] }
  exact ⟨Derivation.mk' g hleib, hf⟩

/-- The differential of a homogeneous element of nonzero degree which does not vanish at the point
is not zero at the point. -/
private theorem tmul_D_ne_zero [CharZero κ] (hK : ∀ k : K, algebraMap K A k ∈ 𝒜 0) (d : ℤ)
    (hd : d ≠ 0) (a : A) (ha : a ∈ 𝒜 d) (hxa : algebraMap A κ a ≠ 0) :
    (1 : κ) ⊗ₜ[A] KaehlerDifferential.D K A a ≠ 0 := by
  obtain ⟨ε, hε⟩ := exists_euler_derivation (κ := κ) 𝒜 hK
  intro h
  have h1 := congrArg (ε.liftKaehlerDifferential.liftBaseChange κ) h
  rw [LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D,
    map_zero, hε d a ha, zsmul_eq_mul] at h1
  exact mul_ne_zero (Int.cast_ne_zero.mpr hd) hxa h1

/-- The selection of homogeneous elements in `exists_homogeneous_basis_kaehler`, for a map `v`
with the formal properties of the differential at a point. -/
private theorem exists_linearIndepOn_homogeneous {E : Type*} [AddCommGroup E] [Module κ E]
    (hK : ∀ k : K, algebraMap K A k ∈ 𝒜 0)
    (hres : ∀ a : A, ∃ k : K, algebraMap K κ k = algebraMap A κ a)
    (hsymm : ∀ d, ∀ a ∈ 𝒜 d, algebraMap A κ a ≠ 0 → ∃ b ∈ 𝒜 (-d), algebraMap A κ b ≠ 0)
    (v : A → E) (hvadd : ∀ a b, v (a + b) = v a + v b)
    (hvmul : ∀ a b, v (a * b) = algebraMap A κ a • v b + algebraMap A κ b • v a)
    (hvK : ∀ k : K, v (algebraMap K A k) = 0)
    (hspanv : Submodule.span κ (Set.range v) = ⊤)
    (heul : ∀ d ≠ 0, ∀ a ∈ 𝒜 d, algebraMap A κ a ≠ 0 → v a ≠ 0) :
    ∃ (k : ℤ) (u : A), u ∈ 𝒜 k ∧ algebraMap A κ u ≠ 0 ∧
      (∀ d, ∀ a ∈ 𝒜 d, algebraMap A κ a ≠ 0 → ∃ j : ℤ, d = j * k) ∧
      ∃ T ⊆ {a | (∃ d, a ∈ 𝒜 d) ∧ algebraMap A κ a = 0} ∪ {u}, LinearIndepOn κ v T ∧
        Submodule.span κ (v '' T) = ⊤ ∧ (k ≠ 0 → u ∈ T) ∧
        (k = 0 → T ⊆ {a | (∃ d, a ∈ 𝒜 d) ∧ algebraMap A κ a = 0}) := by
  classical
  -- The group of degrees which occur at the point.
  let G : AddSubgroup ℤ :=
    { carrier := {d | ∃ a ∈ 𝒜 d, algebraMap A κ a ≠ 0}
      add_mem' := by
        rintro d e ⟨a, ha, hxa⟩ ⟨b, hb, hxb⟩
        exact ⟨a * b, SetLike.mul_mem_graded ha hb, by
          rw [map_mul]
          exact mul_ne_zero hxa hxb⟩
      zero_mem' := ⟨1, SetLike.GradedOne.one_mem, by
        rw [map_one]
        exact one_ne_zero⟩
      neg_mem' := by
        rintro d ⟨a, ha, hxa⟩
        exact hsymm d a ha hxa }
  obtain ⟨⟨k, u, hu, hxu⟩, hgen⟩ := (AddSubgroup.isAddCyclic G).exists_zsmul_surjective
  have hk : ∀ d, ∀ a ∈ 𝒜 d, algebraMap A κ a ≠ 0 → ∃ j : ℤ, d = j * k := by
    intro d a ha hxa
    obtain ⟨j, hj⟩ := hgen ⟨d, a, ha, hxa⟩
    exact ⟨j, by
      have h : j • k = d := congrArg Subtype.val hj
      rw [← h, smul_eq_mul]⟩
  -- The homogeneous elements which vanish at the point.
  let S : Set A := {a | (∃ d, a ∈ 𝒜 d) ∧ algebraMap A κ a = 0}
  have hS0 : ∀ a ∈ 𝒜 0, v a ∈ Submodule.span κ (v '' S) := by
    intro a ha
    obtain ⟨c, hc⟩ := hres a
    have h1 : v a = v (a - algebraMap K A c) := by
      have h2 := hvadd (a - algebraMap K A c) (algebraMap K A c)
      rwa [sub_add_cancel, hvK, add_zero] at h2
    rw [h1]
    refine Submodule.subset_span ⟨_, ⟨⟨0, sub_mem ha (hK c)⟩, ?_⟩, rfl⟩
    rw [map_sub, ← hc, IsScalarTower.algebraMap_apply K A κ, sub_self]
  -- Reduction to homogeneous elements.
  have hhom : ∀ N : Submodule κ E, (∀ d, ∀ a ∈ 𝒜 d, v a ∈ N) → N = ⊤ := by
    intro N hN
    rw [← top_le_iff, ← hspanv, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    refine DirectSum.Decomposition.inductionOn 𝒜 ?_ (fun {i} a => hN i a a.2) ?_ a
    · have := hN 0 0 (zero_mem _)
      exact this
    · intro a b ha hb
      change v (a + b) ∈ N
      rw [hvadd]
      exact add_mem ha hb
  refine ⟨k, u, hu, hxu, hk, ?_⟩
  by_cases hk0 : k = 0
  · have h0 : LinearIndepOn κ v (∅ : Set A) := linearIndepOn_empty _ _
    refine ⟨h0.extend (Set.empty_subset S), (h0.extend_subset _).trans Set.subset_union_left,
      h0.linearIndepOn_extend _, hhom _ fun d a ha => ?_, fun h => absurd hk0 h,
      fun _ => h0.extend_subset _⟩
    have hle : Submodule.span κ (v '' S) ≤
        Submodule.span κ (v '' h0.extend (Set.empty_subset S)) :=
      Submodule.span_le.mpr (h0.image_subset_span_image_extend _)
    by_cases hxa : algebraMap A κ a = 0
    · exact hle (Submodule.subset_span ⟨a, ⟨⟨d, ha⟩, hxa⟩, rfl⟩)
    · obtain ⟨j, hj⟩ := hk d a ha hxa
      rw [hk0, mul_zero] at hj
      exact hle (hS0 a (hj ▸ ha))
  · -- The differential of `u` does not vanish.
    have hvu : v u ≠ 0 := heul k hk0 u hu hxu
    have h0 : LinearIndepOn κ v ({u} : Set A) := LinearIndepOn.singleton hvu
    have hsub : ({u} : Set A) ⊆ S ∪ {u} := Set.subset_union_right
    refine ⟨h0.extend hsub, h0.extend_subset _, h0.linearIndepOn_extend _,
      hhom _ fun d a ha => ?_, fun _ => h0.subset_extend _ rfl, fun h => absurd h hk0⟩
    have hle : Submodule.span κ (v '' (S ∪ {u})) ≤ Submodule.span κ (v '' h0.extend hsub) :=
      Submodule.span_le.mpr (h0.image_subset_span_image_extend _)
    refine hle ?_
    have hS0' : ∀ a ∈ 𝒜 0, v a ∈ Submodule.span κ (v '' (S ∪ {u})) := fun a ha =>
      Submodule.span_mono (Set.image_mono Set.subset_union_left) (hS0 a ha)
    have hvu' : v u ∈ Submodule.span κ (v '' (S ∪ {u})) :=
      Submodule.subset_span ⟨u, Or.inr rfl, rfl⟩
    -- The span is closed under division by elements which do not vanish.
    have hdiv : ∀ (N : Submodule κ E) (a b : A), v (a * b) ∈ N → v b ∈ N →
        algebraMap A κ b ≠ 0 → v a ∈ N := by
      intro N a b hab hb hxb
      have h1 : algebraMap A κ b • v a ∈ N := by
        have h2 := sub_mem hab (N.smul_mem (algebraMap A κ a) hb)
        rwa [hvmul, add_sub_cancel_left] at h2
      have h2 := N.smul_mem (algebraMap A κ b)⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hxb, one_smul] at h2
    have hpow : ∀ (N : Submodule κ E) (b : A), v b ∈ N → ∀ m : ℕ, v (b ^ m) ∈ N := by
      intro N b hb m
      induction m with
      | zero =>
        have h1 := hvK 1
        rw [map_one] at h1
        rw [pow_zero, h1]
        exact zero_mem N
      | succ m ih =>
        rw [pow_succ, hvmul]
        exact add_mem (N.smul_mem _ hb) (N.smul_mem _ ih)
    obtain ⟨u', hu', hxu'⟩ := hsymm k u hu hxu
    have hvu'' : v u' ∈ Submodule.span κ (v '' (S ∪ {u})) := by
      refine hdiv _ u' u (hS0' _ ?_) hvu' hxu
      have := SetLike.mul_mem_graded hu' hu
      rwa [neg_add_cancel] at this
    by_cases hxa : algebraMap A κ a = 0
    · exact Submodule.subset_span ⟨a, Or.inl ⟨⟨d, ha⟩, hxa⟩, rfl⟩
    · obtain ⟨j, hj⟩ := hk d a ha hxa
      obtain ⟨m, hm | hm⟩ := j.eq_nat_or_neg
      · refine hdiv _ a (u' ^ m) (hS0' _ ?_) (hpow _ _ hvu'' m)
          (by rw [map_pow]; exact pow_ne_zero _ hxu')
        have := SetLike.mul_mem_graded ha (SetLike.pow_mem_graded m hu')
        rwa [hj, hm, nsmul_eq_mul, mul_neg, add_neg_cancel] at this
      · refine hdiv _ a (u ^ m) (hS0' _ ?_) (hpow _ _ hvu' m)
          (by rw [map_pow]; exact pow_ne_zero _ hxu)
        have := SetLike.mul_mem_graded ha (SetLike.pow_mem_graded m hu)
        rwa [hj, hm, nsmul_eq_mul, neg_mul, neg_add_cancel] at this

/-- Homogeneous coordinates at a point of a graded algebra. Suppose that the residue field at the
point consists of constants, that its characteristic is zero, and that the degrees of the homogeneous
elements which do not vanish at the point are closed under negation. Then the cotangent space at
the point has a basis formed by differentials of homogeneous elements `z i`. All of them vanish at
the point if these degrees are zero; otherwise exactly one of them does not vanish, and its degree
generates these degrees. -/
theorem exists_homogeneous_basis_kaehler [CharZero κ]
    (hK : ∀ k : K, algebraMap K A k ∈ 𝒜 0)
    (hres : ∀ a : A, ∃ k : K, algebraMap K κ k = algebraMap A κ a)
    (hsymm : ∀ d, ∀ a ∈ 𝒜 d, algebraMap A κ a ≠ 0 → ∃ b ∈ 𝒜 (-d), algebraMap A κ b ≠ 0)
    [FiniteDimensional κ (κ ⊗[A] Ω[A⁄K])] (n : ℕ)
    (hn : Module.finrank κ (κ ⊗[A] Ω[A⁄K]) = n) :
    ∃ (z : Fin n → A) (w : Fin n → ℤ) (k : ℤ), (∀ i, z i ∈ 𝒜 (w i)) ∧
      (∀ d, ∀ a ∈ 𝒜 d, algebraMap A κ a ≠ 0 → k ∣ d) ∧
      ((k = 0 ∧ ∀ i, algebraMap A κ (z i) = 0) ∨
        (k ≠ 0 ∧ ∃ i₀, w i₀ = k ∧ algebraMap A κ (z i₀) ≠ 0 ∧
          ∀ i ≠ i₀, algebraMap A κ (z i) = 0)) ∧
      ∃ b : Module.Basis (Fin n) κ (κ ⊗[A] Ω[A⁄K]),
        ∀ i, b i = 1 ⊗ₜ KaehlerDifferential.D K A (z i) := by
  classical
  let E := κ ⊗[A] Ω[A⁄K]
  let v : A → E := fun a => 1 ⊗ₜ KaehlerDifferential.D K A a
  have hvadd : ∀ a b, v (a + b) = v a + v b := fun a b => by
    change (1 : κ) ⊗ₜ[A] _ = _
    rw [map_add, TensorProduct.tmul_add]
  have hvmul : ∀ a b, v (a * b) = algebraMap A κ a • v b + algebraMap A κ b • v a := by
    intro a b
    change (1 : κ) ⊗ₜ[A] _ = _
    rw [Derivation.leibniz, TensorProduct.tmul_add]
    congr 1 <;>
    · rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]
  have hvK : ∀ k : K, v (algebraMap K A k) = 0 := fun k => by
    change (1 : κ) ⊗ₜ[A] _ = _
    rw [Derivation.map_algebraMap, TensorProduct.tmul_zero]
  have hspanv : Submodule.span κ (Set.range v) = ⊤ := by
    have h1 := Submodule.baseChange_span (R := A) (M := Ω[A⁄K]) (A := κ)
      (Set.range (KaehlerDifferential.D K A))
    rw [KaehlerDifferential.span_range_derivation, Submodule.baseChange_top] at h1
    rw [h1, ← Set.range_comp]
    rfl
  obtain ⟨k, u, hu, hxu, hk, T, hTs, hT, hTspan⟩ := exists_linearIndepOn_homogeneous (K := K) 𝒜 hK
    hres hsymm v hvadd hvmul hvK hspanv (tmul_D_ne_zero 𝒜 hK)
  obtain ⟨hTspan, hTu, hTS⟩ := hTspan
  let bT : Module.Basis T κ E := Module.Basis.mk hT (by
    rw [← hTspan, Set.image_eq_range])
  have hbT : ∀ a : T, bT a = v a := fun a => Module.Basis.mk_apply _ _ _
  have hfin : Finite T := Module.Finite.finite_basis bT
  have hcard : Nat.card T = n := by
    rw [← hn, Module.finrank_eq_nat_card_basis bT]
  let e : T ≃ Fin n := (Finite.equivFin T).trans (finCongr hcard)
  let z : Fin n → A := fun i => (e.symm i : A)
  have hz : ∀ i, z i ∈ {a | (∃ d, a ∈ 𝒜 d) ∧ algebraMap A κ a = 0} ∪ {u} :=
    fun i => hTs (e.symm i).2
  have hw : ∀ i, ∃ w, z i ∈ 𝒜 w ∧ (z i = u → w = k) := by
    intro i
    by_cases h : z i = u
    · exact ⟨k, h ▸ hu, fun _ => rfl⟩
    · obtain ⟨d, hd⟩ := ((hz i).resolve_right h).1
      exact ⟨d, hd, fun h' => absurd h' h⟩
  choose w hw hwu using hw
  refine ⟨z, w, k, hw, fun d a ha hxa => ?_, ?_, bT.reindex e, fun i => ?_⟩
  · obtain ⟨j, hj⟩ := hk d a ha hxa
    exact ⟨j, by rw [hj, mul_comm]⟩
  · by_cases hk0 : k = 0
    · exact Or.inl ⟨hk0, fun i => (hTS hk0 (e.symm i).2).2⟩
    · let i₀ := e ⟨u, hTu hk0⟩
      have hi₀ : z i₀ = u := by simp [z, i₀]
      refine Or.inr ⟨hk0, i₀, hwu i₀ hi₀, hi₀ ▸ hxu, fun i hi => ?_⟩
      refine ((hz i).resolve_right fun h => hi ?_).2
      exact e.symm.injective (Subtype.ext ((show z i = u from h).trans hi₀.symm))
  · rw [Module.Basis.reindex_apply, hbT]

end

end HodgeAtoms

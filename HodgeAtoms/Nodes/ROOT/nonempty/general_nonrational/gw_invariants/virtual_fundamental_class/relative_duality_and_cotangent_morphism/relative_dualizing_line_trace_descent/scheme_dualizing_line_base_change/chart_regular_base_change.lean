module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.lci_curve_chart
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.NoetherianDescent
import TauCeti.Algebra.Regular.SMul
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.RingTheory.Flat.Extensions
import TauCeti.RingTheory.Flat.Locus
import TauCeti.RingTheory.Flat.QuotSMulTop
import TauCeti.RingTheory.Flat.QuotientRegular
import TauCeti.RingTheory.LocalRing.ResidueField.Fiber
import TauCeti.RingTheory.Regular.Flat
import TauCeti.RingTheory.Regular.Localization
import TauCeti.RingTheory.Regular.RegularSequence

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Pointwise

namespace HodgeAtoms

/-! ### Step 1: Noetherian model for a smooth algebra and a list of elements -/

private theorem exists_isNoetherianRing_and_map_eq_one_tmul
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [Algebra.Smooth R B]
    (rs : List B) :
    ∃ (A₀ B₀ : Type u) (_ : CommRing A₀) (_ : CommRing B₀) (_ : Algebra A₀ R)
      (_ : Algebra A₀ B₀), IsNoetherianRing A₀ ∧ Algebra.Smooth A₀ B₀ ∧
        ∃ (e : B ≃ₐ[R] R ⊗[A₀] B₀) (rs₀ : List B₀),
          rs.map e = rs₀.map (fun b => (1 : R) ⊗ₜ[A₀] b) := by
  classical
  obtain ⟨A₁, B₁, _, _, hA₁, _, ⟨e₁⟩⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ R B
  have : IsNoetherianRing A₁ := isNoetherianRing_of_fg hA₁
  let finsetOf (b : B) : Finset (R × B₁) := (TensorProduct.exists_finset (e₁ b)).choose
  have hfinsetOf (b : B) : e₁ b = ∑ p ∈ finsetOf b, p.1 ⊗ₜ[A₁] p.2 :=
    (TensorProduct.exists_finset (e₁ b)).choose_spec
  let coeffs : Finset R := rs.toFinset.biUnion fun b => (finsetOf b).image Prod.fst
  let A₀ : Subalgebra A₁ R := Algebra.adjoin A₁ (coeffs : Set R)
  have hmem (b : B) (hb : b ∈ rs) (p : R × B₁) (hp : p ∈ finsetOf b) : p.1 ∈ A₀ := by
    apply Algebra.subset_adjoin
    rw [Finset.mem_coe]
    exact Finset.mem_biUnion.mpr ⟨b, List.mem_toFinset.mpr hb, Finset.mem_image_of_mem _ hp⟩
  let e : B ≃ₐ[R] R ⊗[A₀] (A₀ ⊗[A₁] B₁) :=
    e₁.trans (Algebra.TensorProduct.cancelBaseChange A₁ A₀ R R B₁).symm
  let liftElem (b : B) (hb : b ∈ rs) : A₀ ⊗[A₁] B₁ :=
    ∑ p ∈ (finsetOf b).attach, (⟨p.val.1, hmem b hb p.val p.property⟩ : A₀) ⊗ₜ[A₁] p.val.2
  have hlift (b : B) (hb : b ∈ rs) : e b = (1 : R) ⊗ₜ[A₀] liftElem b hb := by
    dsimp only [e, liftElem]
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, hfinsetOf b, TensorProduct.tmul_sum,
      map_sum (Algebra.TensorProduct.cancelBaseChange A₁ A₀ R R B₁), ← Finset.sum_attach (finsetOf b)]
    simp [Algebra.smul_def]
  let rs₀ : List (A₀ ⊗[A₁] B₁) := rs.attach.map fun ⟨b, hb⟩ => liftElem b hb
  refine ⟨A₀, A₀ ⊗[A₁] B₁, inferInstance, inferInstance, inferInstance, inferInstance,
    isNoetherianRing_of_fg (Subalgebra.fg_adjoin_finset _), inferInstance, e, rs₀, ?_⟩
  refine List.ext_getElem (by simp [rs₀]) fun i hi₁ hi₂ => ?_
  have hi : i < rs.length := by simpa using hi₁
  simp only [List.getElem_map, rs₀, List.getElem_attach]
  exact hlift rs[i] (List.getElem_mem hi)

/-! ### Step 2: Elementary H₁-Koszul exactness -/

private noncomputable def koszulRelMap {A : Type*} [CommRing A] {n : ℕ} (x : Fin n → A) :
    (Fin n × Fin n → A) →ₗ[A] (Fin n → A) where
  toFun c := ∑ p : Fin n × Fin n, c p • (x p.2 • Pi.single p.1 1 - x p.1 • Pi.single p.2 1)
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

private lemma linearCombination_comp_koszulRelMap {A : Type*} [CommRing A] {n : ℕ}
    (x : Fin n → A) :
    (Fintype.linearCombination A x).comp (koszulRelMap x) = 0 := by
  ext c
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, koszulRelMap, LinearMap.coe_mk,
    AddHom.coe_mk, map_sum, map_smul, map_sub, smul_eq_mul]
  refine Finset.sum_eq_zero fun p _ => ?_
  simp only [Fintype.linearCombination_apply, Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma koszulRelMap_single {A : Type*} [CommRing A] {n : ℕ} (x : Fin n → A)
    (i j : Fin n) :
    koszulRelMap x (Pi.single (i, j) 1) = x j • Pi.single i 1 - x i • Pi.single j 1 := by
  simp [koszulRelMap]

private lemma exact_koszulRelMap_of_isWeaklyRegular {A : Type*} [CommRing A] :
    ∀ {n : ℕ} (x : Fin n → A),
      RingTheory.Sequence.IsWeaklyRegular A (List.ofFn x) →
      Function.Exact (koszulRelMap x) (Fintype.linearCombination A x)
  | 0, x, _ => by
    intro v
    exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => by simp [Fintype.linearCombination_apply]⟩
  | n + 1, x, hx => by
    intro v
    constructor
    · intro hv
      rw [List.ofFn_succ', List.concat_eq_append, RingTheory.Sequence.isWeaklyRegular_append_iff,
        RingTheory.Sequence.isWeaklyRegular_singleton_iff] at hx
      obtain ⟨hx', hlast⟩ := hx
      let x' : Fin n → A := fun i => x i.castSucc
      let y : A := x (Fin.last n)
      have hsum : (∑ i : Fin n, v i.castSucc * x' i) + v (Fin.last n) * y = 0 := by
        simpa [Fintype.linearCombination_apply, Fin.sum_univ_castSucc, smul_eq_mul, x', y] using hv
      have hy_mem : y * v (Fin.last n) ∈ Ideal.ofList (List.ofFn x') := by
        have h1 : y * v (Fin.last n) = ∑ i : Fin n, (-v i.castSucc) * x' i := by
          have := eq_neg_of_add_eq_zero_right hsum
          rw [mul_comm, this, ← Finset.sum_neg_distrib]
          congr 1; ext i; ring
        rw [h1, Ideal.ofList_ofFn]
        exact Ideal.sum_mem _ fun i _ =>
          Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      have hv_last : v (Fin.last n) ∈ Ideal.ofList (List.ofFn x') := by
        have hreg : IsSMulRegular (A ⧸ Ideal.ofList (List.ofFn x')) y := by
          have htop : (Ideal.ofList (List.ofFn x') • ⊤ : Submodule A A) =
              Ideal.ofList (List.ofFn x') := by
            rw [smul_eq_mul, Ideal.mul_top]
          rwa [htop] at hlast
        have h0 : y • Ideal.Quotient.mk (Ideal.ofList (List.ofFn x')) (v (Fin.last n)) = 0 := by
          rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
            Ideal.Quotient.eq_zero_iff_mem]
          exact hy_mem
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        exact hreg (h0.trans (smul_zero y).symm)
      rw [Ideal.ofList_ofFn, Ideal.mem_span_range_iff_exists_fun] at hv_last
      obtain ⟨c, hc⟩ := hv_last
      let rel : Fin (n + 1) → A :=
        ∑ i : Fin n, c i • (y • Pi.single i.castSucc 1 - x' i • Pi.single (Fin.last n) 1)
      have hrel_mem : rel ∈ LinearMap.range (koszulRelMap x) := by
        refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
        exact ⟨Pi.single (i.castSucc, Fin.last n) 1, koszulRelMap_single x i.castSucc (Fin.last n)⟩
      let w : Fin (n + 1) → A := v + rel
      have hw_last : w (Fin.last n) = 0 := by
        simp only [w, rel, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
          Pi.single_apply, (Fin.castSucc_ne_last _).symm, ↓reduceIte, smul_eq_mul,
          mul_zero, mul_one, zero_sub, mul_neg, Finset.sum_neg_distrib]
        rw [hc]; ring
      have hw_lin : Fintype.linearCombination A x w = 0 := by
        have hrel0 : Fintype.linearCombination A x rel = 0 := by
          obtain ⟨u, hu⟩ := hrel_mem
          rw [← hu]
          exact LinearMap.congr_fun (linearCombination_comp_koszulRelMap x) u
        rw [map_add, hv, hrel0, add_zero]
      let w' : Fin n → A := fun i => w i.castSucc
      have hw'_lin : Fintype.linearCombination A x' w' = 0 := by
        simpa [Fintype.linearCombination_apply, Fin.sum_univ_castSucc, hw_last, x', w'] using hw_lin
      obtain ⟨u', hu'⟩ := (exact_koszulRelMap_of_isWeaklyRegular x' hx' w').mp hw'_lin
      let u : Fin (n + 1) × Fin (n + 1) → A := fun p =>
        Fin.lastCases 0 (fun i => Fin.lastCases 0 (fun j => u' (i, j)) p.2) p.1
      have hu : koszulRelMap x u = w := by
        have hsum_u : koszulRelMap x u =
            ∑ p : Fin n × Fin n, u' p •
              (x' p.2 • Pi.single p.1.castSucc 1 - x' p.1 • Pi.single p.2.castSucc 1) := by
          dsimp only [koszulRelMap, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
          simp only [u, Fin.lastCases_last, zero_smul, Finset.sum_const_zero, add_zero]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_castSucc]
          simp [Fin.lastCases_castSucc, Fin.lastCases_last, x']
        ext k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · rw [hw_last, hsum_u]
          simp [Fin.castSucc_ne_last]
        · have hj := congrFun hu' j
          rw [hsum_u]
          simpa [koszulRelMap, w', Pi.single_apply, Fin.castSucc_inj] using hj
      have hw_mem : w ∈ LinearMap.range (koszulRelMap x) := ⟨u, hu⟩
      have hv_eq : v = w - rel := by simp [w]
      rw [hv_eq]
      exact Submodule.sub_mem _ hw_mem hrel_mem
    · rintro ⟨c, rfl⟩
      exact LinearMap.congr_fun (linearCombination_comp_koszulRelMap x) c

private lemma isWeaklyRegular_of_exact_koszulRelMap_of_isLocalRing
    {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    ∀ {n : ℕ} (x : Fin n → A),
      (∀ i, x i ∈ IsLocalRing.maximalIdeal A) →
      Function.Exact (koszulRelMap x) (Fintype.linearCombination A x) →
      RingTheory.Sequence.IsWeaklyRegular A (List.ofFn x)
  | 0, _, _, _ => by simp
  | n + 1, x, hxm, hex => by
    let x' : Fin n → A := fun i => x i.castSucc
    let y : A := x (Fin.last n)
    have hdecompose (u : Fin (n + 1) × Fin (n + 1) → A) :
        ∃ (u' : Fin n × Fin n → A) (b : Fin n → A),
          (∀ j : Fin n, koszulRelMap x u j.castSucc =
            koszulRelMap x' u' j + y * b j) ∧
          koszulRelMap x u (Fin.last n) = -Fintype.linearCombination A x' b := by
      let u' : Fin n × Fin n → A := fun p => u (p.1.castSucc, p.2.castSucc)
      let b : Fin n → A := fun i => u (i.castSucc, Fin.last n) - u (Fin.last n, i.castSucc)
      refine ⟨u', b, fun j => ?_, ?_⟩
      · dsimp only [koszulRelMap, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
        rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
        simp only [Fin.castSucc_ne_last, ↓reduceIte, mul_zero, zero_sub]
        have h1 : ∑ i : Fin n, ∑ k : Fin (n + 1),
            u (i.castSucc, k) * (x k * (if j.castSucc = i.castSucc then (1 : A) else 0) -
              x i.castSucc * (if j.castSucc = k then 1 else 0)) =
            (∑ p : Fin n × Fin n,
              u' p * (x' p.2 * (if j = p.1 then (1 : A) else 0) -
                x' p.1 * (if j = p.2 then 1 else 0))) +
            u (j.castSucc, Fin.last n) * y := by
          rw [Fintype.sum_prod_type]
          trans (∑ i : Fin n, ((∑ k : Fin n, u (i.castSucc, k.castSucc) *
              (x' k * (if j = i then (1 : A) else 0) - x' i * (if j = k then 1 else 0))) +
              u (i.castSucc, Fin.last n) * (y * (if j = i then 1 else 0))))
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [Fin.sum_univ_castSucc]
            simp [Fin.castSucc_inj, Fin.castSucc_ne_last, x', y]
          · rw [Finset.sum_add_distrib]
            congr 1
            simp [Finset.sum_ite_eq, mul_comm]
        have h2 : ∑ k : Fin (n + 1),
            u (Fin.last n, k) * -(y * (if j.castSucc = k then (1 : A) else 0)) =
            -(u (Fin.last n, j.castSucc) * y) := by
          rw [Fin.sum_univ_castSucc]
          simp [Fin.castSucc_inj, Fin.castSucc_ne_last, y, mul_comm]
        rw [h1, h2]
        simp only [b]; ring
      · dsimp only [koszulRelMap, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul,
          Fintype.linearCombination_apply]
        rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
        have h1 : ∑ i : Fin n, ∑ k : Fin (n + 1),
            u (i.castSucc, k) * (x k * (if Fin.last n = i.castSucc then (1 : A) else 0) -
              x i.castSucc * (if Fin.last n = k then 1 else 0)) =
            -(∑ i : Fin n, u (i.castSucc, Fin.last n) * x' i) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_castSucc]
          simp [(Fin.castSucc_ne_last _).symm, x']
        have h2 : ∑ k : Fin (n + 1),
            u (Fin.last n, k) * (x k * (if Fin.last n = Fin.last n then (1 : A) else 0) -
              x (Fin.last n) * (if Fin.last n = k then 1 else 0)) =
            ∑ i : Fin n, u (Fin.last n, i.castSucc) * x' i := by
          rw [Fin.sum_univ_castSucc]
          simp [(Fin.castSucc_ne_last _).symm, x']
        rw [h1, h2, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [b]; ring
    -- Claim 1: `y` is regular on `A ⧸ Ideal.ofList (List.ofFn x')`.
    have hy_reg : IsSMulRegular (A ⧸ Ideal.ofList (List.ofFn x')) y := by
      intro q₁ q₂ hq
      obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
      obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      have hya : y * (a₁ - a₂) ∈ Ideal.ofList (List.ofFn x') := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, mul_sub]
        exact sub_eq_zero.mpr (by simpa [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using hq)
      rw [Ideal.ofList_ofFn, Ideal.mem_span_range_iff_exists_fun] at hya
      obtain ⟨v', hv'⟩ := hya
      let v : Fin (n + 1) → A := Fin.lastCases (a₁ - a₂) (fun i => -v' i)
      have hv0 : Fintype.linearCombination A x v = 0 := by
        rw [Fintype.linearCombination_apply, Fin.sum_univ_castSucc]
        simp only [v, Fin.lastCases_castSucc, Fin.lastCases_last, smul_eq_mul, neg_mul,
          Finset.sum_neg_distrib]
        have : ∑ i : Fin n, v' i * x i.castSucc = y * (a₁ - a₂) := by
          simpa [x', smul_eq_mul] using hv'
        rw [this]; ring
      obtain ⟨u, hu⟩ := (hex v).mp hv0
      obtain ⟨_, b, _, hlast⟩ := hdecompose u
      have ha : a₁ - a₂ = -Fintype.linearCombination A x' b := by
        have := congrFun hu (Fin.last n)
        simpa [v] using this.symm.trans hlast
      rw [ha, Ideal.ofList_ofFn, Fintype.linearCombination_apply, ← Finset.sum_neg_distrib]
      exact Ideal.sum_mem _ fun i _ => by
        rw [smul_eq_mul, ← neg_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    -- Claim 2: `Function.Exact (koszulRelMap x') (Fintype.linearCombination A x')` by Nakayama.
    have hex' : Function.Exact (koszulRelMap x') (Fintype.linearCombination A x') := by
      let K : Submodule A (Fin n → A) := LinearMap.ker (Fintype.linearCombination A x')
      let R : Submodule A (Fin n → A) := LinearMap.range (koszulRelMap x')
      have hRK : R ≤ K := by
        rintro _ ⟨u', rfl⟩
        exact LinearMap.congr_fun (linearCombination_comp_koszulRelMap x') u'
      let Q := K ⧸ R.comap K.subtype
      have hQfg : (⊤ : Submodule A Q).FG := by
        have : Module.Finite A K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
        exact Module.Finite.fg_top
      have hQle : (⊤ : Submodule A Q) ≤ Ideal.span {y} • (⊤ : Submodule A Q) := by
        rintro q _
        obtain ⟨⟨v', hv'⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        let v : Fin (n + 1) → A := Fin.lastCases 0 v'
        have hv0 : Fintype.linearCombination A x v = 0 := by
          rw [Fintype.linearCombination_apply, Fin.sum_univ_castSucc]
          rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hv'
          simpa [v, x'] using hv'
        obtain ⟨u, hu⟩ := (hex v).mp hv0
        obtain ⟨u', b, hcast, hlast⟩ := hdecompose u
        have hbK : b ∈ K := by
          have h0 : (0 : A) = -Fintype.linearCombination A x' b := by
            have := congrFun hu (Fin.last n)
            simpa [v] using this.symm.trans hlast
          exact neg_eq_zero.mp h0.symm
        have hv'eq : v' - y • b = koszulRelMap x' u' := by
          ext j
          have hj := congrFun hu j.castSucc
          have hj' := hcast j
          simp only [v, Fin.lastCases_castSucc] at hj
          rw [hj'] at hj
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [← hj]; ring
        have hqeq : Submodule.Quotient.mk (p := R.comap K.subtype) ⟨v', hv'⟩ =
            y • Submodule.Quotient.mk (p := R.comap K.subtype) ⟨b, hbK⟩ := by
          change (R.comap K.subtype).mkQ ⟨v', hv'⟩ = y • (R.comap K.subtype).mkQ ⟨b, hbK⟩
          rw [← sub_eq_zero, ← map_smul, ← map_sub, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          exact ⟨u', hv'eq.symm⟩
        rw [hqeq]
        exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
      have hQbot : (⊤ : Submodule A Q) = ⊥ :=
        (Submodule.eq_smul_of_le_smul_of_le_jacobson (J := ⊥) hQfg hQle (by
          rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.span_singleton_le_iff_mem]
          exact hxm (Fin.last n))).trans (Submodule.bot_smul _)
      intro v'
      constructor
      · intro hv'
        have h0 : Submodule.Quotient.mk (p := R.comap K.subtype) ⟨v', hv'⟩ = 0 := by
          have : Submodule.Quotient.mk (p := R.comap K.subtype) ⟨v', hv'⟩ ∈ (⊥ : Submodule A Q) := by
            rw [← hQbot]; trivial
          exact this
        rwa [Submodule.Quotient.mk_eq_zero] at h0
      · rintro ⟨u', rfl⟩
        exact LinearMap.congr_fun (linearCombination_comp_koszulRelMap x') u'
    rw [List.ofFn_succ', List.concat_eq_append, RingTheory.Sequence.isWeaklyRegular_append_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    refine ⟨isWeaklyRegular_of_exact_koszulRelMap_of_isLocalRing x' (fun i => hxm i.castSucc) hex', ?_⟩
    have htop : (Ideal.ofList (List.ofFn x') • ⊤ : Submodule A A) =
        Ideal.ofList (List.ofFn x') := by
      rw [smul_eq_mul, Ideal.mul_top]
    rwa [htop]

private lemma exact_koszulRelMap_tensorProduct
    {R B S : Type u} [CommRing R] [CommRing B] [CommRing S] [Algebra R B] [Algebra R S]
    [Module.Flat R B] {n : ℕ} (x : Fin n → B)
    [Module.Flat R (B ⧸ Ideal.ofList (List.ofFn x))]
    (hex : Function.Exact (koszulRelMap x) (Fintype.linearCombination B x)) :
    Function.Exact (koszulRelMap (fun i => (1 : S) ⊗ₜ[R] x i))
      (Fintype.linearCombination (S ⊗[R] B) (fun i => (1 : S) ⊗ₜ[R] x i)) := by
  let I : Ideal B := Ideal.ofList (List.ofFn x)
  let d₀ : (Fin n → B) →ₗ[R] B := (Fintype.linearCombination B x).restrictScalars R
  let d₁ : (Fin n × Fin n → B) →ₗ[R] (Fin n → B) := (koszulRelMap x).restrictScalars R
  let π : B →ₗ[R] B ⧸ I := (Ideal.Quotient.mkₐ R I).toLinearMap
  have hrange : LinearMap.range d₀ = I.restrictScalars R := by
    ext b
    change b ∈ LinearMap.range (Fintype.linearCombination B x) ↔ b ∈ I
    simp only [LinearMap.mem_range, I, Ideal.ofList_ofFn,
      Ideal.mem_span_range_iff_exists_fun, Fintype.linearCombination_apply, smul_eq_mul]
  -- `0 → ker π → B → B ⧸ I → 0` has flat middle and right, so `ker π` is flat over `R`.
  have hexπ : Function.Exact (LinearMap.ker π).subtype π := LinearMap.exact_subtype_ker_map π
  have hkerπ_flat : Module.Flat R (LinearMap.ker π) :=
    hexπ.flat_left_of_injective_of_surjective Subtype.val_injective Ideal.Quotient.mk_surjective
  have hkerπ_eq : LinearMap.ker π = LinearMap.range d₀ := by
    rw [hrange]
    ext b
    simp [π, Ideal.Quotient.eq_zero_iff_mem]
  have hπ_inj : Function.Injective ((LinearMap.ker π).subtype.lTensor S) :=
    LinearMap.lTensor_injective_of_exact_of_flat π Ideal.Quotient.mk_surjective
      (LinearMap.ker π).subtype Subtype.val_injective hexπ S
  -- Factor `d₀` onto `ker π`: `0 → ker d₀ → (Fin n → B) → ker π → 0`.
  let d₀' : (Fin n → B) →ₗ[R] LinearMap.ker π := d₀.codRestrict (LinearMap.ker π) fun v => by
    rw [hkerπ_eq]; exact LinearMap.mem_range_self d₀ v
  have hd₀'_surj : Function.Surjective d₀' := by
    rintro ⟨b, hb⟩
    rw [hkerπ_eq] at hb
    obtain ⟨v, hv⟩ := hb
    exact ⟨v, Subtype.ext hv⟩
  have hkerd₀ : LinearMap.ker d₀' = LinearMap.ker d₀ := by
    ext v; simp [d₀']
  have hex₀ : Function.Exact (LinearMap.ker d₀').subtype d₀' := LinearMap.exact_subtype_ker_map d₀'
  have hExactTensor : Function.Exact (d₁.lTensor S) (d₀.lTensor S) := by
    intro z
    constructor
    · intro hz
      have hz' : d₀'.lTensor S z = 0 := by
        apply hπ_inj
        rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
        exact hz
      obtain ⟨w, rfl⟩ := (_root_.lTensor_exact S hex₀ hd₀'_surj z).mp hz'
      let d₁' : (Fin n × Fin n → B) →ₗ[R] LinearMap.ker d₀' :=
        d₁.codRestrict (LinearMap.ker d₀') fun c => by
          rw [hkerd₀]
          exact LinearMap.congr_fun (linearCombination_comp_koszulRelMap x) c
      have hd₁'_surj : Function.Surjective d₁' := by
        rintro ⟨v, hv⟩
        rw [hkerd₀] at hv
        obtain ⟨c, hc⟩ := (hex v).mp hv
        exact ⟨c, Subtype.ext hc⟩
      obtain ⟨t, rfl⟩ := LinearMap.lTensor_surjective S hd₁'_surj w
      exact ⟨t, by rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]; rfl⟩
    · rintro ⟨t, rfl⟩
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      have hcomp : d₀.comp d₁ = 0 :=
        LinearMap.ext fun c => LinearMap.congr_fun (linearCombination_comp_koszulRelMap x) c
      rw [hcomp, LinearMap.lTensor_zero, LinearMap.zero_apply]
  -- Transport along `TensorProduct.piRight R S S _`.
  let e1 : S ⊗[R] (Fin n → B) ≃ₗ[S] (Fin n → S ⊗[R] B) :=
    TensorProduct.piRight R S S (fun _ : Fin n => B)
  let e2 : S ⊗[R] (Fin n × Fin n → B) ≃ₗ[S] (Fin n × Fin n → S ⊗[R] B) :=
    TensorProduct.piRight R S S (fun _ : Fin n × Fin n => B)
  have hd₀_comm : ∀ z : S ⊗[R] (Fin n → B),
      Fintype.linearCombination (S ⊗[R] B) (fun i => (1 : S) ⊗ₜ[R] x i) (e1 z) =
        d₀.lTensor S z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp [map_add, ha, hb]
    | tmul s v =>
      simp [e1, d₀, Fintype.linearCombination_apply, TensorProduct.tmul_sum,
        Algebra.TensorProduct.tmul_mul_tmul, smul_eq_mul, mul_comm]
  have hd₁_comm : ∀ t : S ⊗[R] (Fin n × Fin n → B),
      koszulRelMap (fun i => (1 : S) ⊗ₜ[R] x i) (e2 t) = e1 (d₁.lTensor S t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp [map_add, ha, hb]
    | tmul s c =>
      ext k
      simp only [e1, e2, d₁, koszulRelMap, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply,
        TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, Finset.sum_apply,
        Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;>
        simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_neg,
          mul_sub]
  intro v
  obtain ⟨z, rfl⟩ := e1.surjective v
  rw [hd₀_comm z]
  constructor
  · intro hz
    obtain ⟨t, ht⟩ := (hExactTensor z).mp hz
    exact ⟨e2 t, (hd₁_comm t).trans (congrArg e1 ht)⟩
  · rintro ⟨w, hw⟩
    obtain ⟨t, rfl⟩ := e2.surjective w
    rw [hd₁_comm t] at hw
    exact (hExactTensor z).mpr ⟨t, e1.injective hw⟩

private lemma exact_koszulRelMap_localization
    {A : Type u} [CommRing A] (M : Submonoid A) (S : Type u) [CommRing S] [Algebra A S]
    [IsLocalization M S] {n : ℕ} (x : Fin n → A)
    (hex : Function.Exact (koszulRelMap x) (Fintype.linearCombination A x)) :
    Function.Exact (koszulRelMap (fun i => algebraMap A S (x i)))
      (Fintype.linearCombination S (fun i => algebraMap A S (x i))) := by
  intro v
  constructor
  · intro hv
    -- Clear denominators for `v : Fin n → S`.
    have hex_denom : ∃ (s : M) (w : Fin n → A), ∀ i, algebraMap A S (s : A) * v i = algebraMap A S (w i) := by
      classical
      have h1 : ∀ i : Fin n, ∃ a : A, ∃ s : M, v i = IsLocalization.mk' S a s := fun i => by
        obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective M (v i)
        exact ⟨a, s, hs.symm⟩
      choose a s hs using h1
      let P : M := ∏ i : Fin n, s i
      refine ⟨P, fun i => (∏ j ∈ Finset.univ.erase i, (s j : A)) * a i, fun i => ?_⟩
      rw [hs i, map_mul, show (P : A) = (∏ j ∈ Finset.univ.erase i, (s j : A)) * (s i : A) by
        change M.subtype (∏ i, s i) = _
        rw [map_prod]
        change (∏ j, (s j : A)) = _
        rw [← Finset.mul_prod_erase Finset.univ (fun j => (s j : A)) (Finset.mem_univ i), mul_comm]]
      rw [map_mul, mul_assoc, IsLocalization.mul_mk'_eq_mk'_of_mul,
        IsLocalization.mk'_mul_cancel_left]
    obtain ⟨s, w, hw⟩ := hex_denom
    have hw_zero : algebraMap A S (Fintype.linearCombination A x w) = 0 := by
      rw [Fintype.linearCombination_apply, map_sum]
      trans algebraMap A S (s : A) * Fintype.linearCombination S (fun i => algebraMap A S (x i)) v
      · rw [Fintype.linearCombination_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [smul_eq_mul, map_mul, ← mul_assoc, hw i]
      · rw [hv, mul_zero]
    obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff M S _).mp hw_zero
    let w' : Fin n → A := fun i => (t : A) * w i
    have hw'0 : Fintype.linearCombination A x w' = 0 := by
      have : Fintype.linearCombination A x w' = (t : A) * Fintype.linearCombination A x w := by
        simp [w', Fintype.linearCombination_apply, Finset.mul_sum, smul_eq_mul, mul_assoc]
      rw [this, ht]
    obtain ⟨c, hc⟩ := (hex w').mp hw'0
    let st : M := t * s
    have hunit : IsUnit (algebraMap A S (st : A)) := IsLocalization.map_units S st
    let cS : Fin n × Fin n → S := fun p => (↑hunit.unit⁻¹ : S) * algebraMap A S (c p)
    refine ⟨cS, ?_⟩
    ext i
    apply hunit.mul_left_cancel
    have hci : algebraMap A S (st : A) * koszulRelMap (fun i => algebraMap A S (x i)) cS i =
        algebraMap A S (koszulRelMap x c i) := by
      simp only [koszulRelMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        Pi.sub_apply, Pi.single_apply, smul_eq_mul, map_sum, map_mul, map_sub, Finset.mul_sum, cS]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hinv : algebraMap A S (st : A) * (↑hunit.unit⁻¹ : S) = 1 := hunit.mul_val_inv
      rw [← mul_assoc, ← mul_assoc, hinv, one_mul]
      by_cases h1 : i = p.1 <;> by_cases h2 : i = p.2 <;> simp [h1, h2]
    rw [hci, hc]
    simp only [w', st, Submonoid.coe_mul, map_mul, mul_assoc, hw i]
  · rintro ⟨c, rfl⟩
    exact LinearMap.congr_fun (linearCombination_comp_koszulRelMap _) c

/-! ### Step 4: Inductive local criterion over Noetherian local rings -/

private lemma isWeaklyRegular_and_flat_of_closedFiber
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsNoetherianRing R] [IsLocalRing S] [IsNoetherianRing S]
    [IsLocalHom (algebraMap R S)] :
    ∀ (rs : List S) (J : Ideal S) [Module.Flat R (S ⧸ J)],
      RingTheory.Sequence.IsWeaklyRegular
        ((S ⧸ J) ⧸ ((IsLocalRing.maximalIdeal R).map (algebraMap R S) • ⊤ : Submodule S (S ⧸ J))) rs →
      RingTheory.Sequence.IsWeaklyRegular (S ⧸ J) rs ∧
        ∀ j ≤ rs.length, Module.Flat R (S ⧸ (J ⊔ Ideal.ofList (rs.take j)))
  | [], J, _, _ => by
    refine ⟨by simp, fun j hj => ?_⟩
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    rw [List.take_zero, Ideal.ofList_nil, sup_bot_eq]
    infer_instance
  | a :: rs, J, _, hreg => by
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hreg
    obtain ⟨ha, htail⟩ := hreg
    have haN : IsSMulRegular (S ⧸ J) a := Module.Flat.isSMulRegular_of_isSMulRegular_quotient ha
    have hQflat : Module.Flat R (QuotSMulTop a (S ⧸ J)) :=
      Module.Flat.quotSMulTop_of_isSMulRegular_quotient ha
    have hmkQ_top (I₀ : Ideal S) : Submodule.map I₀.mkQ (⊤ : Submodule S S) = ⊤ := by
      rw [Submodule.map_top, Submodule.range_mkQ]
    let J' : Ideal S := J ⊔ Ideal.span {a}
    have heQ_sub : (a • ⊤ : Submodule S (S ⧸ J)) = Submodule.map J.mkQ J' := by
      rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq,
        ← Submodule.ideal_span_singleton_smul, ← hmkQ_top J, ← Submodule.map_smul'',
        smul_eq_mul, Ideal.mul_top]
    let eQ : QuotSMulTop a (S ⧸ J) ≃ₗ[S] S ⧸ J' :=
      (Submodule.quotEquivOfEq _ _ heQ_sub).trans
        (Submodule.quotientQuotientEquivQuotient J J' le_sup_left)
    have hJ'flat : Module.Flat R (S ⧸ J') := Module.Flat.of_linearEquiv (eQ.symm.restrictScalars R)
    let mS : Ideal S := (IsLocalRing.maximalIdeal R).map (algebraMap R S)
    -- Identify `(S ⧸ J') ⧸ mS • ⊤` with `QuotSMulTop a ((S ⧸ J) ⧸ mS • ⊤)`.
    let Q₁ := (S ⧸ J') ⧸ (mS • ⊤ : Submodule S (S ⧸ J'))
    let Q₂ := QuotSMulTop a ((S ⧸ J) ⧸ (mS • ⊤ : Submodule S (S ⧸ J)))
    let K : Ideal S := J' ⊔ mS
    have hK₁ : (mS • ⊤ : Submodule S (S ⧸ J')) = Submodule.map J'.mkQ K := by
      rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq,
        ← hmkQ_top J', ← Submodule.map_smul'', smul_eq_mul, Ideal.mul_top]
    let e₁ : Q₁ ≃ₗ[S] S ⧸ K :=
      (Submodule.quotEquivOfEq _ _ hK₁).trans
        (Submodule.quotientQuotientEquivQuotient J' K le_sup_left)
    let Jm : Ideal S := J ⊔ mS
    have hJm : (mS • ⊤ : Submodule S (S ⧸ J)) = Submodule.map J.mkQ Jm := by
      rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq,
        ← hmkQ_top J, ← Submodule.map_smul'', smul_eq_mul, Ideal.mul_top]
    let eJm : ((S ⧸ J) ⧸ (mS • ⊤ : Submodule S (S ⧸ J))) ≃ₗ[S] S ⧸ Jm :=
      (Submodule.quotEquivOfEq _ _ hJm).trans
        (Submodule.quotientQuotientEquivQuotient J Jm le_sup_left)
    have hKeq : Jm ⊔ Ideal.span {a} = K := by
      dsimp only [Jm, K, J']
      rw [sup_assoc, sup_comm mS (Ideal.span {a}), ← sup_assoc]
    have hK₂ : (a • ⊤ : Submodule S (S ⧸ Jm)) = Submodule.map Jm.mkQ K := by
      rw [← hKeq, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq,
        ← Submodule.ideal_span_singleton_smul, ← hmkQ_top Jm, ← Submodule.map_smul'',
        smul_eq_mul, Ideal.mul_top]
    let e₂ : Q₂ ≃ₗ[S] S ⧸ K :=
      (Submodule.Quotient.equiv _ _ eJm (by
        rw [Submodule.map_pointwise_smul, Submodule.map_top,
          LinearMap.range_eq_top.mpr eJm.surjective])).trans
        ((Submodule.quotEquivOfEq _ _ hK₂).trans
          (Submodule.quotientQuotientEquivQuotient Jm K (by rw [← hKeq]; exact le_sup_left)))
    have htail' : RingTheory.Sequence.IsWeaklyRegular Q₁ rs :=
      (e₁.trans e₂.symm).isWeaklyRegular_congr rs |>.mpr htail
    obtain ⟨hreg_tail, hflat_tail⟩ :=
      isWeaklyRegular_and_flat_of_closedFiber rs J' htail'
    have hreg_quot : RingTheory.Sequence.IsWeaklyRegular (QuotSMulTop a (S ⧸ J)) rs :=
      (eQ.isWeaklyRegular_congr rs).mpr hreg_tail
    refine ⟨(RingTheory.Sequence.isWeaklyRegular_cons_iff (S ⧸ J) a rs).mpr ⟨haN, hreg_quot⟩, ?_⟩
    intro j hj
    cases j with
    | zero =>
      rw [List.take_zero, Ideal.ofList_nil, sup_bot_eq]
      infer_instance
    | succ j =>
      have hj' : j ≤ rs.length := Nat.le_of_succ_le_succ hj
      have hfj := hflat_tail j hj'
      have heq : J ⊔ Ideal.ofList ((a :: rs).take (j + 1)) = J' ⊔ Ideal.ofList (rs.take j) := by
        rw [List.take_succ_cons, Ideal.ofList_cons, sup_assoc]
      rw [heq]
      exact hfj

/-! ### Step 5b: Base change of a weakly regular sequence with flat intermediate quotients -/

private lemma isWeaklyRegular_tensorProduct_of_flat_prefixes
    {A₀ R' : Type u} [CommRing A₀] [CommRing R'] [Algebra A₀ R'] :
    ∀ {B₀ : Type u} [CommRing B₀] [Algebra A₀ B₀] (rs : List B₀),
      RingTheory.Sequence.IsWeaklyRegular B₀ rs →
      (∀ j ≤ rs.length, Module.Flat A₀ (B₀ ⧸ Ideal.ofList (rs.take j))) →
      RingTheory.Sequence.IsWeaklyRegular (R' ⊗[A₀] B₀)
        (rs.map fun b => (1 : R') ⊗ₜ[A₀] b)
  | _, _, _, [], _, _ => by simp
  | B₀, _, _, a :: rs, hreg, hflat => by
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hreg
    obtain ⟨ha, htail⟩ := hreg
    have hflat1 : Module.Flat A₀ (B₀ ⧸ Ideal.span {a}) := by
      have h1 := hflat 1 (Nat.succ_le_succ (Nat.zero_le _))
      rw [List.take_succ_cons, List.take_zero, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq] at h1
      exact h1
    have ha' : IsSMulRegular (R' ⊗[A₀] B₀) ((1 : R') ⊗ₜ[A₀] a) :=
      Module.Flat.isSMulRegular_one_tmul_of_quotient_span_singleton ha R'
    let Q := B₀ ⧸ Ideal.span {a}
    have hregQ : RingTheory.Sequence.IsWeaklyRegular Q (rs.map (Ideal.Quotient.mk (Ideal.span {a}))) := by
      have eQ : QuotSMulTop a B₀ ≃ₗ[B₀] Q :=
        Submodule.quotEquivOfEq _ _ (by
          rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top])
      have h1 : RingTheory.Sequence.IsWeaklyRegular Q rs :=
        (eQ.isWeaklyRegular_congr rs).mp htail
      exact (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff
        (R := B₀) (S := Q) (M := Q) rs).mpr h1
    have hflatQ : ∀ j ≤ (rs.map (Ideal.Quotient.mk (Ideal.span {a}))).length,
        Module.Flat A₀ (Q ⧸ Ideal.ofList ((rs.map (Ideal.Quotient.mk (Ideal.span {a}))).take j)) := by
      intro j hj
      rw [List.length_map] at hj
      have hf := hflat (j + 1) (Nat.succ_le_succ hj)
      have hmap : Ideal.ofList ((rs.map (Ideal.Quotient.mk (Ideal.span {a}))).take j) =
          (Ideal.ofList ((a :: rs).take (j + 1))).map (Ideal.Quotient.mk (Ideal.span {a})) := by
        rw [List.take_succ_cons, Ideal.ofList_cons, Ideal.map_sup,
          Ideal.map_quotient_self, bot_sup_eq, ← List.map_take, Ideal.map_ofList]
      rw [hmap]
      have hle : Ideal.span {a} ≤ Ideal.ofList ((a :: rs).take (j + 1)) := by
        rw [List.take_succ_cons, Ideal.ofList_cons]; exact le_sup_left
      exact Module.Flat.of_linearEquiv
        (DoubleQuot.quotQuotEquivQuotOfLEₐ A₀ hle).toLinearEquiv
    have hIH := isWeaklyRegular_tensorProduct_of_flat_prefixes (A₀ := A₀) (R' := R') (B₀ := Q)
      (rs.map (Ideal.Quotient.mk (Ideal.span {a}))) hregQ hflatQ
    -- Transport `R' ⊗[A₀] Q` to `QuotSMulTop ((1 : R') ⊗ₜ a) (R' ⊗[A₀] B₀)`.
    let f : R' ⊗[A₀] B₀ →ₐ[R'] R' ⊗[A₀] Q :=
      Algebra.TensorProduct.map (AlgHom.id R' R') (Ideal.Quotient.mkₐ A₀ (Ideal.span {a}))
    let : Algebra (R' ⊗[A₀] B₀) (R' ⊗[A₀] Q) := f.toRingHom.toAlgebra
    let eT : QuotSMulTop ((1 : R') ⊗ₜ[A₀] a) (R' ⊗[A₀] B₀) ≃ₗ[R' ⊗[A₀] B₀] R' ⊗[A₀] Q := by
      have hf_surj : Function.Surjective f :=
        LinearMap.lTensor_surjective R' Ideal.Quotient.mk_surjective
      have hf_ker : RingHom.ker f.toRingHom = Ideal.span {(1 : R') ⊗ₜ[A₀] a} := by
        ext z
        rw [RingHom.mem_ker]
        have hker_lin : LinearMap.ker (LinearMap.lTensor R' (Ideal.Quotient.mkₐ A₀ (Ideal.span {a})).toLinearMap) =
            LinearMap.range (LinearMap.lTensor R' (LinearMap.mulLeft A₀ a)) := by
          have hex : Function.Exact (LinearMap.mulLeft A₀ a)
              (Ideal.Quotient.mkₐ A₀ (Ideal.span {a})).toLinearMap := fun y => by
            simp [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton', mul_comm]
          exact (_root_.lTensor_exact R' hex Ideal.Quotient.mk_surjective).linearMap_ker_eq
        change z ∈ LinearMap.ker (LinearMap.lTensor R' (Ideal.Quotient.mkₐ A₀ (Ideal.span {a})).toLinearMap) ↔ _
        rw [hker_lin, LinearMap.mem_range, Ideal.mem_span_singleton']
        constructor
        · rintro ⟨w, rfl⟩
          refine ⟨w, ?_⟩
          induction w using TensorProduct.inductionOn with
          | add x y hx hy => simp [map_add, add_mul, hx, hy]
          | tmul r b => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm]
        · rintro ⟨w, rfl⟩
          refine ⟨w, ?_⟩
          induction w using TensorProduct.inductionOn with
          | add x y hx hy => simp [map_add, add_mul, hx, hy]
          | tmul r b => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm]
      let fAlg : (R' ⊗[A₀] B₀) →ₐ[R' ⊗[A₀] B₀] (R' ⊗[A₀] Q) :=
        Algebra.ofId (R' ⊗[A₀] B₀) (R' ⊗[A₀] Q)
      let eAlg : ((R' ⊗[A₀] B₀) ⧸ Ideal.span {(1 : R') ⊗ₜ[A₀] a}) ≃ₐ[R' ⊗[A₀] B₀] R' ⊗[A₀] Q :=
        (Ideal.quotientEquivAlgOfEq _ hf_ker.symm).trans
          (Ideal.quotientKerAlgEquivOfSurjective (f := fAlg) hf_surj)
      exact (Submodule.quotEquivOfEq _ _ (by
        rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top])).trans
        eAlg.toLinearEquiv
    rw [List.map_cons, RingTheory.Sequence.isWeaklyRegular_cons_iff]
    refine ⟨ha', ?_⟩
    have hIH' : RingTheory.Sequence.IsWeaklyRegular (R' ⊗[A₀] Q)
        (rs.map fun b => (1 : R') ⊗ₜ[A₀] b) := by
      rw [List.map_map] at hIH
      have hmap : (rs.map fun b => (1 : R') ⊗ₜ[A₀] b).map
          (algebraMap (R' ⊗[A₀] B₀) (R' ⊗[A₀] Q)) =
          rs.map ((fun b => (1 : R') ⊗ₜ[A₀] b) ∘ Ideal.Quotient.mk (Ideal.span {a})) := by
        rw [List.map_map]
        refine List.map_congr_left fun b _ => ?_
        simp [RingHom.algebraMap_toAlgebra, f]
        rfl
      rw [← hmap] at hIH
      exact (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff
        (R := R' ⊗[A₀] B₀) (S := R' ⊗[A₀] Q) (M := R' ⊗[A₀] Q) _).mp hIH
    exact (eT.isWeaklyRegular_congr _).mpr hIH'
termination_by _ _ _ rs _ _ => rs.length
decreasing_by simp

private lemma flat_of_tensorProduct_equiv
    {k k' C D : Type u} [CommRing k] [CommRing k'] [CommRing C] [CommRing D]
    [Algebra k k'] [Algebra k C] [Module.Flat k k']
    (φ : C →+* D) (e : k' ⊗[k] C ≃+* D)
    (h : ∀ c : C, φ c = e ((1 : k') ⊗ₜ[k] c)) :
    φ.Flat := by
  let : Algebra C D := φ.toAlgebra
  let e' : C ⊗[k] k' ≃+* D := (Algebra.TensorProduct.comm k C k').toRingEquiv.trans e
  let hlin : (C ⊗[k] k') ≃ₗ[C] D :=
    { toFun := e'
      invFun := e'.symm
      left_inv := e'.left_inv
      right_inv := e'.right_inv
      map_add' := e'.map_add
      map_smul' := fun c z => by
        simp only [RingHom.id_apply]
        induction z using TensorProduct.inductionOn with
        | add a b ha hb => simp [smul_add, ha, hb]
        | tmul x y =>
          rw [TensorProduct.smul_tmul', smul_eq_mul]
          have hmul : (c * x) ⊗ₜ[k] y = (c ⊗ₜ[k] (1 : k')) * (x ⊗ₜ[k] y) := by
            simp [Algebra.TensorProduct.tmul_mul_tmul]
          rw [hmul, map_mul]
          rw [show e' (c ⊗ₜ[k] (1 : k')) = φ c from by simp [e', h c],
            Algebra.smul_def, RingHom.algebraMap_toAlgebra] }
  rw [RingHom.Flat]
  have : Module.Flat C (C ⊗[k] k') := Module.Flat.baseChange (R := k) (S := C) (M := k')
  exact Module.Flat.of_linearEquiv hlin.symm

private lemma isWeaklyRegular_of_flat_localRingHom
    {C D : Type u} [CommRing C] [CommRing D] (f : C →+* D) (hf : f.Flat)
    (P : Ideal C) [P.IsPrime] (Q : Ideal D) [Q.IsPrime] (h : P = Q.comap f)
    (xs : List C)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime Q)
      (xs.map fun c => algebraMap D (Localization.AtPrime Q) (f c))) :
    RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime P)
      (xs.map (algebraMap C (Localization.AtPrime P))) := by
  let : Algebra C D := f.toAlgebra
  have : Module.Flat C D := hf
  let locMap := Localization.localRingHom P Q f h
  let : Algebra (Localization.AtPrime P) (Localization.AtPrime Q) := locMap.toAlgebra
  have : IsScalarTower C (Localization.AtPrime P) (Localization.AtPrime Q) :=
    .of_algebraMap_eq fun c => (Localization.localRingHom_to_map P Q f h c).symm
  have : IsLocalHom (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q)) :=
    Localization.isLocalHom_localRingHom P Q f h
  have : Module.Flat (Localization.AtPrime P) (Localization.AtPrime Q) := inferInstance
  have : Module.FaithfullyFlat (Localization.AtPrime P) (Localization.AtPrime Q) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  rw [← RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff_of_faithfullyFlat
    (R := Localization.AtPrime P) (S := Localization.AtPrime Q)]
  rw [List.map_map]
  have hmap_eq : xs.map (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q) ∘
      algebraMap C (Localization.AtPrime P)) =
      xs.map fun c => algebraMap D (Localization.AtPrime Q) (f c) := by
    refine List.map_congr_left fun c _ => ?_
    exact Localization.localRingHom_to_map P Q f h c
  rwa [hmap_eq]

private lemma isWeaklyRegular_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {rs : List R} (h : RingTheory.Sequence.IsWeaklyRegular R rs) :
    RingTheory.Sequence.IsWeaklyRegular S (rs.map e) :=
  (e.toAddEquiv.isWeaklyRegular_congr
    (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ x => e.map_mul r x))).mp h

/-- A weakly regular sequence whose initial segments have quotients flat over the base stays weakly
regular in every ring which is isomorphic to a base change. -/
theorem isWeaklyRegular_of_tensorProduct_ringEquiv {R R' A A' : Type u} [CommRing R]
    [CommRing R'] [CommRing A] [CommRing A'] [Algebra R R'] [Algebra R A]
    (e : R' ⊗[R] A ≃+* A') (rs : List A) (hreg : RingTheory.Sequence.IsWeaklyRegular A rs)
    (hflat : ∀ j ≤ rs.length, Module.Flat R (A ⧸ Ideal.ofList (rs.take j))) :
    RingTheory.Sequence.IsWeaklyRegular A' (rs.map fun a => e ((1 : R') ⊗ₜ[R] a)) := by
  have h := isWeaklyRegular_map_ringEquiv e
    (isWeaklyRegular_tensorProduct_of_flat_prefixes (R' := R') rs hreg hflat)
  rwa [List.map_map] at h

private theorem exists_notMem_away_weaklyRegular_and_flat_prefixes
    {A₀ B₀ : Type u} [CommRing A₀] [CommRing B₀] [Algebra A₀ B₀]
    [IsNoetherianRing A₀] [IsNoetherianRing B₀] [Algebra.FiniteType A₀ B₀] [Module.Flat A₀ B₀]
    (p₀ : Ideal A₀) [p₀.IsPrime]
    (Q₀ : Ideal (p₀.Fiber B₀)) [Q₀.IsPrime]
    (rs₀ : List B₀)
    (hFibRegQ₀ : RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime Q₀)
      (rs₀.map (fun b₀ => algebraMap (p₀.Fiber B₀) (Localization.AtPrime Q₀)
        ((1 : p₀.ResidueField) ⊗ₜ[A₀] b₀)))) :
    let q₀ : Ideal B₀ := Q₀.comap (Algebra.TensorProduct.includeRight : B₀ →ₐ[A₀] p₀.Fiber B₀)
    ∃ h₀ : B₀, h₀ ∉ q₀ ∧
      RingTheory.Sequence.IsWeaklyRegular (Localization.Away h₀)
        (rs₀.map (algebraMap B₀ (Localization.Away h₀))) ∧
      ∀ j ≤ rs₀.length, Module.Flat A₀
        (Localization.Away h₀ ⧸
          Ideal.ofList ((rs₀.map (algebraMap B₀ (Localization.Away h₀))).take j)) := by
  classical
  intro q₀
  have hq₀p₀ : q₀.comap (algebraMap A₀ B₀) = p₀ := by
    have h1 := ((PrimeSpectrum.preimageEquivFiber A₀ B₀ ⟨p₀, inferInstance⟩).symm
      ⟨Q₀, inferInstance⟩).property
    rw [Set.mem_preimage, Set.mem_singleton_iff, PrimeSpectrum.ext_iff,
      PrimeSpectrum.comap_asIdeal, PrimeSpectrum.preimageEquivFiber_symm_apply_coe,
      PrimeSpectrum.comap_asIdeal] at h1
    exact h1
  let A₀p := Localization.AtPrime p₀
  let B₀q := Localization.AtPrime q₀
  have : q₀.LiesOver p₀ := ⟨hq₀p₀.symm⟩
  let : Algebra A₀p B₀q := Localization.AtPrime.algebraOfLiesOver p₀ q₀
  have : IsLocalHom (algebraMap A₀p B₀q) := Localization.isLocalHom_localRingHom p₀ q₀ _ hq₀p₀.symm
  have : Module.Flat A₀p B₀q := inferInstance
  have : IsNoetherianRing A₀p := IsLocalization.isNoetherianRing p₀.primeCompl A₀p inferInstance
  have : IsNoetherianRing B₀q := IsLocalization.isNoetherianRing q₀.primeCompl B₀q inferInstance
  let eLocFib := (Ideal.Fiber.localizationAlgEquivQuotient p₀ Q₀).toRingEquiv
  have hmax : ((IsLocalRing.maximalIdeal A₀p).map (algebraMap A₀p B₀q) • ⊤ : Submodule B₀q B₀q) =
      p₀.map (algebraMap A₀ B₀q) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq, smul_eq_mul, Ideal.mul_top]
  have hClosedFib : RingTheory.Sequence.IsWeaklyRegular
      ((B₀q ⧸ (⊥ : Ideal B₀q)) ⧸
        ((IsLocalRing.maximalIdeal A₀p).map (algebraMap A₀p B₀q) • ⊤ :
          Submodule B₀q (B₀q ⧸ (⊥ : Ideal B₀q))))
      (rs₀.map (algebraMap B₀ B₀q)) := by
    have hq_eq : (rs₀.map (algebraMap B₀ B₀q)).map (Ideal.Quotient.mk (p₀.map (algebraMap A₀ B₀q))) =
        (rs₀.map (fun b₀ => algebraMap (p₀.Fiber B₀) (Localization.AtPrime Q₀)
          ((1 : p₀.ResidueField) ⊗ₜ[A₀] b₀))).map eLocFib := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun b₀ _ => ?_
      simp [eLocFib, B₀q, q₀, Ideal.Fiber.localizationAlgEquivQuotient,
        ← Ideal.Quotient.mk_algebraMap]
    have hwr : RingTheory.Sequence.IsWeaklyRegular (B₀q ⧸ p₀.map (algebraMap A₀ B₀q))
        ((rs₀.map (algebraMap B₀ B₀q)).map (Ideal.Quotient.mk (p₀.map (algebraMap A₀ B₀q)))) := by
      rw [hq_eq]
      exact isWeaklyRegular_map_ringEquiv eLocFib hFibRegQ₀
    have hwr0 : RingTheory.Sequence.IsWeaklyRegular (B₀q ⧸ p₀.map (algebraMap A₀ B₀q))
        (rs₀.map (algebraMap B₀ B₀q)) :=
      (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff
        (R := B₀q) (S := B₀q ⧸ p₀.map (algebraMap A₀ B₀q))
        (M := B₀q ⧸ p₀.map (algebraMap A₀ B₀q)) _).mp hwr
    let eBot : (B₀q ⧸ (⊥ : Ideal B₀q)) ≃ₗ[B₀q] B₀q :=
      Submodule.quotEquivOfEqBot (p := (⊥ : Ideal B₀q)) rfl
    let eQuot : ((B₀q ⧸ (⊥ : Ideal B₀q)) ⧸
        ((IsLocalRing.maximalIdeal A₀p).map (algebraMap A₀p B₀q) • ⊤ :
          Submodule B₀q (B₀q ⧸ (⊥ : Ideal B₀q)))) ≃ₗ[B₀q]
        (B₀q ⧸ p₀.map (algebraMap A₀ B₀q)) :=
      Submodule.Quotient.equiv _ _ eBot (by
        rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr eBot.surjective,
          hmax])
    exact (eQuot.isWeaklyRegular_congr _).mpr hwr0
  have : Module.Flat A₀p (B₀q ⧸ (⊥ : Ideal B₀q)) :=
    Module.Flat.of_linearEquiv
      ((Submodule.quotEquivOfEqBot (p := (⊥ : Ideal B₀q)) rfl).restrictScalars A₀p)
  obtain ⟨hB₀q_reg', hB₀q_flat'⟩ :=
    isWeaklyRegular_and_flat_of_closedFiber (R := A₀p) (rs₀.map (algebraMap B₀ B₀q)) ⊥ hClosedFib
  have hB₀q_reg : RingTheory.Sequence.IsWeaklyRegular B₀q (rs₀.map (algebraMap B₀ B₀q)) :=
    ((Submodule.quotEquivOfEqBot (p := (⊥ : Ideal B₀q)) rfl).isWeaklyRegular_congr _).mp hB₀q_reg'
  have hB₀q_flat : ∀ j ≤ rs₀.length,
      Module.Flat A₀p (B₀q ⧸ Ideal.ofList ((rs₀.map (algebraMap B₀ B₀q)).take j)) := by
    intro j hj
    have h := hB₀q_flat' j (by simpa using hj)
    exact Module.Flat.of_linearEquiv
      ((Submodule.quotEquivOfEq _ _ (bot_sup_eq _)).symm.restrictScalars A₀p)
  have hSpreadFlat : ∀ j : Fin (rs₀.length + 1),
      ∃ a : B₀, a ∉ q₀ ∧ ∀ (q₁ : Ideal B₀) [q₁.IsPrime], a ∉ q₁ →
        Module.Flat A₀ (LocalizedModule q₁.primeCompl (B₀ ⧸ Ideal.ofList (rs₀.take j))) := by
    intro j
    have hfj_A₀p := hB₀q_flat j (Nat.le_of_lt_succ j.isLt)
    have : Module.Flat A₀ (B₀q ⧸ Ideal.ofList ((rs₀.map (algebraMap B₀ B₀q)).take j)) :=
      Module.Flat.trans A₀ A₀p _
    let Ij : Ideal B₀ := Ideal.ofList (rs₀.take j)
    have hflat_loc : Module.Flat A₀ (LocalizedModule q₀.primeCompl (B₀ ⧸ Ij)) := by
      let e1 : LocalizedModule q₀.primeCompl (B₀ ⧸ Ij) ≃ₗ[B₀] B₀q ⊗[B₀] (B₀ ⧸ Ij) :=
        IsLocalizedModule.iso q₀.primeCompl (TensorProduct.mk B₀ B₀q (B₀ ⧸ Ij) 1)
      let e2 : B₀q ⊗[B₀] (B₀ ⧸ Ij) ≃ₗ[B₀q] B₀q ⧸ (Ij.map (algebraMap B₀ B₀q)) :=
        (TensorProduct.AlgebraTensorModule.tensorQuotEquivQuotMapSMul (S := B₀q) (N := B₀q) Ij).trans
          (Submodule.quotEquivOfEq _ _ (by rw [smul_eq_mul, Ideal.mul_top]))
      have hmap_eq : Ij.map (algebraMap B₀ B₀q) =
          Ideal.ofList ((rs₀.map (algebraMap B₀ B₀q)).take j) := by
        rw [← List.map_take, ← Ideal.map_ofList]
      exact Module.Flat.of_linearEquiv
        ((e1.restrictScalars A₀).trans
          ((e2.trans (Submodule.quotEquivOfEq _ _ hmap_eq)).restrictScalars A₀))
    exact Module.Flat.exists_notMem_forall_flat_localizedModule q₀ hflat_loc
  choose aFlat haFlat_notMem haFlat using hSpreadFlat
  have hSpreadReg : ∀ j : Fin rs₀.length,
      ∃ b : B₀, b ∉ q₀ ∧
        ∀ m : B₀ ⧸ Ideal.ofList (rs₀.take j), rs₀[j] • m = 0 → b • m = 0 := by
    intro j
    let Ij : Ideal B₀ := Ideal.ofList (rs₀.take j)
    let Mj := B₀ ⧸ Ij
    let Tj : Submodule B₀ Mj := {
      carrier := {m | rs₀[j] • m = 0}
      add_mem' := fun {x y} hx hy => by
        change rs₀[j] • (x + y) = 0
        rw [smul_add, hx, hy, add_zero]
      zero_mem' := by simp
      smul_mem' := fun r x hx => by
        change rs₀[j] • (r • x) = 0
        rw [smul_comm, hx, smul_zero] }
    have hTj_fg : Tj.FG := IsNoetherian.noetherian Tj
    obtain ⟨S_gen, hS_gen⟩ := hTj_fg
    have hkill : ∀ m ∈ S_gen, ∃ s : B₀, s ∉ q₀ ∧ s • m = 0 := by
      intro m hm
      have hmT : rs₀[j] • m = 0 := show m ∈ Tj from hS_gen ▸ Submodule.subset_span hm
      have hreg_j : IsSMulRegular (B₀q ⧸ Ideal.ofList ((rs₀.take j).map (algebraMap B₀ B₀q)))
          (algebraMap B₀ B₀q rs₀[j]) := by
        have hsplit : rs₀ = rs₀.take j ++ rs₀[j] :: rs₀.drop (j + 1) := by
          conv_lhs => rw [← List.take_append_drop j rs₀]
          congr 1
          exact List.drop_eq_getElem_cons j.isLt
        have hwr := hB₀q_reg
        rw [hsplit, List.map_append, List.map_cons, RingTheory.Sequence.isWeaklyRegular_append_iff,
          RingTheory.Sequence.isWeaklyRegular_cons_iff] at hwr
        have htop : (Ideal.ofList ((rs₀.take j).map (algebraMap B₀ B₀q)) • ⊤ : Submodule B₀q B₀q) =
            Ideal.ofList ((rs₀.take j).map (algebraMap B₀ B₀q)) := by
          rw [smul_eq_mul, Ideal.mul_top]
        exact htop ▸ hwr.2.1
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective m
      have hr0 : algebraMap B₀ B₀q rs₀[j] •
          Ideal.Quotient.mk (Ideal.ofList ((rs₀.take j).map (algebraMap B₀ B₀q)))
            (algebraMap B₀ B₀q r) = 0 := by
        change Ideal.Quotient.mk _ (algebraMap B₀ B₀q rs₀[j] * algebraMap B₀ B₀q r) = 0
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.map_ofList]
        apply Ideal.mem_map_of_mem
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        exact hmT
      have hmem_loc : algebraMap B₀ B₀q r ∈ Ij.map (algebraMap B₀ B₀q) := by
        rw [Ideal.map_ofList, ← Ideal.Quotient.eq_zero_iff_mem]
        exact hreg_j (hr0.trans (smul_zero _).symm)
      rw [IsLocalization.mem_map_algebraMap_iff q₀.primeCompl B₀q] at hmem_loc
      obtain ⟨⟨x, s⟩, hsx⟩ := hmem_loc
      rw [← map_mul] at hsx
      obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists q₀.primeCompl B₀q).mp hsx
      refine ⟨(t * s : q₀.primeCompl), (t * s).property, ?_⟩
      change (t * s : B₀) • Ideal.Quotient.mk Ij r = 0
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      have hts : (t : B₀) * (s : B₀) * r = (t : B₀) * (x : B₀) := by
        rw [mul_assoc, mul_comm (s : B₀) r]
        exact ht
      rw [hts]
      exact Ij.mul_mem_left _ x.property
    choose sGen hsGen_notMem hsGen using hkill
    refine ⟨∏ m ∈ S_gen.attach, sGen m.1 m.2, ?_, ?_⟩
    · exact q₀.primeCompl.prod_mem fun m _ => hsGen_notMem m.1 m.2
    · intro m hm
      have hmS : m ∈ Submodule.span B₀ (S_gen : Set Mj) := hS_gen.symm ▸ hm
      refine Submodule.span_induction (p := fun y _ => (∏ x ∈ S_gen.attach, sGen x.1 x.2) • y = 0)
        ?_ (by simp) (fun x y _ _ hx hy => by rw [smul_add, hx, hy, add_zero])
        (fun r x _ hx => by rw [smul_comm, hx, smul_zero]) hmS
      intro y hy
      rw [← Finset.mul_prod_erase S_gen.attach (fun x => sGen x.1 x.2) (Finset.mem_attach _ ⟨y, hy⟩),
        mul_comm, mul_smul, hsGen y hy, smul_zero]
  choose bReg hbReg_notMem hbReg using hSpreadReg
  let h₀ : B₀ := (∏ j : Fin (rs₀.length + 1), aFlat j) * (∏ j : Fin rs₀.length, bReg j)
  have hh₀_notMem : h₀ ∉ q₀ :=
    q₀.primeCompl.mul_mem
      (q₀.primeCompl.prod_mem fun j _ => haFlat_notMem j)
      (q₀.primeCompl.prod_mem fun j _ => hbReg_notMem j)
  let C₀ := Localization.Away h₀
  have hC₀_flat : ∀ j ≤ rs₀.length,
      Module.Flat A₀ (C₀ ⧸ Ideal.ofList ((rs₀.map (algebraMap B₀ C₀)).take j)) := by
    intro j hj
    let Ij : Ideal B₀ := Ideal.ofList (rs₀.take j)
    let Mj := C₀ ⧸ Ideal.ofList ((rs₀.map (algebraMap B₀ C₀)).take j)
    have hloc_max : ∀ (m : Ideal C₀) [m.IsMaximal],
        Module.Flat A₀ (LocalizedModule m.primeCompl Mj) := by
      intro m _
      let q₁ : Ideal B₀ := m.comap (algebraMap B₀ C₀)
      have ha_notMem : aFlat ⟨j, Nat.lt_succ_of_le hj⟩ ∉ q₁ := by
        intro haq₁
        have hh₀_q₁ : h₀ ∈ q₁ := by
          apply q₁.mul_mem_right
          rw [← Finset.mul_prod_erase Finset.univ aFlat (Finset.mem_univ ⟨j, Nat.lt_succ_of_le hj⟩)]
          exact q₁.mul_mem_right _ haq₁
        have hunit : IsUnit (algebraMap B₀ C₀ h₀) := IsLocalization.Away.algebraMap_isUnit h₀
        exact (Ideal.IsPrime.ne_top ‹m.IsMaximal›.isPrime) (Ideal.eq_top_of_isUnit_mem m hh₀_q₁ hunit)
      have hflat_q₁ := haFlat ⟨j, Nat.lt_succ_of_le hj⟩ q₁ ha_notMem
      have hq₁_prime : q₁.IsPrime := Ideal.IsPrime.comap _
      have hdisj : Disjoint (Submonoid.powers h₀ : Set B₀) q₁ :=
        (Ideal.disjoint_powers_iff_notMem h₀ hq₁_prime.isRadical).mpr fun hh₀_q₁ =>
          (Ideal.IsPrime.ne_top ‹m.IsMaximal›.isPrime)
            (Ideal.eq_top_of_isUnit_mem m hh₀_q₁ (IsLocalization.Away.algebraMap_isUnit h₀))
      have hloc_sub : IsLocalization.localizationLocalizationSubmodule (Submonoid.powers h₀)
          m.primeCompl = q₁.primeCompl := by
        ext b
        rw [IsLocalization.mem_localizationLocalizationSubmodule]
        constructor
        · rintro ⟨⟨y, hy⟩, ⟨z, n, rfl⟩, hbz⟩
          change algebraMap B₀ C₀ b ∉ m
          rw [hbz]
          exact m.primeCompl.mul_mem hy (fun hm =>
            ‹m.IsMaximal›.isPrime.ne_top
              (Ideal.eq_top_of_isUnit_mem m hm
                (by rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit h₀).pow n)))
        · intro hb
          exact ⟨⟨algebraMap B₀ C₀ b, hb⟩, ⟨1, 0, pow_zero h₀⟩, by simp⟩
      have : IsLocalization.AtPrime (Localization.AtPrime m) q₁ := by
        have hloc := IsLocalization.localization_localization_isLocalization
          (Submonoid.powers h₀) m.primeCompl (Localization.AtPrime m)
        rwa [hloc_sub] at hloc
      let eB : Localization.AtPrime m ≃ₐ[B₀] Localization.AtPrime q₁ :=
        IsLocalization.algEquiv q₁.primeCompl (Localization.AtPrime m) (Localization.AtPrime q₁)
      let eM1 : LocalizedModule m.primeCompl Mj ≃ₗ[C₀]
          Localization.AtPrime m ⊗[C₀] Mj :=
        IsLocalizedModule.iso m.primeCompl (TensorProduct.mk C₀ (Localization.AtPrime m) Mj 1)
      let eM2 : Localization.AtPrime m ⊗[C₀] Mj ≃ₗ[Localization.AtPrime m]
          Localization.AtPrime m ⧸ (Ideal.ofList ((rs₀.map (algebraMap B₀ C₀)).take j)).map
            (algebraMap C₀ (Localization.AtPrime m)) :=
        (TensorProduct.AlgebraTensorModule.tensorQuotEquivQuotMapSMul _).trans
          (Submodule.quotEquivOfEq _ _ (by rw [smul_eq_mul, Ideal.mul_top]))
      let eM3 : LocalizedModule q₁.primeCompl (B₀ ⧸ Ij) ≃ₗ[A₀]
          Localization.AtPrime q₁ ⧸ Ij.map (algebraMap B₀ (Localization.AtPrime q₁)) :=
        ((IsLocalizedModule.iso q₁.primeCompl (TensorProduct.mk B₀ (Localization.AtPrime q₁) (B₀ ⧸ Ij) 1)).restrictScalars A₀).trans
          (((TensorProduct.AlgebraTensorModule.tensorQuotEquivQuotMapSMul _).trans
            (Submodule.quotEquivOfEq _ _ (by rw [smul_eq_mul, Ideal.mul_top]))).restrictScalars A₀)
      have hmap_eq : ((Ideal.ofList ((rs₀.map (algebraMap B₀ C₀)).take j)).map
          (algebraMap C₀ (Localization.AtPrime m))).map (eB.restrictScalars A₀).toRingHom =
          Ij.map (algebraMap B₀ (Localization.AtPrime q₁)) := by
        rw [← List.map_take, ← Ideal.map_ofList, Ideal.map_map, Ideal.map_map]
        congr 1
        ext b
        simp [eB, ← IsScalarTower.algebraMap_apply]
      let eQuot : (Localization.AtPrime m ⧸ (Ideal.ofList ((rs₀.map (algebraMap B₀ C₀)).take j)).map
          (algebraMap C₀ (Localization.AtPrime m))) ≃ₗ[A₀]
          (Localization.AtPrime q₁ ⧸ Ij.map (algebraMap B₀ (Localization.AtPrime q₁))) :=
        (Ideal.quotientEquivAlg _ _ (eB.restrictScalars A₀) hmap_eq.symm).toLinearEquiv
      exact Module.Flat.of_linearEquiv
        ((eM1.restrictScalars A₀).trans ((eM2.restrictScalars A₀).trans (eQuot.trans eM3.symm)))
    exact Module.flat_of_isLocalized_maximal C₀ Mj
      (fun m _ => LocalizedModule m.primeCompl Mj)
      (fun m _ => LocalizedModule.mkLinearMap m.primeCompl Mj) hloc_max
  have hC₀_reg : RingTheory.Sequence.IsWeaklyRegular C₀ (rs₀.map (algebraMap B₀ C₀)) := by
    have hstep : ∀ k (hk : k ≤ rs₀.length),
        RingTheory.Sequence.IsWeaklyRegular C₀ ((rs₀.take k).map (algebraMap B₀ C₀)) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k < rs₀.length := hk
        rw [List.take_succ_eq_append_getElem hk', List.map_append, List.map_singleton,
          RingTheory.Sequence.isWeaklyRegular_append_iff,
          RingTheory.Sequence.isWeaklyRegular_singleton_iff]
        refine ⟨ih (Nat.le_of_lt hk'), ?_⟩
        rw [Ideal.smul_eq_mul, Ideal.mul_top]
        intro x y hxy
        rw [← sub_eq_zero] at hxy ⊢
        rw [← smul_sub] at hxy
        obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (x - y)
        rw [← hz] at hxy ⊢
        obtain ⟨a, n, rfl⟩ : ∃ (a : B₀) (n : ℕ),
            z = IsLocalization.mk' C₀ a (⟨h₀ ^ n, n, rfl⟩ : Submonoid.powers h₀) := by
          obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hz'⟩ := IsLocalization.mk'_surjective (Submonoid.powers h₀) z
          exact ⟨a, n, hz'.symm⟩
        let yn : Submonoid.powers h₀ := ⟨h₀ ^ n, n, rfl⟩
        have hmem : algebraMap B₀ C₀ (rs₀[k] * a) ∈ Ideal.ofList ((rs₀.take k).map (algebraMap B₀ C₀)) := by
          have h1 : algebraMap B₀ C₀ (yn : B₀) * (algebraMap B₀ C₀ rs₀[k] *
              IsLocalization.mk' C₀ a yn) = algebraMap B₀ C₀ (rs₀[k] * a) := by
            rw [mul_left_comm, IsLocalization.mul_mk'_eq_mk'_of_mul,
              IsLocalization.mk'_mul_cancel_left, map_mul]
          rw [← h1]
          apply Ideal.mul_mem_left
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          simpa [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using hxy
        rw [← Ideal.map_ofList, IsLocalization.mem_map_algebraMap_iff (Submonoid.powers h₀) C₀] at hmem
        obtain ⟨⟨u, ⟨_, m, rfl⟩⟩, hmu⟩ := hmem
        rw [← map_mul] at hmu
        obtain ⟨⟨_, r, rfl⟩, hr⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers h₀) C₀).mp hmu
        have hzero : rs₀[k] • Ideal.Quotient.mk (Ideal.ofList (rs₀.take k)) (h₀ ^ (r + m) * a) = 0 := by
          rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
          have hkey : rs₀[k] * (h₀ ^ (r + m) * a) = h₀ ^ r * (u : B₀) := by
            rw [pow_add]
            simpa [mul_comm, mul_left_comm, mul_assoc] using hr
          rw [hkey]
          exact (Ideal.ofList (rs₀.take k)).mul_mem_left _ u.property
        have hkilled := hbReg ⟨k, hk'⟩ _ hzero
        have hba : bReg ⟨k, hk'⟩ * (h₀ ^ (r + m) * a) ∈ Ideal.ofList (rs₀.take k) := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          simpa [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using hkilled
        have hunit_b : IsUnit (algebraMap B₀ C₀ (bReg ⟨k, hk'⟩)) := by
          have hdvd : bReg ⟨k, hk'⟩ ∣ h₀ := by
            refine dvd_mul_of_dvd_right ?_ _
            exact Finset.dvd_prod_of_mem bReg (Finset.mem_univ (⟨k, hk'⟩ : Fin rs₀.length))
          exact isUnit_of_dvd_unit (map_dvd (algebraMap B₀ C₀) hdvd)
            (IsLocalization.Away.algebraMap_isUnit h₀)
        have hunit_h : IsUnit (algebraMap B₀ C₀ (h₀ ^ (r + m))) := by
          rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit h₀).pow _
        have ha_mem : algebraMap B₀ C₀ a ∈ Ideal.ofList ((rs₀.take k).map (algebraMap B₀ C₀)) := by
          rw [← Ideal.map_ofList]
          have hmem' : algebraMap B₀ C₀ (bReg ⟨k, hk'⟩ * (h₀ ^ (r + m) * a)) ∈
              (Ideal.ofList (rs₀.take k)).map (algebraMap B₀ C₀) := Ideal.mem_map_of_mem _ hba
          rw [map_mul, map_mul] at hmem'
          exact (Ideal.unit_mul_mem_iff_mem _ hunit_h).mp
            ((Ideal.unit_mul_mem_iff_mem _ hunit_b).mp hmem')
        rw [Ideal.Quotient.eq_zero_iff_mem]
        have hunit_yn : IsUnit (algebraMap B₀ C₀ (yn : B₀)) := IsLocalization.map_units C₀ yn
        have hmk : IsLocalization.mk' C₀ a yn =
            (↑hunit_yn.unit⁻¹ : C₀) * algebraMap B₀ C₀ a := by
          apply hunit_yn.mul_left_cancel
          rw [← mul_assoc, hunit_yn.mul_val_inv, one_mul,
            IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
        rw [hmk]
        exact Ideal.mul_mem_left _ _ ha_mem
    simpa using hstep rs₀.length le_rfl
  exact ⟨h₀, hh₀_notMem, hC₀_reg, hC₀_flat⟩

/-! ### Putting Steps 1–5 together -/

private theorem exists_notMem_isRegular_localization_away
    {R R' B B' : Type u} [CommRing R] [CommRing R'] [CommRing B] [CommRing B']
    [Algebra R R'] [Algebra R B] [Algebra R B'] [Algebra R' B'] [Algebra B B']
    [IsScalarTower R R' B'] [IsScalarTower R B B'] [Algebra.IsPushout R R' B B']
    [Algebra.Smooth R B]
    (rs : List B) (hrs : RingTheory.Sequence.IsRegular B rs)
    [Module.Flat R (B ⧸ Ideal.ofList rs)]
    (q' : Ideal B') [q'.IsPrime] (hq' : Ideal.ofList (rs.map (algebraMap B B')) ≤ q') :
    ∃ h : B', h ∉ q' ∧
      RingTheory.Sequence.IsRegular (Localization.Away h)
        ((rs.map (algebraMap B B')).map (algebraMap B' (Localization.Away h))) := by
  classical
  -- Step 1: Noetherian model `B ≃ₐ[R] R ⊗[A₀] B₀` with `rs` lifted to `rs₀`.
  obtain ⟨A₀, B₀, _, _, _, _, _, _, e, rs₀, hers⟩ :=
    exists_isNoetherianRing_and_map_eq_one_tmul (R := R) rs
  have : IsNoetherianRing B₀ := Algebra.FiniteType.isNoetherianRing A₀ B₀
  have : Module.Flat A₀ B₀ := inferInstance
  -- Primes under `q'`.
  let q : Ideal B := q'.comap (algebraMap B B')
  let p : Ideal R := q.comap (algebraMap R B)
  have hq_rs : Ideal.ofList rs ≤ q := by
    intro b hb
    exact hq' (Ideal.map_ofList (algebraMap B B') rs ▸ Ideal.mem_map_of_mem _ hb)
  let q₀' : Ideal B₀ := (q.comap e.symm.toRingHom).comap
    (Algebra.TensorProduct.includeRight : B₀ →ₐ[A₀] R ⊗[A₀] B₀).toRingHom
  let p₀ : Ideal A₀ := p.comap (algebraMap A₀ R)
  have hq₀'p₀ : q₀'.comap (algebraMap A₀ B₀) = p₀ := by
    ext a
    simp only [q₀', p₀, p, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply]
    change e.symm ((1 : R) ⊗ₜ[A₀] algebraMap A₀ B₀ a) ∈ q ↔ algebraMap R B (algebraMap A₀ R a) ∈ q
    have h1 : e.symm ((1 : R) ⊗ₜ[A₀] algebraMap A₀ B₀ a) = algebraMap R B (algebraMap A₀ R a) := by
      apply e.injective
      rw [e.apply_symm_apply, e.commutes]
      simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul', Algebra.TensorProduct.one_def]
    rw [h1]
  -- Step 2: Fiberwise Koszul exactness at `Q` over `q` gives regularity of `1 ⊗ rs` in `(p.Fiber B)_Q`.
  obtain ⟨Q, _, hQq⟩ : ∃ Q : Ideal (p.Fiber B), Q.IsPrime ∧
      Q.comap (Algebra.TensorProduct.includeRight : B →ₐ[R] p.Fiber B) = q := by
    let eqv := PrimeSpectrum.preimageEquivFiber R B ⟨p, inferInstance⟩
    refine ⟨(eqv ⟨⟨q, inferInstance⟩, PrimeSpectrum.ext rfl⟩).asIdeal, inferInstance, ?_⟩
    have := congrArg Subtype.val (eqv.symm_apply_apply ⟨⟨q, inferInstance⟩, PrimeSpectrum.ext rfl⟩)
    rwa [PrimeSpectrum.preimageEquivFiber_symm_apply_coe, PrimeSpectrum.ext_iff,
      PrimeSpectrum.comap_asIdeal] at this
  have : IsNoetherianRing (p.Fiber B) := Algebra.FiniteType.isNoetherianRing p.ResidueField (p.Fiber B)
  have hFibRegQ : RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime Q)
      (rs.map (fun b => algebraMap (p.Fiber B) (Localization.AtPrime Q) ((1 : p.ResidueField) ⊗ₜ[R] b))) := by
    have hfn : rs = List.ofFn rs.get := (List.ofFn_get rs).symm
    have hexB : Function.Exact (koszulRelMap rs.get) (Fintype.linearCombination B rs.get) :=
      exact_koszulRelMap_of_isWeaklyRegular rs.get (by rw [List.ofFn_get]; exact hrs.toIsWeaklyRegular)
    have hflat_get : Module.Flat R (B ⧸ Ideal.ofList (List.ofFn rs.get)) := by
      rw [List.ofFn_get]; infer_instance
    have hexF : Function.Exact (koszulRelMap (fun i => (1 : p.ResidueField) ⊗ₜ[R] rs.get i))
        (Fintype.linearCombination (p.Fiber B) (fun i => (1 : p.ResidueField) ⊗ₜ[R] rs.get i)) :=
      exact_koszulRelMap_tensorProduct (S := p.ResidueField) rs.get hexB
    have hexQ : Function.Exact
        (koszulRelMap (fun i => algebraMap (p.Fiber B) (Localization.AtPrime Q)
          ((1 : p.ResidueField) ⊗ₜ[R] rs.get i)))
        (Fintype.linearCombination (Localization.AtPrime Q)
          (fun i => algebraMap (p.Fiber B) (Localization.AtPrime Q)
            ((1 : p.ResidueField) ⊗ₜ[R] rs.get i))) :=
      exact_koszulRelMap_localization Q.primeCompl (Localization.AtPrime Q) _ hexF
    have hxm : ∀ i : Fin rs.length, algebraMap (p.Fiber B) (Localization.AtPrime Q)
        ((1 : p.ResidueField) ⊗ₜ[R] rs.get i) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime Q) := by
      intro i
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q]
      have : rs.get i ∈ q := hq_rs (Ideal.subset_span (List.get_mem rs i))
      rwa [← hQq] at this
    have hwr := isWeaklyRegular_of_exact_koszulRelMap_of_isLocalRing _ hxm hexQ
    rw [hfn, List.map_ofFn]
    exact hwr
  -- Step 3: Descent from `(p.Fiber B)_Q` to `(p₀.Fiber B₀)_{Q₀}`.
  obtain ⟨Q₀, _, hQ₀q₀'⟩ : ∃ Q₀ : Ideal (p₀.Fiber B₀), Q₀.IsPrime ∧
      Q₀.comap (Algebra.TensorProduct.includeRight : B₀ →ₐ[A₀] p₀.Fiber B₀) = q₀' := by
    let eqv := PrimeSpectrum.preimageEquivFiber A₀ B₀ ⟨p₀, inferInstance⟩
    refine ⟨(eqv ⟨⟨q₀', inferInstance⟩, PrimeSpectrum.ext hq₀'p₀⟩).asIdeal, inferInstance, ?_⟩
    have := congrArg Subtype.val (eqv.symm_apply_apply ⟨⟨q₀', inferInstance⟩, PrimeSpectrum.ext hq₀'p₀⟩)
    rwa [PrimeSpectrum.preimageEquivFiber_symm_apply_coe, PrimeSpectrum.ext_iff,
      PrimeSpectrum.comap_asIdeal] at this
  set q₀ : Ideal B₀ := Q₀.comap (Algebra.TensorProduct.includeRight : B₀ →ₐ[A₀] p₀.Fiber B₀)
  have hq₀_eq : q₀ = q₀' := hQ₀q₀'
  have hq₀p₀ : q₀.comap (algebraMap A₀ B₀) = p₀ := hq₀_eq.symm ▸ hq₀'p₀
  let ιp : p₀.ResidueField →ₐ[A₀] p.ResidueField :=
    Ideal.ResidueField.mapₐ p₀ p (Algebra.ofId A₀ R) rfl
  let : Algebra p₀.ResidueField p.ResidueField := ιp.toRingHom.toAlgebra
  have : IsScalarTower A₀ p₀.ResidueField p.ResidueField :=
    .of_algebraMap_eq fun a => (ιp.commutes a).symm
  let φFib : p₀.Fiber B₀ →ₐ[A₀] p.Fiber B :=
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : p.ResidueField ≃ₐ[R] _) e.symm).toAlgHom.restrictScalars A₀).comp
      (((Algebra.TensorProduct.cancelBaseChange A₀ R p.ResidueField p.ResidueField B₀).symm.toAlgHom.restrictScalars A₀).comp
        (Algebra.TensorProduct.map ιp (AlgHom.id A₀ B₀)))
  have hφFib_flat : φFib.toRingHom.Flat := by
    let eFib : p.ResidueField ⊗[p₀.ResidueField] p₀.Fiber B₀ ≃ₐ[A₀] p.Fiber B :=
      ((Algebra.TensorProduct.cancelBaseChange A₀ p₀.ResidueField p.ResidueField p.ResidueField B₀).restrictScalars A₀).trans
        (((Algebra.TensorProduct.cancelBaseChange A₀ R p.ResidueField p.ResidueField B₀).symm.restrictScalars A₀).trans
          ((Algebra.TensorProduct.congr (AlgEquiv.refl : p.ResidueField ≃ₐ[R] _) e.symm).restrictScalars A₀))
    refine flat_of_tensorProduct_equiv (k := p₀.ResidueField) (k' := p.ResidueField)
      φFib.toRingHom eFib.toRingEquiv fun z => ?_
    induction z using TensorProduct.inductionOn with
    | add a b ha hb =>
      simp only [map_add, TensorProduct.tmul_add]
      exact congrArg₂ (· + ·) ha hb
    | tmul r b =>
      simp [φFib, eFib, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  have hQcomap : Q.comap φFib.toRingHom = Q₀ := by
    let eqv := PrimeSpectrum.preimageEquivFiber A₀ B₀ ⟨p₀, inferInstance⟩
    change (⟨Q.comap φFib.toRingHom, inferInstance⟩ : PrimeSpectrum (p₀.Fiber B₀)).asIdeal =
      (⟨Q₀, inferInstance⟩ : PrimeSpectrum (p₀.Fiber B₀)).asIdeal
    apply congrArg PrimeSpectrum.asIdeal
    apply eqv.symm.injective
    apply Subtype.ext
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.preimageEquivFiber_symm_apply_coe, PrimeSpectrum.preimageEquivFiber_symm_apply_coe,
      PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal]
    dsimp only
    rw [show Q₀.comap Algebra.TensorProduct.includeRight.toRingHom = q₀' from hQ₀q₀']
    ext b₀
    have hφb : φFib ((1 : p₀.ResidueField) ⊗ₜ[A₀] b₀) =
        (1 : p.ResidueField) ⊗ₜ[R] e.symm ((1 : R) ⊗ₜ[A₀] b₀) := by
      simp [φFib]
    change φFib ((1 : p₀.ResidueField) ⊗ₜ[A₀] b₀) ∈ Q ↔ e.symm ((1 : R) ⊗ₜ[A₀] b₀) ∈ q
    rw [hφb]
    exact SetLike.ext_iff.mp hQq (e.symm ((1 : R) ⊗ₜ[A₀] b₀))
  have hFibRegQ₀ : RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime Q₀)
      (rs₀.map (fun b₀ => algebraMap (p₀.Fiber B₀) (Localization.AtPrime Q₀)
        ((1 : p₀.ResidueField) ⊗ₜ[A₀] b₀))) := by
    rw [show (rs₀.map fun b₀ => algebraMap (p₀.Fiber B₀) (Localization.AtPrime Q₀)
        ((1 : p₀.ResidueField) ⊗ₜ[A₀] b₀)) =
        (rs₀.map fun b₀ => (1 : p₀.ResidueField) ⊗ₜ[A₀] b₀).map
          (algebraMap (p₀.Fiber B₀) (Localization.AtPrime Q₀)) by rw [List.map_map]; rfl]
    refine isWeaklyRegular_of_flat_localRingHom φFib.toRingHom hφFib_flat Q₀ Q hQcomap.symm _ ?_
    rw [List.map_map]
    have hmap_eq : rs₀.map ((fun c => algebraMap (p.Fiber B) (Localization.AtPrime Q) (φFib.toRingHom c)) ∘
        fun b₀ => (1 : p₀.ResidueField) ⊗ₜ[A₀] b₀) =
        rs.map (fun b => algebraMap (p.Fiber B) (Localization.AtPrime Q) ((1 : p.ResidueField) ⊗ₜ[R] b)) := by
      have h1 : rs.map (fun b => algebraMap (p.Fiber B) (Localization.AtPrime Q) ((1 : p.ResidueField) ⊗ₜ[R] b)) =
          (rs.map e).map (fun z => algebraMap (p.Fiber B) (Localization.AtPrime Q) ((1 : p.ResidueField) ⊗ₜ[R] e.symm z)) := by
        rw [List.map_map]
        refine List.map_congr_left fun b _ => ?_
        simp
      rw [h1, hers, List.map_map]
      refine List.map_congr_left fun b₀ _ => ?_
      simp [φFib]
    rwa [hmap_eq]
  -- Steps 4–5a: Local criterion + Noetherian spreading to `Localization.Away h₀`.
  obtain ⟨h₀, hh₀_notMem, hC₀_reg, hC₀_flat⟩ :=
    exists_notMem_away_weaklyRegular_and_flat_prefixes p₀ Q₀ rs₀ hFibRegQ₀
  let C₀ := Localization.Away h₀
  -- Apply Step 5b to `C₀` over `A₀`, base changing to `R'`.
  let : Algebra A₀ R' := ((algebraMap R R').comp (algebraMap A₀ R)).toAlgebra
  have : IsScalarTower A₀ R R' := .of_algebraMap_eq' rfl
  have hTensorReg := isWeaklyRegular_tensorProduct_of_flat_prefixes (A₀ := A₀) (R' := R')
    (rs₀.map (algebraMap B₀ C₀)) hC₀_reg (by
      intro j hj
      rw [List.length_map] at hj
      exact hC₀_flat j hj)
  -- Identify `R' ⊗[A₀] C₀` with `Localization.Away h` in `B'`.
  let φB₀B' : B₀ →+* B' := (algebraMap B B').comp
    (e.symm.toRingHom.comp (Algebra.TensorProduct.includeRight : B₀ →ₐ[A₀] R ⊗[A₀] B₀).toRingHom)
  let h : B' := φB₀B' h₀
  have hh_notMem : h ∉ q' := by
    intro hhq'
    exact hh₀_notMem (by change h₀ ∈ q₀; rw [hq₀_eq]; exact hhq')
  refine ⟨h, hh_notMem, ?_⟩
  let eB'Ring : R' ⊗[A₀] B₀ ≃+* B' :=
    (Algebra.TensorProduct.cancelBaseChange A₀ R R' R' B₀).symm.toRingEquiv.trans
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : R' ≃ₐ[R] _) e.symm).toRingEquiv.trans
        (Algebra.IsPushout.equiv R R' B B').toRingEquiv)
  have heB'Ring_tmul (r' : R') (b₀ : B₀) :
      eB'Ring (r' ⊗ₜ[A₀] b₀) = algebraMap R' B' r' * φB₀B' b₀ := by
    change (Algebra.IsPushout.equiv R R' B B') (r' ⊗ₜ[R] e.symm ((1 : R) ⊗ₜ[A₀] b₀)) = _
    rw [Algebra.IsPushout.equiv_tmul]
    rfl
  let ιLoc : B' →+* Localization.Away h := algebraMap B' (Localization.Away h)
  have hunit_h₀ : ∀ y : Submonoid.powers h₀, IsUnit ((ιLoc.comp φB₀B') y) := by
    rintro ⟨_, n, rfl⟩
    change IsUnit (ιLoc (φB₀B' (h₀ ^ n)))
    rw [map_pow, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit h).pow n
  let liftC₀ : C₀ →+* Localization.Away h := IsLocalization.lift hunit_h₀
  let : Algebra A₀ (Localization.Away h) := (ιLoc.comp ((algebraMap R' B').comp (algebraMap A₀ R'))).toAlgebra
  let fR' : R' →ₐ[A₀] Localization.Away h :=
    { (ιLoc.comp (algebraMap R' B')) with commutes' := fun _ => rfl }
  let fC₀ : C₀ →ₐ[A₀] Localization.Away h :=
    { liftC₀ with
      commutes' := fun a => by
        change liftC₀ (algebraMap B₀ C₀ (algebraMap A₀ B₀ a)) =
          ιLoc (algebraMap R' B' (algebraMap R R' (algebraMap A₀ R a)))
        rw [IsLocalization.lift_eq hunit_h₀]
        change ιLoc (algebraMap B B' (e.symm ((1 : R) ⊗ₜ[A₀] algebraMap A₀ B₀ a))) = _
        rw [← IsScalarTower.algebraMap_apply R R' B', IsScalarTower.algebraMap_apply R B B']
        congr 2
        apply e.injective
        rw [e.apply_symm_apply, e.commutes]
        simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul', Algebra.TensorProduct.one_def] }
  let fLoc : R' ⊗[A₀] C₀ →+* Localization.Away h :=
    (Algebra.TensorProduct.lift fR' fC₀ fun _ _ => mul_comm _ _).toRingHom
  let mapB₀C₀ : R' ⊗[A₀] B₀ →+* R' ⊗[A₀] C₀ :=
    (Algebra.TensorProduct.map (AlgHom.id A₀ R') (IsScalarTower.toAlgHom A₀ B₀ C₀)).toRingHom
  let gB' : B' →+* R' ⊗[A₀] C₀ := mapB₀C₀.comp eB'Ring.symm.toRingHom
  have hgB'_h : gB' h = (1 : R') ⊗ₜ[A₀] algebraMap B₀ C₀ h₀ := by
    have hh_eq : eB'Ring ((1 : R') ⊗ₜ[A₀] h₀) = h := by
      rw [heB'Ring_tmul, map_one, one_mul]
    change mapB₀C₀ (eB'Ring.symm h) = _
    rw [← hh_eq, eB'Ring.symm_apply_apply]
    simp [mapB₀C₀]
  have hunit_h : ∀ y : Submonoid.powers h, IsUnit (gB' y) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow, hgB'_h]
    have hu : IsUnit ((1 : R') ⊗ₜ[A₀] algebraMap B₀ C₀ h₀) := by
      obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := C₀) h₀
      refine ⟨⟨(1 : R') ⊗ₜ[A₀] (u : C₀), (1 : R') ⊗ₜ[A₀] (↑u⁻¹ : C₀), ?_, ?_⟩, ?_⟩
      · simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]
      · simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]
      · simp [hu]
    exact hu.pow n
  let gLoc : Localization.Away h →+* R' ⊗[A₀] C₀ := IsLocalization.lift hunit_h
  have hfg : fLoc.comp gLoc = RingHom.id (Localization.Away h) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers h)
    apply RingHom.ext
    intro b'
    obtain ⟨z, rfl⟩ := eB'Ring.surjective b'
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add] at hx hy ⊢; exact congrArg₂ (· + ·) hx hy
    | tmul r' b₀ =>
      simp only [RingHom.comp_apply, RingHom.id_apply, gLoc, IsLocalization.lift_eq, gB']
      change fLoc (mapB₀C₀ (eB'Ring.symm (eB'Ring (r' ⊗ₜ[A₀] b₀)))) = ιLoc (eB'Ring (r' ⊗ₜ[A₀] b₀))
      rw [eB'Ring.symm_apply_apply, heB'Ring_tmul, map_mul]
      change fR' r' * fC₀ (algebraMap B₀ C₀ b₀) = _
      change ιLoc (algebraMap R' B' r') * liftC₀ (algebraMap B₀ C₀ b₀) = _
      rw [IsLocalization.lift_eq hunit_h₀]
      rfl
  have hgf : gLoc.comp fLoc = RingHom.id (R' ⊗[A₀] C₀) := by
    have hpow_tmul : ∀ m : ℕ,
        ((1 : R') ⊗ₜ[A₀] algebraMap B₀ C₀ h₀) ^ m =
          (1 : R') ⊗ₜ[A₀] ((algebraMap B₀ C₀ h₀) ^ m) := by
      intro m
      induction m with
      | zero => simp [Algebra.TensorProduct.one_def]
      | succ k ih =>
        rw [pow_succ, pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    apply RingHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add] at hx hy ⊢; exact congrArg₂ (· + ·) hx hy
    | tmul r' c₀ =>
      obtain ⟨⟨b₀, ⟨_, n, rfl⟩⟩, hc₀⟩ := IsLocalization.surj (Submonoid.powers h₀) c₀
      have hmul : c₀ * algebraMap B₀ C₀ (h₀ ^ n) = algebraMap B₀ C₀ b₀ := hc₀
      have hunit_c : IsUnit ((1 : R') ⊗ₜ[A₀] algebraMap B₀ C₀ (h₀ ^ n)) := by
        rw [map_pow, ← hpow_tmul n]
        have hu : IsUnit ((1 : R') ⊗ₜ[A₀] algebraMap B₀ C₀ h₀) := by
          obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := C₀) h₀
          refine ⟨⟨(1 : R') ⊗ₜ[A₀] (u : C₀), (1 : R') ⊗ₜ[A₀] (↑u⁻¹ : C₀), ?_, ?_⟩, ?_⟩
          · simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]
          · simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]
          · simp [hu]
        exact hu.pow n
      apply hunit_c.mul_right_cancel
      have h1 : ∀ (r₁ : R') (b₁ : B₀),
          gLoc (fLoc (r₁ ⊗ₜ[A₀] algebraMap B₀ C₀ b₁)) = r₁ ⊗ₜ[A₀] algebraMap B₀ C₀ b₁ := by
        intro r₁ b₁
        change gLoc (ιLoc (algebraMap R' B' r₁) * liftC₀ (algebraMap B₀ C₀ b₁)) = _
        rw [IsLocalization.lift_eq hunit_h₀]
        change gLoc (ιLoc (algebraMap R' B' r₁) * ιLoc (φB₀B' b₁)) = _
        rw [← map_mul, ← heB'Ring_tmul, IsLocalization.lift_eq hunit_h]
        change mapB₀C₀ (eB'Ring.symm (eB'Ring (r₁ ⊗ₜ[A₀] b₁))) = _
        rw [eB'Ring.symm_apply_apply]
        simp [mapB₀C₀]
      simp only [RingHom.comp_apply, RingHom.id_apply]
      calc
        gLoc (fLoc (r' ⊗ₜ[A₀] c₀)) * ((1 : R') ⊗ₜ[A₀] algebraMap B₀ C₀ (h₀ ^ n))
            = gLoc (fLoc (r' ⊗ₜ[A₀] c₀)) * gLoc (fLoc ((1 : R') ⊗ₜ[A₀] algebraMap B₀ C₀ (h₀ ^ n))) := by
              rw [h1]
        _ = gLoc (fLoc ((r' ⊗ₜ[A₀] c₀) * ((1 : R') ⊗ₜ[A₀] algebraMap B₀ C₀ (h₀ ^ n)))) := by
              rw [← map_mul, ← map_mul]
        _ = gLoc (fLoc (r' ⊗ₜ[A₀] algebraMap B₀ C₀ b₀)) := by
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hmul]
        _ = r' ⊗ₜ[A₀] algebraMap B₀ C₀ b₀ := h1 r' b₀
        _ = (r' ⊗ₜ[A₀] c₀) * ((1 : R') ⊗ₜ[A₀] algebraMap B₀ C₀ (h₀ ^ n)) := by
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hmul]
  let eLoc : R' ⊗[A₀] C₀ ≃+* Localization.Away h :=
    { fLoc with
      invFun := gLoc
      left_inv := fun x => RingHom.congr_fun hgf x
      right_inv := fun y => RingHom.congr_fun hfg y }
  have hwr_loc : RingTheory.Sequence.IsWeaklyRegular (Localization.Away h)
      ((rs.map (algebraMap B B')).map (algebraMap B' (Localization.Away h))) := by
    have h1 := isWeaklyRegular_map_ringEquiv eLoc hTensorReg
    rw [List.map_map, List.map_map] at h1
    rw [List.map_map]
    have heq : rs₀.map ((eLoc : R' ⊗[A₀] C₀ → Localization.Away h) ∘
        (fun x => (1 : R') ⊗ₜ[A₀] x) ∘ algebraMap B₀ C₀) =
        rs.map (algebraMap B' (Localization.Away h) ∘ algebraMap B B') := by
      have h2 : rs.map (algebraMap B' (Localization.Away h) ∘ algebraMap B B') =
          (rs.map e).map (fun z => algebraMap B' (Localization.Away h) (algebraMap B B' (e.symm z))) := by
        rw [List.map_map]; refine List.map_congr_left fun b _ => by simp
      rw [h2, hers, List.map_map]
      refine List.map_congr_left fun b₀ _ => ?_
      change fR' 1 * fC₀ (algebraMap B₀ C₀ b₀) = _
      rw [map_one, one_mul]
      exact IsLocalization.lift_eq hunit_h₀ b₀
    rwa [← heq]
  refine ⟨hwr_loc, ?_⟩
  rw [smul_eq_mul, Ideal.mul_top]
  intro htop
  have hdisj : Disjoint (Submonoid.powers h : Set B') q' :=
    (Ideal.disjoint_powers_iff_notMem h ‹q'.IsPrime›.isRadical).mpr hh_notMem
  have hq'_loc : (q'.map (algebraMap B' (Localization.Away h))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers h) _ q' inferInstance hdisj
  have hle : Ideal.ofList ((rs.map (algebraMap B B')).map (algebraMap B' (Localization.Away h))) ≤
      q'.map (algebraMap B' (Localization.Away h)) := by
    rw [← Ideal.map_ofList]
    exact Ideal.map_mono hq'
  rw [← htop] at hle
  exact hq'_loc.ne_top (top_le_iff.mp hle)

/-- Regularity of the closed immersion in a chart is preserved by flat base change. -/
@[blueprint "dualizing_chart_base_change_regular"]
theorem lciCurveChart_baseChange_regular
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} [Flat f] {f' : C' ⟶ S'} {g : S' ⟶ S}
    {gC : C' ⟶ C} (hbase : IsPullback gC f' f g) (A : LCICurveChart f)
    {W' P' : Scheme.{u}} {k : W' ⟶ A.W} {e' : W' ⟶ C'}
    {l : P' ⟶ A.P} {p' : P' ⟶ S'} {i' : W' ⟶ P'}
    (hW : IsPullback k e' A.e gC) (hP : IsPullback l p' A.p g)
    (hI : IsPullback k i' A.i l) :
    IsRegularClosedImmersion i' := by
  let _ := hbase
  let _ := hW
  have hClosed : IsClosedImmersion i' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hI A.regular.1
  let : IsClosedImmersion A.i := A.regular.1
  let : IsClosedImmersion i' := hClosed
  let : Etale A.e := A.etale
  have : Flat (A.i ≫ A.p) := by rw [A.comm]; infer_instance
  have : Flat (A.i.ker.subschemeι ≫ A.p) := by
    have hcomp : inv A.i.toImage ≫ (A.i ≫ A.p) = A.i.ker.subschemeι ≫ A.p := by
      rw [← Category.assoc, (IsIso.inv_comp_eq A.i.toImage).mpr A.i.toImage_imageι.symm]
    rw [← hcomp]; infer_instance
  refine ⟨hClosed, fun w' => ?_⟩
  let x' : P' := i' w'
  let w : A.W := k w'
  have hx : l x' = A.i w := by
    change (i' ≫ l) w' = (k ≫ A.i) w'
    rw [hI.w]
  obtain ⟨VS, hVS, hxVS, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := A.p (A.i w)) (U := ⊤) trivial
  have hxS' : p' x' ∈ g ⁻¹ᵁ VS := by
    change g (p' x') ∈ VS
    rw [← Scheme.Hom.comp_apply, ← hP.w, Scheme.Hom.comp_apply, hx]
    exact hxVS
  obtain ⟨VS', hVS', hxVS', hVS'le⟩ :=
    exists_isAffineOpen_mem_and_subset (x := p' x') (U := g ⁻¹ᵁ VS) hxS'
  obtain ⟨U₀, hxwU₀, rs₀, hrs₀, hI₀⟩ := A.regular.2 w
  obtain ⟨t, ht_le, hxt⟩ := U₀.property.exists_basicOpen_le (V := A.p ⁻¹ᵁ VS) ⟨A.i w, hxVS⟩ hxwU₀
  let UP : A.P.affineOpens := A.P.affineBasicOpen t
  have hUPle : UP.val ≤ A.p ⁻¹ᵁ VS := ht_le
  have : IsLocalization.Away t Γ(A.P, A.P.basicOpen t) := U₀.property.isLocalization_basicOpen t
  let ρt : Γ(A.P, U₀) →+* Γ(A.P, UP) := (A.P.presheaf.map (homOfLE (A.P.basicOpen_le t)).op).hom
  let rs : List Γ(A.P, UP) := rs₀.map ρt
  have hI_UP : Ideal.ofList rs = A.i.ker.ideal UP := by
    change Ideal.ofList (rs₀.map (A.P.presheaf.map (homOfLE (A.P.basicOpen_le t)).op).hom) =
      A.i.ker.ideal (A.P.affineBasicOpen t)
    rw [← Ideal.map_ofList, hI₀, ← A.i.ker.map_ideal_basicOpen U₀ t]
  have hrs_UP : RingTheory.Sequence.IsRegular Γ(A.P, UP) rs := by
    have hwr : RingTheory.Sequence.IsWeaklyRegular Γ(A.P, UP) rs := by
      change RingTheory.Sequence.IsWeaklyRegular Γ(A.P, A.P.basicOpen t)
        (rs₀.map (A.P.presheaf.map (homOfLE (A.P.basicOpen_le t)).op).hom)
      exact hrs₀.toIsWeaklyRegular.of_isLocalization _ (Submonoid.powers t)
    refine ⟨hwr, ?_⟩
    rw [smul_eq_mul, Ideal.mul_top, hI_UP]
    intro htop
    have hz : A.i w ∈ A.i.ker.support := A.i.range_subset_ker_support ⟨w, rfl⟩
    have hz' := (A.i.ker.mem_support_iff_of_mem (U := UP) hxt).mp hz
    rw [← htop] at hz'
    simp only [Submodule.top_coe, Scheme.zeroLocus_univ, Set.mem_compl_iff, SetLike.mem_coe] at hz'
    exact hz' hxt
  -- Pull back to `U'₀ = l ⁻¹ᵁ UP ⊓ p' ⁻¹ᵁ VS'` in `P'`.
  let U'₀ : P'.Opens := l ⁻¹ᵁ UP.val ⊓ p' ⁻¹ᵁ VS'
  have hxU'₀ : x' ∈ U'₀ := ⟨by change l x' ∈ UP.val; rw [hx]; exact hxt, hxVS'⟩
  have hU'₀ : IsAffineOpen U'₀ := by
    have : IsAffine VS.toScheme := hVS
    have : IsAffine VS'.toScheme := hVS'
    have : IsAffine UP.val.toScheme := UP.property
    exact .of_isIso (Scheme.Hom.isPullback_resLE hP hVS'le hUPle rfl).isoPullback.hom
  let U'₀aff : P'.affineOpens := ⟨U'₀, hU'₀⟩
  have hpush := (isIso_pushoutSection_iff hP hVS'le hUPle rfl).mp
    (isIso_pushoutSection_of_isAffineOpen hP hVS'le hUPle rfl hVS hVS' UP.property)
  let R := Γ(S, VS)
  let R' := Γ(S', VS')
  let B := Γ(A.P, UP)
  let B' := Γ(P', U'₀aff)
  let : Algebra R B := (A.p.appLE VS UP hUPle).hom.toAlgebra
  let : Algebra R R' := (g.appLE VS VS' hVS'le).hom.toAlgebra
  let : Algebra R' B' := (p'.appLE VS' U'₀aff inf_le_right).hom.toAlgebra
  let : Algebra B B' := (l.appLE UP U'₀aff inf_le_left).hom.toAlgebra
  let : Algebra R B' := ((p'.appLE VS' U'₀aff inf_le_right).hom.comp (g.appLE VS VS' hVS'le).hom).toAlgebra
  have : IsScalarTower R R' B' := .of_algebraMap_eq' rfl
  have : IsScalarTower R B B' := .of_algebraMap_eq' (by
    simpa only [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp] using
      congrArg CommRingCat.Hom.hom hpush.w.symm)
  have : Algebra.IsPushout R R' B B' :=
    CommRingCat.isPushout_iff_isPushout.mp (by
      simpa only [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom] using hpush.flip)
  have : Algebra.Smooth R B := (A.p.smooth_appLE hVS UP.property hUPle).toAlgebra
  have : Module.Flat R (B ⧸ Ideal.ofList rs) := by
    rw [hI_UP, ← RingHom.flat_algebraMap_iff]
    exact A.i.ker.flat_appLE_comp_ofHom_quotient_mk A.p hVS UP hUPle
  have hI_U'₀ : i'.ker.ideal U'₀aff = Ideal.ofList (rs.map (algebraMap B B')) := by
    rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback A.i hI.flip,
      Scheme.IdealSheafData.ideal_comap_of_le A.i.ker l UP U'₀aff inf_le_left,
      ← hI_UP, Ideal.map_ofList]
    rfl
  let q' : Ideal B' := (hU'₀.primeIdealOf ⟨x', hxU'₀⟩).asIdeal
  have hq'_rs : Ideal.ofList (rs.map (algebraMap B B')) ≤ q' := by
    rw [← hI_U'₀]
    intro a ha
    have hz : x' ∈ i'.ker.support := i'.range_subset_ker_support ⟨w', rfl⟩
    have hz' := (i'.ker.mem_support_iff_of_mem (U := U'₀aff) hxU'₀).mp hz
    rw [Scheme.mem_zeroLocus_iff] at hz'
    simpa [q', hU'₀.mem_basicOpen_iff_notMem_primeIdealOf ⟨x', hxU'₀⟩] using hz' a ha
  obtain ⟨h, hh_notMem, hreg_loc⟩ :=
    exists_notMem_isRegular_localization_away (R := R) (R' := R') (B := B) (B' := B')
      rs hrs_UP q' hq'_rs
  let h' : Γ(P', U'₀aff) := h
  let U' : P'.affineOpens := P'.affineBasicOpen h'
  have hxU' : x' ∈ U'.val :=
    (hU'₀.mem_basicOpen_iff_notMem_primeIdealOf ⟨x', hxU'₀⟩ h').mpr hh_notMem
  have : IsLocalization.Away h' Γ(P', P'.basicOpen h') := hU'₀.isLocalization_basicOpen h'
  let eLoc : Localization.Away h' ≃ₐ[B'] Γ(P', P'.basicOpen h') :=
    IsLocalization.algEquiv (Submonoid.powers h') (Localization.Away h') Γ(P', P'.basicOpen h')
  let ρh : B' →+* Γ(P', U') := (P'.presheaf.map (homOfLE (P'.basicOpen_le h')).op).hom
  have hρh : ρh = algebraMap B' Γ(P', P'.basicOpen h') := rfl
  refine ⟨U', hxU', (rs.map (algebraMap B B')).map ρh, ?_, ?_⟩
  · have h1 : RingTheory.Sequence.IsRegular Γ(P', P'.basicOpen h')
        (((rs.map (algebraMap B B')).map (algebraMap B' (Localization.Away h'))).map eLoc) :=
      (eLoc.toRingEquiv.toAddEquiv.isRegular_congr
        (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ x =>
          eLoc.map_mul r x))).mp hreg_loc
    rw [List.map_map] at h1
    have hcomp : (eLoc : Localization.Away h' → Γ(P', P'.basicOpen h')) ∘
        algebraMap B' (Localization.Away h') = ρh := by
      ext b; rw [hρh]; exact eLoc.commutes b
    rw [hcomp] at h1
    exact h1
  · rw [← Ideal.map_ofList, ← hI_U'₀, ← i'.ker.map_ideal_basicOpen U'₀aff h']
    rfl

end HodgeAtoms

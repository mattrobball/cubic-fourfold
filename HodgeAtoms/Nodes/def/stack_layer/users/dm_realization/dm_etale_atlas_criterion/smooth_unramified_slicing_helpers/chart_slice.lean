module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped Polynomial

namespace HodgeAtoms.Stack

universe u

/-- An opaque copy of `ULift ℤ` so that `Algebra ZBaseSlice R` has no `ULift.smulLeft` diamond. -/
private def ZBaseSlice : Type u := ULift.{u} ℤ

@[local instance_reducible]
private def zbaseSliceCommRing : CommRing ZBaseSlice := ULift.commRing

attribute [local instance] zbaseSliceCommRing

private def zbaseSliceRingEquiv : ZBaseSlice.{u} ≃+* ℤ := ULift.ringEquiv

private def zbaseSliceToULiftEquiv : ZBaseSlice.{u} ≃+* ULift.{u} ℤ := RingEquiv.refl (ULift.{u} ℤ)

private lemma zbaseSlice_nontrivial : Nontrivial ZBaseSlice.{u} :=
  zbaseSliceRingEquiv.symm.injective.nontrivial

attribute [local instance] zbaseSlice_nontrivial

/-- Nonzero multivariate polynomial over a field does not vanish identically on any finite grid
`F^n` with `P.totalDegree < F.card`. -/
private lemma exists_eval_ne_zero_of_finset {L : Type u} [Field L]
    (F : Finset L) :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) L),
      P ≠ 0 → P.totalDegree < F.card →
      ∃ c : Fin n → L, (∀ i, c i ∈ F) ∧ MvPolynomial.eval c P ≠ 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro P hP _
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    have hEq : P = MvPolynomial.C (P.coeff 0) := by
      ext m
      rw [Subsingleton.elim m 0, MvPolynomial.coeff_C]
      simp
    rw [hEq, MvPolynomial.eval_C]
    intro h0
    apply hP
    rw [hEq, h0, map_zero]
  | succ n ih =>
    intro P hP hdeg
    let Q : Polynomial (MvPolynomial (Fin n) L) := MvPolynomial.finSuccEquiv L n P
    have hQ_ne : Q ≠ 0 := by
      intro h0
      exact hP ((MvPolynomial.finSuccEquiv L n).injective (by simpa [Q] using h0))
    have hlc_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    have hQ_deg : Q.natDegree ≤ P.totalDegree := by
      have h1 : Q.natDegree = P.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv P
      rw [h1]
      exact MvPolynomial.degreeOf_le_totalDegree P 0
    have hlc_deg : Q.leadingCoeff.totalDegree ≤ P.totalDegree := by
      have hle := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P Q.natDegree hlc_ne
      exact le_trans (Nat.le_add_right _ _) hle
    obtain ⟨c', hc'_mem, hc'_ne⟩ := ih Q.leadingCoeff hlc_ne (lt_of_le_of_lt hlc_deg hdeg)
    let q : Polynomial L := Q.map (MvPolynomial.eval c')
    have hq_ne : q ≠ 0 := by
      intro h0
      have := congrArg (fun p => p.coeff Q.natDegree) h0
      simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact hc'_ne this
    have hq_deg : q.natDegree ≤ Q.natDegree := Polynomial.natDegree_map_le
    have hroots_lt : q.roots.toFinset.card < F.card := by
      calc q.roots.toFinset.card
          ≤ q.roots.card := Multiset.toFinset_card_le _
        _ ≤ q.natDegree := Polynomial.card_roots' q
        _ ≤ Q.natDegree := hq_deg
        _ ≤ P.totalDegree := hQ_deg
        _ < F.card := hdeg
    have hnot_sub : ¬ F ⊆ q.roots.toFinset := fun hsub =>
      not_lt_of_ge (Finset.card_le_card hsub) hroots_lt
    obtain ⟨c₀, hc₀F, hc₀_not⟩ := Finset.not_subset.mp hnot_sub
    have hq_eval : q.eval c₀ ≠ 0 := by
      intro h0
      apply hc₀_not
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]
      exact h0
    refine ⟨Fin.cons c₀ c', fun i => Fin.cases hc₀F hc'_mem i, ?_⟩
    have heval : MvPolynomial.eval (Fin.cons c₀ c') P = q.eval c₀ := by
      have h1 := MvPolynomial.eval_eq_eval_mv_eval' c' c₀ P
      simpa [q, Q, Polynomial.eval_map] using h1
    rw [heval]
    exact hq_eval

/-- Lift a polynomial over `ZMod p` to a polynomial over `ZBaseSlice` with the same coefficients. -/
private noncomputable def liftPolyZMod {p : ℕ} [NeZero p] (q : Polynomial (ZMod p)) :
    Polynomial ZBaseSlice.{u} :=
  ∑ i ∈ q.support, Polynomial.C (zbaseSliceRingEquiv.symm (q.coeff i).val) * Polynomial.X ^ i

private lemma liftPolyZMod_map {p : ℕ} [NeZero p] (q : Polynomial (ZMod p)) :
    (liftPolyZMod.{u} q).map ((Int.castRingHom (ZMod p)).comp zbaseSliceRingEquiv.toRingHom) = q := by
  ext k
  rw [Polynomial.coeff_map, liftPolyZMod]
  change ((Int.castRingHom (ZMod p)).comp zbaseSliceRingEquiv.toRingHom)
    (Polynomial.lcoeff ZBaseSlice.{u} k _) = q.coeff k
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq]
  split_ifs with hk
  · simp [RingHom.comp_apply]
  · simp only [map_zero]
    rw [Polynomial.notMem_support_iff.mp hk]

/-- Lift a monic polynomial over `ZMod p` to a monic polynomial over `ZBaseSlice`. -/
private noncomputable def liftMonicPolyZMod {p : ℕ} [NeZero p] (μ : Polynomial (ZMod p)) :
    Polynomial ZBaseSlice.{u} :=
  Polynomial.X ^ μ.natDegree +
    ∑ i ∈ Finset.range μ.natDegree,
      Polynomial.C (zbaseSliceRingEquiv.symm (μ.coeff i).val) * Polynomial.X ^ i

private lemma liftMonicPolyZMod_monic {p : ℕ} [NeZero p] (μ : Polynomial (ZMod p)) :
    (liftMonicPolyZMod.{u} μ).Monic := by
  unfold liftMonicPolyZMod
  rw [add_comm]
  apply Polynomial.Monic.add_of_right (Polynomial.monic_X_pow μ.natDegree)
  calc (∑ i ∈ Finset.range μ.natDegree,
        Polynomial.C (zbaseSliceRingEquiv.symm (μ.coeff i).val) * Polynomial.X ^ i).degree
      ≤ (Finset.range μ.natDegree).sup (fun i =>
        (Polynomial.C (zbaseSliceRingEquiv.symm (μ.coeff i).val) * Polynomial.X ^ i).degree) :=
        Polynomial.degree_sum_le _ _
    _ < (Polynomial.X ^ μ.natDegree : Polynomial ZBaseSlice.{u}).degree := by
        rw [Polynomial.degree_X_pow]
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro i hi
        rw [Finset.mem_range] at hi
        calc (Polynomial.C (zbaseSliceRingEquiv.symm (μ.coeff i).val) * Polynomial.X ^ i).degree
            ≤ (Polynomial.C (zbaseSliceRingEquiv.symm (μ.coeff i).val)).degree +
              (Polynomial.X ^ i : Polynomial ZBaseSlice.{u}).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + (i : WithBot ℕ) := by
              gcongr
              · exact Polynomial.degree_C_le
              · rw [Polynomial.degree_X_pow]
          _ = (i : WithBot ℕ) := zero_add _
          _ < (μ.natDegree : WithBot ℕ) := WithBot.coe_lt_coe.mpr hi

private lemma liftMonicPolyZMod_map {p : ℕ} [NeZero p] (μ : Polynomial (ZMod p))
    (hμ : μ.Monic) :
    (liftMonicPolyZMod.{u} μ).map ((Int.castRingHom (ZMod p)).comp zbaseSliceRingEquiv.toRingHom) = μ := by
  ext k
  rw [Polynomial.coeff_map, liftMonicPolyZMod, Polynomial.coeff_add, Polynomial.coeff_X_pow]
  have hsum : (∑ i ∈ Finset.range μ.natDegree,
      Polynomial.C (zbaseSliceRingEquiv.symm (μ.coeff i).val) * Polynomial.X ^ i).coeff k =
      if k < μ.natDegree then zbaseSliceRingEquiv.symm (μ.coeff k).val else 0 := by
    change Polynomial.lcoeff ZBaseSlice.{u} k _ = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range]
  rw [hsum]
  by_cases hk : k = μ.natDegree
  · subst hk
    simp [hμ.coeff_natDegree]
  · by_cases hlt : k < μ.natDegree
    · simp [hk, hlt, RingHom.comp_apply]
    · have hgt : μ.natDegree < k := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hk)
      simp [hk, hlt, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

/-- Given a field `κ` and a nonzero polynomial `P : MvPolynomial (ULift (Fin n)) κ`, there exists
an étale `ZBaseSlice`-algebra `A`, a tuple `a : ULift (Fin n) → A`, a field `L`, and ring homs
`ι_κ : κ →+* L` and `ι_A : A →+* L` such that `P` does not vanish at `(ι_A (a i))`. -/
private lemma exists_etale_ring_nonvanishing {κ : Type u} [Field κ] {n : ℕ}
    (P : MvPolynomial (ULift.{u} (Fin n)) κ) (hP : P ≠ 0) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra ZBaseSlice.{u} A)
      (_ : Algebra.Etale ZBaseSlice.{u} A)
      (a : ULift.{u} (Fin n) → A)
      (L : Type u) (_ : Field L) (ι_κ : κ →+* L) (ι_A : A →+* L),
      MvPolynomial.eval₂ ι_κ (fun i => ι_A (a i)) P ≠ 0 := by
  classical
  let P₀ : MvPolynomial (Fin n) κ := MvPolynomial.rename ULift.down P
  have hP₀ : P₀ ≠ 0 := by
    intro h0
    apply hP
    have h1 := congrArg (MvPolynomial.rename ULift.up) h0
    dsimp only [P₀] at h1
    rw [MvPolynomial.rename_rename] at h1
    have hid : (ULift.up ∘ ULift.down : ULift.{u} (Fin n) → ULift.{u} (Fin n)) = id :=
      funext fun ⟨_⟩ => rfl
    rw [hid, MvPolynomial.rename_id] at h1
    simpa using h1
  obtain ⟨p, hp⟩ := CharP.exists κ
  rcases CharP.char_is_prime_or_zero κ p with hp_prime | rfl
  · -- Positive characteristic `p`: use `GaloisField p d` with `p^d > P₀.totalDegree`.
    have : Fact p.Prime := ⟨hp_prime⟩
    have : NeZero p := ⟨hp_prime.ne_zero⟩
    let d : ℕ := P₀.totalDegree + 1
    have hd_ne : d ≠ 0 := Nat.succ_ne_zero _
    let F := GaloisField p d
    have hcardNat : Nat.card F = p ^ d := GaloisField.card p d hd_ne
    have : Finite F := Nat.finite_of_card_ne_zero (by rw [hcardNat]; exact pow_ne_zero d hp_prime.ne_zero)
    let : Fintype F := Fintype.ofFinite F
    have hcardF : Fintype.card F = p ^ d := by
      rw [← Nat.card_eq_fintype_card]
      exact hcardNat
    have hdeg_lt : P₀.totalDegree < Fintype.card F := by
      rw [hcardF]
      have hp2 : 2 ≤ p := hp_prime.two_le
      calc P₀.totalDegree < d := Nat.lt_succ_self _
        _ < 2 ^ d := Nat.lt_two_pow_self
        _ ≤ p ^ d := Nat.pow_le_pow_left hp2 d
    obtain ⟨γ, hγ⟩ := Field.exists_primitive_element (ZMod p) F
    let μ : Polynomial (ZMod p) := minpoly (ZMod p) γ
    have hμ_int : IsIntegral (ZMod p) γ := Algebra.IsIntegral.isIntegral γ
    have hμ_monic : μ.Monic := minpoly.monic hμ_int
    have hμ_sep : μ.Separable := Algebra.IsSeparable.isSeparable (ZMod p) γ
    let h : Polynomial ZBaseSlice.{u} := liftMonicPolyZMod μ
    have hh_monic : h.Monic := liftMonicPolyZMod_monic μ
    let P_et : StandardEtalePair ZBaseSlice.{u} :=
      ⟨h, hh_monic, h.derivative, ⟨1, 0, 1, by simp⟩⟩
    let A : Type u := P_et.Ring
    let L : Type u := AlgebraicClosure κ
    let ι_κ : κ →+* L := algebraMap κ L
    have : CharP L p := charP_of_injective_algebraMap ι_κ.injective p
    let : Algebra (ZMod p) L := ZMod.algebra L p
    let φ_F : F →ₐ[ZMod p] L := IsAlgClosed.lift
    have hφ_inj : Function.Injective φ_F := φ_F.toRingHom.injective
    let S_L : Finset L := Finset.univ.image φ_F
    have hcardS : S_L.card = Fintype.card F := Finset.card_image_of_injective _ hφ_inj
    let P_L : MvPolynomial (Fin n) L := MvPolynomial.map ι_κ P₀
    have hP_L_ne : P_L ≠ 0 := by
      intro h0
      apply hP₀
      exact MvPolynomial.map_injective ι_κ ι_κ.injective (by simpa [P_L] using h0)
    have hP_L_deg_le : P_L.totalDegree ≤ P₀.totalDegree := by
      rw [MvPolynomial.totalDegree]
      apply Finset.sup_le
      intro s hs
      exact MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset _ _ hs)
    have hP_L_deg : P_L.totalDegree < S_L.card := by
      rw [hcardS]
      exact lt_of_le_of_lt hP_L_deg_le hdeg_lt
    obtain ⟨cL, hcL_mem, hcL_ne⟩ := exists_eval_ne_zero_of_finset S_L n P_L hP_L_ne hP_L_deg
    have hcF_ex : ∀ i : Fin n, ∃ x : F, φ_F x = cL i := fun i => by
      have := hcL_mem i
      simp only [S_L, Finset.mem_image, Finset.mem_univ, true_and] at this
      exact this
    let cF : Fin n → F := fun i => (hcF_ex i).choose
    have hcF_eq : ∀ i : Fin n, φ_F (cF i) = cL i := fun i => (hcF_ex i).choose_spec
    have hq_ex : ∀ i : Fin n, ∃ q : Polynomial (ZMod p), Polynomial.aeval γ q = cF i := by
      intro i
      have hmem : cF i ∈ (IntermediateField.adjoin (ZMod p) ({γ} : Set F)).toSubalgebra := by
        rw [hγ]; trivial
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hμ_int.isAlgebraic,
        Algebra.adjoin_singleton_eq_range_aeval] at hmem
      exact hmem
    let q : Fin n → Polynomial (ZMod p) := fun i => (hq_ex i).choose
    have hq_eq : ∀ i : Fin n, Polynomial.aeval γ (q i) = cF i := fun i => (hq_ex i).choose_spec
    let a : ULift.{u} (Fin n) → A := fun i => Polynomial.aeval P_et.X (liftPolyZMod (q i.down))
    let : Algebra ZBaseSlice.{u} L :=
      ((algebraMap ℤ L).comp zbaseSliceRingEquiv.toRingHom).toAlgebra
    let zToZMod : ZBaseSlice.{u} →+* ZMod p :=
      (Int.castRingHom (ZMod p)).comp zbaseSliceRingEquiv.toRingHom
    have hzComp : (algebraMap (ZMod p) L).comp zToZMod = algebraMap ZBaseSlice.{u} L := by
      apply RingHom.ext
      intro z
      change algebraMap (ZMod p) L ((zbaseSliceRingEquiv z : ℤ) : ZMod p) =
        algebraMap ℤ L (zbaseSliceRingEquiv z)
      simp
    have haeval_lift : ∀ r : Polynomial ZBaseSlice.{u},
        Polynomial.aeval (φ_F γ) r = φ_F (Polynomial.aeval γ (r.map zToZMod)) := by
      intro r
      rw [Polynomial.aeval_def, Polynomial.aeval_def, ← hzComp, ← Polynomial.eval₂_map]
      symm
      change φ_F.toRingHom (Polynomial.eval₂ (algebraMap (ZMod p) F) γ (r.map zToZMod)) = _
      rw [Polynomial.hom_eval₂]
      congr 1
      ext x
      simp
    have hHasMap : P_et.HasMap (φ_F γ) := by
      constructor
      · change Polynomial.aeval (φ_F γ) h = 0
        rw [haeval_lift, liftMonicPolyZMod_map μ hμ_monic, minpoly.aeval, map_zero]
      · change IsUnit (Polynomial.aeval (φ_F γ) h.derivative)
        rw [haeval_lift, ← Polynomial.derivative_map, liftMonicPolyZMod_map μ hμ_monic]
        have hderiv_ne : Polynomial.aeval γ μ.derivative ≠ 0 := by
          obtain ⟨u, v, huv⟩ := hμ_sep
          intro h0
          have := congrArg (Polynomial.aeval γ) huv
          have hμ0 : Polynomial.aeval γ μ = 0 := minpoly.aeval (ZMod p) γ
          simp only [map_add, map_mul, map_one, hμ0, h0, mul_zero, add_zero] at this
          exact zero_ne_one this
        exact isUnit_iff_ne_zero.mpr (by rw [ne_eq, map_eq_zero_iff φ_F hφ_inj]; exact hderiv_ne)
    let ι_A : A →+* L := (P_et.lift (φ_F γ) hHasMap).toRingHom
    refine ⟨A, inferInstance, inferInstance, inferInstance, a, L, inferInstance, ι_κ, ι_A, ?_⟩
    have hιA_a : ∀ i : ULift.{u} (Fin n), ι_A (a i) = cL i.down := by
      intro i
      change (P_et.lift (φ_F γ) hHasMap) (Polynomial.aeval P_et.X (liftPolyZMod (q i.down))) = _
      rw [← Polynomial.aeval_algHom_apply, StandardEtalePair.lift_X, haeval_lift,
        liftPolyZMod_map, hq_eq, hcF_eq]
    have hev : MvPolynomial.eval₂ ι_κ (fun i => ι_A (a i)) P = MvPolynomial.eval cL P_L := by
      simp only [hιA_a, P_L, P₀, MvPolynomial.eval_map, MvPolynomial.eval₂_rename]
      rfl
    rw [hev]
    exact hcL_ne
  · -- Characteristic 0: `ℤ ↪ κ` is infinite, so `A = ZBaseSlice` (`Spec (ULift ℤ)`) works!
    have : CharZero κ := CharP.charP_to_charZero κ
    let S_κ : Finset κ := (Finset.range (P₀.totalDegree + 1)).image (fun k : ℕ => (k : κ))
    have hcardS : S_κ.card = P₀.totalDegree + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    obtain ⟨c, hc_mem, hc_ne⟩ :=
      exists_eval_ne_zero_of_finset S_κ n P₀ hP₀ (by omega)
    have hk_ex : ∀ i : Fin n, ∃ k : ℕ, (k : κ) = c i := fun i => by
      have := hc_mem i
      simp only [S_κ, Finset.mem_image, Finset.mem_range] at this
      obtain ⟨k, _, hk⟩ := this
      exact ⟨k, hk⟩
    let a : ULift.{u} (Fin n) → ZBaseSlice.{u} :=
      fun i => zbaseSliceRingEquiv.symm ((hk_ex i.down).choose : ℤ)
    let ι_A : ZBaseSlice.{u} →+* κ := (algebraMap ℤ κ).comp zbaseSliceRingEquiv.toRingHom
    refine ⟨ZBaseSlice.{u}, inferInstance, inferInstance, inferInstance, a,
      κ, inferInstance, RingHom.id κ, ι_A, ?_⟩
    have hιA_a : ∀ i : ULift.{u} (Fin n), ι_A (a i) = c i.down := by
      intro i
      change algebraMap ℤ κ (zbaseSliceRingEquiv.{u} (zbaseSliceRingEquiv.{u}.symm ((hk_ex i.down).choose : ℤ))) = _
      rw [RingEquiv.apply_symm_apply]
      simpa using (hk_ex i.down).choose_spec
    have hev : MvPolynomial.eval₂ (RingHom.id κ) (fun i => ι_A (a i)) P = MvPolynomial.eval c P₀ := by
      have h1 : MvPolynomial.eval c P₀ = MvPolynomial.eval₂ (RingHom.id κ) c P₀ := rfl
      rw [h1]
      dsimp only [P₀]
      rw [MvPolynomial.eval₂_rename]
      congr 1
      ext i
      exact hιA_a i
    rw [hev]
    exact hc_ne

/-- Canonical isomorphism `𝔸(σ; U) ≅ U ⨯ 𝔸(σ; Spec (ULift ℤ))`. -/
private noncomputable def affineSpaceIsoProdSlice (σ : Type u) (U : Scheme.{u}) :
    AffineSpace σ U ≅ U ⨯ AffineSpace σ (Spec (CommRingCat.of (ULift.{u} ℤ))) := by
  let Z0 : Scheme.{u} := Spec (CommRingCat.of (ULift.{u} ℤ))
  let hTerm : IsTerminal Z0 := AlgebraicGeometry.specULiftZIsTerminal
  refine
    { hom := prod.lift (𝔸(σ; U) ↘ U) (AffineSpace.map σ (hTerm.from U))
      inv := AffineSpace.homOfVector prod.fst
        (fun i => Scheme.Hom.appTop prod.snd (AffineSpace.coord Z0 i))
      hom_inv_id := by
        apply AffineSpace.hom_ext
        · rw [Category.assoc, AffineSpace.homOfVector_over, prod.lift_fst, Category.id_comp]
        · intro i
          rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
            ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, prod.lift_snd,
            AffineSpace.map_appTop_coord, Scheme.Hom.id_appTop, CommRingCat.id_apply]
      inv_hom_id := by
        apply prod.hom_ext
        · rw [Category.assoc, prod.lift_fst, AffineSpace.homOfVector_over, Category.id_comp]
        · rw [Category.assoc, prod.lift_snd, Category.id_comp]
          apply AffineSpace.hom_ext
          · exact hTerm.hom_ext _ _
          · intro i
            rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord,
              AffineSpace.homOfVector_appTop_coord] }

/-- A local étale chart over `U` admits a locally finitely presented transverse slice. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.dm_etale_atlas_criterion.smooth_unramified_slicing.chart_slice"]
theorem etale_chart_slice {U W : Scheme.{u}} (s t : W ⟶ U)
    [LocallyOfFiniteType (prod.lift t s)] (w : W)
    (U' : Scheme.{u}) (j : U' ⟶ U) [IsOpenImmersion j]
    (V : W.Opens) (hw : w ∈ V)
    (t' : V.toScheme ⟶ U')
    (ht : t' ≫ j = V.ι ≫ t) (n : ℕ)
    (f : U' ⟶ AffineSpace (ULift.{u} (Fin n))
      (Spec (CommRingCat.of (ULift.{u} ℤ))))
    (g : V.toScheme ⟶ U ⨯ AffineSpace (ULift.{u} (Fin n))
      (Spec (CommRingCat.of (ULift.{u} ℤ))))
    (hg : Etale g)
    (h₁ : g ≫ prod.fst = V.ι ≫ s)
    (h₂ : g ≫ prod.snd = t' ≫ f) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ U) (_ : LocallyOfFinitePresentation i)
      (W₀ : (pullback t i).Opens) (w₀ : W₀),
      s (pullback.fst t i w₀.1) = s w ∧
        Etale (W₀.ι ≫ pullback.fst t i ≫ s) := by
  classical
  let σ := ULift.{u} (Fin n)
  let Z0 : Scheme.{u} := Spec (CommRingCat.of (ULift.{u} ℤ))
  let hTerm : IsTerminal Z0 := AlgebraicGeometry.specULiftZIsTerminal
  let A_n : Scheme.{u} := AffineSpace σ Z0
  -- Step 1: Analyze the étale fiber of `g` over `u := s w`.
  let u : U := s w
  let κ : Type u := U.residueField u
  let fromU : Spec (U.residueField u) ⟶ U := U.fromSpecResidueField u
  let g' : V.toScheme ⟶ AffineSpace σ U := g ≫ (affineSpaceIsoProdSlice σ U).inv
  have hg'_et : Etale g' := inferInstance
  have hg'_over : g' ≫ 𝔸(σ; U) ↘ U = V.ι ≫ s := by
    dsimp only [g', affineSpaceIsoProdSlice]
    rw [Category.assoc, AffineSpace.homOfVector_over, h₁]
  let V_u : Scheme.{u} := pullback g' (AffineSpace.map σ fromU)
  let g_κ : V_u ⟶ AffineSpace σ (Spec (U.residueField u)) :=
    pullback.snd g' (AffineSpace.map σ fromU)
  have hg_κ_et : Etale g_κ := inferInstance
  have hg_κ_open : IsOpen (Set.range g_κ) := by
    have : UniversallyOpen g_κ := inferInstance
    simpa [Set.image_univ] using g_κ.isOpenMap Set.univ isOpen_univ
  -- Show `Set.range g_κ` is nonempty (contains a lift of `w`).
  have hg_κ_ne : (Set.range g_κ).Nonempty := by
    let wV : V.toScheme := ⟨w, hw⟩
    let p_κ : Spec (U.residueField u) := IsLocalRing.closedPoint (U.residueField u)
    have hu_eq : (𝔸(σ; U) ↘ U) (g' wV) = fromU p_κ := by
      rw [← Scheme.Hom.comp_apply, hg'_over, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
      rfl
    have hpb_A : IsPullback (AffineSpace.map σ fromU) (𝔸(σ; Spec (U.residueField u)) ↘ Spec (U.residueField u))
        (𝔸(σ; U) ↘ U) fromU := AffineSpace.isPullback_map fromU
    let eA_pb : AffineSpace σ (Spec (U.residueField u)) ≅ pullback (𝔸(σ; U) ↘ U) fromU :=
      hpb_A.isoPullback
    obtain ⟨zA, hzA1, _⟩ := Scheme.Pullback.exists_preimage_pullback (g' wV) p_κ hu_eq
    let y₀ : AffineSpace σ (Spec (U.residueField u)) := eA_pb.inv zA
    have hy₀ : AffineSpace.map σ fromU y₀ = g' wV := by
      have hfst : eA_pb.inv ≫ AffineSpace.map σ fromU = pullback.fst (𝔸(σ; U) ↘ U) fromU := by
        rw [Iso.inv_comp_eq]; exact (IsPullback.isoPullback_hom_fst hpb_A).symm
      rw [← Scheme.Hom.comp_apply, hfst]
      exact hzA1
    obtain ⟨zV, _, hzV2⟩ := Scheme.Pullback.exists_preimage_pullback wV y₀ hy₀.symm
    exact ⟨y₀, zV, hzV2⟩
  -- Pick a nonempty basic open `D(P) ⊆ (SpecIso σ κ).hom '' Set.range g_κ`.
  let eSpecκ : AffineSpace σ (Spec (U.residueField u)) ≅
      Spec (CommRingCat.of (MvPolynomial σ κ)) := AffineSpace.SpecIso σ (U.residueField u)
  let O_κ : Set (PrimeSpectrum (MvPolynomial σ κ)) := eSpecκ.hom '' Set.range g_κ
  have hO_κ_open : IsOpen O_κ := (Scheme.homeoOfIso eSpecκ).isOpenMap _ hg_κ_open
  obtain ⟨y₀, hy₀⟩ := hg_κ_ne
  obtain ⟨_, ⟨P, rfl⟩, hy₀P, hP_sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (Set.mem_image_of_mem eSpecκ.hom hy₀) hO_κ_open
  have hP_ne : P ≠ 0 := by
    intro h0
    change eSpecκ.hom y₀ ∈ (PrimeSpectrum.basicOpen P : Set (PrimeSpectrum (MvPolynomial σ κ))) at hy₀P
    rw [h0, PrimeSpectrum.basicOpen_zero] at hy₀P
    exact hy₀P
  -- Step 2: Build an étale `ZBaseSlice`-algebra `A`, `a : σ → A`, and `L`-point hitting `D(P)`.
  obtain ⟨A, _, _, hA_et, a, L, _, ι_κ, ι_A, hP_eval⟩ :=
    exists_etale_ring_nonvanishing P hP_ne
  -- Build `σ_map : Spec A ⟶ A_n` and prove `Etale (Spec A ⟶ Z0)` and `LocallyOfFinitePresentation σ_map`.
  let eZBase : Spec (CommRingCat.of ZBaseSlice.{u}) ≅ Z0 :=
    Scheme.Spec.mapIso zbaseSliceToULiftEquiv.toCommRingCatIso.symm.op
  let pA : Spec (CommRingCat.of A) ⟶ Z0 := hTerm.from (Spec (CommRingCat.of A))
  have hpA_et : Etale pA := by
    have hEq : pA = Spec.map (CommRingCat.ofHom (algebraMap ZBaseSlice.{u} A)) ≫ eZBase.hom :=
      hTerm.hom_ext _ _
    rw [hEq]
    have h1 : Etale (Spec.map (CommRingCat.ofHom (algebraMap ZBaseSlice.{u} A))) :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr hA_et)
    infer_instance
  let σ_map : Spec (CommRingCat.of A) ⟶ A_n :=
    AffineSpace.homOfVector pA (fun i => (Scheme.ΓSpecIso (CommRingCat.of A)).inv (a i))
  have hσ_lfp : LocallyOfFinitePresentation σ_map := by
    let θ_ring : MvPolynomial σ ZBaseSlice.{u} →+* A :=
      (MvPolynomial.aeval (R := ZBaseSlice.{u}) a).toRingHom
    let : Algebra (MvPolynomial σ ZBaseSlice.{u}) A := θ_ring.toAlgebra
    have : IsScalarTower ZBaseSlice.{u} (MvPolynomial σ ZBaseSlice.{u}) A :=
      IsScalarTower.of_algebraMap_eq fun z => by
        change algebraMap ZBaseSlice.{u} A z = MvPolynomial.aeval a (MvPolynomial.C z)
        exact (MvPolynomial.aeval_C _ z).symm
    have : Algebra.FinitePresentation ZBaseSlice.{u} A := hA_et.finitePresentation
    have : Algebra.FiniteType ZBaseSlice.{u} (MvPolynomial σ ZBaseSlice.{u}) := inferInstance
    have hfp : Algebra.FinitePresentation (MvPolynomial σ ZBaseSlice.{u}) A :=
      Algebra.FinitePresentation.of_restrict_scalars_finitePresentation ZBaseSlice.{u} _ A
    have hSpec_lfp : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom θ_ring)) :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
        (RingHom.finitePresentation_algebraMap.mpr hfp)
    let eMvZ : MvPolynomial σ ZBaseSlice.{u} ≃+* MvPolynomial σ (ULift.{u} ℤ) :=
      MvPolynomial.mapEquiv σ zbaseSliceToULiftEquiv
    let eAn : Spec (CommRingCat.of (MvPolynomial σ ZBaseSlice.{u})) ≅ A_n :=
      Scheme.Spec.mapIso eMvZ.toCommRingCatIso.symm.op ≪≫
        (AffineSpace.SpecIso σ (CommRingCat.of (ULift.{u} ℤ))).symm
    have hσ_eq : σ_map = Spec.map (CommRingCat.ofHom θ_ring) ≫ eAn.hom := by
      apply AffineSpace.hom_ext
      · exact hTerm.hom_ext _ _
      · intro i
        rw [AffineSpace.homOfVector_appTop_coord]
        dsimp only [eAn, Z0, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.op_hom,
          Scheme.Spec_map, Quiver.Hom.unop_op]
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          CommRingCat.comp_apply, AffineSpace.SpecIso_inv_appTop_coord]
        rw [← CommRingCat.comp_apply (Scheme.ΓSpecIso _).inv, ← Scheme.ΓSpecIso_inv_naturality,
          CommRingCat.comp_apply]
        rw [← CommRingCat.comp_apply (Scheme.ΓSpecIso _).inv, ← Scheme.ΓSpecIso_inv_naturality,
          CommRingCat.comp_apply]
        congr 1
        change a i = θ_ring (eMvZ.symm (MvPolynomial.X i))
        simp [eMvZ, θ_ring]
    rw [hσ_eq]
    infer_instance
  -- Step 3: Set `Z := pullback f σ_map`, `i := pullback.fst f σ_map ≫ j`, `W₀ := (pullback.fst t i) ⁻¹ᵁ V`.
  let Z : Scheme.{u} := pullback f σ_map
  let i : Z ⟶ U := pullback.fst f σ_map ≫ j
  have hi_lfp : LocallyOfFinitePresentation i := inferInstance
  let W₀ : (pullback t i).Opens := (pullback.fst t i) ⁻¹ᵁ V
  -- Identify `W₀.toScheme ≅ pullback g (prod.map (𝟙 U) σ_map)`.
  let p₁ : W₀.toScheme ⟶ V.toScheme := (pullback.fst t i).resLE V W₀ le_rfl
  have hp₁_ι : p₁ ≫ V.ι = W₀.ι ≫ pullback.fst t i := Scheme.Hom.resLE_comp_ι _ le_rfl
  let p₂ : W₀.toScheme ⟶ Z := W₀.ι ≫ pullback.snd t i
  have hp₁_t' : p₁ ≫ t' = p₂ ≫ pullback.fst f σ_map := by
    rw [← cancel_mono j, Category.assoc, ht, ← Category.assoc, hp₁_ι, Category.assoc,
      pullback.condition, Category.assoc]
    rfl
  let qU : W₀.toScheme ⟶ U := W₀.ι ≫ pullback.fst t i ≫ s
  let qA : W₀.toScheme ⟶ Spec (CommRingCat.of A) := p₂ ≫ pullback.snd f σ_map
  have hhom_comm : p₁ ≫ g = prod.lift qU qA ≫ prod.map (𝟙 U) σ_map := by
    apply prod.hom_ext
    · rw [Category.assoc, h₁, ← Category.assoc, hp₁_ι, Category.assoc,
        Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst]
    · rw [Category.assoc, h₂, ← Category.assoc, hp₁_t', Category.assoc, pullback.condition,
        Category.assoc, Category.assoc, prod.map_snd, prod.lift_snd_assoc]
      rfl
  -- Construct inverse `pullback g (prod.map (𝟙 U) σ_map) ⟶ W₀.toScheme`.
  let Pb := pullback g (prod.map (𝟙 U) σ_map)
  let r₁ : Pb ⟶ V.toScheme := pullback.fst g (prod.map (𝟙 U) σ_map)
  let r₂ : Pb ⟶ U ⨯ Spec (CommRingCat.of A) := pullback.snd g (prod.map (𝟙 U) σ_map)
  have hr_f : (r₁ ≫ t') ≫ f = (r₂ ≫ prod.snd) ≫ σ_map := by
    rw [Category.assoc, ← h₂, pullback.condition_assoc, prod.map_snd, Category.assoc]
  let rZ : Pb ⟶ Z := pullback.lift (r₁ ≫ t') (r₂ ≫ prod.snd) hr_f
  have hr_t : (r₁ ≫ V.ι) ≫ t = rZ ≫ i := by
    dsimp only [i, rZ]
    rw [Category.assoc, ← ht, ← Category.assoc, pullback.lift_fst_assoc]
  let rPb : Pb ⟶ pullback t i := pullback.lift (r₁ ≫ V.ι) rZ hr_t
  have hrPb_range : Set.range rPb ⊆ Set.range W₀.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change (pullback.fst t i) (rPb x) ∈ V
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply]
    exact (r₁ x).2
  let rW₀ : Pb ⟶ W₀.toScheme := IsOpenImmersion.lift W₀.ι rPb hrPb_range
  have hrW₀_ι : rW₀ ≫ W₀.ι = rPb := IsOpenImmersion.lift_fac W₀.ι rPb hrPb_range
  let eW₀ : W₀.toScheme ≅ Pb :=
    { hom := pullback.lift p₁ (prod.lift qU qA) hhom_comm
      inv := rW₀
      hom_inv_id := by
        rw [← cancel_mono W₀.ι, Category.assoc, hrW₀_ι, Category.id_comp]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hp₁_ι]
        · rw [Category.assoc, pullback.lift_snd]
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hp₁_t']
          · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, prod.lift_snd]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
          rw [← cancel_mono V.ι, Category.assoc, hp₁_ι, ← Category.assoc, hrW₀_ι,
            pullback.lift_fst]
        · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
          apply prod.hom_ext
          · rw [Category.assoc, prod.lift_fst]
            dsimp only [qU]
            rw [← Category.assoc, ← Category.assoc, hrW₀_ι]
            dsimp only [rPb]
            rw [pullback.lift_fst, Category.assoc, ← h₁, pullback.condition_assoc,
              prod.map_fst, Category.comp_id]
          · rw [Category.assoc, prod.lift_snd]
            dsimp only [qA, p₂]
            rw [← Category.assoc, ← Category.assoc, hrW₀_ι]
            dsimp only [rPb]
            rw [pullback.lift_snd, pullback.lift_snd] }
  have hqU_eq : W₀.ι ≫ pullback.fst t i ≫ s = eW₀.hom ≫ r₂ ≫ prod.fst := by
    dsimp only [eW₀, r₂]
    rw [pullback.lift_snd_assoc, prod.lift_fst]
  have hEt_qU : Etale (W₀.ι ≫ pullback.fst t i ≫ s) := by
    rw [hqU_eq]
    have hr₂_et : Etale r₂ := inferInstance
    have hpb_fst : IsPullback (prod.fst : U ⨯ Spec (CommRingCat.of A) ⟶ U)
        (prod.snd : U ⨯ Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of A))
        (hTerm.from U) pA := by
      refine (IsPullback.of_hasPullback (hTerm.from U) pA).of_iso
        { hom := prod.lift (pullback.fst _ _) (pullback.snd _ _)
          inv := pullback.lift prod.fst prod.snd (hTerm.hom_ext _ _)
          hom_inv_id := by apply pullback.hom_ext <;> simp
          inv_hom_id := by apply prod.hom_ext <;> simp }
        (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
    have : Etale (prod.fst : U ⨯ Spec (CommRingCat.of A) ⟶ U) :=
      MorphismProperty.of_isPullback hpb_fst.flip hpA_et
    have : IsIso eW₀.hom := Iso.isIso_hom eW₀
    have : Etale eW₀.hom := inferInstance
    have : Etale (r₂ ≫ prod.fst) := inferInstance
    infer_instance
  -- Step 4: Produce `w₀ : W₀` with `s (pullback.fst t i w₀.1) = s w`.
  let pL : Spec (CommRingCat.of L) := IsLocalRing.closedPoint (CommRingCat.of L)
  let x_L : Spec (CommRingCat.of L) ⟶ U ⨯ Spec (CommRingCat.of A) :=
    prod.lift (Spec.map (CommRingCat.ofHom ι_κ) ≫ fromU) (Spec.map (CommRingCat.ofHom ι_A))
  let φ_eval : MvPolynomial σ κ →+* L := MvPolynomial.eval₂Hom ι_κ (fun i => ι_A (a i))
  let p_c : Spec (CommRingCat.of (MvPolynomial σ κ)) :=
    Spec.map (CommRingCat.ofHom φ_eval) pL
  have hp_c_mem : p_c ∈ PrimeSpectrum.basicOpen P := by
    change P ∉ (PrimeSpectrum.comap φ_eval pL).asIdeal
    change φ_eval P ∉ pL.asIdeal
    have hpL_bot : pL.asIdeal = ⊥ := IsLocalRing.maximalIdeal_eq_bot
    rw [hpL_bot, Ideal.mem_bot]
    exact hP_eval
  obtain ⟨y_c, hy_c_range, hy_c_eq⟩ := hP_sub hp_c_mem
  obtain ⟨z_c, hz_c_eq⟩ := hy_c_range
  let v₀ : V.toScheme := pullback.fst g' (AffineSpace.map σ fromU) z_c
  have hg'_v₀ : g' v₀ = AffineSpace.map σ fromU (eSpecκ.inv p_c) := by
    have h1 : g' v₀ = AffineSpace.map σ fromU (g_κ z_c) := by
      dsimp only [v₀, g_κ]
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    rw [h1, hz_c_eq]
    have h2 : y_c = eSpecκ.inv p_c := by
      rw [← hy_c_eq, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
      rfl
    rw [h2]
  have hSpec_match : x_L ≫ prod.map (𝟙 U) σ_map =
      Spec.map (CommRingCat.ofHom φ_eval) ≫ eSpecκ.inv ≫ AffineSpace.map σ fromU ≫
        (affineSpaceIsoProdSlice σ U).hom := by
    apply prod.hom_ext
    · rw [Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst]
      have hfst : (affineSpaceIsoProdSlice σ U).hom ≫ prod.fst = 𝔸(σ; U) ↘ U := prod.lift_fst _ _
      rw [Category.assoc, Category.assoc, Category.assoc, hfst, AffineSpace.map_over,
        AffineSpace.SpecIso_inv_over_assoc, ← Spec.map_comp_assoc]
      congr 2
      ext x
      change ι_κ x = φ_eval (MvPolynomial.C x)
      simp [φ_eval]
    · rw [Category.assoc, prod.map_snd, prod.lift_snd_assoc]
      have hsnd : (affineSpaceIsoProdSlice σ U).hom ≫ prod.snd =
          AffineSpace.map σ (hTerm.from U) := prod.lift_snd _ _
      rw [Category.assoc, Category.assoc, Category.assoc, hsnd]
      apply AffineSpace.hom_ext
      · exact hTerm.hom_ext _ _
      · intro idx
        dsimp only [eSpecκ]
        simp only [σ_map, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          AffineSpace.homOfVector_appTop_coord, AffineSpace.map_appTop_coord]
        rw [AffineSpace.SpecIso_inv_appTop_coord]
        rw [← CommRingCat.comp_apply (Scheme.ΓSpecIso _).inv, ← Scheme.ΓSpecIso_inv_naturality,
          CommRingCat.comp_apply]
        rw [← CommRingCat.comp_apply (Scheme.ΓSpecIso _).inv, ← Scheme.ΓSpecIso_inv_naturality,
          CommRingCat.comp_apply]
        congr 1
        change ι_A (a idx) = φ_eval (MvPolynomial.X idx)
        simp [φ_eval]
  have hg_match : g v₀ = (prod.map (𝟙 U) σ_map) (x_L pL) := by
    have hv₀_g : g v₀ = (affineSpaceIsoProdSlice σ U).hom (g' v₀) := by
      change g v₀ = ((g ≫ (affineSpaceIsoProdSlice σ U).inv) ≫ (affineSpaceIsoProdSlice σ U).hom) v₀
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hv₀_g, hg'_v₀]
    have hpt := congrArg (fun k => k pL) hSpec_match
    simpa only [Scheme.Hom.comp_apply, p_c] using hpt.symm
  obtain ⟨y_pb, _, hy_pb2⟩ := Scheme.Pullback.exists_preimage_pullback v₀ (x_L pL) hg_match
  let w₀ : W₀ := eW₀.inv y_pb
  refine ⟨Z, i, hi_lfp, W₀, w₀, ?_, hEt_qU⟩
  change (W₀.ι ≫ pullback.fst t i ≫ s) w₀ = s w
  rw [hqU_eq]
  change (r₂ ≫ prod.fst) (eW₀.hom (eW₀.inv y_pb)) = s w
  have heW₀_id : eW₀.hom (eW₀.inv y_pb) = y_pb := by
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  rw [heW₀_id, Scheme.Hom.comp_apply]
  change (prod.fst : U ⨯ Spec (CommRingCat.of A) ⟶ U) (r₂ y_pb) = s w
  rw [hy_pb2, ← Scheme.Hom.comp_apply, prod.lift_fst, Scheme.Hom.comp_apply,
    Scheme.fromSpecResidueField_apply]

end HodgeAtoms.Stack

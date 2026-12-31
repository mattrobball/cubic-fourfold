module

public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient.terms.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api

public section

open scoped Classical LaurentPolynomial

namespace HodgeAtoms

/-- A nonzero coefficient of a super monomial in series without constant coefficient yields a
list of letters with the prescribed multiset and whose component data sum to the exponent. -/
theorem superMonomial_coeff_ne_zero {J Lam I : Type} [LinearOrder J] [AddCommGroup Lam]
    [Fintype I] [LinearOrder I]
    (degx : J → ℤ) (Eff : AddSubmonoid Lam)
    (hEff : ∀ x ∈ effMonomialCone (BW := J) Eff, {fs : List (Lam × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ effMonomialCone (BW := J) Eff ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (α : I ×ₗ (ℕ ×ₗ ℤ) → TwistSeries (familyTwist degx (effMonomialCone Eff) hEff))
    (hα0 : ∀ b, (α b).coeff 0 = 0)
    {e : (I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ} {t : Lam × (J →₀ ℕ)}
    (h : (superMonomial α e).coeff t ≠ 0) :
    ∃ l : List ((I ×ₗ (ℕ ×ₗ ℤ)) × (Lam × (J →₀ ℕ))),
      ((l.map Prod.fst : List (I ×ₗ (ℕ ×ₗ ℤ))) : Multiset (I ×ₗ (ℕ ×ₗ ℤ))) = e.toMultiset ∧
      (∀ y ∈ l, (α y.1).coeff y.2 ≠ 0 ∧ y.2 ∈ effMonomialCone (BW := J) Eff ∧ y.2 ≠ 0) ∧
      (l.map Prod.snd).sum = t := by
  classical
  refine superMonomial_induction
    (p := fun e => ∀ t : Lam × (J →₀ ℕ),
      (superMonomial α e).coeff t ≠ 0 →
      ∃ l : List ((I ×ₗ (ℕ ×ₗ ℤ)) × (Lam × (J →₀ ℕ))),
        ((l.map Prod.fst : List (I ×ₗ (ℕ ×ₗ ℤ))) : Multiset (I ×ₗ (ℕ ×ₗ ℤ))) = e.toMultiset ∧
        (∀ y ∈ l, (α y.1).coeff y.2 ≠ 0 ∧ y.2 ∈ effMonomialCone (BW := J) Eff ∧ y.2 ≠ 0) ∧
        (l.map Prod.snd).sum = t) ?_ ?_ e t h
  · intro t h0
    rw [superMonomial_zero, TwistSeries.coeff_one] at h0
    have ht : t = 0 := by
      by_contra t0
      exact h0 (ite_eq_right t0)
    subst ht
    exact ⟨[], by simp, by simp, by simp⟩
  · intro P i hi ih t h
    rw [superMonomial_add_single_of_le α P i hi] at h
    obtain ⟨⟨t1, t2⟩, hpanti, h1, h2⟩ :=
      TwistSeries.exists_of_coeff_mul_ne_zero (α i) (superMonomial α P) t h
    obtain ⟨l2, hml2, hcl2, hsl2⟩ := ih t2 h2
    have hpair := ((familyTwist degx (effMonomialCone Eff) hEff).mem_anti t (t1, t2)).mp hpanti
    have ht1 : t1 ∈ (familyTwist degx (effMonomialCone Eff) hEff).K ∧
        (familyTwist degx (effMonomialCone Eff) hEff).good t1 := by
      by_contra hcon
      rw [(α i).coeff_eq_zero t1 hcon] at h1
      exact h1 rfl
    have hcone1 : t1 ∈ effMonomialCone (BW := J) Eff :=
      (familyTwist_mem_K degx (effMonomialCone Eff) hEff t1).mp ht1.1
    have ht1ne : t1 ≠ 0 := by
      rintro rfl
      rw [hα0] at h1
      exact h1 rfl
    refine ⟨(i, t1) :: l2, ?_, ?_, ?_⟩
    · have hcons : (((((i, t1) :: l2).map Prod.fst : List (I ×ₗ (ℕ ×ₗ ℤ)))) : Multiset _) =
          (i ::ₘ ((l2.map Prod.fst : List (I ×ₗ (ℕ ×ₗ ℤ))) : Multiset _)) := by
        simp [Multiset.cons_coe]
      rw [hcons, hml2, Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_smul,
        add_comm, Multiset.singleton_add]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy2
      · exact ⟨h1, hcone1, ht1ne⟩
      · exact hcl2 y hy2
    · rw [List.map_cons, List.sum_cons, hsl2]
      exact hpair.2.2

/-- A nonzero coefficient of the product splits into a pushed class and a list of letters;
the pushed class lies in the effective cone. -/
theorem witness_of_mul_coeff_ne_zero {ΓZ J Lam I : Type} [Zero ΓZ] [LinearOrder J]
    [AddCommGroup Lam] [Fintype I] [LinearOrder I]
    (degx : J → ℤ) (Eff : AddSubmonoid Lam)
    (hEff : ∀ x ∈ effMonomialCone (BW := J) Eff, {fs : List (Lam × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ effMonomialCone (BW := J) Eff ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (pushZ : ΓZ → Lam)
    (u : ΓZ → TwistSeries (familyTwist degx (effMonomialCone Eff) hEff))
    (hu : ∀ d s, (u d).coeff s = if s = (pushZ d, 0) then 1 else 0)
    (α : I ×ₗ (ℕ ×ₗ ℤ) → TwistSeries (familyTwist degx (effMonomialCone Eff) hEff))
    (hα0 : ∀ b, (α b).coeff 0 = 0)
    {d : ΓZ} {e : (I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ} {s : Lam × (J →₀ ℕ)}
    (h : (u d * superMonomial α e).coeff s ≠ 0) :
    ∃ l : List ((I ×ₗ (ℕ ×ₗ ℤ)) × (Lam × (J →₀ ℕ))),
      ((l.map Prod.fst : List (I ×ₗ (ℕ ×ₗ ℤ))) : Multiset (I ×ₗ (ℕ ×ₗ ℤ))) = e.toMultiset ∧
      (∀ y ∈ l, (α y.1).coeff y.2 ≠ 0 ∧ y.2 ∈ effMonomialCone (BW := J) Eff ∧ y.2 ≠ 0) ∧
      (l.map Prod.snd).sum + (pushZ d, 0) = s ∧ pushZ d ∈ Eff := by
  classical
  obtain ⟨p, hpanti, h1, h2⟩ := TwistSeries.exists_of_coeff_mul_ne_zero (u d) (superMonomial α e) s h
  have hp1 : p.1 = (pushZ d, 0) := by
    have h' := h1
    rw [hu] at h'
    split_ifs at h' with he
    · exact he
    · exact absurd rfl h'
  have hpair := ((familyTwist degx (effMonomialCone Eff) hEff).mem_anti s p).mp hpanti
  have hpushEff : pushZ d ∈ Eff := by
    have hK := (familyTwist_mem_K degx (effMonomialCone Eff) hEff p.1).mp hpair.1
    rw [hp1] at hK
    exact mem_effMonomialCone.mp hK
  obtain ⟨l, hml, hcl, hsl⟩ := superMonomial_coeff_ne_zero degx Eff hEff α hα0 h2
  refine ⟨l, hml, hcl, ?_, hpushEff⟩
  have hsum := hpair.2.2
  rw [hsl, ← hp1, add_comm]
  exact hsum

theorem laurent_coeff_add {H : Type} [Ring H] (p q : H[T;T⁻¹]) (n : ℤ) :
    (p + q).coeff n = p.coeff n + q.coeff n := by
  rw [AddMonoidAlgebra.coeff_add]
  rfl

theorem laurent_coeff_zero {H : Type} [Ring H] (n : ℤ) :
    (0 : H[T;T⁻¹]).coeff n = 0 := by
  simp [AddMonoidAlgebra.coeff_zero]

theorem laurent_coeff_sum {H : Type} [Ring H] {ι : Type} [DecidableEq ι]
    (t : Finset ι) (f : ι → H[T;T⁻¹]) (n : ℤ) :
    (∑ i ∈ t, f i).coeff n = ∑ i ∈ t, (f i).coeff n := by
  induction t using Finset.induction with
  | empty => simp
  | insert b t' hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

theorem laurent_coeff_C_mul_T {H : Type} [Ring H] (r : H) (m n : ℤ) :
    (LaurentPolynomial.C r * LaurentPolynomial.T n).coeff m = if m = n then r else 0 := by
  show (AddMonoidAlgebra.single (0 : ℤ) r * AddMonoidAlgebra.single n 1).coeff m = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one, AddMonoidAlgebra.coeff_single]
  by_cases h : m = n
  · rw [ite_eq_left h, ← h]
    exact Finsupp.single_eq_same
  · rw [ite_eq_right h]
    exact Finsupp.single_eq_of_ne h

/-- After substitution of series without constant coefficient, only finitely many pairs of a curve
class and a bulk monomial contribute to the coefficient of the twisted big J-function at one
exponent and one power of `λ`, for all powers of `z` together. -/
theorem finite_sources_of_substitution {ΓZ J Lam H I : Type} [Zero ΓZ] [LinearOrder J]
    [AddCommGroup Lam] [Ring H] [Algebra ℂ H] [Fintype I] [LinearOrder I]
    (degx : J → ℤ) (Eff : AddSubmonoid Lam)
    (hEff : ∀ x ∈ effMonomialCone (BW := J) Eff, {fs : List (Lam × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ effMonomialCone (BW := J) Eff ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (pushZ : ΓZ → Lam) (hpushZ : ∀ l, {d | pushZ d = l}.Finite)
    (α : I ×ₗ (ℕ ×ₗ ℤ) → TwistSeries (familyTwist degx (effMonomialCone Eff) hEff))
    (hα0 : ∀ b, (α b).coeff 0 = 0)
    (hαk : ∀ i k s, {c : ℤ | (α (toLex (i, toLex (k, c)))).coeff s ≠ 0}.Finite)
    (hαc : ∀ i c s, {k : ℕ | (α (toLex (i, toLex (k, c)))).coeff s ≠ 0}.Finite)
    (u : ΓZ → TwistSeries (familyTwist degx (effMonomialCone Eff) hEff))
    (hu : ∀ d s, (u d).coeff s = if s = (pushZ d, 0) then 1 else 0)
    (corr : ∀ m : ℕ, ΓZ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (hpsi : ∀ q d, ∃ B : ℤ, ∀ x b, B < ∑ j, (b j : ℤ) → corr q d x b = 0)
    (φ : I → H) (deg : I → ℕ) (φdual : I → H) (eul : LaurentPolynomial H)
    (s : Lam × (J →₀ ℕ)) (a : ℤ) :
    {x : ΓZ × ((I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) | (u x.1 * superMonomial α x.2).coeff s ≠ 0 ∧
      ∃ p, (twistedBigJCoefficient φ deg φdual eul corr x.1 x.2 p).coeff a ≠ 0}.Finite := by
  classical
  by_cases hsEff : s.1 ∈ Eff
  swap
  · refine (Set.finite_empty).subset ?_
    rintro ⟨d, e⟩ ⟨h1, -⟩
    obtain ⟨l, -, hcl, hsum, hpushEff⟩ :=
      witness_of_mul_coeff_ne_zero degx Eff hEff pushZ u hu α hα0 h1
    have hcone : (l.map Prod.snd).sum ∈ effMonomialCone (BW := J) Eff :=
      sum_mem_effMonomialCone fun y hy => by
        rw [List.mem_map] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        exact (hcl z hz).2.1
    have hcone1 : (l.map Prod.snd).sum.1 ∈ Eff := mem_effMonomialCone.mp hcone
    have hfst := congrArg Prod.fst hsum
    have h' : (l.map Prod.snd).sum.1 + pushZ d = s.1 := by simpa using hfst
    exact (hsEff (h' ▸ Eff.add_mem hcone1 hpushEff)).elim
  have hscone : s ∈ effMonomialCone (BW := J) Eff := mem_effMonomialCone.mpr hsEff
  set F := (hEff s hscone).toFinset with hF
  set F' := F ∪ F.image List.tail with hF'
  set L := F'.sup List.length with hL
  set chunkT := F'.biUnion List.toFinset with hchunkT
  set Df := F'.biUnion fun cs => (hpushZ (s.1 - cs.sum.1)).toFinset with hDf
  set NK : ℤ := 1 + ∑ q ∈ Finset.range (L + 2),
    ∑ dd ∈ Df, max 0 (Classical.choose (hpsi q dd)) with hNK
  have hNK0 : 0 ≤ NK := by
    have h1 : (0 : ℤ) ≤ ∑ q ∈ Finset.range (L + 2),
        ∑ dd ∈ Df, max 0 (Classical.choose (hpsi q dd)) :=
      Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun dd _ => le_max_left _ _
    omega
  have hNK_le : ∀ q dd, q ∈ Finset.range (L + 2) → dd ∈ Df →
      Classical.choose (hpsi q dd) ≤ NK := by
    intro q dd hq hd
    have h1 : Classical.choose (hpsi q dd) ≤ max 0 (Classical.choose (hpsi q dd)) :=
      le_max_right _ _
    have h2 : max 0 (Classical.choose (hpsi q dd)) ≤
        ∑ d' ∈ Df, max 0 (Classical.choose (hpsi q d')) :=
      Finset.single_le_sum (fun d' _ => le_max_left 0 (Classical.choose (hpsi q d'))) hd
    have h3 : ∑ d' ∈ Df, max 0 (Classical.choose (hpsi q d')) ≤
        ∑ q' ∈ Finset.range (L + 2), ∑ d' ∈ Df, max 0 (Classical.choose (hpsi q' d')) :=
      Finset.single_le_sum (fun q' _ =>
        Finset.sum_nonneg fun d'' _ => le_max_left 0 (Classical.choose (hpsi q' d''))) hq
    omega
  have hNKn : (NK.toNat : ℤ) = NK := Int.toNat_of_nonneg hNK0
  have hF'sup : ∀ cs ∈ F', cs.length ≤ L := fun cs hcs => by
    rw [hL]
    exact Finset.le_sup (f := List.length) hcs
  have hPiece : ∀ t : Lam × (J →₀ ℕ),
      {y : (I ×ₗ (ℕ ×ₗ ℤ)) × (Lam × (J →₀ ℕ)) |
        y.2 = t ∧ y.1 ∈ Finset.univ.biUnion (fun i : I =>
          (Finset.Iic NK.toNat).biUnion (fun k : ℕ =>
            (hαk i k t).toFinset.image fun c => toLex (i, toLex (k, c))))}.Finite := by
    intro t
    refine Set.Finite.subset ((Finset.finite_toSet (Finset.univ.biUnion fun i : I =>
      (Finset.Iic NK.toNat).biUnion fun k : ℕ =>
        (hαk i k t).toFinset.image fun c => toLex (i, toLex (k, c)))).prod
      (Set.finite_singleton t)) ?_
    rintro ⟨b, t'⟩ ⟨rfl, hb⟩
    exact ⟨Finset.mem_coe.mpr hb, Set.mem_singleton _⟩
  have hPairSet : {y : (I ×ₗ (ℕ ×ₗ ℤ)) × (Lam × (J →₀ ℕ)) |
      (α y.1).coeff y.2 ≠ 0 ∧ y.2 ∈ effMonomialCone (BW := J) Eff ∧ y.2 ≠ 0 ∧
        y.2 ∈ (↑chunkT : Set (Lam × (J →₀ ℕ))) ∧
          (ofLex (ofLex y.1).2).1 ≤ NK.toNat}.Finite := by
    have hsub : {y : (I ×ₗ (ℕ ×ₗ ℤ)) × (Lam × (J →₀ ℕ)) |
        (α y.1).coeff y.2 ≠ 0 ∧ y.2 ∈ effMonomialCone (BW := J) Eff ∧ y.2 ≠ 0 ∧
          y.2 ∈ (↑chunkT : Set (Lam × (J →₀ ℕ))) ∧
            (ofLex (ofLex y.1).2).1 ≤ NK.toNat} ⊆
        ⋃ t ∈ (↑chunkT : Set (Lam × (J →₀ ℕ))),
          {y | y.2 = t ∧ y.1 ∈ Finset.univ.biUnion (fun i : I =>
            (Finset.Iic NK.toNat).biUnion (fun k : ℕ =>
              (hαk i k t).toFinset.image fun c => toLex (i, toLex (k, c))))} := by
      rintro y ⟨hyα, -, -, hyt, hk⟩
      have hdecomp : y.1 = toLex ((ofLex y.1).1,
          toLex ((ofLex (ofLex y.1).2).1, (ofLex (ofLex y.1).2).2)) := by
        refine congrArg toLex ?_
        refine Prod.ext_iff.mpr ⟨rfl, ?_⟩
        exact (toLex_ofLex ((ofLex y.1).2)).symm
      refine Set.mem_biUnion hyt ⟨rfl, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨(ofLex y.1).1, Finset.mem_univ _, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨(ofLex (ofLex y.1).2).1, Finset.mem_Iic.mpr hk, ?_⟩
      refine Finset.mem_image.mpr ⟨(ofLex (ofLex y.1).2).2, ?_, hdecomp.symm⟩
      have hyα' : (α (toLex ((ofLex y.1).1, toLex ((ofLex (ofLex y.1).2).1,
          (ofLex (ofLex y.1).2).2)))).coeff y.2 ≠ 0 := by
        rw [← hdecomp]
        exact hyα
      exact (Set.Finite.mem_toFinset (hαk _ _ _)).mpr hyα'
    exact (Set.Finite.biUnion chunkT.finite_toSet (fun t _ => hPiece t)).subset hsub
  have hfinLists : {l : List ((I ×ₗ (ℕ ×ₗ ℤ)) × (Lam × (J →₀ ℕ))) |
      l.length ≤ L ∧ ∀ y ∈ l, y ∈ {y | (α y.1).coeff y.2 ≠ 0 ∧
        y.2 ∈ effMonomialCone (BW := J) Eff ∧ y.2 ≠ 0 ∧
          y.2 ∈ (↑chunkT : Set (Lam × (J →₀ ℕ))) ∧
            (ofLex (ofLex y.1).2).1 ≤ NK.toNat}}.Finite :=
    finite_lists_bounded _ hPairSet L
  have hSB : (⋃ cs ∈ (F' : Set (List (Lam × (J →₀ ℕ)))),
        ⋃ d ∈ (((hpushZ (s.1 - cs.sum.1)).toFinset) : Set ΓZ),
          (fun l : List ((I ×ₗ (ℕ ×ₗ ℤ)) × (Lam × (J →₀ ℕ))) =>
              (d, Multiset.toFinsupp ((l.map Prod.fst : List (I ×ₗ (ℕ ×ₗ ℤ))) :
                Multiset (I ×ₗ (ℕ ×ₗ ℤ))))) ''
            {l | l.length ≤ L ∧ ∀ y ∈ l, y ∈ {y | (α y.1).coeff y.2 ≠ 0 ∧
              y.2 ∈ effMonomialCone (BW := J) Eff ∧ y.2 ≠ 0 ∧
                y.2 ∈ (↑chunkT : Set (Lam × (J →₀ ℕ))) ∧
                  (ofLex (ofLex y.1).2).1 ≤ NK.toNat}}).Finite := by
    refine Set.Finite.biUnion F'.finite_toSet fun cs _ => ?_
    exact Set.Finite.biUnion (hpushZ (s.1 - cs.sum.1)).toFinset.finite_toSet fun d _ =>
      hfinLists.image _
  have hSA : ({(0, 0)} ∪ ((fun b : I ×ₗ (ℕ ×ₗ ℤ) => ((0 : ΓZ),
          Finsupp.single b 1)) ''
        (↑(Finset.univ.biUnion fun i : I =>
          (hαc i a (s.1 - pushZ 0, s.2)).toFinset.image fun k : ℕ =>
            toLex (i, toLex (k, a))) : Set (I ×ₗ (ℕ ×ₗ ℤ))))).Finite :=
    (Set.finite_singleton ((0 : ΓZ), 0)).union
      ((Finset.univ.biUnion fun i : I =>
        (hαc i a (s.1 - pushZ 0, s.2)).toFinset.image fun k : ℕ =>
          toLex (i, toLex (k, a))).finite_toSet.image _)
  refine (hSA.union hSB).subset ?_
  rintro ⟨d, e⟩ ⟨h1, hp⟩
  obtain ⟨p, hp⟩ := hp
  by_cases hp0 : 0 ≤ p
  · -- the coefficient is `z + t(z)`: one letter, and the z-exponent freezes the last index
    rw [twistedBigJCoefficient_of_nonneg φ deg φdual eul corr d e p hp0] at hp
    by_cases hF1 : ((if d = 0 ∧ e = 0 ∧ p = 1 then (1 : H[T;T⁻¹]) else 0).coeff a ≠ 0)
    · have hcond : d = 0 ∧ e = 0 ∧ p = 1 := by
        by_contra hc
        rw [ite_eq_right hc] at hF1
        exact hF1 (laurent_coeff_zero a)
      obtain ⟨rfl, rfl, -⟩ := hcond
      exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_singleton_iff.mpr rfl))
    have hF1' : (if d = 0 ∧ e = 0 ∧ p = 1 then (1 : H[T;T⁻¹]) else 0).coeff a = 0 :=
      not_not.mp hF1
    rw [laurent_coeff_add] at hp
    have hF2 : (∑ b ∈ e.support, if d = 0 ∧ e = Finsupp.single b 1 ∧
        p = ((ofLex (ofLex b).2).1 : ℤ) then LaurentPolynomial.C (φ (ofLex b).1) *
          LaurentPolynomial.T (ofLex (ofLex b).2).2 else 0).coeff a ≠ 0 := by
      rwa [hF1', zero_add] at hp
    rw [laurent_coeff_sum] at hF2
    obtain ⟨b, -, hb_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hF2
    by_cases hterm : d = 0 ∧ e = Finsupp.single b 1 ∧
        p = ((ofLex (ofLex b).2).1 : ℤ)
    · obtain ⟨hd0, he0, hp1⟩ := hterm
      have hterm' : d = 0 ∧ e = Finsupp.single b 1 ∧
          p = ((ofLex (ofLex b).2).1 : ℤ) := ⟨hd0, he0, hp1⟩
      rw [ite_eq_left hterm'] at hb_ne
      rw [laurent_coeff_C_mul_T] at hb_ne
      by_cases ham : a = (ofLex (ofLex b).2).2
      · subst hd0
        subst he0
        obtain ⟨l, hml, hcl, hsum, -⟩ :=
          witness_of_mul_coeff_ne_zero degx Eff hEff pushZ u hu α hα0 h1
        have hperm : List.Perm (l.map Prod.fst) [b] := by
          have h := hml
          rw [Finsupp.toMultiset_single, one_smul, ← Multiset.coe_singleton,
            Multiset.coe_eq_coe] at h
          exact h
        obtain ⟨y, rfl⟩ : ∃ y, l = [y] :=
          List.length_eq_one_iff.mp (by
            have := hperm.length_eq
            rwa [List.length_map, List.length_singleton] at this)
        obtain ⟨hyα, -, -⟩ := hcl y (List.mem_singleton_self y)
        have hcons : ([y].map Prod.fst : List (I ×ₗ (ℕ ×ₗ ℤ))) = [y.1] := rfl
        rw [hcons, Multiset.coe_singleton] at hml
        rw [Finsupp.toMultiset_single, one_smul] at hml
        have hy1b : y.1 = b := Multiset.singleton_inj.mp hml
        have hsum' : y.2 + (pushZ 0, 0) = s := by
          have h := hsum
          rw [List.map_singleton, List.sum_singleton] at h
          exact h
        have hy2fst : y.2.1 = s.1 - pushZ 0 := by
          have hfst := congrArg Prod.fst hsum'
          have h' : y.2.1 + pushZ 0 = s.1 := by simpa using hfst
          exact eq_sub_of_add_eq h'
        have hy2snd : y.2.2 = s.2 := by
          have hsnd := congrArg Prod.snd hsum'
          have h' : y.2.2 + 0 = s.2 := by simpa using hsnd
          rwa [add_zero] at h'
        have hy2v : y.2 = (s.1 - pushZ 0, s.2) := Prod.ext hy2fst hy2snd
        rw [hy1b, hy2v] at hyα
        have hbdec : b = toLex ((ofLex b).1, toLex ((ofLex (ofLex b).2).1, a)) := by
          have h1 : (ofLex b).2 = toLex ((ofLex (ofLex b).2).1, a) := by
            rw [ham]
            exact (toLex_ofLex ((ofLex b).2)).symm
          calc b = toLex (ofLex b) := (toLex_ofLex b).symm
            _ = toLex ((ofLex b).1, toLex ((ofLex (ofLex b).2).1, a)) :=
                congrArg toLex (Prod.ext_iff.mpr ⟨rfl, h1⟩)
        have hyα'' : (α (toLex ((ofLex b).1, toLex ((ofLex (ofLex b).2).1,
            a)))).coeff (s.1 - pushZ 0, s.2) ≠ 0 := by
          rw [← hbdec]
          exact hyα
        have hbga : b ∈ Finset.univ.biUnion (fun i : I =>
            (hαc i a (s.1 - pushZ 0, s.2)).toFinset.image fun k : ℕ =>
              toLex (i, toLex (k, a))) := by
          refine Finset.mem_biUnion.mpr ⟨(ofLex b).1, Finset.mem_univ _, ?_⟩
          refine Finset.mem_image.mpr ⟨(ofLex (ofLex b).2).1, ?_, hbdec.symm⟩
          exact (Set.Finite.mem_toFinset (hαc _ _ _)).mpr hyα''
        exact Set.mem_union_left _ (Set.mem_union_right _
          (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hbga)))
      · exact (hb_ne (ite_eq_right ham)).elim
    · rw [ite_eq_right hterm] at hb_ne
      exact (hb_ne (laurent_coeff_zero a)).elim
  · -- the coefficient is a sum of correlator terms
    have hplt : p < 0 := not_le.mp hp0
    rw [twistedBigJCoefficient_of_neg φ deg φdual eul corr d e p hplt] at hp
    by_cases hcond : d = 0 ∧ e.degree ≤ 1
    · rw [ite_eq_left hcond] at hp
      exact (hp (laurent_coeff_zero a)).elim
    rw [ite_eq_right hcond, laurent_coeff_sum] at hp
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    have hddbc : descendantBulkCoefficient
        (fun b : I ×ₗ (ℕ ×ₗ ℤ) => decide (Odd (deg (ofLex b).1))) e
        (fun word => LaurentPolynomial.C
              ((-1 : ℂ) ^ (word.map fun b : I ×ₗ (ℕ ×ₗ ℤ) => (ofLex (ofLex b).2).1).sum) *
            LaurentPolynomial.T
              (word.map fun b : I ×ₗ (ℕ ×ₗ ℤ) => (ofLex (ofLex b).2).2).sum *
            corr (word.length + 1) d
              (Fin.snoc (fun j => φ (ofLex (word.get j)).1) (φ i))
              (Fin.snoc (fun j => (ofLex (ofLex (word.get j)).2).1)
                (-p - 1).toNat)) ≠ 0 := by
      intro hzero
      rw [hzero, AddMonoidAlgebra.map_zero, mul_zero, mul_zero] at hi
      exact hi (laurent_coeff_zero a)
    obtain ⟨word, hword, heval⟩ :=
      exists_evaluate_ne_zero_of_descendantBulkCoefficient_ne_zero _ _ _ hddbc
    have hcorr : corr (word.length + 1) d
        (Fin.snoc (fun j => φ (ofLex (word.get j)).1) (φ i))
        (Fin.snoc (fun j => (ofLex (ofLex (word.get j)).2).1) (-p - 1).toNat) ≠ 0 := by
      intro hzero
      exact heval (by rw [hzero, mul_zero])
    obtain ⟨l, hml, hcl, hsum, hpushEff⟩ :=
      witness_of_mul_coeff_ne_zero degx Eff hEff pushZ u hu α hα0 h1
    have hsum1 : (l.map Prod.snd).sum + (pushZ d, 0) = s := hsum
    have hdmem0 : pushZ d = s.1 - (l.map Prod.snd).sum.1 := by
      have hfst := congrArg Prod.fst hsum1
      have h' : (l.map Prod.snd).sum.1 + pushZ d = s.1 := by simpa using hfst
      rw [add_comm] at h'
      exact eq_sub_of_add_eq h'
    have hcsmem : l.map Prod.snd ∈ F' := by
      by_cases hz : (pushZ d, 0) = (0 : Lam × (J →₀ ℕ))
      · refine Finset.mem_union.mpr (Or.inl ?_)
        have hsum' : (l.map Prod.snd).sum = s := by
          rw [hz, add_zero] at hsum1
          exact hsum1
        rw [hF, Set.Finite.mem_toFinset]
        refine ⟨?_, hsum'⟩
        intro y hy
        have hyc := List.mem_map.mp hy
        obtain ⟨z, hz', rfl⟩ := hyc
        exact ⟨(hcl z hz').2.1, (hcl z hz').2.2⟩
      · refine Finset.mem_union.mpr (Or.inr ?_)
        refine Finset.mem_image.mpr ⟨(pushZ d, 0) :: l.map Prod.snd, ?_, List.tail_cons⟩
        rw [hF, Set.Finite.mem_toFinset]
        refine ⟨?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy2
          · exact ⟨mem_effMonomialCone.mpr hpushEff, hz⟩
          · have hyc := List.mem_map.mp hy2
            obtain ⟨z, hz', rfl⟩ := hyc
            exact ⟨(hcl z hz').2.1, (hcl z hz').2.2⟩
        · rw [List.sum_cons]
          rw [← hsum1]
          exact add_comm _ _
    have hdmem : d ∈ Df := by
      refine Finset.mem_biUnion.mpr ⟨l.map Prod.snd, hcsmem, ?_⟩
      exact (Set.Finite.mem_toFinset (hpushZ _)).mpr hdmem0
    have hwperm : List.Perm word e.toMultiset.toList :=
      List.mem_permutations.mp (List.mem_toFinset.mp hword)
    have hwlen : word.length ≤ L := by
      have hwl : word.length = e.toMultiset.toList.length := hwperm.length_eq
      rw [hwl, Multiset.length_toList]
      have hcard : e.toMultiset.card = l.length := by
        have hperm' : List.Perm (l.map Prod.fst) e.toMultiset.toList := by
          have h := hml
          rw [← Multiset.coe_toList e.toMultiset] at h
          exact (Multiset.coe_eq_coe.mp h)
        calc e.toMultiset.card = e.toMultiset.toList.length := (Multiset.length_toList _).symm
          _ = (l.map Prod.fst).length := hperm'.length_eq.symm
          _ = l.length := by simp
      rw [hcard, ← List.length_map (f := Prod.snd)]
      exact hF'sup _ hcsmem
    have hBB : Classical.choose (hpsi (word.length + 1) d) ≤ NK :=
      hNK_le (word.length + 1) d (Finset.mem_range.mpr (by omega)) hdmem
    let sp : Fin (word.length + 1) → ℕ :=
      Fin.snoc (fun j => (ofLex (ofLex (word.get j)).2).1) (-p - 1).toNat
    have hcorr_sum : ∑ m : Fin (word.length + 1), (sp m : ℤ) ≤
        Classical.choose (hpsi (word.length + 1) d) := by
      by_contra hc
      push Not at hc
      exact hcorr ((Classical.choose_spec (hpsi (word.length + 1) d) _ _ hc))
    have hpj : ∀ j : Fin word.length, (ofLex (ofLex (word.get j)).2).1 ≤ NK.toNat := by
      intro j
      have hcast : sp j.castSucc = (ofLex (ofLex (word.get j)).2).1 := by
        have hsp : sp = (Fin.snoc (fun jj : Fin word.length => (ofLex (ofLex (word.get jj)).2).1)
            (-p - 1).toNat : Fin (word.length + 1) → ℕ) := rfl
        rw [hsp, Fin.snoc_castSucc]
      have h1 : (sp j.castSucc : ℤ) ≤ ∑ m : Fin (word.length + 1), (sp m : ℤ) :=
        Finset.single_le_sum (s := Finset.univ) (f := fun m : Fin (word.length + 1) => (sp m : ℤ))
          (fun m _ => Int.natCast_nonneg _) (Finset.mem_univ j.castSucc)
      omega
    have hPair : ∀ y ∈ l, y ∈ {y | (α y.1).coeff y.2 ≠ 0 ∧
        y.2 ∈ effMonomialCone (BW := J) Eff ∧ y.2 ≠ 0 ∧
          y.2 ∈ (↑chunkT : Set (Lam × (J →₀ ℕ))) ∧
            (ofLex (ofLex y.1).2).1 ≤ NK.toNat} := by
      intro y hy
      have hbmem : y.1 ∈ e.toMultiset := by
        have h1 := Multiset.mem_coe.mpr (List.mem_map_of_mem (f := Prod.fst) hy)
        rwa [hml] at h1
      have hto : y.1 ∈ e.toMultiset.toList := Multiset.mem_toList.mpr hbmem
      have hwordm : y.1 ∈ word := hwperm.mem_iff.mpr hto
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hwordm
      have hpow : (ofLex (ofLex y.1).2).1 ≤ NK.toNat := by
        rw [← hj]
        exact hpj j
      refine ⟨(hcl y hy).1, (hcl y hy).2.1, (hcl y hy).2.2, ?_, hpow⟩
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨l.map Prod.snd, hcsmem,
        List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.snd) hy)⟩)
    have he : e = Multiset.toFinsupp ((l.map Prod.fst : List (I ×ₗ (ℕ ×ₗ ℤ))) :
        Multiset (I ×ₗ (ℕ ×ₗ ℤ))) := by
      have hs : Finsupp.toMultiset e = ((l.map Prod.fst : List (I ×ₗ (ℕ ×ₗ ℤ))) :
          Multiset (I ×ₗ (ℕ ×ₗ ℤ))) := by
        simpa using hml.symm
      exact (Finsupp.toMultiset_eq_iff (f := e) (s := _)).mp hs
    apply Set.mem_union_right
    apply Set.mem_biUnion (Finset.mem_coe.mpr hcsmem)
    apply Set.mem_biUnion (Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr hdmem0))
    refine ⟨l, ⟨?_, hPair⟩, ?_⟩
    · rw [← List.length_map (f := Prod.snd)]
      exact hF'sup _ hcsmem
    · rw [he]

end HodgeAtoms

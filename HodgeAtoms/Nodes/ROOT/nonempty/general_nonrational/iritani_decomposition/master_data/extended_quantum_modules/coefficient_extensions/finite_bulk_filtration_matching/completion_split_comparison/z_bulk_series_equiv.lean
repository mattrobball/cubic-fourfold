module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.completion_split_comparison.z_bulk_signed_novikov_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.completion_split_comparison.z_bulk_signed_novikov_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.RingTheory.NovikovSeries.Grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.energy_completion_and_character_derivation.character_derivation_public.finiteDegreeSubalgebra

public section

open scoped Classical DirectSum

namespace HodgeAtoms

private lemma shuffleSign_eq_pow {α : Type*} [LinearOrder α] (S₁ S₂ : Finset α)
    (hd : Disjoint S₁ S₂) :
    (Set.powersetCard.permOfDisjoint
      (s := (⟨S₁, rfl⟩ : Set.powersetCard α S₁.card))
      (t := (⟨S₂, rfl⟩ : Set.powersetCard α S₂.card)) hd).sign =
    (-1 : ℤˣ) ^ (∑ i ∈ S₁, ∑ j ∈ S₂, if j < i then 1 else 0) := by
  let s : Set.powersetCard α S₁.card := ⟨S₁, rfl⟩
  let s' : Set.powersetCard α S₂.card := ⟨S₂, rfl⟩
  let p := Set.powersetCard.permOfDisjoint (s := s) (t := s') hd
  let u := Set.powersetCard.disjUnion (s := s) (t := s') hd
  let o := Set.powersetCard.orderIsoOfFin u
  have hleft (i : Fin S₁.card) : (o (p (Fin.castAdd S₂.card i))).val =
      (Set.powersetCard.orderIsoOfFin s i).val := by
    simp [o, p, u, Set.powersetCard.permOfDisjoint]
    exact congrArg Subtype.val (OrderIso.apply_symm_apply _ _)
  have hright (j : Fin S₂.card) : (o (p (Fin.natAdd S₁.card j))).val =
      (Set.powersetCard.orderIsoOfFin s' j).val := by
    simp [o, p, u, Set.powersetCard.permOfDisjoint]
    exact congrArg Subtype.val (OrderIso.apply_symm_apply _ _)
  have hsign : p.sign = ∏ i : Fin (S₁.card + S₂.card), ∏ j : Fin (S₁.card + S₂.card),
      if i < j then (if p i < p j then (1 : ℤˣ) else -1) else 1 := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
    apply Finset.prod_congr rfl; intro i _
    rw [← Finset.prod_filter]; congr 1; ext j; simp
  have hcmp (i j : Fin (S₁.card + S₂.card)) : p i < p j ↔ (o (p i)).val < (o (p j)).val :=
    (o.lt_iff_lt).symm
  have hll (i j : Fin S₁.card) : p (Fin.castAdd S₂.card i) < p (Fin.castAdd S₂.card j) ↔ i < j := by
    rw [hcmp, hleft, hleft]; exact (Set.powersetCard.orderIsoOfFin s).lt_iff_lt
  have hrr (i j : Fin S₂.card) : p (Fin.natAdd S₁.card i) < p (Fin.natAdd S₁.card j) ↔ i < j := by
    rw [hcmp, hright, hright]; exact (Set.powersetCard.orderIsoOfFin s').lt_iff_lt
  have hlr (i : Fin S₁.card) (j : Fin S₂.card) :
      p (Fin.castAdd S₂.card i) < p (Fin.natAdd S₁.card j) ↔
        (Set.powersetCard.orderIsoOfFin s i).val < (Set.powersetCard.orderIsoOfFin s' j).val := by
    rw [hcmp, hleft, hright]
  have hprod : p.sign = ∏ i : Fin S₁.card, ∏ j : Fin S₂.card,
      if (Set.powersetCard.orderIsoOfFin s' j).val < (Set.powersetCard.orderIsoOfFin s i).val
      then (-1 : ℤˣ) else 1 := by
    rw [hsign, Fin.prod_univ_add]
    simp_rw [Fin.prod_univ_add, hll, hrr, hlr]
    have hll' (i j : Fin S₁.card) : Fin.castAdd S₂.card i < Fin.castAdd S₂.card j ↔ i < j := Iff.rfl
    have hrr' (i j : Fin S₂.card) : Fin.natAdd S₁.card i < Fin.natAdd S₁.card j ↔ i < j := by
      simp only [Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left]
    have hlr' (i : Fin S₁.card) (j : Fin S₂.card) : Fin.castAdd S₂.card i < Fin.natAdd S₁.card j := by
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
    have hrl' (i : Fin S₂.card) (j : Fin S₁.card) : ¬ Fin.natAdd S₁.card i < Fin.castAdd S₂.card j := by
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
    simp_rw [hll', hrr', hlr', hrl']
    simp only [ite_true, ite_false, Finset.prod_const_one, one_mul]
    have hdbl (P : Prop) [Decidable P] : (if P then (if P then (1 : ℤˣ) else -1) else 1) = 1 := by
      by_cases h : P <;> simp [h]
    simp_rw [hdbl]
    simp only [Finset.prod_const_one, one_mul, mul_one]
    apply Finset.prod_congr rfl; intro i _
    apply Finset.prod_congr rfl; intro j _
    have hne : (Set.powersetCard.orderIsoOfFin s i).val ≠ (Set.powersetCard.orderIsoOfFin s' j).val := by
      intro he
      exact Finset.disjoint_left.mp hd (Set.powersetCard.orderIsoOfFin s i).property
        (he.symm ▸ (Set.powersetCard.orderIsoOfFin s' j).property)
    by_cases hlt : (Set.powersetCard.orderIsoOfFin s i).val < (Set.powersetCard.orderIsoOfFin s' j).val
    · simp only [ite_eq_left hlt, ite_eq_right (not_lt_of_gt hlt)]
    · have hgt := (lt_or_gt_of_ne hne).resolve_left hlt
      simp only [ite_eq_right hlt, ite_eq_left hgt]
  rw [hprod]
  have hpow_fin : (∏ i : Fin S₁.card, ∏ j : Fin S₂.card,
      if (Set.powersetCard.orderIsoOfFin s' j).val < (Set.powersetCard.orderIsoOfFin s i).val
      then (-1 : ℤˣ) else 1) =
      (-1 : ℤˣ) ^ (∑ i : Fin S₁.card, ∑ j : Fin S₂.card,
        if (Set.powersetCard.orderIsoOfFin s' j).val < (Set.powersetCard.orderIsoOfFin s i).val
        then 1 else 0) := by
    symm
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl; intro i _
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl; intro j _
    split_ifs <;> simp
  rw [hpow_fin]
  congr 1
  calc
    (∑ i : Fin S₁.card, ∑ j : Fin S₂.card,
        if (Set.powersetCard.orderIsoOfFin s' j).val < (Set.powersetCard.orderIsoOfFin s i).val
        then 1 else 0) =
      ∑ i : ↥S₁, ∑ j : ↥S₂, if j.val < i.val then 1 else 0 := by
        exact Fintype.sum_equiv (Set.powersetCard.orderIsoOfFin s).toEquiv _
          (fun i : ↥S₁ => ∑ j : ↥S₂, if j.val < i.val then 1 else 0)
          (fun i => Fintype.sum_equiv (Set.powersetCard.orderIsoOfFin s').toEquiv _ _ (fun _ => rfl))
    _ = ∑ i : ↥S₁, ∑ j ∈ S₂, if j < i.val then 1 else 0 := by
        apply Finset.sum_congr rfl; intro i _
        exact Finset.sum_coe_sort S₂ (fun j => if j < i.val then 1 else 0)
    _ = ∑ i ∈ S₁, ∑ j ∈ S₂, if j < i then 1 else 0 :=
        Finset.sum_coe_sort S₁ (fun i => ∑ j ∈ S₂, if j < i then 1 else 0)

/-- Let `M` be an additive commutative monoid with integer grading `g` and nonnegative real
energy whose sublevel sets are finite. Let `R` be its finite-degree Novikov subalgebra, with the
induced graded algebra structure and zero odd-graded pieces. For finite bulk degrees `e`, use
labels `m = ((a, β), (p, S))`, where `p` is finitely supported on even-degree bulk indices and
`S` is a finite set of odd-degree bulk indices. Assume `U` has exactly this indexing type for an
`ℂ`-basis `uBasis`; its unit is the label `((0, 0), (0, ∅))`, disjoint odd sets multiply by the
sign of their shuffle and union, and overlapping odd sets multiply to zero. Give `m` integer
degree `2a + g β + ∑ p(i) (2 - e(i)) + ∑_{i ∈ S} (2 - e(i))`. The associated bulk exponent
has value `a` at `⊥`, value `p(i)` at even coordinates, and value one at an odd coordinate
exactly when that coordinate belongs to `S`; it is therefore at most one at every odd
coordinate. Assume each component `Udeg w` is
the span of basis vectors of degree `w`, scalars have degree zero, and multiplication preserves
degree. The parity of `2 - e(i)` is required to equal that of `e(i)`. Let `IU n` consist exactly of
elements whose basis coefficients vanish on labels with energy `energy β < n + 1` and bulk degree
`∑ p(i) + |S| < n + 1`. For any quotient-component-product data for these filtered homogeneous
pieces, there is a ring isomorphism from the signed z-bulk series ring over `R` to their
degreewise completion. For each label `m` and series `x`, at every sufficiently large level, any
representative of the completed component of the image of `x` has `m`-th basis coefficient
equal to the `β` coefficient of the z-bulk coefficient of `x` at the degree and bulk exponent
determined by `m`. -/
theorem zBulkSeriesCompletionEquiv_fin
    {M : Type} [AddCommMonoid M]
    (g : M →+ ℤ)
    (energy : M →+ ℝ)
    (henergy_nonneg : ∀ β : M, 0 ≤ energy β)
    (henergy_fin : ∀ B : ℝ, {β : M | energy β < B}.Finite)
    (L : ℕ)
    (e : Fin L → ℕ)
    (grading : GradedAlgebra (fun w : ℤ =>
      (TauCeti.NovikovSeries.gradeBy ℂ energy g w).comap
        (ESeries.finiteDegreeSubalgebra (R := ℂ) g energy).val.toLinearMap))
    (even : ∀ w : ℤ, Odd w →
      (TauCeti.NovikovSeries.gradeBy ℂ energy g w).comap
        (ESeries.finiteDegreeSubalgebra (R := ℂ) g energy).val.toLinearMap = ⊥)
    (parity : ∀ i : Fin L, ((2 - (e i : ℤ) : ℤ) : ZMod 2) = (e i : ZMod 2))
    (admissible : ∀ (m : (ℕ × M) ×
          (({i : Fin L // Even (e i)} →₀ ℕ) × Finset {i : Fin L // Odd (e i)}))
        (i : WithBot (Fin L)),
        Option.elim i 0 (fun k => (e k : ZMod 2)) = 1 →
          zBulkSignedExponent e m i ≤ 1)
    {U : Type} [Ring U] [Algebra ℂ U]
    (uBasis : Module.Basis
      ((ℕ × M) × (({i : Fin L // Even (e i)} →₀ ℕ) × Finset {i : Fin L // Odd (e i)}))
      ℂ U)
    (_uBasis_one : uBasis ((0, 0), (0, ∅)) = (1 : U))
    (uBasis_mul_disjoint :
      ∀ (m₁ m₂ : (ℕ × M) ×
          (({i : Fin L // Even (e i)} →₀ ℕ) × Finset {i : Fin L // Odd (e i)}))
        (hd : Disjoint m₁.2.2 m₂.2.2),
        uBasis m₁ * uBasis m₂ =
          (Set.powersetCard.permOfDisjoint
            (s := (⟨m₁.2.2, rfl⟩ : Set.powersetCard {i : Fin L // Odd (e i)} m₁.2.2.card))
            (t := (⟨m₂.2.2, rfl⟩ : Set.powersetCard {i : Fin L // Odd (e i)} m₂.2.2.card))
            hd).sign •
          uBasis ((m₁.1.1 + m₂.1.1, m₁.1.2 + m₂.1.2), (m₁.2.1 + m₂.2.1, m₁.2.2 ∪ m₂.2.2)))
    (uBasis_mul_not_disjoint :
      ∀ (m₁ m₂ : (ℕ × M) ×
          (({i : Fin L // Even (e i)} →₀ ℕ) × Finset {i : Fin L // Odd (e i)})),
        ¬Disjoint m₁.2.2 m₂.2.2 → uBasis m₁ * uBasis m₂ = 0)
    (IU : ℕ → Ideal U)
    (hIU_iff : ∀ n (x : U), x ∈ IU n ↔
      ∀ m, energy m.1.2 < ((n + 1 : ℕ) : ℝ) →
        m.2.1.degree + m.2.2.card < n + 1 → uBasis.repr x m = 0)
    (Udeg : ℤ → Submodule ℂ U)
    (hUdeg : Udeg = fun w => Submodule.span ℂ (uBasis '' {m |
      2 * (m.1.1 : ℤ) + g m.1.2 + (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1 = w})) :
    let R := ESeries.finiteDegreeSubalgebra (R := ℂ) g energy
    let pieces : ℤ → Submodule ℂ R := fun w =>
      (TauCeti.NovikovSeries.gradeBy ℂ energy g w).comap R.val.toLinearMap
    let τDegree : Fin L → ℤ := fun i => 2 - (e i : ℤ)
    let τParity : Fin L → ZMod 2 := fun i => (e i : ZMod 2)
    let Eτ := {i : Fin L // Even (e i)}
    let Oτ := {i : Fin L // Odd (e i)}
    let degreeτ (m : (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)) :=
      2 * (m.1.1 : ℤ) + g m.1.2 + (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1
    letI := grading
    let series := (zBulkSeriesRing (R := R) pieces τDegree τParity even parity).1.1
    ∀ (scalarU : ∀ a : ℂ, algebraMap ℂ U a ∈ Udeg 0)
      (mulU : ∀ w v (x : Udeg w) (y : Udeg v), (x : U) * y ∈ Udeg (w + v))
      (dataU : QuotientComponentProductData Udeg
        (fun w n => ((IU n).restrictScalars ℂ).comap (Udeg w).subtype) IU scalarU mulU),
      ∃ equiv : series ≃+* degreewiseBulkCoordinateCompletion dataU,
        ∀ m x, ∃ n₀, ∀ n ≥ n₀, ∀ a : Udeg (degreeτ m),
          (dataU.quotientTower (degreeτ m)).limπ n
            (degreewiseCompletionComponent dataU (equiv x) (degreeτ m)) =
          TauCeti.ModuleTower.quotientsπ
            (fun n => ((IU n).restrictScalars ℂ).comap (Udeg (degreeτ m)).subtype)
            (dataU.kernel_antitone (degreeτ m)) n a →
          uBasis.repr a.1 m =
            zBulkSignedNovikovCoefficient R pieces e even parity
              (degreeτ m) m (admissible m) x := by
  classical
  subst hUdeg
  intro R pieces τDegree τParity Eτ Oτ degreeτ series scalarU mulU dataU
  let addZ : Eτ ↪ WithBot (Fin L) :=
    ⟨fun i => i.1, fun _ _ h => Subtype.ext (WithBot.coe_injective h)⟩
  have hexp_def : ∀ m : (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ), zBulkSignedExponent e m =
      Finsupp.single (⊥ : WithBot (Fin L)) m.1.1 + m.2.1.embDomain addZ +
        ∑ i ∈ m.2.2, Finsupp.single (↑i.1 : WithBot (Fin L)) 1 :=
    fun m => zBulkSignedExponent_def e m
  let Udeg (w : ℤ) : Submodule ℂ U := Submodule.span ℂ (uBasis '' {m | degreeτ m = w})
  let _ : GradedAlgebra pieces := grading
  let KU (w : ℤ) (n : ℕ) := ((IU n).restrictScalars ℂ).comap (Udeg w).subtype
  let mkU (w : ℤ) (n : ℕ) : Udeg w →ₗ[ℂ] (dataU.quotientTower w).obj (Opposite.op n) :=
    TauCeti.ModuleTower.quotientsπ (KU w) (dataU.kernel_antitone w) n
  let zDegree : WithBot (Fin L) → ℤ := fun i => Option.elim i 2 τDegree
  let zParity : WithBot (Fin L) → ZMod 2 := fun i => Option.elim i 0 τParity
  have hZParity : ∀ i, (zDegree i : ZMod 2) = zParity i := by
    intro i
    cases i with
    | bot => change ((2 : ℤ) : ZMod 2) = 0; decide
    | coe i => exact parity i
  let F := signedCoefficientFamily (R := R) pieces zDegree zParity even hZParity
  let Index := ↥F.2.2.1
  let family := F.2.2.2.1
  let _ : ∀ w : ℤ, AddCommGroup (family w) := by
    intro v
    change AddCommGroup (∀ K : Index, ↥(pieces (v - Finsupp.weight zDegree K.1)))
    exact @Pi.addCommGroup _ _ fun _ => Submodule.addCommGroup _
  let completion := gradedCompletionIdentification_coefficientRing
    (R := R) pieces zDegree zParity even hZParity
  let _ : DirectSum.GRing family := completion.choose
  have hGRing_mul : ∀ (w v : ℤ) (a : family w) (b : family v),
      GradedMonoid.GMul.mul (A := family) a b = F.2.2.2.2.2 w v a b :=
    completion.choose_spec.1
  -- Shuffle sign identity: permOfDisjoint.sign = (-1)^(inversions)
  have hShuffleSign : ∀ (S₁ S₂ : Finset Oτ) (hd : Disjoint S₁ S₂),
      (Set.powersetCard.permOfDisjoint
        (s := (⟨S₁, rfl⟩ : Set.powersetCard Oτ S₁.card))
        (t := (⟨S₂, rfl⟩ : Set.powersetCard Oτ S₂.card)) hd).sign =
      (-1 : ℤˣ) ^ (∑ i ∈ S₁, ∑ j ∈ S₂, if j < i then 1 else 0) :=
    shuffleSign_eq_pow
  -- Bijection between Index and (ℕ × ((Eτ →₀ ℕ) × Finset Oτ))
  let toIndex (m : (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)) : Index := ⟨zBulkSignedExponent e m, admissible m⟩
  let fromIndex (K : Index) (β : M) : (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ) :=
    ((K.1 ⊥, β),
      (Finsupp.onFinset Finset.univ (fun i : Eτ => K.1 (↑i.1)) (fun _ _ => Finset.mem_univ _),
       Finset.univ.filter fun i : Oτ => K.1 (↑i.1) = 1))
  have hexp_bot : ∀ m : (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ),
      zBulkSignedExponent e m ⊥ = m.1.1 := by
    intro m
    simp only [hexp_def, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.finsetSum_apply]
    have h1 : m.2.1.embDomain addZ ⊥ = 0 :=
      Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨a, ha⟩; exact WithBot.coe_ne_bot ha)
    have h2 : ∑ i ∈ m.2.2, Finsupp.single (↑i.1 : WithBot (Fin L)) 1 ⊥ = 0 :=
      Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne WithBot.coe_ne_bot.symm
    rw [h1, h2, add_zero, add_zero]
  have hexp_even : ∀ (m : (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)) (i : Eτ),
      zBulkSignedExponent e m (↑i.1 : WithBot (Fin L)) = m.2.1 i := by
    intro m i
    simp only [hexp_def, Finsupp.add_apply, Finsupp.finsetSum_apply]
    have h1 : Finsupp.single (⊥ : WithBot (Fin L)) m.1.1 (↑i.1) = 0 :=
      Finsupp.single_eq_of_ne WithBot.coe_ne_bot
    have h2 : m.2.1.embDomain addZ (↑i.1) = m.2.1 i := Finsupp.embDomain_apply_self addZ m.2.1 i
    have h3 : ∑ k ∈ m.2.2, Finsupp.single (↑k.1 : WithBot (Fin L)) 1 (↑i.1) = 0 := by
      apply Finset.sum_eq_zero; intro k _
      apply Finsupp.single_eq_of_ne
      intro heq
      have hval : i.1 = k.1 := WithBot.coe_injective heq
      exact (Nat.not_even_iff_odd.mpr k.2) (hval ▸ i.2)
    rw [h1, h2, h3, zero_add, add_zero]
  have hexp_odd : ∀ (m : (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)) (i : Oτ),
      zBulkSignedExponent e m (↑i.1 : WithBot (Fin L)) = if i ∈ m.2.2 then 1 else 0 := by
    intro m i
    simp only [hexp_def, Finsupp.add_apply, Finsupp.finsetSum_apply]
    have h1 : Finsupp.single (⊥ : WithBot (Fin L)) m.1.1 (↑i.1) = 0 :=
      Finsupp.single_eq_of_ne WithBot.coe_ne_bot
    have h2 : m.2.1.embDomain addZ (↑i.1) = 0 := by
      apply Finsupp.embDomain_of_notMem_range
      rintro ⟨a, ha⟩
      have hval : a.1 = i.1 := WithBot.coe_injective ha
      exact (Nat.not_even_iff_odd.mpr i.2) (hval ▸ a.2)
    have h3 : ∑ k ∈ m.2.2, Finsupp.single (↑k.1 : WithBot (Fin L)) 1 (↑i.1) =
        if i ∈ m.2.2 then 1 else 0 := by
      by_cases hi : i ∈ m.2.2
      · simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · exact Finsupp.single_eq_same
        · intro k _ hki
          apply Finsupp.single_eq_of_ne
          intro heq; exact hki (Subtype.ext (WithBot.coe_injective heq).symm)
        · intro hnot; exact absurd hi hnot
      · simp only [hi, ↓reduceIte]
        apply Finset.sum_eq_zero; intro k hk
        apply Finsupp.single_eq_of_ne
        intro heq
        have hki : i = k := Subtype.ext (WithBot.coe_injective heq)
        exact hi (hki ▸ hk)
    rw [h1, h2, h3, zero_add, zero_add]
  have hfrom_to : ∀ m, fromIndex (toIndex m) m.1.2 = m := by
    intro m
    apply Prod.ext
    · exact Prod.ext (hexp_bot m) rfl
    · apply Prod.ext
      · ext i; simp [fromIndex, toIndex, hexp_even]
      · ext i; simp [fromIndex, toIndex, hexp_odd]
  have hto_from : ∀ (K : Index) (β : M), toIndex (fromIndex K β) = K := by
    intro K β
    apply Subtype.ext; ext j
    cases j with
    | bot => exact hexp_bot (fromIndex K β)
    | coe i =>
      by_cases he : Even (e i)
      · exact hexp_even (fromIndex K β) ⟨i, he⟩
      · have ho : Odd (e i) := Nat.not_even_iff_odd.mp he
        rw [hexp_odd (fromIndex K β) ⟨i, ho⟩]
        simp only [fromIndex, Finset.mem_filter, Finset.mem_univ, true_and]
        have hz1 : zParity (↑i : WithBot (Fin L)) = 1 := by
          change (e i : ZMod 2) = 1
          exact ho.natCast_zmod_two
        have hle1 : K.1 (↑i : WithBot (Fin L)) ≤ 1 := K.2 (↑i) hz1
        split_ifs <;> omega
  have hdeg_weight : ∀ m, degreeτ m = g m.1.2 + Finsupp.weight zDegree (zBulkSignedExponent e m) := by
    intro m
    have hwt : Finsupp.weight zDegree (zBulkSignedExponent e m) =
        2 * (m.1.1 : ℤ) + (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1 := by
      have hbot : zDegree ⊥ = 2 := rfl
      have hcoe : ∀ i : Fin L, zDegree (↑i : WithBot (Fin L)) = 2 - (e i : ℤ) :=
        fun _ => rfl
      have h1 : Finsupp.weight zDegree (Finsupp.single (⊥ : WithBot (Fin L)) m.1.1) =
          2 * (m.1.1 : ℤ) := by
        rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), hbot, nsmul_eq_mul]
        ring
      have h2 : Finsupp.weight zDegree (m.2.1.embDomain addZ) =
          m.2.1.sum (fun a n => (n : ℤ) * (2 - (e a.1 : ℤ))) := by
        rw [Finsupp.weight_apply, Finsupp.sum_embDomain]
        refine Finsupp.sum_congr fun a _ => ?_
        change (m.2.1 a : ℕ) • zDegree (↑a.1 : WithBot (Fin L)) = _
        rw [hcoe, nsmul_eq_mul]
      have h3 : Finsupp.weight zDegree
          (∑ i ∈ m.2.2, Finsupp.single (↑i.1 : WithBot (Fin L)) 1) =
          m.2.2.sum (fun a => 2 - (e a.1 : ℤ)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), one_smul, hcoe]
      rw [hexp_def m]
      dsimp only [CountableSuperPolynomialAlgebra.monomialBidegree]
      rw [map_add, map_add, h1, h2, h3]
      ring
    rw [hwt]
    dsimp only [degreeτ]
    ring
  -- Surviving monomials at degree w and level n
  let SurvU (w : ℤ) (n : ℕ) : Set ((ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)) :=
    {m | degreeτ m = w ∧ energy m.1.2 < ((n + 1 : ℕ) : ℝ) ∧ m.2.1.degree + m.2.2.card < n + 1}
  have hSurvU_fin : ∀ w n, (SurvU w n).Finite := by
    intro w n
    let enc : ((ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)) →
        M × ((Eτ → Fin (n + 1)) × Finset Oτ) := fun m =>
      (m.1.2, (fun i => if h : m.2.1 i < n + 1 then ⟨m.2.1 i, h⟩ else 0, m.2.2))
    have hinj : Set.InjOn enc (SurvU w n) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have hM : m₁.1.2 = m₂.1.2 := congrArg Prod.fst heq
      have hO : m₁.2.2 = m₂.2.2 := congrArg (fun z => z.2.2) heq
      have hE : m₁.2.1 = m₂.2.1 := by
        ext i
        have hi := congrFun (congrArg (fun z => z.2.1) heq) i
        have hlt1 : m₁.2.1 i < n + 1 := by
          have hle : m₁.2.1 i ≤ m₁.2.1.degree := by
            change m₁.2.1 i ≤ ∑ j ∈ m₁.2.1.support, m₁.2.1 j
            by_cases h0 : m₁.2.1 i = 0
            · rw [h0]; exact Nat.zero_le _
            · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
          have := hm₁.2.2; omega
        have hlt2 : m₂.2.1 i < n + 1 := by
          have hle : m₂.2.1 i ≤ m₂.2.1.degree := by
            change m₂.2.1 i ≤ ∑ j ∈ m₂.2.1.support, m₂.2.1 j
            by_cases h0 : m₂.2.1 i = 0
            · rw [h0]; exact Nat.zero_le _
            · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
          have := hm₂.2.2; omega
        simp only [enc, hlt1, hlt2, ↓reduceDIte] at hi
        exact congrArg Fin.val hi
      have hZ : m₁.1.1 = m₂.1.1 := by
        have h1 := hm₁.1
        have h2 := hm₂.1
        have h2' : m₁.2 = m₂.2 := Prod.ext hE hO
        dsimp only [degreeτ] at h1 h2
        rw [hM, h2'] at h1
        omega
      exact Prod.ext (Prod.ext hZ hM) (Prod.ext hE hO)
    have himg : enc '' SurvU w n ⊆
        ({β : M | energy β < ((n + 1 : ℕ) : ℝ)} ×ˢ
          (Set.univ : Set ((Eτ → Fin (n + 1)) × Finset Oτ))) := by
      rintro _ ⟨m, hm, rfl⟩
      exact ⟨hm.2.1, trivial⟩
    have hfin_tgt : ({β : M | energy β < ((n + 1 : ℕ) : ℝ)} ×ˢ
        (Set.univ : Set ((Eτ → Fin (n + 1)) × Finset Oτ))).Finite :=
      (henergy_fin ((n + 1 : ℕ) : ℝ)).prod (Set.toFinite _)
    exact Set.Finite.of_finite_image (hfin_tgt.subset himg) hinj
  -- Truncation of a degree-w family element at level n
  let trunc (w : ℤ) (n : ℕ) (a : family w) : Udeg w :=
    ∑ m ∈ (hSurvU_fin w n).toFinset.attach,
      ((a (toIndex m.1)).1.1.coeff m.1.1.2) •
        ⟨uBasis m.1, Submodule.subset_span ⟨m.1, ((hSurvU_fin w n).mem_toFinset.mp m.2).1, rfl⟩⟩
  have htrunc_val : ∀ w n (a : family w),
      (trunc w n a).1 =
        ∑ m' ∈ (hSurvU_fin w n).toFinset, ((a (toIndex m')).1.1.coeff m'.1.2) • uBasis m' := by
    intro w n a
    dsimp only [trunc]
    rw [Submodule.coe_sum]
    simpa only [SetLike.val_smul] using
      (Finset.sum_attach (hSurvU_fin w n).toFinset
        (fun m' => ((a (toIndex m')).1.1.coeff m'.1.2) • uBasis m'))
  have htrunc_repr : ∀ w n (a : family w) m,
      uBasis.repr (trunc w n a).1 m =
        if m ∈ SurvU w n then (a (toIndex m)).1.1.coeff m.1.2 else 0 := by
    intro w n a m
    rw [htrunc_val, map_sum]
    simp only [map_smul, Finsupp.finsetSum_apply, uBasis.repr_self]
    by_cases hm : m ∈ SurvU w n
    · simp only [hm, ↓reduceIte]
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; simp [hbm]
      · intro hnot; exact absurd ((hSurvU_fin w n).mem_toFinset.mpr hm) hnot
    · simp only [hm, ↓reduceIte]
      apply Finset.sum_eq_zero; intro b hb
      have hbm : b ≠ m := fun heq => hm (heq ▸ (hSurvU_fin w n).mem_toFinset.mp hb)
      simp [hbm]
  -- Forward map family w →+ (dataU.quotientTower w).lim
  have htrunc_compat : ∀ w n (a : family w),
      (dataU.quotientTower w).transition n (mkU w (n + 1) (trunc w (n + 1) a)) =
        mkU w n (trunc w n a) := by
    intro w n a
    dsimp only [mkU]
    erw [TauCeti.ModuleTower.transition_quotientsπ,
      TauCeti.ModuleTower.quotientsπ_eq_quotientsπ_iff]
    change (trunc w (n + 1) a).1 - (trunc w n a).1 ∈ IU n
    rw [hIU_iff n]
    intro m hE hD
    rw [map_sub, Finsupp.sub_apply, htrunc_repr, htrunc_repr]
    by_cases hdeg : degreeτ m = w
    · have hm0 : m ∈ SurvU w n := ⟨hdeg, hE, hD⟩
      have hm1 : m ∈ SurvU w (n + 1) := ⟨hdeg, by push_cast at hE ⊢; linarith, by omega⟩
      simp only [hm0, hm1, ↓reduceIte, sub_self]
    · have hm0 : m ∉ SurvU w n := fun h => hdeg h.1
      have hm1 : m ∉ SurvU w (n + 1) := fun h => hdeg h.1
      simp only [hm0, hm1, ↓reduceIte, sub_self]
  let toLim (w : ℤ) : family w →+ (dataU.quotientTower w).lim :=
    { toFun := fun a =>
        ⟨fun n => mkU w n (trunc w n a),
          (TauCeti.ModuleTower.mem_lim _).mpr (fun n => htrunc_compat w n a)⟩
      map_zero' := by
        apply Subtype.ext; funext n
        change mkU w n (trunc w n 0) = 0
        have hz : trunc w n (0 : family w) = 0 := by
          apply Subtype.ext
          apply uBasis.repr.injective; ext m
          rw [htrunc_repr, Submodule.coe_zero, map_zero, Finsupp.zero_apply]
          split_ifs
          · change (0 : ↥(pieces (w - Finsupp.weight zDegree (toIndex m).1))).1.1.coeff m.1.2 = 0
            rfl
          · rfl
        rw [hz, map_zero]
      map_add' := fun a b => by
        apply Subtype.ext; funext n
        change mkU w n (trunc w n (a + b)) = mkU w n (trunc w n a) + mkU w n (trunc w n b)
        rw [← map_add]
        congr 1
        apply Subtype.ext
        apply uBasis.repr.injective; ext m
        rw [Submodule.coe_add, map_add, Finsupp.add_apply, htrunc_repr, htrunc_repr, htrunc_repr]
        split_ifs
        · exact TauCeti.NovikovSeries.coeff_add _ _ _
        · simp }
  have htoLim_limπ : ∀ w n (a : family w),
      (dataU.quotientTower w).limπ n (toLim w a) = mkU w n (trunc w n a) := fun w n a => by
    rw [TauCeti.ModuleTower.limπ_apply]; rfl
  -- Inverse map (dataU.quotientTower w).lim → family w
  let limCoeff (w : ℤ) (x : (dataU.quotientTower w).lim)
      (m : (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)) : ℂ :=
    let n₀ := max (Nat.floor (energy m.1.2)) (m.2.1.degree + m.2.2.card)
    TauCeti.ModuleTower.quotientsLift (KU w) (dataU.kernel_antitone w) n₀
      ((Finsupp.lapply m).comp (uBasis.repr.toLinearMap.comp (Udeg w).subtype))
      (fun a ha => by
        rw [LinearMap.mem_ker]
        change uBasis.repr a.1 m = 0
        apply (hIU_iff n₀ a.1).mp ha m
        · have hlt : energy m.1.2 < (Nat.floor (energy m.1.2) : ℝ) + 1 := Nat.lt_floor_add_one _
          have hle : (Nat.floor (energy m.1.2) : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast le_max_left _ _
          push_cast; linarith
        · exact Nat.lt_succ_of_le (le_max_right _ _))
      ((dataU.quotientTower w).limπ n₀ x)
  have hlimCoeff_eq : ∀ w (x : (dataU.quotientTower w).lim) m n (a : Udeg w),
      energy m.1.2 < ((n + 1 : ℕ) : ℝ) →
      m.2.1.degree + m.2.2.card < n + 1 →
      (dataU.quotientTower w).limπ n x = mkU w n a →
      limCoeff w x m = uBasis.repr a.1 m := by
    intro w x m n a hE hD ha
    let n₀ := max (Nat.floor (energy m.1.2)) (m.2.1.degree + m.2.2.card)
    have hle : n₀ ≤ n := by
      apply max_le
      · have hfl : (Nat.floor (energy m.1.2) : ℝ) ≤ energy m.1.2 :=
          Nat.floor_le (henergy_nonneg m.1.2)
        have hlt : (Nat.floor (energy m.1.2) : ℝ) < ((n + 1 : ℕ) : ℝ) := lt_of_le_of_lt hfl hE
        have hnat : Nat.floor (energy m.1.2) < n + 1 := by exact_mod_cast hlt
        omega
      · omega
    have ha0 : mkU w n₀ a = (dataU.quotientTower w).limπ n₀ x :=
      TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le hle ha.symm
    dsimp only [limCoeff]
    rw [← ha0]
    exact TauCeti.ModuleTower.quotientsLift_quotientsπ _ _ _ _ _ a
  let fromLim (w : ℤ) (x : (dataU.quotientTower w).lim) : family w := fun K =>
    let coeffFn : M → ℂ := fun β =>
      if g β = w - Finsupp.weight zDegree K.1 then limCoeff w x (fromIndex K β) else 0
    let ns : TauCeti.NovikovSeries ℂ M energy :=
      { coeff := coeffFn
        finite_lt := fun B =>
          (henergy_fin B).subset (fun β hβ => hβ.2) }
    have hns_grade : ns ∈ TauCeti.NovikovSeries.gradeBy ℂ energy g
        (w - Finsupp.weight zDegree K.1) := by
      rw [TauCeti.NovikovSeries.mem_gradeBy_iff]
      intro β hβ
      change g β = w - Finsupp.weight zDegree K.1
      by_contra hne
      have hne0 : coeffFn β ≠ 0 := TauCeti.NovikovSeries.mem_support.mp hβ
      exact hne0 (by simp [coeffFn, hne])
    have hns_R : ns ∈ R := by
      change (g '' ns.support).Finite
      refine (Set.finite_singleton (w - Finsupp.weight zDegree K.1)).subset ?_
      rintro _ ⟨β, hβ, rfl⟩
      exact (TauCeti.NovikovSeries.mem_gradeBy_iff.mp hns_grade) hβ
    ⟨⟨ns, hns_R⟩, hns_grade⟩
  -- Check toLim and fromLim are mutually inverse
  have hfrom_to_lim : ∀ w (a : family w), fromLim w (toLim w a) = a := by
    intro w a
    funext K
    apply Subtype.ext; apply Subtype.ext; apply TauCeti.NovikovSeries.ext; intro β
    change (if g β = w - Finsupp.weight zDegree K.1 then
      limCoeff w (toLim w a) (fromIndex K β) else 0) = (a K).1.1.coeff β
    by_cases hdeg : g β = w - Finsupp.weight zDegree K.1
    · simp only [hdeg, ↓reduceIte]
      let m := fromIndex K β
      let n := max (Nat.floor (energy m.1.2)) (m.2.1.degree + m.2.2.card)
      have hE : energy m.1.2 < ((n + 1 : ℕ) : ℝ) := by
        have hlt := Nat.lt_floor_add_one (energy m.1.2)
        have hle : (Nat.floor (energy m.1.2) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left _ _
        push_cast; linarith
      have hD : m.2.1.degree + m.2.2.card < n + 1 := Nat.lt_succ_of_le (le_max_right _ _)
      have hdeg_m : degreeτ m = w := by
        rw [hdeg_weight m, show zBulkSignedExponent e m = K.1 from congrArg Subtype.val (hto_from K β)]
        change g β + Finsupp.weight zDegree K.1 = w
        omega
      have hlim : (dataU.quotientTower w).limπ n (toLim w a) = mkU w n (trunc w n a) :=
        htoLim_limπ w n a
      rw [hlimCoeff_eq w (toLim w a) m n (trunc w n a) hE hD hlim, htrunc_repr]
      have hsurv : m ∈ SurvU w n := ⟨hdeg_m, hE, hD⟩
      simp only [hsurv, ↓reduceIte]
      rw [hto_from K β]
    · simp only [hdeg, ↓reduceIte]
      symm
      by_contra hne
      have hmem : β ∈ (a K).1.1.support := TauCeti.NovikovSeries.mem_support.mpr hne
      have hgrade : (a K).1.1 ∈ TauCeti.NovikovSeries.gradeBy ℂ energy g
          (w - Finsupp.weight zDegree K.1) := (a K).2
      exact hdeg ((TauCeti.NovikovSeries.mem_gradeBy_iff.mp hgrade) hmem)
  have hto_from_lim : ∀ w (x : (dataU.quotientTower w).lim), toLim w (fromLim w x) = x := by
    intro w x
    apply Subtype.ext; funext n
    rw [← TauCeti.ModuleTower.limπ_apply, ← TauCeti.ModuleTower.limπ_apply, htoLim_limπ]
    obtain ⟨a, ha⟩ := TauCeti.ModuleTower.quotientsπ_surjective (KU w)
      (dataU.kernel_antitone w) n ((dataU.quotientTower w).limπ n x)
    rw [← ha]
    dsimp only [mkU]
    erw [TauCeti.ModuleTower.quotientsπ_eq_quotientsπ_iff]
    change (trunc w n (fromLim w x)).1 - a.1 ∈ IU n
    rw [hIU_iff n]
    intro m hE hD
    rw [map_sub, Finsupp.sub_apply]
    erw [htrunc_repr]
    by_cases hdeg : degreeτ m = w
    · have hsurv : m ∈ SurvU w n := ⟨hdeg, hE, hD⟩
      simp only [hsurv, ↓reduceIte]
      have hg : g m.1.2 = w - Finsupp.weight zDegree (zBulkSignedExponent e m) := by
        have := hdeg_weight m; omega
      change (if g m.1.2 = w - Finsupp.weight zDegree (zBulkSignedExponent e m) then
        limCoeff w x (fromIndex (toIndex m) m.1.2) else 0) - uBasis.repr a.1 m = 0
      simp only [hg, ↓reduceIte]
      rw [hfrom_to m, hlimCoeff_eq w x m n a hE hD ha.symm, sub_self]
    · have hnsurv : m ∉ SurvU w n := fun h => hdeg h.1
      simp only [hnsurv, ↓reduceIte, zero_sub, neg_eq_zero]
      have ha_span : a.1 ∈ Submodule.span ℂ (uBasis '' {m' | degreeτ m' = w}) := a.2
      refine Submodule.span_induction (p := fun y _ => uBasis.repr y m = 0) ?_ (by simp)
        (fun _ _ _ _ h1 h2 => by simp [h1, h2]) (fun c _ _ h1 => by simp [h1]) ha_span
      rintro _ ⟨m', hm', rfl⟩
      rw [uBasis.repr_self, Finsupp.single_apply]
      simp [show m' ≠ m from fun heq => hdeg (heq ▸ hm')]
  let eComp (w : ℤ) : family w ≃+ (dataU.quotientTower w).lim :=
    { toFun := toLim w
      invFun := fromLim w
      left_inv := hfrom_to_lim w
      right_inv := hto_from_lim w
      map_add' := map_add (toLim w) }
  let _ : ∀ w : ℤ, AddCommGroup ↥((dataU.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup ℂ
  let _ : DirectSum.GRing (fun w => ↥((dataU.quotientTower w).lim)) := dataU.sequenceGRing
  let _ : DirectSum.GAlgebra ℂ (fun w => ↥((dataU.quotientTower w).lim)) := dataU.sequenceGAlgebra
  let eAdd : DirectSum ℤ family ≃+ DirectSum ℤ (fun w => ↥((dataU.quotientTower w).lim)) :=
    DirectSum.congrAddEquiv eComp
  -- Prove toLim preserves multiplication (convolution -> coordinatewiseProduct)
  have htoLim_mul : ∀ (w v : ℤ) (a : family w) (b : family v),
      toLim (w + v) (F.2.2.2.2.2 w v a b) =
        dataU.coordinatewiseProduct w v (toLim w a) (toLim v b) := by
    intro w v a b
    apply Subtype.ext; funext n
    rw [← TauCeti.ModuleTower.limπ_apply, ← TauCeti.ModuleTower.limπ_apply]
    have hRHS : (dataU.quotientTower (w + v)).limπ n
        (dataU.coordinatewiseProduct w v (toLim w a) (toLim v b)) =
        mkU (w + v) n ⟨(trunc w n a).1 * (trunc v n b).1, mulU w v (trunc w n a) (trunc v n b)⟩ := by
      apply (TauCeti.ModuleTower.quotientsObjEquiv (KU (w + v)) (dataU.kernel_antitone (w + v)) n).injective
      rw [TauCeti.ModuleTower.limπ_apply,
        (dataU.degreewise_inverse_limits).2.1 w v (toLim w a) (toLim v b) n,
        ← TauCeti.ModuleTower.limπ_apply, ← TauCeti.ModuleTower.limπ_apply,
        htoLim_limπ, htoLim_limπ]
      erw [TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ,
        TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ,
        TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
      exact dataU.product_mk w v n (trunc w n a) (trunc v n b)
    rw [hRHS]
    erw [htoLim_limπ]
    dsimp only [mkU]
    erw [TauCeti.ModuleTower.quotientsπ_eq_quotientsπ_iff]
    change (trunc (w + v) n (F.2.2.2.2.2 w v a b)).1 - (trunc w n a).1 * (trunc v n b).1 ∈ IU n
    rw [hIU_iff n]
    intro m hE hD
    rw [map_sub, Finsupp.sub_apply]
    erw [htrunc_repr]
    by_cases hdeg : degreeτ m = w + v
    · have hsurv : m ∈ SurvU (w + v) n := ⟨hdeg, hE, hD⟩
      simp only [hsurv, ↓reduceIte, sub_eq_zero]
      have hRHS_expand : uBasis.repr ((trunc w n a).1 * (trunc v n b).1) m =
          ∑ m₁ ∈ (hSurvU_fin w n).toFinset, ∑ m₂ ∈ (hSurvU_fin v n).toFinset,
            if h : Disjoint m₁.2.2 m₂.2.2 ∧
                ((m₁.1.1 + m₂.1.1, m₁.1.2 + m₂.1.2), (m₁.2.1 + m₂.2.1, m₁.2.2 ∪ m₂.2.2)) = m then
              ((Set.powersetCard.permOfDisjoint
                (s := (⟨m₁.2.2, rfl⟩ : Set.powersetCard Oτ m₁.2.2.card))
                (t := (⟨m₂.2.2, rfl⟩ : Set.powersetCard Oτ m₂.2.2.card)) h.1).sign : ℂ) *
                ((a (toIndex m₁)).1.1.coeff m₁.1.2 * (b (toIndex m₂)).1.1.coeff m₂.1.2)
            else 0 := by
        rw [htrunc_val w n a, htrunc_val v n b, Finset.sum_mul]
        simp_rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
        apply Finset.sum_congr rfl; intro m₁ _
        apply Finset.sum_congr rfl; intro m₂ _
        rw [smul_mul_smul_comm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hd : Disjoint m₁.2.2 m₂.2.2
        · rw [uBasis_mul_disjoint m₁ m₂ hd, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ,
            map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            uBasis.repr_self, Finsupp.single_apply]
          by_cases hsum : ((m₁.1.1 + m₂.1.1, m₁.1.2 + m₂.1.2), (m₁.2.1 + m₂.2.1, m₁.2.2 ∪ m₂.2.2)) = m
          · have hboth : Disjoint m₁.2.2 m₂.2.2 ∧
                ((m₁.1.1 + m₂.1.1, m₁.1.2 + m₂.1.2), (m₁.2.1 + m₂.2.1, m₁.2.2 ∪ m₂.2.2)) = m := ⟨hd, hsum⟩
            simp only [hboth, ↓reduceDIte, ↓reduceIte, and_self, mul_one]
            rw [mul_comm]
          · simp only [hsum, ↓reduceDIte, ↓reduceIte, and_false, mul_zero]
        · have hnboth : ¬(Disjoint m₁.2.2 m₂.2.2 ∧
              ((m₁.1.1 + m₂.1.1, m₁.1.2 + m₂.1.2), (m₁.2.1 + m₂.2.1, m₁.2.2 ∪ m₂.2.2)) = m) :=
            fun h => hd h.1
          rw [uBasis_mul_not_disjoint m₁ m₂ hd, map_zero, Finsupp.zero_apply, mul_zero]
          simp only [hnboth, ↓reduceDIte]
      let K := toIndex m
      let Iadm : {x // x ∈ Finset.Iic K.1} → Index := fun I =>
        ⟨I.1, fun j hj => (Finset.mem_Iic.mp I.2 j).trans (K.2 j hj)⟩
      let Ladm : {x // x ∈ Finset.Iic K.1} → Index := fun I =>
        ⟨K.1 - I.1, fun j hj => by
          rw [Finsupp.tsub_apply]; exact (Nat.sub_le (K.1 j) (I.1 j)).trans (K.2 j hj)⟩
      have hLHS_expand : (F.2.2.2.2.2 w v a b K).1.1.coeff m.1.2 =
          ∑ I ∈ (Finset.Iic K.1).attach,
            let exp : ℕ := ∑ i : WithBot (Fin L), ∑ j : WithBot (Fin L),
              if j < i then (zParity i).val * (zParity j).val * I.1 i * (K.1 - I.1) j else 0
            (-1 : ℂ) ^ exp *
              ∑ p ∈ (TauCeti.NovikovSeries.finite_setOf_add_eq
                (a (Iadm I)).1.1 (b (Ladm I)).1.1 m.1.2).toFinset,
                (a (Iadm I)).1.1.coeff p.1 * (b (Ladm I)).1.1.coeff p.2 := by
        change ((∑ I ∈ (Finset.Iic K.1).attach, _ : ↥(pieces ((w + v) - Finsupp.weight zDegree K.1))).1.1).coeff m.1.2 = _
        have hcoe : ∀ (s : Finset {x // x ∈ Finset.Iic K.1})
            (f : {x // x ∈ Finset.Iic K.1} → ↥(pieces ((w + v) - Finsupp.weight zDegree K.1))),
            ((∑ x ∈ s, f x).1.1).coeff m.1.2 = ∑ x ∈ s, ((f x).1.1).coeff m.1.2 := by
          intro s f
          induction s using Finset.induction_on with
          | empty => simp
          | insert x s hx ih =>
            rw [Finset.sum_insert hx, Finset.sum_insert hx]
            change ((f x).1.1 + (∑ y ∈ s, f y).1.1).coeff m.1.2 = _
            rw [TauCeti.NovikovSeries.coeff_add, ih]
        rw [hcoe]
        apply Finset.sum_congr rfl; intro I _
        change ((-1 : ℂ) ^ _ • ((a (Iadm I)).1.1 * (b (Ladm I)).1.1)).coeff m.1.2 = _
        rw [TauCeti.NovikovSeries.coeff_smul, smul_eq_mul, TauCeti.NovikovSeries.coeff_mul]
      rw [hLHS_expand, hRHS_expand]
      rw [Finset.sum_congr rfl (fun I _ => Finset.mul_sum _ _ _)]
      rw [Finset.sum_sigma']
      rw [← Finset.sum_product']
      have hRHS_filt : ∀ s : Finset (((ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)) ×
            ((ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ))),
          ∑ q ∈ s, (if h : Disjoint q.1.2.2 q.2.2.2 ∧
              ((q.1.1.1 + q.2.1.1, q.1.1.2 + q.2.1.2), (q.1.2.1 + q.2.2.1, q.1.2.2 ∪ q.2.2.2)) = m then
            ((Set.powersetCard.permOfDisjoint
              (s := (⟨q.1.2.2, rfl⟩ : Set.powersetCard Oτ q.1.2.2.card))
              (t := (⟨q.2.2.2, rfl⟩ : Set.powersetCard Oτ q.2.2.2.card)) h.1).sign : ℂ) *
              ((a (toIndex q.1)).1.1.coeff q.1.1.2 * (b (toIndex q.2)).1.1.coeff q.2.1.2)
          else 0) =
          ∑ q ∈ s.filter (fun q => Disjoint q.1.2.2 q.2.2.2 ∧
              ((q.1.1.1 + q.2.1.1, q.1.1.2 + q.2.1.2), (q.1.2.1 + q.2.2.1, q.1.2.2 ∪ q.2.2.2)) = m),
            (if h : Disjoint q.1.2.2 q.2.2.2 ∧
                ((q.1.1.1 + q.2.1.1, q.1.1.2 + q.2.1.2), (q.1.2.1 + q.2.2.1, q.1.2.2 ∪ q.2.2.2)) = m then
              ((Set.powersetCard.permOfDisjoint
                (s := (⟨q.1.2.2, rfl⟩ : Set.powersetCard Oτ q.1.2.2.card))
                (t := (⟨q.2.2.2, rfl⟩ : Set.powersetCard Oτ q.2.2.2.card)) h.1).sign : ℂ) *
                ((a (toIndex q.1)).1.1.coeff q.1.1.2 * (b (toIndex q.2)).1.1.coeff q.2.1.2)
            else 0) := by
        intro s
        symm
        apply Finset.sum_subset (Finset.filter_subset _ s)
        intro q hqs hnot
        simp only [Finset.mem_filter, hqs, true_and] at hnot
        simp only [hnot, ↓reduceDIte]
      rw [hRHS_filt]
      have hRHS_nz : ∀ s : Finset (((ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)) ×
            ((ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ))),
          ∑ q ∈ s, (if h : Disjoint q.1.2.2 q.2.2.2 ∧
              ((q.1.1.1 + q.2.1.1, q.1.1.2 + q.2.1.2), (q.1.2.1 + q.2.2.1, q.1.2.2 ∪ q.2.2.2)) = m then
            ((Set.powersetCard.permOfDisjoint
              (s := (⟨q.1.2.2, rfl⟩ : Set.powersetCard Oτ q.1.2.2.card))
              (t := (⟨q.2.2.2, rfl⟩ : Set.powersetCard Oτ q.2.2.2.card)) h.1).sign : ℂ) *
              ((a (toIndex q.1)).1.1.coeff q.1.1.2 * (b (toIndex q.2)).1.1.coeff q.2.1.2)
          else 0) =
          ∑ q ∈ s.filter (fun q => (a (toIndex q.1)).1.1.coeff q.1.1.2 ≠ 0 ∧
              (b (toIndex q.2)).1.1.coeff q.2.1.2 ≠ 0),
            (if h : Disjoint q.1.2.2 q.2.2.2 ∧
                ((q.1.1.1 + q.2.1.1, q.1.1.2 + q.2.1.2), (q.1.2.1 + q.2.2.1, q.1.2.2 ∪ q.2.2.2)) = m then
              ((Set.powersetCard.permOfDisjoint
                (s := (⟨q.1.2.2, rfl⟩ : Set.powersetCard Oτ q.1.2.2.card))
                (t := (⟨q.2.2.2, rfl⟩ : Set.powersetCard Oτ q.2.2.2.card)) h.1).sign : ℂ) *
                ((a (toIndex q.1)).1.1.coeff q.1.1.2 * (b (toIndex q.2)).1.1.coeff q.2.1.2)
            else 0) := by
        intro s
        symm
        apply Finset.sum_subset (Finset.filter_subset _ s)
        intro q hqs hnot
        simp only [Finset.mem_filter, hqs, true_and, not_and_or, not_not] at hnot
        split_ifs
        · rcases hnot with h0 | h0 <;> simp [h0]
        · rfl
      rw [hRHS_nz]
      have hsign_eq : ∀ (I' L' : Index) (m₁ m₂ : (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)),
          I'.1 = zBulkSignedExponent e m₁ → L'.1 = zBulkSignedExponent e m₂ →
          ∀ hd : Disjoint m₁.2.2 m₂.2.2,
            (-1 : ℂ) ^ (∑ i : WithBot (Fin L), ∑ j : WithBot (Fin L),
              if j < i then (zParity i).val * (zParity j).val * I'.1 i * L'.1 j else 0) =
            ((Set.powersetCard.permOfDisjoint
              (s := (⟨m₁.2.2, rfl⟩ : Set.powersetCard Oτ m₁.2.2.card))
              (t := (⟨m₂.2.2, rfl⟩ : Set.powersetCard Oτ m₂.2.2.card)) hd).sign : ℂ) := by
        intro I' L' m₁ m₂ hI1 hL1 hd
        rw [hShuffleSign m₁.2.2 m₂.2.2 hd]
        have hcast : (((-1 : ℤˣ) ^ (∑ i ∈ m₁.2.2, ∑ j ∈ m₂.2.2, if j < i then 1 else 0) : ℤˣ) : ℂ) =
            (-1 : ℂ) ^ (∑ i ∈ m₁.2.2, ∑ j ∈ m₂.2.2, if j < i then 1 else 0) := by
          push_cast; rfl
        rw [hcast]
        congr 1
        have hsum_odd : ∀ (S : Finset Oτ) (f : WithBot (Fin L) → ℕ),
            (∑ i : WithBot (Fin L),
              (zParity i).val * (if h : ∃ o : Oτ, (↑o.1 : WithBot (Fin L)) = i ∧ o ∈ S then 1 else 0) * f i) =
            ∑ o ∈ S, f (↑o.1) := by
          intro S f
          let emb : Oτ ↪ WithBot (Fin L) :=
            ⟨fun o => (↑o.1 : WithBot (Fin L)), fun _ _ h => Subtype.ext (WithBot.coe_injective h)⟩
          rw [← Finset.sum_subset (Finset.subset_univ (S.map emb))]
          · rw [Finset.sum_map]
            apply Finset.sum_congr rfl; intro o ho
            have hp : (zParity (↑o.1 : WithBot (Fin L))).val = 1 := by
              change ((e o.1 : ZMod 2)).val = 1
              rw [o.2.natCast_zmod_two]; rfl
            have hex : ∃ o' : Oτ, (↑o'.1 : WithBot (Fin L)) = (↑o.1 : WithBot (Fin L)) ∧ o' ∈ S :=
              ⟨o, rfl, ho⟩
            have hemb : emb o = (↑o.1 : WithBot (Fin L)) := rfl
            rw [hemb, hp]
            simp only [hex, ↓reduceDIte, one_mul]
          · intro x _ hx
            have hnot : ¬∃ o : Oτ, (↑o.1 : WithBot (Fin L)) = x ∧ o ∈ S := by
              rintro ⟨o, rfl, ho⟩
              exact hx (Finset.mem_map.mpr ⟨o, ho, rfl⟩)
            simp only [hnot, ↓reduceDIte, mul_zero, zero_mul]
        have hterm_eq : ∀ i j : WithBot (Fin L),
            (if j < i then (zParity i).val * (zParity j).val * I'.1 i * L'.1 j else 0) =
            (zParity i).val *
              (if h : ∃ o : Oτ, (↑o.1 : WithBot (Fin L)) = i ∧ o ∈ m₁.2.2 then 1 else 0) *
              ((zParity j).val *
                (if h : ∃ o : Oτ, (↑o.1 : WithBot (Fin L)) = j ∧ o ∈ m₂.2.2 then 1 else 0) *
                (if j < i then 1 else 0)) := by
          intro i j
          induction i using WithBot.recBotCoe with
          | bot =>
            have hzb : (zParity ⊥).val = 0 := rfl
            simp only [hzb, zero_mul, ite_self]
          | coe i =>
            induction j using WithBot.recBotCoe with
            | bot =>
              have hzb : (zParity ⊥).val = 0 := rfl
              simp only [hzb, mul_zero, zero_mul, ite_self]
            | coe j =>
              by_cases hi : Odd (e i)
              · by_cases hj : Odd (e j)
                · have hpi : (zParity (↑i : WithBot (Fin L))).val = 1 := by
                    change ((e i : ZMod 2)).val = 1; rw [hi.natCast_zmod_two]; rfl
                  have hpj : (zParity (↑j : WithBot (Fin L))).val = 1 := by
                    change ((e j : ZMod 2)).val = 1; rw [hj.natCast_zmod_two]; rfl
                  have hIi : I'.1 (↑i : WithBot (Fin L)) =
                      if (⟨i, hi⟩ : Oτ) ∈ m₁.2.2 then 1 else 0 := by
                    rw [hI1]; exact hexp_odd m₁ ⟨i, hi⟩
                  have hLj : L'.1 (↑j : WithBot (Fin L)) =
                      if (⟨j, hj⟩ : Oτ) ∈ m₂.2.2 then 1 else 0 := by
                    rw [hL1]; exact hexp_odd m₂ ⟨j, hj⟩
                  have hex1 : (∃ o : Oτ, (↑o.1 : WithBot (Fin L)) = ↑i ∧ o ∈ m₁.2.2) ↔
                      (⟨i, hi⟩ : Oτ) ∈ m₁.2.2 := by
                    constructor
                    · rintro ⟨o, ho, hmem⟩
                      exact (Subtype.ext (WithBot.coe_injective ho) : o = ⟨i, hi⟩) ▸ hmem
                    · intro hmem; exact ⟨⟨i, hi⟩, rfl, hmem⟩
                  have hex2 : (∃ o : Oτ, (↑o.1 : WithBot (Fin L)) = ↑j ∧ o ∈ m₂.2.2) ↔
                      (⟨j, hj⟩ : Oτ) ∈ m₂.2.2 := by
                    constructor
                    · rintro ⟨o, ho, hmem⟩
                      exact (Subtype.ext (WithBot.coe_injective ho) : o = ⟨j, hj⟩) ▸ hmem
                    · intro hmem; exact ⟨⟨j, hj⟩, rfl, hmem⟩
                  rw [hpi, hpj, hIi, hLj]
                  simp only [hex1, hex2]
                  by_cases h1 : (⟨i, hi⟩ : Oτ) ∈ m₁.2.2 <;>
                  by_cases h2 : (⟨j, hj⟩ : Oτ) ∈ m₂.2.2 <;>
                  by_cases hlt : (↑j : WithBot (Fin L)) < ↑i <;>
                  simp [h1, h2, hlt]
                · have hej : Even (e j) := Nat.not_odd_iff_even.mp hj
                  have hpj : (zParity (↑j : WithBot (Fin L))).val = 0 := by
                    change ((e j : ZMod 2)).val = 0; rw [hej.natCast_zmod_two]; rfl
                  simp only [hpj, mul_zero, zero_mul, ite_self]
              · have hei : Even (e i) := Nat.not_odd_iff_even.mp hi
                have hpi : (zParity (↑i : WithBot (Fin L))).val = 0 := by
                  change ((e i : ZMod 2)).val = 0; rw [hei.natCast_zmod_two]; rfl
                simp only [hpi, zero_mul, ite_self]
        calc
          (∑ i : WithBot (Fin L), ∑ j : WithBot (Fin L),
              if j < i then (zParity i).val * (zParity j).val * I'.1 i * L'.1 j else 0)
            = ∑ i : WithBot (Fin L),
                (zParity i).val *
                  (if h : ∃ o : Oτ, (↑o.1 : WithBot (Fin L)) = i ∧ o ∈ m₁.2.2 then 1 else 0) *
                  (∑ j : WithBot (Fin L),
                    (zParity j).val *
                      (if h : ∃ o : Oτ, (↑o.1 : WithBot (Fin L)) = j ∧ o ∈ m₂.2.2 then 1 else 0) *
                      (if j < i then 1 else 0)) := by
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _
              exact hterm_eq i j
          _ = ∑ o₁ ∈ m₁.2.2, ∑ o₂ ∈ m₂.2.2, if o₂ < o₁ then 1 else 0 := by
              rw [hsum_odd m₁.2.2]
              apply Finset.sum_congr rfl; intro o₁ _
              rw [hsum_odd m₂.2.2]
              apply Finset.sum_congr rfl; intro o₂ _
              have : ((↑o₂.1 : WithBot (Fin L)) < ↑o₁.1) ↔ o₂ < o₁ := by
                simp [WithBot.coe_lt_coe]
              simp [this]
      -- Bijection between sigma Finset and filtered product Finset
      refine Finset.sum_bij (fun x _ => (fromIndex (Iadm x.1) x.2.1, fromIndex (Ladm x.1) x.2.2))
        ?_ ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_sigma.mp hx with ⟨_, hp⟩
        rw [Set.Finite.mem_toFinset] at hp
        rcases hp with ⟨hadd_m, ha_nz, hb_nz⟩
        let m₁ := fromIndex (Iadm x.1) x.2.1
        let m₂ := fromIndex (Ladm x.1) x.2.2
        have hle : x.1.1 ≤ K.1 := Finset.mem_Iic.mp x.1.2
        have hcancel : x.1.1 + (K.1 - x.1.1) = K.1 := add_tsub_cancel_of_le hle
        have hto1 : toIndex m₁ = Iadm x.1 := hto_from (Iadm x.1) x.2.1
        have hto2 : toIndex m₂ = Ladm x.1 := hto_from (Ladm x.1) x.2.2
        have hdeg1 : degreeτ m₁ = w := by
          have hg1 : g x.2.1 = w - Finsupp.weight zDegree x.1.1 :=
            (TauCeti.NovikovSeries.mem_gradeBy_iff.mp (a (Iadm x.1)).2)
              (TauCeti.NovikovSeries.mem_support.mpr ha_nz)
          rw [hdeg_weight m₁, show zBulkSignedExponent e m₁ = x.1.1 from congrArg Subtype.val hto1]
          change g x.2.1 + Finsupp.weight zDegree x.1.1 = w
          omega
        have hdeg2 : degreeτ m₂ = v := by
          have hg2 : g x.2.2 = v - Finsupp.weight zDegree (K.1 - x.1.1) :=
            (TauCeti.NovikovSeries.mem_gradeBy_iff.mp (b (Ladm x.1)).2)
              (TauCeti.NovikovSeries.mem_support.mpr hb_nz)
          rw [hdeg_weight m₂, show zBulkSignedExponent e m₂ = K.1 - x.1.1 from congrArg Subtype.val hto2]
          change g x.2.2 + Finsupp.weight zDegree (K.1 - x.1.1) = v
          omega
        have hE1 : energy m₁.1.2 < ((n + 1 : ℕ) : ℝ) := by
          have : energy x.2.1 + energy x.2.2 = energy m.1.2 := by rw [← map_add, hadd_m]
          change energy x.2.1 < _
          linarith [henergy_nonneg x.2.2]
        have hE2 : energy m₂.1.2 < ((n + 1 : ℕ) : ℝ) := by
          have : energy x.2.1 + energy x.2.2 = energy m.1.2 := by rw [← map_add, hadd_m]
          change energy x.2.2 < _
          linarith [henergy_nonneg x.2.1]
        have hdisj : Disjoint m₁.2.2 m₂.2.2 := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          simp only [m₁, m₂, fromIndex, Iadm, Ladm, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
          have hsum_i : x.1.1 (↑i.1 : WithBot (Fin L)) +
              (K.1 - x.1.1) (↑i.1 : WithBot (Fin L)) = K.1 (↑i.1 : WithBot (Fin L)) :=
            congrFun (congrArg DFunLike.coe hcancel) (↑i.1)
          have hle1 : K.1 (↑i.1 : WithBot (Fin L)) ≤ 1 :=
            K.2 (↑i.1) (by change (e i.1 : ZMod 2) = 1; exact i.2.natCast_zmod_two)
          omega
        have hsum_m : ((m₁.1.1 + m₂.1.1, m₁.1.2 + m₂.1.2), (m₁.2.1 + m₂.2.1, m₁.2.2 ∪ m₂.2.2)) = m := by
          apply Prod.ext
          · apply Prod.ext
            · have hb : x.1.1 ⊥ + (K.1 - x.1.1) ⊥ = K.1 ⊥ :=
                congrFun (congrArg DFunLike.coe hcancel) ⊥
              change x.1.1 ⊥ + (K.1 - x.1.1) ⊥ = m.1.1
              rw [hb]; exact hexp_bot m
            · exact hadd_m
          · apply Prod.ext
            · ext i
              have hi : x.1.1 (↑i.1 : WithBot (Fin L)) +
                  (K.1 - x.1.1) (↑i.1 : WithBot (Fin L)) = K.1 (↑i.1 : WithBot (Fin L)) :=
                congrFun (congrArg DFunLike.coe hcancel) (↑i.1)
              change x.1.1 (↑i.1) + (K.1 - x.1.1) (↑i.1) = m.2.1 i
              rw [hi]; exact hexp_even m i
            · ext i
              have hi : x.1.1 (↑i.1 : WithBot (Fin L)) +
                  (K.1 - x.1.1) (↑i.1 : WithBot (Fin L)) = K.1 (↑i.1 : WithBot (Fin L)) :=
                congrFun (congrArg DFunLike.coe hcancel) (↑i.1)
              have hKo : K.1 (↑i.1 : WithBot (Fin L)) = if i ∈ m.2.2 then 1 else 0 :=
                hexp_odd m i
              simp only [m₁, m₂, fromIndex, Iadm, Ladm, Finset.mem_union, Finset.mem_filter,
                Finset.mem_univ, true_and]
              by_cases him : i ∈ m.2.2
              · simp only [him, ↓reduceIte] at hKo ⊢
                rw [hKo] at hi
                exact ⟨fun _ => trivial, fun _ => by omega⟩
              · simp only [him, ↓reduceIte] at hKo ⊢
                rw [hKo] at hi
                exact ⟨fun h => by rcases h with h | h <;> omega, False.elim⟩
        have hDsum : (m₁.2.1.degree + m₁.2.2.card) + (m₂.2.1.degree + m₂.2.2.card) =
            m.2.1.degree + m.2.2.card := by
          have heqE : m₁.2.1 + m₂.2.1 = m.2.1 := congrArg (fun z => z.2.1) hsum_m
          have heqO : m₁.2.2 ∪ m₂.2.2 = m.2.2 := congrArg (fun z => z.2.2) hsum_m
          rw [← heqE, ← heqO, map_add Finsupp.degree, Finset.card_union_of_disjoint hdisj]
          omega
        have hD1 : m₁.2.1.degree + m₁.2.2.card < n + 1 := by omega
        have hD2 : m₂.2.1.degree + m₂.2.2.card < n + 1 := by omega
        simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset]
        refine ⟨⟨⟨⟨hdeg1, hE1, hD1⟩, ⟨hdeg2, hE2, hD2⟩⟩, hdisj, hsum_m⟩, ?_, ?_⟩
        · rw [hto1]; exact ha_nz
        · rw [hto2]; exact hb_nz
      · intro x₁ _ x₂ _ heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        have hI : x₁.1 = x₂.1 := by
          apply Subtype.ext
          have := congrArg (fun z => (toIndex z).1) h1
          simpa [hto_from, Iadm] using this
        have hp1 : x₁.2.1 = x₂.2.1 := congrArg (fun z => z.1.2) h1
        have hp2 : x₁.2.2 = x₂.2.2 := congrArg (fun z => z.1.2) h2
        exact Sigma.ext hI (heq_of_eq (Prod.ext hp1 hp2))
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset] at hq
        rcases hq with ⟨⟨_, hd, hsum_m⟩, ha_nz, hb_nz⟩
        have hexp_add : zBulkSignedExponent e q.1 + zBulkSignedExponent e q.2 = K.1 := by
          ext j
          rw [Finsupp.add_apply]
          cases j with
          | bot =>
            rw [hexp_bot, hexp_bot]
            change q.1.1.1 + q.2.1.1 = zBulkSignedExponent e m ⊥
            rw [hexp_bot]
            exact congrArg (fun z => z.1.1) hsum_m
          | coe i =>
            by_cases he : Even (e i)
            · rw [hexp_even q.1 ⟨i, he⟩, hexp_even q.2 ⟨i, he⟩]
              change q.1.2.1 ⟨i, he⟩ + q.2.2.1 ⟨i, he⟩ = zBulkSignedExponent e m (↑i)
              rw [hexp_even m ⟨i, he⟩]
              exact congrFun (congrArg (fun z => DFunLike.coe z.2.1) hsum_m) ⟨i, he⟩
            · have ho : Odd (e i) := Nat.not_even_iff_odd.mp he
              rw [hexp_odd q.1 ⟨i, ho⟩, hexp_odd q.2 ⟨i, ho⟩]
              change (if (⟨i, ho⟩ : Oτ) ∈ q.1.2.2 then 1 else 0) +
                  (if (⟨i, ho⟩ : Oτ) ∈ q.2.2.2 then 1 else 0) = zBulkSignedExponent e m (↑i)
              rw [hexp_odd m ⟨i, ho⟩]
              have hU : q.1.2.2 ∪ q.2.2.2 = m.2.2 := congrArg (fun z => z.2.2) hsum_m
              simp only [← hU, Finset.mem_union]
              by_cases h1 : (⟨i, ho⟩ : Oτ) ∈ q.1.2.2
              · have h2 : (⟨i, ho⟩ : Oτ) ∉ q.2.2.2 := Finset.disjoint_left.mp hd h1
                simp [h1, h2]
              · by_cases h2 : (⟨i, ho⟩ : Oτ) ∈ q.2.2.2 <;> simp [h1, h2]
        have hle : zBulkSignedExponent e q.1 ≤ K.1 := by
          rw [← hexp_add]; exact le_self_add
        let I : {x // x ∈ Finset.Iic K.1} := ⟨zBulkSignedExponent e q.1, Finset.mem_Iic.mpr hle⟩
        have hIadm_eq : Iadm I = toIndex q.1 := Subtype.ext rfl
        have hLadm_eq : Ladm I = toIndex q.2 := by
          apply Subtype.ext
          change K.1 - zBulkSignedExponent e q.1 = zBulkSignedExponent e q.2
          rw [← hexp_add, add_tsub_cancel_left]
        refine ⟨⟨I, (q.1.1.2, q.2.1.2)⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma]
          refine ⟨Finset.mem_attach _ _, ?_⟩
          rw [Set.Finite.mem_toFinset, hIadm_eq, hLadm_eq]
          exact ⟨congrArg (fun z => z.1.2) hsum_m, ha_nz, hb_nz⟩
        · rw [hIadm_eq, hLadm_eq, hfrom_to q.1, hfrom_to q.2]
      · intro x hx
        rcases Finset.mem_sigma.mp hx with ⟨_, hp⟩
        rw [Set.Finite.mem_toFinset] at hp
        rcases hp with ⟨hadd_m, _, _⟩
        let m₁ := fromIndex (Iadm x.1) x.2.1
        let m₂ := fromIndex (Ladm x.1) x.2.2
        have hle : x.1.1 ≤ K.1 := Finset.mem_Iic.mp x.1.2
        have hcancel : x.1.1 + (K.1 - x.1.1) = K.1 := add_tsub_cancel_of_le hle
        have hto1 : toIndex m₁ = Iadm x.1 := hto_from (Iadm x.1) x.2.1
        have hto2 : toIndex m₂ = Ladm x.1 := hto_from (Ladm x.1) x.2.2
        have hdisj : Disjoint m₁.2.2 m₂.2.2 := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          simp only [m₁, m₂, fromIndex, Iadm, Ladm, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
          have hsum_i : x.1.1 (↑i.1 : WithBot (Fin L)) +
              (K.1 - x.1.1) (↑i.1 : WithBot (Fin L)) = K.1 (↑i.1 : WithBot (Fin L)) :=
            congrFun (congrArg DFunLike.coe hcancel) (↑i.1)
          have hle1 : K.1 (↑i.1 : WithBot (Fin L)) ≤ 1 :=
            K.2 (↑i.1) (by change (e i.1 : ZMod 2) = 1; exact i.2.natCast_zmod_two)
          omega
        have hsum_m : ((m₁.1.1 + m₂.1.1, m₁.1.2 + m₂.1.2), (m₁.2.1 + m₂.2.1, m₁.2.2 ∪ m₂.2.2)) = m := by
          apply Prod.ext
          · apply Prod.ext
            · have hb : x.1.1 ⊥ + (K.1 - x.1.1) ⊥ = K.1 ⊥ :=
                congrFun (congrArg DFunLike.coe hcancel) ⊥
              change x.1.1 ⊥ + (K.1 - x.1.1) ⊥ = m.1.1
              rw [hb]; exact hexp_bot m
            · exact hadd_m
          · apply Prod.ext
            · ext i
              have hi : x.1.1 (↑i.1 : WithBot (Fin L)) +
                  (K.1 - x.1.1) (↑i.1 : WithBot (Fin L)) = K.1 (↑i.1 : WithBot (Fin L)) :=
                congrFun (congrArg DFunLike.coe hcancel) (↑i.1)
              change x.1.1 (↑i.1) + (K.1 - x.1.1) (↑i.1) = m.2.1 i
              rw [hi]; exact hexp_even m i
            · ext i
              have hi : x.1.1 (↑i.1 : WithBot (Fin L)) +
                  (K.1 - x.1.1) (↑i.1 : WithBot (Fin L)) = K.1 (↑i.1 : WithBot (Fin L)) :=
                congrFun (congrArg DFunLike.coe hcancel) (↑i.1)
              have hKo : K.1 (↑i.1 : WithBot (Fin L)) = if i ∈ m.2.2 then 1 else 0 :=
                hexp_odd m i
              simp only [m₁, m₂, fromIndex, Iadm, Ladm, Finset.mem_union, Finset.mem_filter,
                Finset.mem_univ, true_and]
              by_cases him : i ∈ m.2.2
              · simp only [him, ↓reduceIte] at hKo ⊢
                rw [hKo] at hi
                exact ⟨fun _ => trivial, fun _ => by omega⟩
              · simp only [him, ↓reduceIte] at hKo ⊢
                rw [hKo] at hi
                exact ⟨fun h => by rcases h with h | h <;> omega, False.elim⟩
        have hboth : Disjoint m₁.2.2 m₂.2.2 ∧
            ((m₁.1.1 + m₂.1.1, m₁.1.2 + m₂.1.2), (m₁.2.1 + m₂.2.1, m₁.2.2 ∪ m₂.2.2)) = m :=
          ⟨hdisj, hsum_m⟩
        change _ = if h : Disjoint m₁.2.2 m₂.2.2 ∧
            ((m₁.1.1 + m₂.1.1, m₁.1.2 + m₂.1.2), (m₁.2.1 + m₂.2.1, m₁.2.2 ∪ m₂.2.2)) = m then
          ((Set.powersetCard.permOfDisjoint
            (s := (⟨m₁.2.2, rfl⟩ : Set.powersetCard Oτ m₁.2.2.card))
            (t := (⟨m₂.2.2, rfl⟩ : Set.powersetCard Oτ m₂.2.2.card)) h.1).sign : ℂ) *
            ((a (toIndex m₁)).1.1.coeff m₁.1.2 * (b (toIndex m₂)).1.1.coeff m₂.1.2)
        else 0
        simp only [hboth]
        rw [hto1, hto2]
        exact congrArg (· * ((a (Iadm x.1)).1.1.coeff x.2.1 * (b (Ladm x.1)).1.1.coeff x.2.2))
          (hsign_eq (Iadm x.1) (Ladm x.1) m₁ m₂
            (congrArg Subtype.val hto1).symm (congrArg Subtype.val hto2).symm hdisj)
    · have hnsurv : m ∉ SurvU (w + v) n := fun h => hdeg h.1
      simp only [hnsurv, ↓reduceIte, zero_sub, neg_eq_zero]
      have hprod_mem : (trunc w n a).1 * (trunc v n b).1 ∈ Udeg (w + v) :=
        mulU w v (trunc w n a) (trunc v n b)
      refine Submodule.span_induction (p := fun y _ => uBasis.repr y m = 0) ?_ (by simp)
        (fun _ _ _ _ h1 h2 => by simp [h1, h2]) (fun c _ _ h1 => by simp [h1]) hprod_mem
      rintro _ ⟨m', hm', rfl⟩
      rw [uBasis.repr_self, Finsupp.single_apply]
      simp [show m' ≠ m from fun heq => hdeg (heq ▸ hm')]
  -- Prove eAdd preserves *
  have heAdd_of : ∀ (u : ℤ) (c : F.2.2.2.1 u),
      eAdd (DirectSum.of F.2.2.2.1 u c) =
        DirectSum.of (fun w => ↥((dataU.quotientTower w).lim)) u (toLim u c) := fun u c =>
    DirectSum.map_of (fun w => (eComp w).toAddMonoidHom) u c
  have heAdd_mul : ∀ x y : DirectSum ℤ family, eAdd (x * y) = eAdd x * eAdd y := by
    intro x y
    induction x using DirectSum.induction_on with
    | zero => simp
    | of w a =>
      induction y using DirectSum.induction_on with
      | zero => simp
      | of v b =>
        rw [DirectSum.of_mul_of, hGRing_mul]
        erw [heAdd_of, heAdd_of, heAdd_of]
        rw [DirectSum.of_mul_of]
        exact congrArg (DirectSum.of _ (w + v)) (htoLim_mul w v a b)
      | add y₁ y₂ ih₁ ih₂ => simp only [mul_add, map_add, ih₁, ih₂]
    | add x₁ x₂ ih₁ ih₂ => simp only [add_mul, map_add, ih₁, ih₂]
  let equiv : series ≃+* degreewiseBulkCoordinateCompletion dataU :=
    { toEquiv := eAdd.toEquiv
      map_mul' := heAdd_mul
      map_add' := map_add eAdd }
  refine ⟨equiv, fun m x => ?_⟩
  let n₀ := max (Nat.floor (energy m.1.2)) (m.2.1.degree + m.2.2.card)
  refine ⟨n₀, fun n hn a ha => ?_⟩
  have hE : energy m.1.2 < ((n + 1 : ℕ) : ℝ) := by
    have hlt := Nat.lt_floor_add_one (energy m.1.2)
    have hle : (Nat.floor (energy m.1.2) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) hn
    push_cast; linarith
  have hD : m.2.1.degree + m.2.2.card < n + 1 :=
    Nat.lt_succ_of_le (le_trans (le_max_right _ _) hn)
  have hcomp : degreewiseCompletionComponent dataU (equiv x) (degreeτ m) =
      toLim (degreeτ m) ((show DirectSum ℤ family from x) (degreeτ m)) := rfl
  rw [hcomp, htoLim_limπ] at ha
  have hdiff : (trunc (degreeτ m) n ((show DirectSum ℤ family from x) (degreeτ m))).1 - a.1 ∈ IU n :=
    (TauCeti.ModuleTower.quotientsπ_eq_quotientsπ_iff (KU (degreeτ m))
      (dataU.kernel_antitone (degreeτ m))).mp ha
  have hzero := (hIU_iff n _).mp hdiff m hE hD
  have hsurv : m ∈ SurvU (degreeτ m) n := ⟨rfl, hE, hD⟩
  rw [map_sub, Finsupp.sub_apply, htrunc_repr] at hzero
  simp only [hsurv, ↓reduceIte, sub_eq_zero] at hzero
  rw [zBulkSignedNovikovCoefficient_apply]
  exact hzero.symm

end HodgeAtoms

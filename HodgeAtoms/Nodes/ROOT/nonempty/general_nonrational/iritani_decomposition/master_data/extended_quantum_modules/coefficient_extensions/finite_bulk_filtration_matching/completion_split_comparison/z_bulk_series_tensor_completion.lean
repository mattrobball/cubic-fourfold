module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.completion_split_comparison.z_bulk_series_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.RingTheory.MvPolynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.completion_split_comparison.super_tensor_finite_setup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.completion_split_comparison.z_bulk_signed_novikov_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.completion_split_comparison.z_bulk_signed_exponent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.z_bulk_series_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.quotient_components_and_products_public.quotient_components_and_products
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.energy_completion_and_character_derivation.character_derivation_public.finiteDegreeSubalgebra
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.RingTheory.NovikovSeries.Grading

public section

open scoped Classical DirectSum TensorProduct

namespace HodgeAtoms

universe u v

/-- The filtration on a graded algebra yields a tower with compatible
quotient-component products and scalars. -/
theorem quotientComponentProductData_nonempty
    {R : Type v} {P : Type u} [CommRing R] [Ring P] [Algebra R P]
    (G : ℤ → Submodule R P) (J : ℕ → Ideal P)
    (hInt : DirectSum.IsInternal G)
    (hone : (1 : P) ∈ G 0)
    (hmul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v))
    (hscalar : ∀ r : R, algebraMap R P r ∈ G 0)
    (hdesc : ∀ n, J (n + 1) ≤ J n)
    (htwo : ∀ n, (J n).IsTwoSided)
    (hhom : ∀ n (x : P), x ∈ J n → ∀ w,
      (((DirectSum.component R ℤ (fun u => ↥(G u)) w)
        ((LinearEquiv.ofBijective (DirectSum.coeLinearMap G) hInt).symm x) : G w) : P) ∈ J n) :
    Nonempty (QuotientComponentProductData G
      (fun w n => ((J n).restrictScalars R).comap (G w).subtype) J hscalar hmul) := by
  obtain ⟨tr, pr, sc, htr, hpr, hsc, hAssoc, hLeft, hRight, hScalar, hCentral,
    hScalarL, hScalarR, hTransP, hTransS, hTransC, _⟩ :=
    quotient_components_and_products G hInt hone hmul J hdesc htwo hhom
  exact ⟨{
    internal := hInt
    one_mem := hone
    kernel_iff := fun _ _ _ => Iff.rfl
    descending := hdesc
    twoSided := htwo
    homogeneous := by
      let _ : GradedAlgebra G :=
        { toDecomposition := hInt.chooseDecomposition
          one_mem := hone
          mul_mem := fun {u v} _ _ hu hv => hmul u v ⟨_, hu⟩ ⟨_, hv⟩ }
      change ∀ n, Ideal.IsHomogeneous G (J n)
      intro n
      rw [Ideal.isHomogeneous_iff_forall_subset]
      intro w x hx
      have hdecomp : DirectSum.decompose G x =
          (LinearEquiv.ofBijective (DirectSum.coeLinearMap G) hInt).symm x := by
        apply hInt.injective
        exact ((DirectSum.decompose G).symm_apply_apply x).trans
          ((LinearEquiv.ofBijective (DirectSum.coeLinearMap G) hInt).apply_symm_apply x).symm
      change ((DirectSum.decompose G x w : G w) : P) ∈ J n
      rw [hdecomp]
      exact hhom n x hx w
    transition := tr
    product := pr
    scalar := sc
    transition_mk := htr
    product_mk := hpr
    scalar_mk := hsc
    product_assoc := hAssoc
    left_unit := hLeft
    right_unit := hRight
    scalar_mul := hScalar
    scalar_central := hCentral
    scalar_action_left := hScalarL
    scalar_action_right := hScalarR
    transition_product := hTransP
    transition_scalar := hTransS
    transition_comp := hTransC }⟩

/-- The finite-coordinate tensor algebra has the quotient data and signed-series
identification for the joint energy and total bulk-degree filtration. -/
@[blueprint "novikov_bulk_source_completion"]
theorem zBulkSeriesTensorCompletion
    {M : Type} [AddCommMonoid M]
    (g : M →+ ℤ) (energy : M →+ ℝ) (henergy : ∀ β, 0 ≤ energy β)
    (henergyFin : ∀ B : ℝ, {β | energy β < B}.Finite)
    (L : ℕ) (e : Fin L → ℕ)
    (grading : GradedAlgebra (fun w : ℤ =>
      (TauCeti.NovikovSeries.gradeBy ℂ energy g w).comap
        (ESeries.finiteDegreeSubalgebra (R := ℂ) g energy).val.toLinearMap))
    (even : ∀ w : ℤ, Odd w →
      (TauCeti.NovikovSeries.gradeBy ℂ energy g w).comap
        (ESeries.finiteDegreeSubalgebra (R := ℂ) g energy).val.toLinearMap = ⊥)
    (parity : ∀ i : Fin L, ((2 - (e i : ℤ) : ℤ) : ZMod 2) = (e i : ZMod 2))
    (admissible :
      ∀ m : (ℕ × M) × (({i : Fin L // Even (e i)} →₀ ℕ) × Finset {i : Fin L // Odd (e i)}),
        ∀ i : WithBot (Fin L),
        Option.elim i 0 (fun k => (e k : ZMod 2)) = 1 →
          zBulkSignedExponent e m i ≤ 1) :
    let R := ESeries.finiteDegreeSubalgebra (R := ℂ) g energy
    let pieces : ℤ → Submodule ℂ R :=
      fun w => (TauCeti.NovikovSeries.gradeBy ℂ energy g w).comap R.val.toLinearMap
    let τDegree : Fin L → ℤ := fun i => 2 - (e i : ℤ)
    let τParity : Fin L → ZMod 2 := fun i => (e i : ZMod 2)
    letI := grading
    let series := (zBulkSeriesRing (R := R) pieces τDegree τParity even parity).1.1
    let RzM := Polynomial ℂ ⊗[ℂ] AddMonoidAlgebra ℂ M
    let Eτ := {i : Fin L // Even (e i)}
    let Oτ := {i : Fin L // Odd (e i)}
    let Pτ := MvPolynomial Eτ ℂ ⊗[ℂ] ExteriorAlgebra ℂ (Oτ →₀ ℂ)
    letI : Ring RzM := Algebra.TensorProduct.instRing
    letI : Algebra ℂ RzM := Algebra.TensorProduct.instAlgebra
    letI : Ring Pτ := Algebra.TensorProduct.instRing
    letI : Algebra ℂ Pτ := Algebra.TensorProduct.instAlgebra
    let U := RzM ⊗[ℂ] Pτ
    letI : Ring U := Algebra.TensorProduct.instRing
    letI : Algebra ℂ U := Algebra.TensorProduct.instAlgebra
    let Index := (ℕ × M) × ((Eτ →₀ ℕ) × Finset Oτ)
    let basis : Module.Basis Index ℂ U := ((Polynomial.basisMonomials ℂ).tensorProduct (AddMonoidAlgebra.basis M ℂ)).tensorProduct
      ((MvPolynomial.basisMonomials Eτ ℂ).tensorProduct
        (Finsupp.basisSingleOne (R := ℂ) (ι := Oτ)).ExteriorAlgebra)
    let degree (m : Index) :=
      2 * (m.1.1 : ℤ) + g m.1.2 + (CountableSuperPolynomialAlgebra.monomialBidegree e m.2).1
    let GU (w : ℤ) : Submodule ℂ U := Submodule.span ℂ (basis '' {m | degree m = w})
    let H : Ideal U := Ideal.span (Set.range fun i => (1 : RzM) ⊗ₜ[ℂ] natBulkGenerator ℂ e i)
    let IU (k : ℕ) : Ideal U :=
      Ideal.span (basis '' {m | ((k + 1 : ℕ) : ℝ) ≤ energy m.1.2}) ⊔ H ^ (k + 1)
    let KU (w : ℤ) (n : ℕ) : Submodule ℂ (GU w) :=
      ((IU n).restrictScalars ℂ).comap (GU w).subtype
    let coeff (m : Index) (x : series) :=
      (zBulkSeriesCoefficient (R := R) pieces τDegree τParity even parity
        (degree m) (zBulkSignedExponent e m) (admissible m) x).1.coeff m.1.2
    ∃ (scalarU : ∀ a : ℂ, algebraMap ℂ U a ∈ GU 0)
      (mulU : ∀ w v (x : GU w) (y : GU v), (x : U) * y ∈ GU (w + v))
      (qU : QuotientComponentProductData (R := ℂ) (P := U) GU KU IU scalarU mulU)
      (equiv : series ≃+* degreewiseBulkCoordinateCompletion qU),
      (∀ n (x : U), x ∈ IU n ↔
        ∀ m, energy m.1.2 < ((n + 1 : ℕ) : ℝ) →
          m.2.1.degree + m.2.2.card < n + 1 → basis.repr x m = 0) ∧
      (∀ w n x, ∃ s : Finset Index,
        (∀ m, m ∈ s ↔ degree m = w ∧ energy m.1.2 < ((n + 1 : ℕ) : ℝ) ∧
          m.2.1.degree + m.2.2.card < n + 1) ∧
        ∃ a : GU w, a.val = ∑ m ∈ s, coeff m x • basis m ∧
          (qU.quotientTower w).limπ n (degreewiseCompletionComponent qU (equiv x) w) =
            TauCeti.ModuleTower.quotientsπ (KU w) (qU.kernel_antitone w) n a) := by
  classical
  intro R pieces τDegree τParity series RzM Eτ Oτ Pτ U Index basis degree GU H IU KU
    coeff
  let _ : Ring RzM := Algebra.TensorProduct.instRing
  let _ : Algebra ℂ RzM := Algebra.TensorProduct.instAlgebra
  let _ : Ring Pτ := Algebra.TensorProduct.instRing
  let _ : Algebra ℂ Pτ := Algebra.TensorProduct.instAlgebra
  let _ : Ring U := Algebra.TensorProduct.instRing
  let _ : Algebra ℂ U := Algebra.TensorProduct.instAlgebra
  obtain ⟨hInt, hgraded, hdesc, htwo, hhom, hcutoff, _, hbasisOne,
    hbasisMulDisjoint, hbasisMulOverlap⟩ :=
    superTensorFiniteSetup_fin (R := ℂ) g energy henergy L e
  letI : SetLike.GradedMonoid GU := hgraded
  have hone : (1 : U) ∈ GU 0 := SetLike.GradedOne.one_mem
  have mulU : ∀ w v (x : GU w) (y : GU v), (x : U) * y ∈ GU (w + v) :=
    fun _ _ x y => SetLike.GradedMul.mul_mem x.2 y.2
  have scalarU (a : ℂ) : algebraMap ℂ U a ∈ GU 0 := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ a hone
  have hhom_expanded : ∀ n (x : U), x ∈ IU n → ∀ w,
      (((DirectSum.component ℂ ℤ (fun u => ↥(GU u)) w)
        ((LinearEquiv.ofBijective (DirectSum.coeLinearMap GU) hInt).symm x) : GU w) : U) ∈
        IU n := by
    intro n x hx w
    letI : DirectSum.Decomposition GU := hInt.chooseDecomposition
    have hdecomp : DirectSum.decompose GU x =
        (LinearEquiv.ofBijective (DirectSum.coeLinearMap GU) hInt).symm x := by
      apply hInt.injective
      exact ((DirectSum.decompose GU).symm_apply_apply x).trans
        ((LinearEquiv.ofBijective (DirectSum.coeLinearMap GU) hInt).apply_symm_apply x).symm
    have hcoord : ((DirectSum.component ℂ ℤ (fun u => ↥(GU u)) w)
        ((LinearEquiv.ofBijective (DirectSum.coeLinearMap GU) hInt).symm x) : GU w) =
        DirectSum.decompose GU x w :=
      congrArg (fun z : ⨁ u, GU u => z w) hdecomp.symm
    rw [hcoord]
    exact hhom hInt n w hx
  obtain ⟨qU⟩ := quotientComponentProductData_nonempty
    GU IU hInt hone mulU scalarU hdesc htwo hhom_expanded
  obtain ⟨equiv, hcoeff⟩ :=
    zBulkSeriesCompletionEquiv_fin g energy henergy henergyFin L e grading even parity
      admissible
      basis hbasisOne hbasisMulDisjoint hbasisMulOverlap
      IU hcutoff GU rfl scalarU mulU qU
  refine ⟨scalarU, mulU, qU, equiv, hcutoff, ?_⟩
  let visible (n : ℕ) (m : Index) :=
    energy m.1.2 < ((n + 1 : ℕ) : ℝ) ∧ m.2.1.degree + m.2.2.card < n + 1
  have hfinite (w : ℤ) (n : ℕ) : {m : Index | degree m = w ∧ visible n m}.Finite := by
    let survive : Set Index := {m | degree m = w ∧ visible n m}
    -- In a fixed total degree, the curve class and bulk label determine the power of z.
    let forgetZ (m : Index) := (m.1.2, m.2)
    have hforgetZ : Set.InjOn forgetZ survive := by
      intro m hm m' hm' heq
      have hcurve : m.1.2 = m'.1.2 := congrArg Prod.fst heq
      have hbulk : m.2 = m'.2 := congrArg (fun p : M × ((Eτ →₀ ℕ) × Finset Oτ) => p.2) heq
      have hd : degree m = w := hm.1
      have hd' : degree m' = w := hm'.1
      dsimp only [degree] at hd hd'
      rw [hcurve, hbulk] at hd
      have hz := add_right_cancel (add_right_cancel (hd.trans hd'.symm))
      have hpower := mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hz
      exact Prod.ext (Prod.ext (Int.ofNat.inj hpower) hcurve) hbulk
    have himage : forgetZ '' survive ⊆
        {β : M | energy β < ((n + 1 : ℕ) : ℝ)} ×ˢ
          ({v : Eτ →₀ ℕ | v.degree < n + 1} ×ˢ (Set.univ : Set (Finset Oτ))) := by
      rintro _ ⟨m, hm, rfl⟩
      exact ⟨hm.2.1, (Nat.le_add_right _ _).trans_lt hm.2.2, Set.mem_univ _⟩
    exact Set.Finite.of_finite_image
        (((henergyFin _).prod ((Finsupp.finite_of_degree_lt _).prod (Set.toFinite _))).subset
          himage) hforgetZ

  -- Work with a general graded basis and quotient tower for the truncation argument.
  have hexact {I V : Type} [Ring V] [Algebra ℂ V]
      (B : Module.Basis I ℂ V) (d : I → ℤ) (J : ℕ → Ideal V) (keep : ℕ → I → Prop)
      (hfinite : ∀ w n, {m | d m = w ∧ keep n m}.Finite)
      (hJ : ∀ n v, v ∈ J n ↔ ∀ m, keep n m → B.repr v m = 0) :
      let G (w : ℤ) := Submodule.span ℂ (B '' {m | d m = w})
      let K (w : ℤ) (n : ℕ) := ((J n).restrictScalars ℂ).comap (G w).subtype
      ∀ (scalar : ∀ a : ℂ, algebraMap ℂ V a ∈ G 0)
        (mul : ∀ w v (x : G w) (y : G v), (x : V) * y ∈ G (w + v))
        (q : QuotientComponentProductData G K J scalar mul)
        (z : ∀ w, (q.quotientTower w).lim) (c : I → ℂ),
        (∀ m, ∃ n₀, ∀ k ≥ n₀, ∀ b : G (d m),
          (q.quotientTower (d m)).limπ k (z (d m)) =
            TauCeti.ModuleTower.quotientsπ (K (d m)) (q.kernel_antitone (d m)) k b →
          B.repr b.1 m = c m) →
        ∀ w n, ∃ s : Finset I, (∀ m, m ∈ s ↔ d m = w ∧ keep n m) ∧
          ∃ a : G w, a.val = ∑ m ∈ s, c m • B m ∧
            (q.quotientTower w).limπ n (z w) =
              TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) n a := by
    intro G K scalar mul q z c hread w n
    let s := (hfinite w n).toFinset
    have hs (m : I) : m ∈ s ↔ d m = w ∧ keep n m :=
      (hfinite w n).mem_toFinset
    let a : G w := ⟨∑ m ∈ s, c m • B m,
      Submodule.sum_mem _ fun m hm =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, ((hs m).mp hm).1, rfl⟩)⟩
    refine ⟨s, hs, a, rfl, ?_⟩

    -- Read all visible coefficients in one representative at a common later level.
    choose threshold hthreshold using hread
    let k := max n (s.sup threshold)
    have hnk : n ≤ k := le_max_left _ _
    let y := z w
    obtain ⟨b, hb⟩ := TauCeti.ModuleTower.quotientsπ_surjective (K w)
      (q.kernel_antitone w) k ((q.quotientTower w).limπ k y)
    have hbcoeff (m : I) (hm : m ∈ s) : B.repr b.1 m = c m := by
      have hmk : threshold m ≤ k :=
        (Finset.le_sup (f := threshold) hm).trans (le_max_right _ _)
      have hd := ((hs m).mp hm).1
      have hstage := hthreshold m k hmk
      rw [hd] at hstage
      exact hstage b hb.symm
    have hacoeff (m : I) : B.repr a.1 m = if m ∈ s then c m else 0 := by
      change B.repr (∑ i ∈ s, c i • B i) m = _
      simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply,
        B.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' s m (fun i => c i)]
    have hclass : TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) n b =
        TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) n a := by
      apply (TauCeti.ModuleTower.quotientsπ_eq_quotientsπ_iff _ _).2
      change b.1 - a.1 ∈ J n
      refine (hJ n _).2 fun m hmKeep => ?_
      rw [map_sub, Finsupp.sub_apply, sub_eq_zero, hacoeff]
      by_cases hd : d m = w
      · have hm := (hs m).2 ⟨hd, hmKeep⟩
        rw [ite_eq_left hm]
        exact hbcoeff m hm
      · have hm : m ∉ s := fun hm => hd ((hs m).1 hm).1
        have hbzero : B.repr b.1 m = 0 := by
          have hsupport := B.mem_span_image.mp b.2
          exact Finsupp.notMem_support_iff.mp fun hm => hd (hsupport hm)
        rw [ite_eq_right hm, hbzero]
    let transition := (q.quotientTower w).transitionOfLE hnk
    have hdown : (q.quotientTower w).limπ n y =
        transition ((q.quotientTower w).limπ k y) :=
      (LinearMap.congr_fun ((q.quotientTower w).transitionOfLE_comp_limπ hnk) y).symm
    have hstep : transition ((q.quotientTower w).limπ k y) =
        transition (TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) k b) :=
      congrArg transition hb.symm
    have htransition : transition (TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) k b) =
        TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) n b :=
      TauCeti.ModuleTower.transitionOfLE_quotientsπ (K w) (q.kernel_antitone w) hnk b
    exact hdown.trans (hstep.trans (htransition.trans hclass))
  have hvisible (n : ℕ) (u : U) :
      u ∈ IU n ↔ ∀ m, visible n m → basis.repr u m = 0 := by
    simpa only [visible, and_imp] using hcutoff n u
  let _ : GradedAlgebra pieces := grading
  let rawEven : Eτ ↪ WithBot (Fin L) :=
    ⟨fun i => i.1, fun _ _ h => Subtype.ext (WithBot.coe_injective h)⟩
  let rawExponent (m : Index) : WithBot (Fin L) →₀ ℕ :=
    Finsupp.single ⊥ m.1.1 + m.2.1.embDomain rawEven +
      ∑ i ∈ m.2.2, Finsupp.single (↑i.1 : WithBot (Fin L)) 1
  have hExponent (m : Index) : zBulkSignedExponent e m = rawExponent m := by
    simpa only [rawExponent, rawEven] using zBulkSignedExponent_def e m
  have hRaw (m : Index) : ∀ i : WithBot (Fin L),
      Option.elim i 0 τParity = 1 → rawExponent m i ≤ 1 := by
    rw [← hExponent m]
    exact admissible m
  let rawCoeff (m : Index) (x : series) :=
    (zBulkSeriesCoefficient (R := R) pieces τDegree τParity even parity
      (degree m) (rawExponent m) (hRaw m) x).1.coeff m.1.2
  have hReadCongr (m : Index) (x : series) (I J : WithBot (Fin L) →₀ ℕ)
      (h : I = J)
      (hI : ∀ i : WithBot (Fin L), Option.elim i 0 τParity = 1 → I i ≤ 1)
      (hJ : ∀ i : WithBot (Fin L), Option.elim i 0 τParity = 1 → J i ≤ 1) :
      (zBulkSeriesCoefficient (R := R) pieces τDegree τParity even parity
        (degree m) I hI x).1.coeff m.1.2 =
      (zBulkSeriesCoefficient (R := R) pieces τDegree τParity even parity
        (degree m) J hJ x).1.coeff m.1.2 := by
    subst J
    rfl
  have hCoeffEq (m : Index) (x : series) : coeff m x = rawCoeff m x :=
    hReadCongr m x _ _ (hExponent m) (admissible m) (hRaw m)
  intro w n x
  obtain ⟨s, hs, a, ha, hp⟩ := hexact basis degree IU visible hfinite hvisible scalarU mulU qU
    (degreewiseCompletionComponent qU (equiv x)) (fun m => rawCoeff m x)
    (fun m => by
      obtain ⟨n₀, hn₀⟩ := hcoeff m x
      refine ⟨n₀, fun n hn b hb => ?_⟩
      have hb2 := hn₀ n hn b hb
      rw [zBulkSignedNovikovCoefficient_apply] at hb2
      rw [hb2]
      exact hReadCongr m x _ _ (hExponent m) (admissible m) (hRaw m)) w n
  refine ⟨s, hs, a, ?_, hp⟩
  rw [ha]
  exact Finset.sum_congr rfl (fun m _ => congrArg (fun c : ℂ => c • basis m) (hCoeffEq m x).symm)

end HodgeAtoms

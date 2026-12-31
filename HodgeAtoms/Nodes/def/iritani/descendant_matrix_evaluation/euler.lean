module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation
public import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation.api
public import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.cone_existence
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_basis_one
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.m_divisor_ordinary.divisor_of_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.connection_convolution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.column_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.right_convolution_sign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.right_bulk_sign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.cross_exponent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Algebra.Module.Injective
public import Mathlib.GroupTheory.Divisible
public import Mathlib.Algebra.Group.Subgroup.Finsupp
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.low_loop_powers
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation.euler_conv

public noncomputable section

open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped Classical MonObj DirectSum TensorProduct

namespace HodgeAtoms

/-- The matrix of the descendant fundamental solution satisfies the Euler equation. Let `ξ` be a
degree two class whose pairing with a curve class is the energy of its exponent. Then the energy
plus the total bulk degree multiplies the coefficients of the matrix `M` as `z⁻¹` times
`M (cup ξ + Q) - (cup ξ) M`, where `Q` is constant in `z` and has the coefficients of `z⁻¹` in `M`
multiplied by the same weight. -/
theorem isDescendantMatrixEvaluation_euler
    {J K Λ : Type} [Fintype J] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (degree : K → ℤ) (p : K → ZMod 2) (hp : ∀ k, (degree k : ZMod 2) = p k)
    (D : AddSubmonoid Λ) (energy : D →+ ℝ) (hpos : ∀ x : D, x ≠ 0 → 0 < energy x)
    (hfin : ∀ B : ℝ, {x : D | energy x < B}.Finite)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (hexpD : ∀ d, (exponent d).1 ∈ D) (hexp : ∀ x : Λ, {d | (exponent d).1 = x}.Finite)
    (hexpAdd : ∀ d d', exponent (d + d') = exponent d + exponent d')
    (h00 : exponent 0 = 0) (h0 : ∀ d, (exponent d).1 = 0 → d = 0)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (hcharAdd : ∀ d d', character (d + d') = character d * character d')
    (hchar0 : character 0 = 1)
    (u : J → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
      D energy)
    (hu : ∀ a k, k ≤ 0 → (((u a).coeff 0).coeff 0).coeff k = 0)
    (hpar : ∀ a, ∃ (q : ℕ) (x : _), b a = DirectSum.of _ q x ∧
      ∀ d m, ((u a).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = (q : ZMod 2))
    (M : Matrix J J (TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p
        (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
          (LaurentSeries (LaurentPolynomial ℂ))))
      D energy)) :
    IsDescendantMatrixEvaluation Y b degree p D energy exponent character u M →
    letI : AlgebraicGeometry.IsIntegral Y.over.left := Y.isIntegral
    letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
    letI : IsProjective Y.over.hom := Y.projective
    letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    letI : SecondCountableTopology (ComplexPoint Y.over) := ComplexPoint.secondCountableTopology Y.over
    let chow := (cycleClass (X := Y.over.left) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup Y.over.left ≤ cyclesOfDimension Y.over.left 1 from
        fun _ hZ => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))
    let rationalize := (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom
    let cl := (projectiveCycleClass Y.over 1).toAddMonoidHom.comp (rationalize.comp chow)
    let mk := QuotientAddGroup.mk' (⨅ L, (oneCyclePairing Y.over.hom L).ker)
    ∀ ξ : (TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2,
    (∀ (β : oneCycleGroup Y.over.left)
      (hβ : mk β ∈ effectiveNumericalCurveClasses Y.structureMap),
      ((energy ⟨(exponent ⟨mk β, hβ⟩).1, hexpD _⟩ : ℝ) : ℂ) =
        mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y.over)) 2 ξ (cl β)) →
    let R := TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p
      (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))) D energy
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let euler (d : D) (m : K →₀ ℕ) : ℂ := (energy d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ)
    let cup : Matrix J J R := Matrix.of fun i j => TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C
        (b.repr ((DirectSum.of _ 2 ξ : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) * b j) i))))
    ∀ Q : Matrix J J R,
    (∀ i j d m k z, coef (Q i j) d m k z = if z = 0 then euler d m * coef (M i j) d m k (-1) else 0) →
    ∀ i j d m k z, euler d m * coef (M i j) d m k z =
      coef ((M * (cup + Q) - cup * M) i j) d m k (z + 1) := by
  classical
  haveI hproper : IsProper (Y.over.left ↘ Spec (.of Complex)) :=
    AlgebraicGeometry.IsProjective.isProper (f := Y.structureMap) (h := Y.projective)
  haveI hdim_struct : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      Y.structureMap := SmoothOfRelativeDimension.of_isIntegral (f := Y.structureMap)
  haveI hsmooth_over : Smooth (Y.over.left ↘ Spec (.of Complex)) := by
    change Smooth Y.structureMap
    exact Y.smooth
  haveI hdim_over : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex)) :=
    SmoothOfRelativeDimension.of_isIntegral (f := Y.over.left ↘ Spec (.of Complex))
  haveI : IsIntegral Y.over.left := Y.isIntegral
  haveI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
  haveI : IsProjective Y.over.hom := Y.projective
  haveI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.structureMap)
  haveI : SecondCountableTopology (ComplexPoint Y.over) := ComplexPoint.secondCountableTopology Y.over
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let L := Λ × ℤ
  by_cases hJne : Nonempty J
  · haveI := hJne
    intro hEva chow rationalize cl mk ξ hHY R coef euler cup Q hQ i j d m k z
    -- open the given matrix through the coefficient family
    rw [isDescendantMatrixEvaluation_iff, isDescendantCoefficientFamily_iff] at hEva
    obtain ⟨δ, hb, hsol⟩ := hEva
    let bulk : L → (K →₀ ℕ) → H := fun l m =>
      if h : l.1 ∈ D then
        ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a
      else 0
    let c : J → J → D → (K →₀ ℕ) → ℤ → ℤ → ℂ := fun i' j' d' m' k' z' =>
      ((((M i' j').coeff d').coeff m').coeff k').coeff z'
    let out (j' : J) : L → (K →₀ ℕ) → ℤ → H := fun l m z =>
      if h : l.1 ∈ D then
        ∑ i', ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i') * c i' j' ⟨l.1, h⟩ m l.2 z) • b i'
      else 0
    let vA (j' : J) : L → (K →₀ ℕ) → Polynomial H := fun l m =>
      if l = 0 ∧ m = 0 then Polynomial.C (b j') else 0
    let v0 (j' : J) : L → (K →₀ ℕ) → Polynomial H := fun l m =>
      @ite (Polynomial H) (l = 0 ∧ m = 0)
        (@instDecidableAnd (l = 0) (m = 0)
          (Classical.propDecidable (l = 0)) (m.instDecidableEq 0))
        (Polynomial.C (b j')) 0
    have hcol : ∀ j', OrdinaryFourierSolutionValue Y degree exponent character bulk (v0 j')
        (out j') := by
      intro j'
      have hv : vA j' = v0 j' := by
        funext l m
        by_cases h : l = 0 ∧ m = 0 <;> simp [vA, v0, h]
      have hA : OrdinaryFourierSolutionValue Y degree exponent character bulk (vA j')
          (out j') := by
        simpa only [out, vA] using hsol j'
      rwa [hv] at hA
    -- finite decompositions and no opposite pairs in D
    have hD_fin : ∀ x ∈ D,
        {fs : List Λ | (∀ y ∈ fs, y ∈ D ∧ y ≠ 0) ∧ fs.sum = x}.Finite :=
      finite_decompositions_of_energy D energy hpos hfin
    have hD0 : ∀ a b, a ∈ D → b ∈ D → a + b = 0 → a = 0 := by
      intro a b ha hb hab
      by_contra ha0
      have hpa : 0 < energy ⟨a, ha⟩ := hpos ⟨a, ha⟩ (fun h => ha0 (congrArg Subtype.val h))
      have hnb : 0 ≤ energy ⟨b, hb⟩ := by
        by_cases hb0 : (⟨b, hb⟩ : D) = 0
        · rw [hb0, map_zero]
        · exact (hpos ⟨b, hb⟩ hb0).le
      have hsum0 : (⟨a, ha⟩ : D) + ⟨b, hb⟩ = 0 := Subtype.ext hab
      have he0 : energy ⟨a, ha⟩ + energy ⟨b, hb⟩ = 0 := by
        rw [← map_add, hsum0, map_zero]
      linarith
    -- elementary integer bounds
    have neg_toNat_le : ∀ a : ℤ, -(((-a).toNat : ℕ) : ℤ) ≤ a := by
      intro a
      by_cases ha : 0 ≤ a
      · have h0 : (-a).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
        rw [h0]
        simpa using ha
      · have hpos' : 0 ≤ -a := by omega
        have h1 : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg hpos'
        rw [h1, neg_neg]
    have neg_toNat_neg_le : ∀ a : ℤ, -((a.toNat : ℕ) : ℤ) ≤ -a := by
      intro a
      simpa using neg_toNat_le (-a)
    -- lower bound c0 for the Laurent series coefficients of u and for the curve exponents
    let c0 : D × (K →₀ ℕ) → ℕ := fun x =>
      max (Finset.univ.sup fun a : J =>
            (-HahnSeries.order (((u a).coeff x.1).coeff x.2)).toNat)
          (if x.2 = 0 then
            ((hexp x.1.1).toFinset.sup fun β : effectiveNumericalCurveClasses Y.structureMap =>
              (-(exponent β).2).toNat)
           else 0)
    have hc0_zero : c0 (0, 0) = 0 := by
      refine le_antisymm ?_ (Nat.zero_le _)
      dsimp only [c0]
      refine max_le ?_ ?_
      · rw [Finset.sup_le_iff]
        intro a _
        have hord : (0 : ℤ) ≤
            HahnSeries.order (((u a).coeff (0 : D)).coeff (0 : K →₀ ℕ)) := by
          by_cases hf : ((u a).coeff (0 : D)).coeff (0 : K →₀ ℕ) = 0
          · rw [hf, HahnSeries.order_zero]
          · rw [HahnSeries.le_order_iff_forall hf]
            intro j hj
            exact hu a j (by omega)
        rw [Int.toNat_eq_zero.mpr (by omega)]
      · rw [if_pos rfl, Finset.sup_le_iff]
        intro β hβ
        have hβprop : (exponent β).1 = ((0 : D).1) := (Set.Finite.mem_toFinset _).mp hβ
        have hβ0 : β = 0 := h0 β (by simpa using hβprop)
        subst hβ0
        rw [h00]
        simp
    obtain ⟨C, Au, hC0, hc0_le, hC_super, hAu_iff, hAu_fin⟩ :=
      exists_superadditive_cone_of_lowerBound D hD_fin hD0 c0 hc0_zero
    -- support of bulk inside Au
    have hτsupp : ∀ l m, (l, m) ∉ Au → bulk l m = 0 := by
      intro l m hnot
      by_cases hl : l.1 ∈ D
      · have hnotle : ¬ (-((C (⟨l.1, hl⟩, m) : ℕ) : ℤ) ≤ l.2) := by
          intro hle
          exact hnot ((hAu_iff (l, m)).mpr ⟨hl, hle⟩)
        have hlt : l.2 < -((C (⟨l.1, hl⟩, m) : ℕ) : ℤ) := not_le.mp hnotle
        dsimp only [bulk]
        rw [dif_pos hl]
        refine Finset.sum_eq_zero fun a _ => ?_
        let f : LaurentSeries ℂ := ((u a).coeff ⟨l.1, hl⟩).coeff m
        have hle_c0 : ((-HahnSeries.order f).toNat : ℕ) ≤ c0 (⟨l.1, hl⟩, m) := by
          dsimp only [c0]
          exact (Finset.le_sup (f := fun a : J =>
              (-HahnSeries.order (((u a).coeff (⟨l.1, hl⟩ : D)).coeff m)).toNat)
              (Finset.mem_univ a)).trans (le_max_left _ _)
        have hleC : ((-HahnSeries.order f).toNat : ℕ) ≤ C (⟨l.1, hl⟩, m) :=
          hle_c0.trans (hc0_le _)
        have hleZ : -((C (⟨l.1, hl⟩, m) : ℕ) : ℤ) ≤
            -(((-HahnSeries.order f).toNat : ℕ) : ℤ) := by
          exact neg_le_neg (by exact_mod_cast hleC)
        have hord_le : -(((-HahnSeries.order f).toNat : ℕ) : ℤ) ≤ HahnSeries.order f :=
          neg_toNat_le (HahnSeries.order f)
        have hk_lt : l.2 < HahnSeries.order f := by linarith
        have hfzero : f.coeff l.2 = 0 := HahnSeries.coeff_eq_zero_of_lt_order hk_lt
        show f.coeff l.2 • b a = 0
        rw [hfzero, zero_smul]
      · dsimp only [bulk]
        rw [dif_neg hl]
    -- bulk vanishes at the origin
    have hτ00 : bulk 0 0 = 0 := by
      dsimp only [bulk]
      have hcond : ((0 : L).1 ∈ D) := by
        simpa using D.zero_mem
      rw [dif_pos hcond]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hsub : (⟨(0 : L).1, hcond⟩ : D) = 0 := Subtype.ext rfl
      have hscalar : (((u a).coeff (⟨(0 : L).1, hcond⟩ : D)).coeff (0 : K →₀ ℕ)).coeff (0 : ℤ) = 0 := by
        rw [hsub]
        exact hu a 0 le_rfl
      show ((((u a).coeff (⟨(0 : L).1, hcond⟩ : D)).coeff (0 : K →₀ ℕ)).coeff (0 : ℤ)) • b a = 0
      rw [hscalar, zero_smul]
    -- parity relation between degree and p
    have hp_odd : ∀ k : K, p k = 1 ↔ Odd (degree k) := by
      intro k
      rw [← hp k]
      exact ZMod.intCast_eq_one_iff_odd
    -- parity of oddDegree and of the weighted degree
    have hodd_mod : ∀ (m : K →₀ ℕ),
        ((TauCeti.oddDegree p m : ℕ) : ZMod 2) =
          (((m.sum fun j c => (c : ℤ) * degree j) : ℤ) : ZMod 2) := by
      intro m
      induction m using Finsupp.induction_linear with
      | zero => simp [TauCeti.oddDegree_apply]
      | add m₁ m₂ ih₁ ih₂ =>
          have hdeg : TauCeti.oddDegree p (m₁ + m₂) =
              TauCeti.oddDegree p m₁ + TauCeti.oddDegree p m₂ := map_add _ _ _
          have hL : ((TauCeti.oddDegree p (m₁ + m₂) : ℕ) : ZMod 2) =
              ((TauCeti.oddDegree p m₁ : ℕ) : ZMod 2) +
              ((TauCeti.oddDegree p m₂ : ℕ) : ZMod 2) := by
            rw [hdeg, Nat.cast_add]
          have hR : ((((m₁ + m₂).sum fun j c => (c : ℤ) * degree j) : ℤ) : ZMod 2) =
              (((m₁.sum fun j c => (c : ℤ) * degree j) : ℤ) : ZMod 2) +
              (((m₂.sum fun j c => (c : ℤ) * degree j) : ℤ) : ZMod 2) := by
            rw [Finsupp.sum_add_index' (h := fun (j : K) (c : ℕ) => (c : ℤ) * degree j)
              (by intro a; simp) (by intro a b₁ b₂; push_cast; ring), Int.cast_add]
          rw [hL, hR, ih₁, ih₂]
      | single j c =>
          rw [TauCeti.oddDegree_single, Finsupp.sum_single_index (by simp)]
          by_cases hj : p j = 1
          · have hjd : (degree j : ZMod 2) = 1 := by rw [hp j, hj]
            rw [if_pos hj]
            push_cast
            rw [hjd]
            ring
          · have hpj : p j = 0 := by
              have hlt : (p j).val < 2 := ZMod.val_lt (p j)
              have hv0 : (p j).val = 0 := by
                by_contra hne
                have hv1 : (p j).val = 1 := by omega
                apply hj
                rw [← ZMod.natCast_zmod_val (p j), hv1]
                norm_num
              rw [← ZMod.natCast_zmod_val (p j), hv0]
              norm_num
            have hjd : (degree j : ZMod 2) = 0 := by rw [hp j, hpj]
            rw [if_neg hj]
            push_cast
            rw [hjd]
            ring
    have hodd_iff : ∀ (m : K →₀ ℕ),
        ((TauCeti.oddDegree p m : ℕ) : ZMod 2) = 1 ↔
          Odd (m.sum fun j c => (c : ℤ) * degree j) := by
      intro m
      rw [hodd_mod m, ZMod.intCast_eq_one_iff_odd]
    -- parity of bulk
    have hparity : ∀ (l : L) (m : K →₀ ℕ) (n : ℕ), (bulk l m) n ≠ 0 →
        (Odd n ↔ Odd (m.sum fun j c => (c : ℤ) * degree j)) := by
      intro l m n hn
      by_cases hl : l.1 ∈ D
      · dsimp only [bulk] at hn
        rw [dif_pos hl] at hn
        have hcomp : (∑ a : J, ((((u a).coeff ⟨l.1, hl⟩).coeff m).coeff l.2) • b a) n =
            ∑ a : J, ((((u a).coeff ⟨l.1, hl⟩).coeff m).coeff l.2) • (b a) n := by
          rw [DirectSum.sum_apply]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [DirectSum.smul_apply]
        rw [hcomp] at hn
        obtain ⟨a, hsa, hba⟩ : ∃ a : J,
            ((((u a).coeff ⟨l.1, hl⟩).coeff m).coeff l.2) ≠ 0 ∧ (b a) n ≠ 0 := by
          by_contra hnone
          push Not at hnone
          apply hn
          exact Finset.sum_eq_zero fun a _ => by
            by_cases hs : ((((u a).coeff ⟨l.1, hl⟩).coeff m).coeff l.2) = 0
            · simp [hs]
            · have hba0 : (b a) n = 0 := hnone a hs
              simp [hba0]
        have hn_val : n = δ a := by
          by_contra hne
          obtain ⟨c', hc⟩ := hb a
          have hba0 : (b a) n = 0 := by
            rw [hc]
            exact DirectSum.of_eq_of_ne (β := fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (δ a) n c' hne
          exact hba hba0
        obtain ⟨q, x, hq, hparq⟩ := hpar a
        have hqδ : q = δ a := by
          by_contra hne
          obtain ⟨x', hx'⟩ := hb a
          have hcomp : (b a) q = x := by
            rw [hq]
            exact DirectSum.of_eq_same (β := fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) q x
          rw [hx', DirectSum.of_eq_of_ne (β := fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (δ a) q x' hne] at hcomp
          have hx0 : x = 0 := hcomp.symm
          have hba0 : b a = 0 := by rw [hq, hx0, map_zero]
          exact absurd hba0 (b.ne_zero a)
        have hpar_a : (δ a : ZMod 2) = (TauCeti.oddDegree p m : ZMod 2) := by
          have hser : ((u a).coeff ⟨l.1, hl⟩).coeff m ≠ 0 := by
            intro h0
            apply hsa
            rw [h0]
            simp
          have h1 := hparq ⟨l.1, hl⟩ m hser
          rw [← hqδ]
          exact h1.symm
        calc Odd n ↔ (n : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd (n := n)).symm
          _ ↔ (δ a : ZMod 2) = 1 := by rw [hn_val]
          _ ↔ (TauCeti.oddDegree p m : ZMod 2) = 1 := by rw [hpar_a]
          _ ↔ Odd (m.sum fun j c => (c : ℤ) * degree j) := hodd_iff m
      · dsimp only [bulk] at hn
        rw [dif_neg hl] at hn
        exact absurd rfl hn
    have hexpFibFinite : ∀ x : L,
        {d : effectiveNumericalCurveClasses Y.structureMap | exponent d = x}.Finite := by
      intro x
      refine (hexp x.1).subset ?_
      intro d hd
      exact congrArg Prod.fst hd
    have hexpMem : ∀ d : effectiveNumericalCurveClasses Y.structureMap,
        (exponent d, (0 : K →₀ ℕ)) ∈ Au := by
      intro d
      rw [hAu_iff]
      refine ⟨hexpD d, ?_⟩
      let dD : D := ⟨(exponent d).1, hexpD d⟩
      have hmemT : d ∈ (hexp dD.1).toFinset := by
        rw [Set.Finite.mem_toFinset]
        rfl
      have hterm_le : ((- (exponent d).2).toNat : ℕ) ≤ c0 (dD, 0) := by
        dsimp only [c0]
        rw [if_pos rfl]
        exact (Finset.le_sup (f := fun β : effectiveNumericalCurveClasses Y.structureMap =>
          (-(exponent β).2).toNat) hmemT).trans (le_max_right _ _)
      have hleC : ((- (exponent d).2).toNat : ℕ) ≤ C (dD, 0) :=
        hterm_le.trans (hc0_le _)
      have hleZ : -((C (dD, 0) : ℕ) : ℤ) ≤ -(((-(exponent d).2).toNat : ℕ) : ℤ) := by
        exact neg_le_neg (by exact_mod_cast hleC)
      have hlast : -(((-(exponent d).2).toNat : ℕ) : ℤ) ≤ (exponent d).2 :=
        neg_toNat_le ((exponent d).2)
      show -((C (dD, 0) : ℕ) : ℤ) ≤ (exponent d).2
      linarith
    -- the energy hom, extended from D to all of Λ through the divisible group ℂ
    let T : D →+ ℂ :=
      { toFun := fun x => ((energy x : ℝ) : ℂ)
        map_zero' := by simp
        map_add' := by intro x y; simp [map_add, Complex.ofReal_add] }
    have hpos_smul : ∀ (n : ℕ) (x : Λ), x ∈ D → ((n : ℤ)) • x ∈ D := by
      intro n x hx
      induction n with
      | zero => simp [D.zero_mem]
      | succ k ih =>
          rw [Nat.cast_succ, add_zsmul, one_zsmul]
          exact D.add_mem ih hx
    -- every integer relation among effective classes is preserved by the energy
    have hGF : ∀ a : D →₀ ℤ,
        Finsupp.linearCombination ℤ (fun d : D => (d : Λ)) a = 0 →
        Finsupp.linearCombination ℤ (fun d : D => (T d)) a = 0 := by
      intro a hFa
      rw [Finsupp.linearCombination_apply] at hFa ⊢
      simp only [Finsupp.sum] at hFa ⊢
      -- split a sum over the support by the sign of the coefficient
      have hsplit : ∀ {M : Type} [AddCommMonoid M] (g : D → M), (∀ d, a d = 0 → g d = 0) →
          (∑ d ∈ a.support, g d) =
            (∑ d ∈ a.support.filter (fun d => 0 < a d), g d) +
            ∑ d ∈ a.support.filter (fun d => a d < 0), g d := by
        intro M _ g hg
        have hdisj : Disjoint (a.support.filter (fun d => 0 < a d))
            (a.support.filter (fun d => a d < 0)) := by
          rw [Finset.disjoint_left]
          rintro d hdP hdN
          simp only [Finset.mem_filter] at hdP hdN
          exact absurd hdP.2 (not_lt_of_ge hdN.2.le)
        have hunion : a.support.filter (fun d => 0 < a d) ∪
            a.support.filter (fun d => a d < 0) =
            a.support.filter (fun d => a d ≠ 0) := by
          apply Finset.ext
          intro d
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, ne_of_gt h2⟩
            · exact ⟨h1, ne_of_lt h2⟩
          · rintro ⟨h1, h2⟩
            rcases lt_or_gt_of_ne h2 with h2' | h2'
            · exact Or.inr ⟨h1, h2'⟩
            · exact Or.inl ⟨h1, h2'⟩
        have h1 : (∑ d ∈ a.support, g d) =
            ∑ d ∈ a.support.filter (fun d => a d ≠ 0), g d := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
          intro d hds hnot
          have hzero : a d = 0 := by
            by_contra hne
            exact hnot (Finset.mem_filter.mpr ⟨hds, hne⟩)
          exact hg d hzero
        rw [h1, ← hunion, Finset.sum_union hdisj]
      -- the positive and negative parts are sums of effective classes
      have hu : (∑ d ∈ a.support.filter (fun d => 0 < a d), a d • (d : Λ)) ∈ D := by
        apply AddSubmonoid.sum_mem D
        intro d hd
        simp only [Finset.mem_filter] at hd
        have hcast : ((a d).toNat : ℤ) = a d := Int.toNat_of_nonneg hd.2.le
        rw [← hcast]
        exact hpos_smul _ _ d.2
      have hv : (∑ d ∈ a.support.filter (fun d => a d < 0), (-a d) • (d : Λ)) ∈ D := by
        apply AddSubmonoid.sum_mem D
        intro d hd
        simp only [Finset.mem_filter] at hd
        have hneg : 0 ≤ -a d := neg_nonneg.mpr hd.2.le
        have hcast : ((-a d).toNat : ℤ) = -a d := Int.toNat_of_nonneg hneg
        rw [← hcast]
        exact hpos_smul _ _ d.2
      -- the two parts agree in Λ (they are both equal to the full sum)
      have huv : (∑ d ∈ a.support.filter (fun d => 0 < a d), a d • (d : Λ))
          = ∑ d ∈ a.support.filter (fun d => a d < 0), (-a d) • (d : Λ) := by
        have heq : (∑ d ∈ a.support.filter (fun d => 0 < a d), a d • (d : Λ))
            + (∑ d ∈ a.support.filter (fun d => a d < 0), a d • (d : Λ)) = 0 := by
          rw [← hsplit (fun d => a d • (d : Λ)) (fun d h0 => by rw [h0, zero_smul])]
          exact hFa
        have hN' : (∑ d ∈ a.support.filter (fun d => a d < 0), (-a d) • (d : Λ))
            = -(∑ d ∈ a.support.filter (fun d => a d < 0), a d • (d : Λ)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun d _ => ?_
          exact neg_zsmul ((d : D) : Λ) (a d)
        have hAB0 : (∑ d ∈ a.support.filter (fun d => 0 < a d), a d • (d : Λ))
            = -(∑ d ∈ a.support.filter (fun d => a d < 0), a d • (d : Λ)) :=
          eq_neg_of_add_eq_zero_left heq
        rw [← hN'] at hAB0
        exact hAB0
      let uD : D := ⟨(∑ d ∈ a.support.filter (fun d => 0 < a d), a d • (d : Λ)), hu⟩
      let vD : D := ⟨(∑ d ∈ a.support.filter (fun d => a d < 0), (-a d) • (d : Λ)), hv⟩
      have huD : uD = ∑ d ∈ a.support.filter (fun d => 0 < a d), (a d).toNat • d := by
        apply Subtype.ext
        show (∑ d ∈ a.support.filter (fun d => 0 < a d), a d • (d : Λ))
          = D.subtype _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro d hd
        simp only [Finset.mem_filter] at hd
        have hcast : ((a d).toNat : ℤ) = a d := Int.toNat_of_nonneg hd.2.le
        have hnsmul : (a d).toNat • D.subtype d = ((a d).toNat : ℤ) • D.subtype d :=
          (Nat.cast_smul_eq_nsmul (R := ℤ) (a d).toNat (D.subtype d)).symm
        rw [map_nsmul, hnsmul, hcast]
        rfl
      have hvD : vD = ∑ d ∈ a.support.filter (fun d => a d < 0), (-a d).toNat • d := by
        apply Subtype.ext
        show (∑ d ∈ a.support.filter (fun d => a d < 0), (-a d) • (d : Λ))
          = D.subtype _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro d hd
        simp only [Finset.mem_filter] at hd
        have hneg : 0 ≤ -a d := neg_nonneg.mpr hd.2.le
        have hcast : ((-a d).toNat : ℤ) = -a d := Int.toNat_of_nonneg hneg
        have hnsmul : (-a d).toNat • D.subtype d = ((-a d).toNat : ℤ) • D.subtype d :=
          (Nat.cast_smul_eq_nsmul (R := ℤ) (-a d).toNat (D.subtype d)).symm
        rw [map_nsmul, hnsmul, hcast]
        rfl
      have huv' : uD = vD := Subtype.ext huv
      have hTsum : ∀ (φ : Finset D) (w : D → ℕ),
          ((energy (∑ d ∈ φ, w d • d) : ℝ) : ℂ)
            = φ.sum fun d => (w d : ℂ) * ((energy d : ℝ) : ℂ) := by
        intro φ w
        rw [map_sum, Complex.ofReal_sum]
        apply Finset.sum_congr rfl
        intro d hd
        rw [map_nsmul, Complex.ofReal_nsmul, nsmul_eq_mul]
      have hTuD : T uD = (a.support.filter (fun d => 0 < a d)).sum
          (fun d => ((a d).toNat : ℂ) * ((energy d : ℝ) : ℂ)) := by
        rw [huD]
        show ((energy (∑ d ∈ a.support.filter (fun d => 0 < a d), (a d).toNat • d) : ℝ) : ℂ)
          = _
        rw [hTsum]
      have hTvD : T vD = (a.support.filter (fun d => a d < 0)).sum
          (fun d => ((-a d).toNat : ℂ) * ((energy d : ℝ) : ℂ)) := by
        rw [hvD]
        show ((energy (∑ d ∈ a.support.filter (fun d => a d < 0), (-a d).toNat • d) : ℝ) : ℂ)
          = _
        rw [hTsum]
      have hTuTv : T uD = T vD := by rw [huv']
      -- the two parts match as complex numbers
      have hPos : (∑ d ∈ a.support.filter (fun d => 0 < a d), a d • T d) =
          (a.support.filter (fun d => 0 < a d)).sum
            (fun d => ((a d).toNat : ℂ) * ((energy d : ℝ) : ℂ)) := by
        apply Finset.sum_congr rfl
        intro d hd
        simp only [Finset.mem_filter] at hd
        have hcast : ((a d).toNat : ℤ) = a d := Int.toNat_of_nonneg hd.2.le
        have hTd : T d = ((energy d : ℝ) : ℂ) := rfl
        have key : (a d : ℂ) = ((a d).toNat : ℂ) := by
          have hcastC : (((a d).toNat : ℤ) : ℂ) = ((a d).toNat : ℂ) := Int.cast_natCast _
          conv_lhs => rw [← hcast]
          rw [hcastC]
        rw [zsmul_eq_mul, key, hTd]
      have hNeg : (∑ d ∈ a.support.filter (fun d => a d < 0), a d • T d) =
          -(a.support.filter (fun d => a d < 0)).sum
            (fun d => ((-a d).toNat : ℂ) * ((energy d : ℝ) : ℂ)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro d hd
        simp only [Finset.mem_filter] at hd
        have hneg : 0 ≤ -a d := neg_nonneg.mpr hd.2.le
        have hcast : ((-a d).toNat : ℤ) = -a d := Int.toNat_of_nonneg hneg
        have hTd : T d = ((energy d : ℝ) : ℂ) := rfl
        have hcastC : (((-a d).toNat : ℤ) : ℂ) = ((-a d).toNat : ℂ) := Int.cast_natCast _
        have key : (a d : ℂ) = -((-a d).toNat : ℂ) := by
          have e1 : a d = -((-a d).toNat : ℤ) := by
            rw [hcast]
            ring
          conv_lhs => rw [e1]
          rw [Int.cast_neg, hcastC]
        rw [zsmul_eq_mul, key, hTd]
        ring
      rw [hsplit (fun d => a d • T d) (fun d h0 => by rw [h0, zero_smul]),
        hPos, hNeg]
      have hAB : (∑ d ∈ a.support.filter (fun d => 0 < a d), ((a d).toNat : ℂ) * ((energy d : ℝ) : ℂ))
          = ∑ d ∈ a.support.filter (fun d => a d < 0),
            ((-a d).toNat : ℂ) * ((energy d : ℝ) : ℂ) := by
        rw [← hTuD, ← hTvD]
        exact hTuTv
      rw [hAB]
      simp
    -- well-definedness of G on the subgroup generated by D
    have hFG : ∀ a a' : D →₀ ℤ,
        Finsupp.linearCombination ℤ (fun d : D => (d : Λ)) a =
        Finsupp.linearCombination ℤ (fun d : D => (d : Λ)) a' →
        Finsupp.linearCombination ℤ (fun d : D => T d) a =
        Finsupp.linearCombination ℤ (fun d : D => T d) a' := by
      intro a a' h
      have h0 : Finsupp.linearCombination ℤ (fun d : D => (d : Λ)) (a - a') = 0 := by
        rw [map_sub, h, sub_self]
      have h1 := hGF (a - a') h0
      rw [map_sub] at h1
      exact sub_eq_zero.mp h1
    let S := AddSubgroup.closure (Set.range fun d : D => (d : Λ))
    have hfrep : ∀ y : S, ∃ a : D →₀ ℤ, y.1 = a.sum fun d n => n • (d : Λ) :=
      fun y => AddSubgroup.exists_finsupp_of_mem_closure_range
        (fun d : D => (d : Λ)) y.1 y.2
    let frep : S → D →₀ ℤ := fun y => Classical.choose (hfrep y)
    have hfrep_eq : ∀ y : S, y.1 = (frep y).sum fun d n => n • (d : Λ) :=
      fun y => Classical.choose_spec (hfrep y)
    have hFG' : ∀ (y : S) (a : D →₀ ℤ),
        y.1 = a.sum (fun d n => n • (d : Λ)) →
        Finsupp.linearCombination ℤ (fun d : D => T d) a =
        Finsupp.linearCombination ℤ (fun d : D => T d) (frep y) := by
      intro y a ha
      apply hFG
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
        ← hfrep_eq y]
      exact ha.symm
    let E1 : S →+ ℂ :=
      { toFun := fun y => Finsupp.linearCombination ℤ (fun d : D => T d) (frep y)
        map_zero' := by
          have h0 : (0 : S).1 = (0 : D →₀ ℤ).sum (fun d n => n • (d : Λ)) := by
            simp [Finsupp.sum]
          calc Finsupp.linearCombination ℤ _ (frep 0)
              = Finsupp.linearCombination ℤ _ 0 := (hFG' 0 0 h0).symm
            _ = 0 := map_zero _
        map_add' := fun y₁ y₂ => by
          show Finsupp.linearCombination ℤ _ (frep (y₁ + y₂)) =
            Finsupp.linearCombination ℤ _ (frep y₁) +
            Finsupp.linearCombination ℤ _ (frep y₂)
          rw [← map_add]
          exact (hFG' (y₁ + y₂) (frep y₁ + frep y₂)
            (by
              show ((y₁ + y₂ : S)).1 = (frep y₁ + frep y₂).sum (fun d n => n • (d : Λ))
              rw [AddSubgroup.coe_add, hfrep_eq y₁, hfrep_eq y₂,
                Finsupp.sum_add_index' (h := fun (d : D) (n : ℤ) => n • (d : Λ))
                  (by intro d; simp) (by intro d b₁ b₂; rw [add_zsmul])])).symm }
    obtain ⟨E, hE⟩ := Module.Baer.extension_property_addMonoidHom
      (Module.Baer.of_divisible ℂ) S.subtype (fun a b h => Subtype.ext h) E1
    let eta : L →+ ℂ :=
      { toFun := fun z => E z.1
        map_zero' := E.map_zero'
        map_add' := fun a b => E.map_add' a.1 b.1 }
    have hηE : ∀ (x : Λ) (hx : x ∈ D), E x = ((energy ⟨x, hx⟩ : ℝ) : ℂ) := by
      intro x hx
      have hxS : x ∈ S := by
        apply AddSubgroup.subset_closure
        exact ⟨⟨x, hx⟩, rfl⟩
      let y : S := ⟨x, hxS⟩
      have h1 : E y.1 = Finsupp.linearCombination ℤ (fun d : D => T d) (frep y) :=
        DFunLike.congr_fun hE y
      have hsingle : Finsupp.linearCombination ℤ (fun d : D => T d)
          (Finsupp.single (⟨x, hx⟩ : D) (1 : ℤ)) =
          Finsupp.linearCombination ℤ (fun d : D => T d) (frep y) := by
        apply hFG'
        show y.1 = (Finsupp.single (⟨x, hx⟩ : D) (1 : ℤ)).sum (fun d n => n • (d : Λ))
        rw [Finsupp.sum_single_index (by simp)]
        simp [y]
      calc E y.1 = Finsupp.linearCombination ℤ (fun d : D => T d) (frep y) := h1
        _ = Finsupp.linearCombination ℤ (fun d : D => T d) (Finsupp.single (⟨x, hx⟩ : D) (1 : ℤ)) :=
            hsingle.symm
        _ = T ⟨x, hx⟩ := by rw [Finsupp.linearCombination_single, one_smul]
        _ = ((energy ⟨x, hx⟩ : ℝ) : ℂ) := rfl
    have hη_exp : ∀ d : effectiveNumericalCurveClasses Y.structureMap,
        eta (exponent d) = ((energy ⟨(exponent d).1, hexpD d⟩ : ℝ) : ℂ) := by
      intro d
      show E (Prod.fst (exponent d)) = _
      exact hηE (exponent d).1 (hexpD d)
    -- A homogeneous basis and fundamental-solution inputs for the connection convolution.
    obtain ⟨N, bFin, degFin, uOne, hbuOne, hduOne, hbFin⟩ :=
      exists_homogeneousBasis_with_one Y
    obtain ⟨B, cor, hIn⟩ := ordinaryFSInputsExist Y
    let xiClass : H := DirectSum.of _ 2 ξ
    -- The pairing scalar of the divisor equation equals the weight `eta` on exponents.
    have hpair : ∀ d : effectiveNumericalCurveClasses Y.structureMap,
        eta (exponent d) =
          (Classical.choose
            (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2) ξ d.1 := by
      intro d
      rw [hη_exp d]
      obtain ⟨β, hβmk⟩ := QuotientAddGroup.mk'_surjective
        (⨅ L, (oneCyclePairing Y.over.hom L).ker) d.1
      have hβmem : (QuotientAddGroup.mk' (⨅ L, (oneCyclePairing Y.over.hom L).ker) β) ∈
          effectiveNumericalCurveClasses Y.structureMap := by
        rw [hβmk]; exact d.2
      let dβ : effectiveNumericalCurveClasses Y.structureMap :=
        ⟨QuotientAddGroup.mk' (⨅ L, (oneCyclePairing Y.over.hom L).ker) β, hβmem⟩
      have hdβ : dβ = d := Subtype.ext hβmk
      have hspec := (Classical.choose_spec
        (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2).1
      have h1 := hHY β hβmem
      calc ((energy ⟨(exponent d).1, hexpD d⟩ : ℝ) : ℂ)
          = ((energy ⟨(exponent dβ).1, hexpD dβ⟩ : ℝ) : ℂ) := by rw [hdβ]
        _ = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y.over)) 2 ξ (cl β) := h1
        _ = (Classical.choose
              (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2) ξ
                (QuotientAddGroup.mk' (⨅ L, (oneCyclePairing Y.over.hom L).ker) β) :=
            (hspec ξ β).symm
        _ = (Classical.choose
              (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2) ξ d.1 := by
            rw [hβmk]
    have hDiv : ∀ (t : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap)
        (P : Fin N →₀ ℕ) (n : ℕ),
        ∑ i, bFin.repr xiClass i •
          (((fourierLeftBulkCoefficient
              (fun k => if decide (degFin k % 2 = 1) then (1 : ℤ) else 0) i P : ℤ) : ℂ) •
            genusZeroFundamentalSolution B bFin (fun j => decide (degFin j % 2 = 1))
              cor (bFin t) (decide (degFin t % 2 = 1)) d
              (P + Finsupp.single i 1) (n + 1)) =
          eta (exponent d) •
            genusZeroFundamentalSolution B bFin (fun j => decide (degFin j % 2 = 1))
              cor (bFin t) (decide (degFin t % 2 = 1)) d P (n + 1) +
          xiClass *
            genusZeroFundamentalSolution B bFin (fun j => decide (degFin j % 2 = 1))
              cor (bFin t) (decide (degFin t % 2 = 1)) d P n := by
      intro t d P n
      rw [hpair d]
      simpa only [xiClass] using genusZeroFundamentalSolution_divisor Y bFin degFin hbFin B cor hIn
        ξ t d P n
    -- The connection convolution for every column of the descendant matrix.
    have hcc : ∀ j' : J,
        let sign (u m : K →₀ ℕ) : ℤ :=
          if u ≤ m ∧ ∀ i, Odd (degree i) → m i ≤ 1 then
            bulkKoszulSign degree (u.toMultiset.sort ++ (m - u).toMultiset.sort).get else 0
        let solves (out' : L → (K →₀ ℕ) → ℤ → H) :=
          ∀ l m z, out' l m z = ∑ᶠ s : L × (K →₀ ℕ), sign s.2 m •
            (∑ i, b.repr (out' s.1 s.2 0) i • out i (l - s.1) (m - s.2) z)
        (∀ a, solves (fun l m z =>
          fourierLeftBulkCoefficient degree a m •
            out j' l (m + Finsupp.single a 1) (z - 1))) ∧
        ∀ (η' : L →+ ℂ) (D' : H),
          (∀ (t : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap)
            (P : Fin N →₀ ℕ) (n : ℕ),
            ∑ i, bFin.repr D' i •
              (((fourierLeftBulkCoefficient
                  (fun k => if decide (degFin k % 2 = 1) then (1 : ℤ) else 0) i P : ℤ) : ℂ) •
                genusZeroFundamentalSolution B bFin (fun j => decide (degFin j % 2 = 1))
                  cor (bFin t) (decide (degFin t % 2 = 1)) d
                  (P + Finsupp.single i 1) (n + 1)) =
              η' (exponent d) •
                genusZeroFundamentalSolution B bFin (fun j => decide (degFin j % 2 = 1))
                  cor (bFin t) (decide (degFin t % 2 = 1)) d P (n + 1) +
              D' *
                genusZeroFundamentalSolution B bFin (fun j => decide (degFin j % 2 = 1))
                  cor (bFin t) (decide (degFin t % 2 = 1)) d P n) →
          solves (fun l m z => η' l • out j' l m (z - 1) + D' * out j' l m z) := by
      intro j'
      have h := ordinaryFourierSolutionValue_connection_convolution
        (Y := Y) degree exponent character Au bulk
        hcharAdd hexpAdd hexpFibFinite hexpMem hAu_fin hτsupp hτ00 hparity
        bFin degFin hbFin B cor hIn h00 hchar0 b δ hb out hcol j'
      -- the statement's basis input coincides with `v0`
      simpa only using h
    have hbulk_j : ∀ j' : J, ∀ a : K,
        let sign (u m : K →₀ ℕ) : ℤ :=
          if u ≤ m ∧ ∀ i, Odd (degree i) → m i ≤ 1 then
            bulkKoszulSign degree (u.toMultiset.sort ++ (m - u).toMultiset.sort).get else 0
        let solves (out' : L → (K →₀ ℕ) → ℤ → H) :=
          ∀ l m z, out' l m z = ∑ᶠ s : L × (K →₀ ℕ), sign s.2 m •
            (∑ i, b.repr (out' s.1 s.2 0) i • out i (l - s.1) (m - s.2) z)
        solves (fun l m z =>
          fourierLeftBulkCoefficient degree a m •
            out j' l (m + Finsupp.single a 1) (z - 1)) := by
      intro j' a
      exact (hcc j').1 a
    have hdiv_j : ∀ j' : J,
        let sign (u m : K →₀ ℕ) : ℤ :=
          if u ≤ m ∧ ∀ i, Odd (degree i) → m i ≤ 1 then
            bulkKoszulSign degree (u.toMultiset.sort ++ (m - u).toMultiset.sort).get else 0
        let solves (out' : L → (K →₀ ℕ) → ℤ → H) :=
          ∀ l m z, out' l m z = ∑ᶠ s : L × (K →₀ ℕ), sign s.2 m •
            (∑ i, b.repr (out' s.1 s.2 0) i • out i (l - s.1) (m - s.2) z)
        solves (fun l m z => eta l • out j' l m (z - 1) + xiClass * out j' l m z) := by
      intro j'
      exact (hcc j').2 eta xiClass hDiv
    let get (a : R) (t : ℤ) (l : Λ × ℤ) (u : K →₀ ℕ) : ℂ :=
      if h : l.1 ∈ D then ((((a.coeff ⟨l.1, h⟩).coeff u).coeff l.2).coeff t) else 0
    have hcoef_mul : ∀ (x y : R),
        (∀ d' m' k' z', z' ≠ 0 → ((((y.coeff d').coeff m').coeff k').coeff z') = 0) →
        ∀ (d : D) (m : K →₀ ℕ) (k z : ℤ), TauCeti.OddSquarefree p m →
        Function.HasFiniteSupport (fun s : L × (K →₀ ℕ) => if s.2 ≤ m then
            (((-1 : ℂ) ^ TauCeti.koszulExponent p (m - s.2) s.2) *
              (get x z ((d.1, k) - s.1) (m - s.2) * get y 0 s.1 s.2)) else 0) ∧
        ((((x * y).coeff d).coeff m).coeff k).coeff z =
          ∑ᶠ s : L × (K →₀ ℕ), if s.2 ≤ m then
            (((-1 : ℂ) ^ TauCeti.koszulExponent p (m - s.2) s.2) *
              (get x z ((d.1, k) - s.1) (m - s.2) * get y 0 s.1 s.2)) else 0 := by
      intro x y hy d m k z hm
      let A0 := LaurentSeries (LaurentPolynomial ℂ)
      have hσn : ∀ (n : ℕ) (a : A0), ((AlgHom.id A0 A0) ^ n) a = a := by
        intro n
        induction n with
        | zero => intro a; rw [pow_zero]; rfl
        | succ n ih =>
            intro a
            rw [pow_succ, AlgHom.mul_apply, AlgHom.id_apply, ih]
      let smCoeff : TauCeti.SuperMvPowerSeries p (AlgHom.id A0 A0) →+ A0 :=
        { toFun := fun a => a.coeff m
          map_zero' := TauCeti.SuperMvPowerSeries.coeff_zero _
          map_add' := fun a b => TauCeti.SuperMvPowerSeries.coeff_add a b m }
      let lpCoeff : LaurentPolynomial ℂ →+ ℂ :=
        { toFun := fun a => a.coeff z
          map_zero' := by simp
          map_add' := by intro a b; simp }
      let Acoeff : A0 →+ ℂ :=
        { toFun := fun a => (a.coeff k).coeff z
          map_zero' := by simp
          map_add' := by
            intro a b
            change ((a + b).coeff k).coeff z = (a.coeff k).coeff z + (b.coeff k).coeff z
            rw [HahnSeries.coeff_add]
            change (a.coeff k + b.coeff k).coeff z =
              (a.coeff k).coeff z + (b.coeff k).coeff z
            simp [AddMonoidAlgebra.coeff_add] }
      let coeffHom : TauCeti.SuperMvPowerSeries p (AlgHom.id A0 A0) →+ ℂ :=
        Acoeff.comp smCoeff
      have hanti :
          (((((x * y).coeff d).coeff m).coeff k).coeff z) =
            ∑ q ∈ (TauCeti.NovikovSeries.finite_setOf_add_eq x y d).toFinset,
              ∑ r ∈ Finset.HasAntidiagonal.antidiagonal m,
                (-1 : ℂ) ^ TauCeti.koszulExponent p r.1 r.2 *
                  ((((x.coeff q.1).coeff r.1 * (y.coeff q.2).coeff r.2).coeff k).coeff z) := by
        rw [TauCeti.NovikovSeries.coeff_mul]
        have hmap : ∀ (s : Finset (D × D))
            (f : D × D → TauCeti.SuperMvPowerSeries p (AlgHom.id A0 A0)),
            (((∑ q ∈ s, f q).coeff m).coeff k).coeff z =
              ∑ q ∈ s, (((f q).coeff m).coeff k).coeff z := by
          intro s f
          change coeffHom (∑ q ∈ s, f q) = _
          rw [map_sum]
          rfl
        rw [hmap]
        refine Finset.sum_congr rfl fun q _ => ?_
        change Acoeff (smCoeff (x.coeff q.1 * y.coeff q.2)) = _
        have hsm : smCoeff (x.coeff q.1 * y.coeff q.2) =
            ∑ r ∈ Finset.HasAntidiagonal.antidiagonal m,
              (((-1 : ℤˣ) ^ TauCeti.koszulExponent p r.1 r.2) •
                ((x.coeff q.1).coeff r.1 * ((AlgHom.id A0 A0) ^ TauCeti.oddDegree p r.1)
                  ((y.coeff q.2).coeff r.2))) := by
          change (x.coeff q.1 * y.coeff q.2).coeff m = _
          rw [TauCeti.SuperMvPowerSeries.coeff_mul _ _ hm]
        rw [hsm, map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hσn, Units.smul_def, map_zsmul]
        change (((-1 : ℤ) ^ TauCeti.koszulExponent p r.1 r.2 : ℤ) •
          ((((x.coeff q.1).coeff r.1 * (y.coeff q.2).coeff r.2).coeff k).coeff z)) = _
        rw [zsmul_eq_mul]
        push_cast
        ring
      let Idex := (D × D) × (K →₀ ℕ) × (K →₀ ℕ)
      let Xf (q : Idex) : A0 := (x.coeff q.1.1).coeff q.2.1
      let Yf (q : Idex) : A0 := (y.coeff q.1.2).coeff q.2.2
      let Tset : Finset Idex :=
        (TauCeti.NovikovSeries.finite_setOf_add_eq x y d).toFinset ×ˢ
          Finset.HasAntidiagonal.antidiagonal m
      let Uset (q : Idex) : Finset (ℤ × ℤ) :=
        Finset.antidiagonal (Xf q).isPWO_support (Yf q).isPWO_support k
      let ff (w : Σ _ : Idex, ℤ × ℤ) : L × (K →₀ ℕ) :=
        ((w.1.1.2.val, w.2.2), w.1.2.2)
      have hmemb (q : Idex) (r : ℤ × ℤ) :
          (⟨q, r⟩ : Σ _ : Idex, ℤ × ℤ) ∈ Tset.sigma Uset ↔
          ((q.1.1 + q.1.2 = d ∧ x.coeff q.1.1 ≠ 0 ∧ y.coeff q.1.2 ≠ 0) ∧
            q.2.1 + q.2.2 = m) ∧
            ((Xf q).coeff r.1 ≠ 0 ∧ (Yf q).coeff r.2 ≠ 0 ∧ r.1 + r.2 = k) := by
        refine Finset.mem_sigma.trans (and_congr ?_ ?_)
        · exact Finset.mem_product.trans
            (and_congr (Set.Finite.mem_toFinset _) Finset.HasAntidiagonal.mem_antidiagonal)
        · exact Finset.mem_antidiagonal
      have hi : Set.InjOn ff ↑(Tset.sigma Uset) := by
        rintro ⟨⟨⟨d₁, d₂⟩, u, v⟩, a, b⟩ h ⟨⟨⟨d₃, d₄⟩, w, t⟩, c, g⟩ h' he
        obtain ⟨⟨⟨hd, -⟩, hu⟩, -, -, ha⟩ := (hmemb _ _).mp h
        obtain ⟨⟨⟨hd', -⟩, hw⟩, -, -, hc⟩ := (hmemb _ _).mp h'
        have h₂ : d₂ = d₄ := Subtype.ext (congrArg (fun x : L × (K →₀ ℕ) => x.1.1) he)
        have hb : b = g := congrArg (fun x : L × (K →₀ ℕ) => x.1.2) he
        have hv : v = t := congrArg Prod.snd he
        subst d₄ g t
        have : d₁ = d₃ := add_right_cancel (hd.trans hd'.symm)
        have : u = w := add_right_cancel (hu.trans hw.symm)
        have : a = c := add_right_cancel (ha.trans hc.symm)
        subst d₃ w c
        rfl
      let term (s : L × (K →₀ ℕ)) : ℂ :=
        if s.2 ≤ m then
          (((-1 : ℂ) ^ TauCeti.koszulExponent p (m - s.2) s.2) *
            (get x z ((d.1, k) - s.1) (m - s.2) * get y 0 s.1 s.2)) else 0
      have hsub : Function.support term ⊆ ↑((Tset.sigma Uset).image ff) := by
        rintro ⟨⟨l, hk⟩, u⟩ h
        change term ((l, hk), u) ≠ 0 at h
        by_cases hu : u ≤ m
        · by_cases hl : l ∈ D
          · by_cases hd : d.val - l ∈ D
            · let d₁ : D := ⟨d.val - l, hd⟩
              let d₂ : D := ⟨l, hl⟩
              let q : Idex := ((d₁, d₂), m - u, u)
              have hgetx : get x z ((d.1, k) - (l, hk)) (m - u) =
                  (((x.coeff d₁).coeff (m - u)).coeff (k - hk)).coeff z := by
                simp only [get]
                rw [Prod.mk_sub_mk]
                simp [d₁, hd]
              have hgety : get y 0 (l, hk) u =
                  (((y.coeff d₂).coeff u).coeff hk).coeff 0 := by
                simp only [get]
                simp [d₂, hl]
              have hxy : (-1 : ℂ) ^ TauCeti.koszulExponent p (m - u) u *
                  ((((x.coeff d₁).coeff (m - u)).coeff (k - hk)).coeff z *
                   (((y.coeff d₂).coeff u).coeff hk).coeff 0) ≠ 0 := by
                have h0 := h
                simp only [term] at h0
                rw [if_pos hu] at h0
                rw [hgetx, hgety] at h0
                exact h0
              have hx := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hxy).2).1
              have hy' := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hxy).2).2
              refine Finset.mem_image.mpr ⟨⟨q, k - hk, hk⟩, (hmemb q (k - hk, hk)).mpr
                ⟨⟨⟨Subtype.ext (sub_add_cancel _ _), ?_, ?_⟩, tsub_add_cancel_of_le hu⟩,
                  ?_, ?_, sub_add_cancel _ _⟩, rfl⟩
              · intro h0
                exact hx (by simp [Xf, q, h0])
              · intro h0
                exact hy' (by simp [Yf, q, h0])
              · intro h0
                exact hx (by simp [Xf, q, h0])
              · intro h0
                exact hy' (by simp [Yf, q, h0])
            · exfalso
              apply h
              simp only [term, hu, ite_true]
              have hgetx0 : get x z ((d.1, k) - (l, hk)) (m - u) = 0 := by
                simp only [get]
                rw [Prod.mk_sub_mk]
                simp [hd]
              rw [hgetx0, zero_mul, mul_zero]
          · exfalso
            apply h
            simp only [term, hu, ite_true]
            have hgety0 : get y 0 (l, hk) u = 0 := by
              simp only [get]
              simp [hl]
            rw [hgety0, mul_zero, mul_zero]
        · exfalso
          apply h
          simp [term, hu]
      refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
      rw [finsum_eq_sum_of_support_subset term hsub]
      rw [Finset.sum_image hi, Finset.sum_sigma, hanti, Finset.sum_product]
      refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun r hr => ?_
      rw [Set.Finite.mem_toFinset] at hq
      have hd := hq.1
      have hmr := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
      rw [HahnSeries.coeff_mul]
      let Xq : A0 := (x.coeff q.1).coeff r.1
      let Yq : A0 := (y.coeff q.2).coeff r.2
      change (-1 : ℂ) ^ TauCeti.koszulExponent p r.1 r.2 *
          (∑ ij ∈ Finset.antidiagonal Xq.isPWO_support Yq.isPWO_support k,
            (Xq.coeff ij.1 * Yq.coeff ij.2)).coeff z = _
      rw [show (∑ ij ∈ Finset.antidiagonal Xq.isPWO_support Yq.isPWO_support k,
            (Xq.coeff ij.1 * Yq.coeff ij.2)).coeff z =
          ∑ ij ∈ Finset.antidiagonal Xq.isPWO_support Yq.isPWO_support k,
            (Xq.coeff ij.1 * Yq.coeff ij.2).coeff z from
          map_sum lpCoeff (fun ij => Xq.coeff ij.1 * Yq.coeff ij.2)
            (Finset.antidiagonal Xq.isPWO_support Yq.isPWO_support k)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ij hij => ?_
      have hk := (Finset.mem_antidiagonal.mp hij).2.2
      have hle : r.2 ≤ m := by rw [← hmr]; exact le_add_self
      have hdm : (d.val, k) - (q.2.val, ij.2) = (q.1.val, ij.1) := by
        rw [← hd, ← hk, AddSubmonoid.coe_add, Prod.mk_sub_mk, add_sub_cancel_right,
          add_sub_cancel_right]
      have hmu : m - r.2 = r.1 := by rw [← hmr, add_tsub_cancel_right]
      -- the right Fourier factor is constant in the loop variable
      have hCcoeff : ∀ (c : ℂ) (w : ℤ),
          (LaurentPolynomial.C c).coeff w = if w = 0 then c else 0 := by
        intro c w
        have h := LaurentPolynomial.coeff_C_mul c (1 : LaurentPolynomial ℂ) w
        rw [mul_one] at h
        rw [h, LaurentPolynomial.coeff_one]
        by_cases hw : w = 0 <;> simp [hw]
      have hYz : Yq.coeff ij.2 = LaurentPolynomial.C ((Yq.coeff ij.2).coeff 0) := by
        refine LaurentPolynomial.ext fun w => ?_
        rw [hCcoeff]
        by_cases hw : w = 0
        · subst hw; simp
        · rw [if_neg hw]
          simpa [Yq] using hy q.2 r.2 ij.2 w hw
      have hprodC : (Xq.coeff ij.1 * Yq.coeff ij.2).coeff z =
          (Xq.coeff ij.1).coeff z * (Yq.coeff ij.2).coeff 0 := by
        conv_lhs => rw [hYz]
        rw [show Xq.coeff ij.1 * LaurentPolynomial.C ((Yq.coeff ij.2).coeff 0) =
            LaurentPolynomial.C ((Yq.coeff ij.2).coeff 0) * Xq.coeff ij.1 from mul_comm _ _]
        rw [LaurentPolynomial.coeff_C_mul]
        ring
      change (-1 : ℂ) ^ TauCeti.koszulExponent p r.1 r.2 *
          ((Xq.coeff ij.1 * Yq.coeff ij.2).coeff z) = _
      rw [hprodC]
      simp only [term, ff, hle, ite_true, hdm, hmu, get, dite_eq_left hd,
        dite_eq_left q.1.property, dite_eq_left q.2.property]
      rfl
    have hmat_mul : ∀ (X Y : Matrix J J R),
        (∀ i j d' m' k' z', z' ≠ 0 → ((((Y i j).coeff d').coeff m').coeff k').coeff z' = 0) →
        ∀ (i j : J) (d : D) (m : K →₀ ℕ) (k z : ℤ), TauCeti.OddSquarefree p m →
        (((((X * Y) i j).coeff d).coeff m).coeff k).coeff z =
          ∑ᶠ s : L × (K →₀ ℕ), if s.2 ≤ m then
            (((-1 : ℂ) ^ TauCeti.koszulExponent p (m - s.2) s.2) *
              (∑ r : J, (get (X i r) z ((d.1, k) - s.1) (m - s.2) *
                get (Y r j) 0 s.1 s.2))) else 0 := by
      intro X Y hy i j d m k z hm
      let coefAt : R →+ ℂ :=
        { toFun := fun a => ((((a.coeff d).coeff m).coeff k).coeff z)
          map_zero' := by simp
          map_add' := by
            intro a c
            change ((((a + c).coeff d).coeff m).coeff k).coeff z =
              ((((a.coeff d).coeff m).coeff k).coeff z) +
                ((((c.coeff d).coeff m).coeff k).coeff z)
            rw [TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add,
              HahnSeries.coeff_add]
            change (((a.coeff d).coeff m).coeff k +
              ((c.coeff d).coeff m).coeff k).coeff z = _
            simp [AddMonoidAlgebra.coeff_add] }
      let termR (r : J) (s : L × (K →₀ ℕ)) : ℂ :=
        if s.2 ≤ m then
          (((-1 : ℂ) ^ TauCeti.koszulExponent p (m - s.2) s.2) *
            (get (X i r) z ((d.1, k) - s.1) (m - s.2) *
              get (Y r j) 0 s.1 s.2)) else 0
      have hstep : ∀ r : J,
          ((((X i r * Y r j).coeff d).coeff m).coeff k).coeff z =
            ∑ᶠ s : L × (K →₀ ℕ), termR r s := by
        intro r
        exact (hcoef_mul (X i r) (Y r j)
          (fun d' m' k' z' hz => hy r j d' m' k' z' hz) d m k z hm).2
      have hfin : ∀ r : J, Function.HasFiniteSupport (fun s => termR r s) := by
        intro r
        exact (hcoef_mul (X i r) (Y r j)
          (fun d' m' k' z' hz => hy r j d' m' k' z' hz) d m k z hm).1
      have hsum_rhs :
          (∑ᶠ s : L × (K →₀ ℕ), if s.2 ≤ m then
            (((-1 : ℂ) ^ TauCeti.koszulExponent p (m - s.2) s.2) *
              (∑ r : J, (get (X i r) z ((d.1, k) - s.1) (m - s.2) *
                get (Y r j) 0 s.1 s.2))) else 0) =
          ∑ᶠ s : L × (K →₀ ℕ), ∑ r : J, termR r s := by
        refine finsum_congr fun s => ?_
        by_cases h : s.2 ≤ m
        · simp only [h, ite_true, termR, Finset.mul_sum]
        · simp [h, termR]
      change coefAt (∑ r : J, X i r * Y r j) = _
      rw [map_sum, hsum_rhs,
        finsum_sum_comm Finset.univ (fun s r => termR r s) (fun r _ => hfin r)]
      exact Finset.sum_congr rfl fun r _ => by
        change ((((X i r * Y r j).coeff d).coeff m).coeff k).coeff z =
          ∑ᶠ s : L × (K →₀ ℕ), termR r s
        exact hstep r
    let alpha (m' : K →₀ ℕ) (i' : J) : ℂ :=
      (-1 : ℂ) ^ (TauCeti.oddDegree p m' * δ i')
    let before (a : K) (m' : K →₀ ℕ) : ℕ := bulkBeforeExp degree a m'
    let mu (a : K) (m' : K →₀ ℕ) : ℂ :=
      (-1 : ℂ) ^ (if Odd (degree a) then before a (m' - Finsupp.single a 1) else 0)
    have hout_coord : ∀ (j' : J) (l : L) (m' : K →₀ ℕ) (z' : ℤ) (i' : J),
        b.repr (out j' l m' z') i' =
          if h : l.1 ∈ D then alpha m' i' * c i' j' ⟨l.1, h⟩ m' l.2 z' else 0 := by
      intro j' l m' z' i'
      simp only [out]
      by_cases h : l.1 ∈ D
      · simp only [dif_pos h]
        let sc (i : J) : ℂ := alpha m' i * c i j' ⟨l.1, h⟩ m' l.2 z'
        have hterm : (∑ i, (alpha m' i * c i j' ⟨l.1, h⟩ m' l.2 z') • b i) =
            ∑ i, sc i • b i := rfl
        rw [hterm]
        have hrepr : b.repr (∑ i, sc i • b i) =
            ∑ i, sc i • Finsupp.single i (1 : ℂ) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, b.repr_self]
        change b.repr (∑ i, sc i • b i) i' = _
        rw [hrepr]
        have hsumapply : ((∑ i, sc i • (Finsupp.single i (1 : ℂ) : J →₀ ℂ)) i') =
            ∑ i, sc i * (if i = i' then (1 : ℂ) else 0) := by
          classical
          have hgen : ∀ s : Finset J,
              ((∑ i ∈ s, sc i • (Finsupp.single i (1 : ℂ) : J →₀ ℂ)) i') =
                ∑ i ∈ s, sc i * (if i = i' then (1 : ℂ) else 0) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply,
                  Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, ih]
          simpa using hgen Finset.univ
        rw [hsumapply]
        rw [Finset.sum_eq_single i']
        · simp [sc]
        · intro i _ hi; simp [hi]
        · intro hi; exact (hi (Finset.mem_univ i')).elim
      · simp [h]
    have hτpar : ∀ (l : L) (m' : K →₀ ℕ) (n : ℕ),
        (bulk l m') n ≠ 0 → (TauCeti.oddDegree p m' : ZMod 2) = (n : ZMod 2) := by
      have hzmod2_eq : ∀ (x y : ZMod 2), (x = 1 ↔ y = 1) → x = y := by
        decide
      intro l m' n hn
      rw [hodd_mod m']
      apply hzmod2_eq
      rw [ZMod.intCast_eq_one_iff_odd, ZMod.natCast_eq_one_iff_odd]
      exact (hparity l m' n hn).symm
    have hMpar : ∀ (row col : J) (d' : D) (m' : K →₀ ℕ) (k' z' : ℤ),
        c row col d' m' k' z' ≠ 0 →
        (TauCeti.oddDegree p m' : ZMod 2) = (δ row : ZMod 2) + (δ col : ZMod 2) := by
      intro row col d' m' k' z' hne
      have hcoord : b.repr (out col (d'.1, k') m' z') row ≠ 0 := by
        rw [hout_coord]
        rw [dif_pos d'.2]
        have hsub : (⟨d'.1, d'.2⟩ : D) = d' := Subtype.ext rfl
        rw [hsub]
        simp only [alpha, ne_eq, mul_eq_zero, not_or]
        refine ⟨?_, hne⟩
        exact pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)
      let eK : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
      let bN := b.reindex eK
      let degN : Fin (Fintype.card J) → ℕ := fun a => δ (eK.symm a)
      have hbN : ∀ a, ∃ x, bN a = DirectSum.of _ (degN a) x := by
        intro a
        obtain ⟨x, hx⟩ := hb (eK.symm a)
        refine ⟨x, ?_⟩
        rw [Module.Basis.reindex_apply]
        exact hx
      have hcoordN : bN.repr (out col (d'.1, k') m' z') (eK row) ≠ 0 := by
        rw [Module.Basis.repr_reindex_apply]
        simpa [eK] using hcoord
      have hcompN := bulkRepr_ne_zero_component_ne_zero Y bN degN hbN
        (out col (d'.1, k') m' z') (eK row) hcoordN
      have hdeg : degN (eK row) = δ row := by
        simp [degN, eK]
      have hcomp : (out col (d'.1, k') m' z') (δ row) ≠ 0 := by
        have h := hcompN
        change (out col (d'.1, k') m' z') (degN (eK row)) ≠ 0 at h
        exact Eq.mp (congrArg (fun n : ℕ => (out col (d'.1, k') m' z') n ≠ 0) hdeg) h
      have hcolpar := ordinaryFourierSolutionValue_column_parity
        (Y := Y)
        degree p exponent character bulk hτpar bFin degFin hbFin (b col) (δ col) (hb col)
        (out col) (hcol col) (d'.1, k') m' z' (δ row) hcomp
      exact hcolpar
    have hzero_nonodd : ∀ (a : R) (d' : D) (m' : K →₀ ℕ) (k' z' : ℤ),
        ¬ TauCeti.OddSquarefree p m' →
        ((((a.coeff d').coeff m').coeff k').coeff z') = 0 := by
      intro a d' m' k' z' hmneg
      rw [TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hmneg]
      simp
    have hout_loop0 : ∀ (j' : J) (l : L) (m' : K →₀ ℕ),
        out j' l m' 0 = if l = 0 ∧ m' = 0 then b j' else 0 := by
      intro j' l m'
      have h := ordinaryFourierSolutionValue_loop_zero (Y := Y) degree exponent h00 character
        hchar0 bulk (b j') (out j') (hcol j') l m'
      convert h using 1
      congr 1
    let cupVal (i j : J) : ℂ := b.repr (xiClass * b j) i
    let A0c := LaurentSeries (LaurentPolynomial ℂ)
    let constR (c : ℂ) : R := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p (AlgHom.id A0c A0c)
        (HahnSeries.C (LaurentPolynomial.C c)))
    have hLC : ∀ (c : ℂ) (w : ℤ),
        (LaurentPolynomial.C c).coeff w = if w = 0 then c else 0 := by
      intro c w
      have h := LaurentPolynomial.coeff_C_mul c (1 : LaurentPolynomial ℂ) w
      rw [mul_one] at h
      rw [h, LaurentPolynomial.coeff_one]
      by_cases hw : w = 0 <;> simp [hw]
    have hcup_entry : ∀ i j : J, cup i j = constR (cupVal i j) := by
      intro i j
      rfl
    have hscalar_left_coeff : ∀ (c : ℂ) (a : R) (d : D) (m' : K →₀ ℕ) (k z : ℤ),
        (((((constR c * a).coeff d).coeff m').coeff k).coeff z) =
          c * ((((a.coeff d).coeff m').coeff k).coeff z) := by
      intro c a d m' k z
      dsimp only [constR]
      rw [TauCeti.NovikovSeries.coeff_single_zero_mul,
        TauCeti.SuperMvPowerSeries.coeff_C_mul]
      change (((HahnSeries.C (LaurentPolynomial.C c) *
        ((a.coeff d).coeff m')).coeff k).coeff z) = _
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        LaurentPolynomial.coeff_C_mul]
    have hscalar_right_coeff : ∀ (c : ℂ) (a : R) (d : D) (m' : K →₀ ℕ) (k z : ℤ),
        (((((a * constR c).coeff d).coeff m').coeff k).coeff z) =
          ((((a.coeff d).coeff m').coeff k).coeff z) * c := by
      intro c a d m' k z
      dsimp only [constR]
      rw [TauCeti.NovikovSeries.coeff_mul_single_zero,
        TauCeti.SuperMvPowerSeries.coeff_mul_C]
      have hσ : ((AlgHom.id A0c A0c) ^ TauCeti.oddDegree p m') = AlgHom.id A0c A0c :=
        one_pow _
      rw [hσ, AlgHom.id_apply]
      change (((((a.coeff d).coeff m') *
        HahnSeries.C (LaurentPolynomial.C c)).coeff k).coeff z) = _
      rw [HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero]
      rw [show ((((a.coeff d).coeff m').coeff k) * LaurentPolynomial.C c).coeff z =
          (((a.coeff d).coeff m').coeff k).coeff z * c from by
        calc
          ((((a.coeff d).coeff m').coeff k) * LaurentPolynomial.C c).coeff z
              = (LaurentPolynomial.C c * ((a.coeff d).coeff m').coeff k).coeff z := by
                  rw [mul_comm]
          _ = c * (((a.coeff d).coeff m').coeff k).coeff z := by
                  rw [LaurentPolynomial.coeff_C_mul]
          _ = (((a.coeff d).coeff m').coeff k).coeff z * c := by rw [mul_comm]]
    have hconst_coeff : ∀ (c : ℂ) (d' : D) (m' : K →₀ ℕ) (k' z' : ℤ),
        (((((constR c).coeff d').coeff m').coeff k').coeff z') =
          if d' = 0 ∧ m' = 0 ∧ k' = 0 ∧ z' = 0 then c else 0 := by
      intro c d' m' k' z'
      dsimp only [constR]
      rw [TauCeti.NovikovSeries.coeff_single]
      by_cases hd : d' = 0
      · subst hd
        rw [Pi.single_eq_same]
        change ((((TauCeti.SuperMvPowerSeries.C p (AlgHom.id A0c A0c)
          (HahnSeries.C (LaurentPolynomial.C c))).coeff m').coeff k').coeff z') = _
        by_cases hm : m' = 0
        · subst hm
          rw [TauCeti.SuperMvPowerSeries.coeff_zero_C]
          change (((HahnSeries.C (LaurentPolynomial.C c)).coeff k').coeff z') = _
          rw [HahnSeries.C_apply, HahnSeries.coeff_single]
          by_cases hk : k' = 0
          · subst hk
            rw [if_pos rfl, hLC]
            by_cases hz : z' = 0
            · subst hz; simp
            · simp [hz]
          · rw [if_neg (by simp [hk])]
            simp [hk]
        · rw [TauCeti.SuperMvPowerSeries.C_apply,
            TauCeti.SuperMvPowerSeries.coeff_monomial_ne hm]
          simp [hm]
      · rw [Pi.single_eq_of_ne (by simpa using hd)]
        simp [hd]
    have hcup_zero : ∀ (i j : J) (d' : D) (m' : K →₀ ℕ) (k' z' : ℤ),
        z' ≠ 0 → ((((cup i j).coeff d').coeff m').coeff k').coeff z' = 0 := by
      intro i j d' m' k' z' hz
      rw [hcup_entry, hconst_coeff]
      have hcond : ¬ (d' = 0 ∧ m' = 0 ∧ k' = 0 ∧ z' = 0) := by
        intro h; exact hz h.2.2.2
      rw [if_neg hcond]
    have hbrepr_component : ∀ (z : H) (i : J), b.repr z i ≠ 0 → z (δ i) ≠ 0 := by
      intro z i hi
      let eA : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
      let bA := b.reindex eA
      let degA : Fin (Fintype.card J) → ℕ := fun a => δ (eA.symm a)
      have hbA : ∀ a, ∃ x, bA a = DirectSum.of _ (degA a) x := by
        intro a
        obtain ⟨x, hx⟩ := hb (eA.symm a)
        refine ⟨x, ?_⟩
        rw [Module.Basis.reindex_apply]
        exact hx
      have hiA : bA.repr z (eA i) ≠ 0 := by
        rw [Module.Basis.repr_reindex_apply]
        simpa [eA] using hi
      have hcomp := bulkRepr_ne_zero_component_ne_zero Y bA degA hbA z (eA i) hiA
      have hdeg : degA (eA i) = δ i := by
        simp [degA, eA]
      change z (δ i) ≠ 0
      exact Eq.mp (congrArg (fun n : ℕ => z n ≠ 0) hdeg) hcomp
    have hnegpow : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
      intro a b h
      have key : ∀ n : ℕ, (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n % 2) := fun n => by
        conv_lhs => rw [show n = n % 2 + 2 * (n / 2) from (Nat.mod_add_div n 2).symm]
        rw [pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, mul_one]
      rw [key a, key b, h]
    have halpha_congr : ∀ (m' : K →₀ ℕ) (i r : J),
        (δ i : ZMod 2) = (δ r : ZMod 2) → alpha m' i = alpha m' r := by
      intro m' i r h
      dsimp only [alpha]
      apply hnegpow
      have hcast : ((TauCeti.oddDegree p m' * δ i : ℕ) : ZMod 2) =
          ((TauCeti.oddDegree p m' * δ r : ℕ) : ZMod 2) := by
        rw [Nat.cast_mul, Nat.cast_mul, h]
      exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mp hcast
    have hcup_parity : ∀ i r : J, cupVal i r ≠ 0 → (δ i : ZMod 2) = (δ r : ZMod 2) := by
      intro i r hne
      obtain ⟨x, hx⟩ := hb r
      have hprod : xiClass * b r = DirectSum.of _ (2 + δ r)
          ((TopCat.of (ComplexPoint Y.over)).singularCup ℂ
            (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
            2 (δ r) (2 + δ r) rfl ξ x) := by
        have hmul := ordinaryCohomologyRing_of_mul_of (ComplexPoint Y.over)
          (p := 2) (q := δ r) (n := 2 + δ r) rfl ξ x
        simpa [xiClass, hx] using hmul
      have hcoord := hbrepr_component (xiClass * b r) i hne
      rw [hprod] at hcoord
      by_contra hneδ
      have hnatne : δ i ≠ 2 + δ r := by
        intro heq
        apply hneδ
        have hc := congrArg (fun n : ℕ => (n : ZMod 2)) heq
        have h2eq : ((2 + δ r : ℕ) : ZMod 2) = (δ r : ZMod 2) := by
          push_cast
          rw [show (2 : ZMod 2) = 0 by decide]
          ring
        rwa [h2eq] at hc
      exact hcoord (DirectSum.of_eq_of_ne _ _ _ hnatne)
    have hxi_out_coord : ∀ (j : J) (l : L) (m' : K →₀ ℕ) (z' : ℤ) (i : J),
        b.repr (xiClass * out j l m' z') i =
          if h : l.1 ∈ D then alpha m' i *
            (∑ r : J, c r j ⟨l.1, h⟩ m' l.2 z' * cupVal i r) else 0 := by
      intro j l m' z' i
      dsimp only [out]
      by_cases h : l.1 ∈ D
      · simp only [dif_pos h]
        have hmul : xiClass *
            (∑ r : J, (alpha m' r * c r j ⟨l.1, h⟩ m' l.2 z') • b r) =
            ∑ r : J, (alpha m' r * c r j ⟨l.1, h⟩ m' l.2 z') •
              (xiClass * b r) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [mul_smul_comm]
        rw [hmul, map_sum]
        have hsumapply :
            (∑ r : J, b.repr ((alpha m' r * c r j ⟨l.1, h⟩ m' l.2 z') •
              (xiClass * b r))) i =
            ∑ r : J, b.repr ((alpha m' r * c r j ⟨l.1, h⟩ m' l.2 z') •
              (xiClass * b r)) i := by
          classical
          have hgen : ∀ s : Finset J,
              (∑ r ∈ s, b.repr ((alpha m' r * c r j ⟨l.1, h⟩ m' l.2 z') •
                (xiClass * b r))) i =
              ∑ r ∈ s, b.repr ((alpha m' r * c r j ⟨l.1, h⟩ m' l.2 z') •
                (xiClass * b r)) i := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
          simpa using hgen Finset.univ
        rw [hsumapply]
        have hterm : ∀ r : J,
            b.repr ((alpha m' r * c r j ⟨l.1, h⟩ m' l.2 z') • (xiClass * b r)) i =
              alpha m' i * (c r j ⟨l.1, h⟩ m' l.2 z' * cupVal i r) := by
          intro r
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
          by_cases hcr : cupVal i r = 0
          · simp [cupVal, hcr]
          · have halpha := halpha_congr m' i r (hcup_parity i r hcr)
            rw [halpha]
            dsimp only [cupVal]
            ring
        trans (∑ r : J, alpha m' i *
            (c r j ⟨l.1, h⟩ m' l.2 z' * cupVal i r))
        · refine Finset.sum_congr rfl fun r _ => ?_
          exact hterm r
        · rw [← Finset.mul_sum]
      · simp [h]
    have hcrossSwap : ∀ (M N : K →₀ ℕ), TauCeti.OddSquarefree p (M + N) →
        TauCeti.koszulExponent p M N + TauCeti.koszulExponent p N M =
          TauCeti.oddDegree p M * TauCeti.oddDegree p N := by
      intro M N hMN
      classical
      let S : Finset K := M.support ∪ N.support
      have hodd : ∀ M' : K →₀ ℕ, M'.support ⊆ S →
          TauCeti.oddDegree p M' =
            ∑ a ∈ S, if p a = 1 then M' a else 0 := by
        intro M' hsub
        rw [TauCeti.oddDegree_apply]
        change (∑ a ∈ M'.support, if p a = 1 then M' a else 0) = _
        exact Finset.sum_subset hsub fun a _ ha => by
          rw [Finsupp.notMem_support_iff.mp ha]; simp
      have hcross : ∀ A B : K →₀ ℕ, A.support ⊆ S → B.support ⊆ S →
          TauCeti.koszulExponent p A B =
            ∑ a ∈ S, ∑ b ∈ S,
              if b < a ∧ p a = 1 ∧ p b = 1 then B b * A a else 0 := by
        intro A B hA hB
        rw [TauCeti.koszulExponent_apply]
        change (∑ a ∈ A.support, ∑ b ∈ B.support,
            if b < a ∧ p a = 1 ∧ p b = 1 then B b * A a else 0) = _
        rw [Finset.sum_subset hA fun a _ ha => by
          rw [Finsupp.notMem_support_iff.mp ha]; simp]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_subset hB fun b _ hb => by
          rw [Finsupp.notMem_support_iff.mp hb]; simp]
      have hSM := hodd M Finset.subset_union_left
      have hSN := hodd N Finset.subset_union_right
      have hKMN := hcross M N Finset.subset_union_left Finset.subset_union_right
      have hKNM := hcross N M Finset.subset_union_right Finset.subset_union_left
      rw [hKMN, hKNM, hSM, hSN, Finset.sum_mul_sum,
        Finset.sum_comm (s := S) (t := S) (f := fun a b =>
          if b < a ∧ p a = 1 ∧ p b = 1 then M b * N a else 0),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : p a = 1
      · by_cases hb : p b = 1
        · rcases lt_trichotomy a b with hab | rfl | hab
          · simp [ha, hb, hab, hab.not_gt] <;> ring
          · have h1 := TauCeti.oddSquarefree_iff.mp hMN a ha
            rw [Finsupp.add_apply] at h1
            have h2 : M a = 0 ∨ N a = 0 := by omega
            rcases h2 with h2 | h2 <;> simp [ha, hb, h2]
          · simp [ha, hb, hab, hab.not_gt] <;> ring
        · simp [hb]
      · simp [ha]
    have hsign_core : ∀ (u' m1 : K →₀ ℕ) (i r : J),
        TauCeti.OddSquarefree p (m1 + u') →
        (TauCeti.oddDegree p m1 : ZMod 2) = (δ i : ZMod 2) + (δ r : ZMod 2) →
        ((-1 : ℂ) ^ TauCeti.koszulExponent p u' m1) * alpha m1 i * alpha u' r =
          alpha (m1 + u') i * ((-1 : ℂ) ^ TauCeti.koszulExponent p m1 u') := by
      intro u' m1 i r hs hpar
      have hcross := hcrossSwap u' m1 (by rwa [add_comm] at hs)
      have hfac' : ((-1 : ℂ) ^ TauCeti.koszulExponent p u' m1) * alpha u' r =
          ((-1 : ℂ) ^ TauCeti.koszulExponent p m1 u') * alpha u' i := by
        change ((-1 : ℂ) ^ TauCeti.koszulExponent p u' m1) *
            ((-1 : ℂ) ^ (TauCeti.oddDegree p u' * δ r)) =
          ((-1 : ℂ) ^ TauCeti.koszulExponent p m1 u') *
            ((-1 : ℂ) ^ (TauCeti.oddDegree p u' * δ i))
        rw [← pow_add, ← pow_add]
        apply hnegpow
        have hswap2 : ∀ a b c d : ZMod 2, a + b = c + d → a + c = b + d := by
          decide
        have hcast : ((TauCeti.koszulExponent p u' m1 +
              TauCeti.oddDegree p u' * δ r : ℕ) : ZMod 2) =
            ((TauCeti.koszulExponent p m1 u' +
              TauCeti.oddDegree p u' * δ i : ℕ) : ZMod 2) := by
          push_cast
          have hcz : ((TauCeti.koszulExponent p u' m1 : ℕ) : ZMod 2) +
              ((TauCeti.koszulExponent p m1 u' : ℕ) : ZMod 2) =
              ((TauCeti.oddDegree p u' : ℕ) : ZMod 2) *
                ((TauCeti.oddDegree p m1 : ℕ) : ZMod 2) := by
            rw [← Nat.cast_add, ← Nat.cast_mul, hcross]
          have hparz : ((TauCeti.oddDegree p m1 : ℕ) : ZMod 2) =
              (δ i : ZMod 2) + (δ r : ZMod 2) := hpar
          have hmul : ((TauCeti.oddDegree p u' : ℕ) : ZMod 2) *
                ((TauCeti.oddDegree p m1 : ℕ) : ZMod 2) =
              ((TauCeti.oddDegree p u' : ℕ) : ZMod 2) * (δ r : ZMod 2) +
                ((TauCeti.oddDegree p u' : ℕ) : ZMod 2) * (δ i : ZMod 2) := by
            rw [hparz]; ring
          exact hswap2 _ _ _ _ (hcz.trans hmul)
        exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mp hcast
      have hαadd : alpha (m1 + u') i = alpha m1 i * alpha u' i := by
        dsimp only [alpha]
        rw [map_add, Nat.add_mul, pow_add]
      rw [hαadd]
      calc
        ((-1 : ℂ) ^ TauCeti.koszulExponent p u' m1) * alpha m1 i * alpha u' r
            = alpha m1 i * (((-1 : ℂ) ^ TauCeti.koszulExponent p u' m1) * alpha u' r) := by
                ring
        _ = alpha m1 i * (((-1 : ℂ) ^ TauCeti.koszulExponent p m1 u') * alpha u' i) := by
                rw [hfac']
        _ = alpha m1 i * alpha u' i * ((-1 : ℂ) ^ TauCeti.koszulExponent p m1 u') := by
                ring
    have hα_add : ∀ (x y : K →₀ ℕ) (i' : J),
        alpha (x + y) i' = alpha x i' * alpha y i' := by
      intro x y i'
      dsimp only [alpha]
      rw [map_add, Nat.add_mul, pow_add]
    have hOS_mono : ∀ {M N : K →₀ ℕ}, TauCeti.OddSquarefree p M → N ≤ M →
        TauCeti.OddSquarefree p N := by
      intro M N hM hNM
      rw [TauCeti.oddSquarefree_iff] at hM ⊢
      intro i hi
      exact le_trans ((Finsupp.le_def.mp hNM) i) (hM i hi)
    have hsubadd : ∀ (m' : K →₀ ℕ) (a : K), 1 ≤ m' a →
        (m' - Finsupp.single a 1) + Finsupp.single a 1 = m' := by
      intro m' a hma
      apply Finsupp.ext
      intro i
      rw [Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hia : i = a
      · subst hia
        simp only [Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_eq_of_ne hia]
        omega
    have hflc_before : ∀ (a : K) (m t : K →₀ ℕ),
        TauCeti.OddSquarefree p m → t ≤ m → 1 ≤ t a →
        mu a m * (fourierLeftBulkCoefficient degree a (t - Finsupp.single a 1) : ℂ) =
          ((-1 : ℂ) ^ (if Odd (degree a) then before a (m - t) else 0)) * (t a : ℂ) := by
      intro a m t hm ht hta
      have hOS_t := hOS_mono hm ht
      let u : K →₀ ℕ := t - Finsupp.single a 1
      have huadd : u + Finsupp.single a 1 = t := hsubadd t a hta
      have hnr : ¬ ∃ i, Odd (degree i) ∧ 1 < u i + Finsupp.single a 1 i := by
        rintro ⟨i, hi, hgt⟩
        have hmi : t i ≤ 1 :=
          TauCeti.oddSquarefree_iff.mp hOS_t i ((hp_odd i).mpr hi)
        have hsum : u i + Finsupp.single a 1 i = t i := by
          rw [← Finsupp.add_apply, huadd]
        omega
      have hflc := fourierLeftBulkCoefficient_of_not_repeated degree a u hnr
      have hmeq : m - Finsupp.single a 1 = (m - t) + u := by
        apply Finsupp.ext
        intro i
        rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.tsub_apply]
        by_cases hia : i = a
        · subst hia
          simp only [Finsupp.single_eq_same]
          have hle : t i ≤ m i := (Finsupp.le_def.mp ht) i
          omega
        · rw [Finsupp.single_eq_of_ne hia]
          have hle : t i ≤ m i := (Finsupp.le_def.mp ht) i
          omega
      have hbef_add : before a (m - Finsupp.single a 1) =
          before a (m - t) + before a u := by
        dsimp only [before]
        rw [hmeq, bulkBeforeExp_add]
      have hflc_eq : (fourierLeftBulkCoefficient degree a u : ℂ) =
          ((-1 : ℂ) ^ (if Odd (degree a) then before a u else 0)) * (t a : ℂ) := by
        rw [hflc]
        have hbef_u : u.sum (fun i n => if i < a ∧ Odd (degree i) then n else 0) =
            before a u := by
          dsimp only [before]
          rw [bulkBeforeExp_def]
        have hu_coeff : u a + 1 = t a := by
          dsimp only [u]
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        push_cast
        rw [hbef_u]
        have huC : (u a : ℂ) + 1 = (t a : ℂ) := by exact_mod_cast hu_coeff
        rw [huC]
      have hmu_exp :
          (-1 : ℂ) ^ (if Odd (degree a) then before a (m - Finsupp.single a 1) else 0) =
            ((-1 : ℂ) ^ (if Odd (degree a) then before a (m - t) else 0)) *
              ((-1 : ℂ) ^ (if Odd (degree a) then before a u else 0)) := by
        rw [hbef_add]
        by_cases hodd : Odd (degree a)
        · rw [if_pos hodd, if_pos hodd, if_pos hodd, pow_add]
        · simp [hodd]
      have hsq : ((-1 : ℂ) ^ (if Odd (degree a) then before a u else 0)) *
          ((-1 : ℂ) ^ (if Odd (degree a) then before a u else 0)) = 1 := by
        rw [← pow_add]
        have he : (if Odd (degree a) then before a u else 0) +
            (if Odd (degree a) then before a u else 0) =
            2 * (if Odd (degree a) then before a u else 0) := by omega
        rw [he, pow_mul]
        norm_num
      dsimp only [mu]
      rw [hmu_exp, hflc_eq]
      calc
        (((-1 : ℂ) ^ (if Odd (degree a) then before a (m - t) else 0)) *
            ((-1 : ℂ) ^ (if Odd (degree a) then before a u else 0))) *
            (((-1 : ℂ) ^ (if Odd (degree a) then before a u else 0)) * (t a : ℂ))
            = ((-1 : ℂ) ^ (if Odd (degree a) then before a (m - t) else 0)) *
                (((-1 : ℂ) ^ (if Odd (degree a) then before a u else 0)) *
                  ((-1 : ℂ) ^ (if Odd (degree a) then before a u else 0))) * (t a : ℂ) := by
              ring
        _ = ((-1 : ℂ) ^ (if Odd (degree a) then before a (m - t) else 0)) * (t a : ℂ) := by
              rw [hsq]; ring
    have hbulk_factor : ∀ (a : K) (m t : K →₀ ℕ) (i r : J),
        TauCeti.OddSquarefree p m → TauCeti.OddSquarefree p t → t ≤ m → 1 ≤ t a →
        (TauCeti.oddDegree p (m - t) : ZMod 2) = (δ i : ZMod 2) + (δ r : ZMod 2) →
        ((-1 : ℂ) ^ (if Odd (degree a) then before a (m - t) else 0)) *
            alpha (Finsupp.single a 1) r =
          ((-1 : ℂ) ^ TauCeti.koszulExponent p (m - t) (Finsupp.single a 1)) *
            alpha (Finsupp.single a 1) i := by
      intro a m t i r hm ht hle hta hpar
      have hOS_m1 := hOS_mono hm (show m - t ≤ m from tsub_le_self)
      have hOS_t := hOS_mono hm hle
      have hz2zero : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
      have hp_iff : ∀ k : K, Odd (degree k) ↔ p k = 1 := fun k => (hp_odd k).symm
      by_cases haodd : Odd (degree a)
      · have hpa : p a = 1 := (hp_odd a).mpr haodd
        have hta1 : t a = 1 := by
          have hle1 : t a ≤ 1 := TauCeti.oddSquarefree_iff.mp hOS_t a hpa
          omega
        have hma1 : m a = 1 := by
          have hle1 : m a ≤ 1 := TauCeti.oddSquarefree_iff.mp hm a hpa
          have hge1 : 1 ≤ m a := le_trans hta ((Finsupp.le_def.mp hle) a)
          omega
        have hm1a : (m - t) a = 0 := by
          rw [Finsupp.tsub_apply]
          have hle_ta : t a ≤ m a := (Finsupp.le_def.mp hle) a
          omega
        have hpart : bulkBeforeExp degree a (m - t) + bulkAfterExp degree a (m - t) =
            TauCeti.oddDegree p (m - t) := by
          rw [bulkBeforeExp_def, bulkAfterExp_def, TauCeti.oddDegree_apply]
          change (∑ i ∈ (m - t).support,
              (if i < a ∧ Odd (degree i) then (m - t) i else 0)) +
            (∑ i ∈ (m - t).support,
              (if Odd (degree i) ∧ a < i then (m - t) i else 0)) =
            ∑ i ∈ (m - t).support, (if p i = 1 then (m - t) i else 0)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hia : i ≠ a := by
            intro h; subst h
            exact (Finsupp.mem_support_iff.mp hi) hm1a
          by_cases hiO : Odd (degree i)
          · have hp_i : p i = 1 := (hp_odd i).mpr hiO
            rw [if_pos hp_i]
            rcases lt_or_gt_of_ne hia with hlt | hgt
            · rw [if_pos ⟨hlt, hiO⟩,
                if_neg (by rintro ⟨_, hgt2⟩; exact lt_asymm hlt hgt2), add_zero]
            · rw [if_neg (by rintro ⟨hlt2, _⟩; exact lt_asymm hgt hlt2),
                if_pos ⟨hiO, hgt⟩, zero_add]
          · have hp_i : p i = 0 := hz2zero (p i) (fun h1 => hiO ((hp_odd i).mp h1))
            rw [if_neg (by simp [hiO]), if_neg (by simp [hiO]),
              if_neg (by simp [hp_i])]
        have hpow_eq :
            ((-1 : ℂ) ^ bulkBeforeExp degree a (m - t)) * ((-1 : ℂ) ^ δ r) =
              ((-1 : ℂ) ^ bulkAfterExp degree a (m - t)) * ((-1 : ℂ) ^ δ i) := by
          rw [← pow_add, ← pow_add]
          apply hnegpow
          apply (ZMod.natCast_eq_natCast_iff' _ _ 2).mp
          push_cast
          have hpartZ : (bulkBeforeExp degree a (m - t) : ZMod 2) +
              (bulkAfterExp degree a (m - t) : ZMod 2) =
              (TauCeti.oddDegree p (m - t) : ZMod 2) := by
            rw [← Nat.cast_add, hpart]
          have hparZ : (TauCeti.oddDegree p (m - t) : ZMod 2) =
              (δ i : ZMod 2) + (δ r : ZMod 2) := hpar
          have hswap2 : ∀ x y z w : ZMod 2, x + y = z + w → x + z = y + w := by decide
          exact hswap2 _ _ _ _ (by rw [hpartZ, hparZ]; ring)
        have hk : TauCeti.koszulExponent p (m - t) (Finsupp.single a 1) =
            bulkAfterExp degree a (m - t) := by
          rw [show TauCeti.koszulExponent p (m - t) (Finsupp.single a 1) =
              bulkCrossExp degree (m - t) (Finsupp.single a 1) from
              (bulkCrossExp_eq_koszulExponent degree p hp_iff _ _).symm,
            bulkCrossExp_single_right]
          simp [haodd]
        have hαr : alpha (Finsupp.single a 1) r = (-1 : ℂ) ^ δ r := by
          dsimp only [alpha]
          rw [TauCeti.oddDegree_single]
          simp [hpa]
        have hαi : alpha (Finsupp.single a 1) i = (-1 : ℂ) ^ δ i := by
          dsimp only [alpha]
          rw [TauCeti.oddDegree_single]
          simp [hpa]
        dsimp only [before]
        rw [if_pos haodd, hk, hαr, hαi]
        exact hpow_eq
      · have hpa : p a = 0 := hz2zero (p a) (fun h1 => haodd ((hp_odd a).mp h1))
        have hk : TauCeti.koszulExponent p (m - t) (Finsupp.single a 1) = 0 := by
          rw [show TauCeti.koszulExponent p (m - t) (Finsupp.single a 1) =
              bulkCrossExp degree (m - t) (Finsupp.single a 1) from
              (bulkCrossExp_eq_koszulExponent degree p hp_iff _ _).symm,
            bulkCrossExp_single_right]
          simp [haodd]
        have hαr : alpha (Finsupp.single a 1) r = 1 := by
          dsimp only [alpha]
          rw [TauCeti.oddDegree_single]
          simp [hpa]
        have hαi : alpha (Finsupp.single a 1) i = 1 := by
          dsimp only [alpha]
          rw [TauCeti.oddDegree_single]
          simp [hpa]
        dsimp only [before]
        rw [if_neg haodd, hk, hαr, hαi]
    have hksign_add : ∀ (A B C : K →₀ ℕ),
        (-1 : ℂ) ^ TauCeti.koszulExponent p A (B + C) =
          ((-1 : ℂ) ^ TauCeti.koszulExponent p A B) *
            ((-1 : ℂ) ^ TauCeti.koszulExponent p A C) := by
      intro A B C
      have hp_iff : ∀ k : K, Odd (degree k) ↔ p k = 1 := fun k => (hp_odd k).symm
      have hk : TauCeti.koszulExponent p A (B + C) =
          TauCeti.koszulExponent p A B + TauCeti.koszulExponent p A C := by
        have hEq : bulkCrossExp degree A (B + C) =
            bulkCrossExp degree A B + bulkCrossExp degree A C :=
          bulkCrossExp_add_right degree A B C
        simpa only [bulkCrossExp_eq_koszulExponent degree p hp_iff] using hEq
      rw [hk, pow_add]
    have hbulk_step : ∀ (a : K) (m t : K →₀ ℕ) (i r : J),
        TauCeti.OddSquarefree p m → TauCeti.OddSquarefree p t → t ≤ m → 1 ≤ t a →
        (TauCeti.oddDegree p (m - t) : ZMod 2) = (δ i : ZMod 2) + (δ r : ZMod 2) →
        ((-1 : ℂ) ^ TauCeti.koszulExponent p (t - Finsupp.single a 1) (m - t)) *
          alpha (m - t) i *
          (mu a m * (fourierLeftBulkCoefficient degree a (t - Finsupp.single a 1) : ℂ)) *
          alpha t r =
        alpha m i * ((-1 : ℂ) ^ TauCeti.koszulExponent p (m - t) t) * (t a : ℂ) := by
      intro a m t i r hm ht hle hta hpar
      let u : K →₀ ℕ := t - Finsupp.single a 1
      let e : K →₀ ℕ := Finsupp.single a 1
      have huadd : u + e = t := hsubadd t a hta
      have hma : 1 ≤ m a := le_trans hta ((Finsupp.le_def.mp hle) a)
      have hmeadd : (m - e) + e = m := hsubadd m a hma
      have hmsum_u : (m - t) + u = m - e := by
        apply Finsupp.ext
        intro j
        rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.tsub_apply, Finsupp.tsub_apply]
        by_cases hja : j = a
        · subst hja
          simp only [e, Finsupp.single_eq_same]
          have hle_j : t j ≤ m j := (Finsupp.le_def.mp hle) j
          omega
        · simp only [e, Finsupp.single_eq_of_ne hja]
          have hle_j : t j ≤ m j := (Finsupp.le_def.mp hle) j
          omega
      have hs : TauCeti.OddSquarefree p ((m - t) + u) := by
        rw [hmsum_u]
        exact hOS_mono hm (show m - e ≤ m from tsub_le_self)
      have hsign := hsign_core u (m - t) i r hs hpar
      have hαt : alpha t r = alpha u r * alpha e r := by
        have h := hα_add u e r
        rwa [huadd] at h
      have hαm : alpha m i = alpha (m - e) i * alpha e i := by
        have h := hα_add (m - e) e i
        rwa [hmeadd] at h
      have hmu := hflc_before a m t hm hle hta
      have hfac := hbulk_factor a m t i r hm ht hle hta hpar
      have hsign_add := hksign_add (m - t) u e
      let s_bef : ℂ := (-1 : ℂ) ^ (if Odd (degree a) then before a (m - t) else 0)
      change ((-1 : ℂ) ^ TauCeti.koszulExponent p u (m - t)) * alpha (m - t) i *
          (mu a m * (fourierLeftBulkCoefficient degree a u : ℂ)) * alpha t r =
        alpha m i * ((-1 : ℂ) ^ TauCeti.koszulExponent p (m - t) t) * (t a : ℂ)
      calc
        ((-1 : ℂ) ^ TauCeti.koszulExponent p u (m - t)) * alpha (m - t) i *
              (mu a m * (fourierLeftBulkCoefficient degree a u : ℂ)) * alpha t r
            = (((-1 : ℂ) ^ TauCeti.koszulExponent p u (m - t)) * alpha (m - t) i *
                alpha u r) * (mu a m * (fourierLeftBulkCoefficient degree a u : ℂ)) *
                alpha e r := by
              rw [hαt]; ring
        _ = (alpha ((m - t) + u) i * ((-1 : ℂ) ^ TauCeti.koszulExponent p (m - t) u)) *
              (mu a m * (fourierLeftBulkCoefficient degree a u : ℂ)) * alpha e r := by
              rw [hsign]
        _ = alpha (m - e) i * ((-1 : ℂ) ^ TauCeti.koszulExponent p (m - t) u) *
              (s_bef * (t a : ℂ)) * alpha e r := by
              rw [hmsum_u]
              have hmu' : mu a m * (fourierLeftBulkCoefficient degree a u : ℂ) =
                  s_bef * (t a : ℂ) := by
                simpa only [s_bef, u] using hmu
              rw [hmu']
        _ = alpha (m - e) i * ((-1 : ℂ) ^ TauCeti.koszulExponent p (m - t) u) *
              (s_bef * alpha e r) * (t a : ℂ) := by ring
        _ = alpha (m - e) i * ((-1 : ℂ) ^ TauCeti.koszulExponent p (m - t) u) *
              (((-1 : ℂ) ^ TauCeti.koszulExponent p (m - t) e) * alpha e i) *
              (t a : ℂ) := by
              have hfac' : s_bef * alpha e r =
                  ((-1 : ℂ) ^ TauCeti.koszulExponent p (m - t) e) * alpha e i := by
                simpa only [s_bef, e] using hfac
              rw [hfac']
        _ = (alpha (m - e) i * alpha e i) *
              (((-1 : ℂ) ^ TauCeti.koszulExponent p (m - t) u) *
                ((-1 : ℂ) ^ TauCeti.koszulExponent p (m - t) e)) * (t a : ℂ) := by ring
        _ = alpha m i * ((-1 : ℂ) ^ TauCeti.koszulExponent p (m - t) (u + e)) *
              (t a : ℂ) := by
              rw [hαm, ← hsign_add]
        _ = alpha m i * ((-1 : ℂ) ^ TauCeti.koszulExponent p (m - t) t) * (t a : ℂ) := by
              rw [huadd]
    let coefR (d' : D) (m' : K →₀ ℕ) (k' z' : ℤ) : R →+ ℂ :=
      { toFun := fun a => ((((a.coeff d').coeff m').coeff k').coeff z')
        map_zero' := by simp
        map_add' := by
          intro a c
          change ((((a + c).coeff d').coeff m').coeff k').coeff z' =
            ((((a.coeff d').coeff m').coeff k').coeff z') +
              ((((c.coeff d').coeff m').coeff k').coeff z')
          rw [TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add,
            HahnSeries.coeff_add]
          change (((a.coeff d').coeff m').coeff k' +
            ((c.coeff d').coeff m').coeff k').coeff z' = _
          simp [AddMonoidAlgebra.coeff_add] }
    have hM_cup_coeff : ∀ (i j : J) (d' : D) (m' : K →₀ ℕ) (k' z' : ℤ),
        (((((M * cup) i j).coeff d').coeff m').coeff k').coeff z' =
          ∑ r : J, ((((M i r).coeff d').coeff m').coeff k').coeff z' * cupVal r j := by
      intro i j d' m' k' z'
      change coefR d' m' k' z' ((M * cup) i j) = _
      rw [Matrix.mul_apply, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      change coefR d' m' k' z' (M i r * cup r j) = _
      rw [hcup_entry]
      exact hscalar_right_coeff (cupVal r j) (M i r) d' m' k' z'
    have hcup_M_coeff : ∀ (i j : J) (d' : D) (m' : K →₀ ℕ) (k' z' : ℤ),
        (((((cup * M) i j).coeff d').coeff m').coeff k').coeff z' =
          ∑ r : J, cupVal i r * ((((M r j).coeff d').coeff m').coeff k').coeff z' := by
      intro i j d' m' k' z'
      change coefR d' m' k' z' ((cup * M) i j) = _
      rw [Matrix.mul_apply, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      change coefR d' m' k' z' (cup i r * M r j) = _
      rw [hcup_entry]
      exact hscalar_left_coeff (cupVal i r) (M r j) d' m' k' z'
    have hQzero : ∀ (i j : J) (d' : D) (m' : K →₀ ℕ) (k' z' : ℤ),
        z' ≠ 0 → ((((Q i j).coeff d').coeff m').coeff k').coeff z' = 0 := by
      intro i j d' m' k' z' hz
      dsimp only [coef] at hQ
      have h := hQ i j d' m' k' z'
      rw [h, if_neg hz]
    have hM_Q_coeff : ∀ (i j : J) (d' : D) (m' : K →₀ ℕ) (k' z' : ℤ),
        TauCeti.OddSquarefree p m' →
        (((((M * Q) i j).coeff d').coeff m').coeff k').coeff z' =
          ∑ᶠ s : L × (K →₀ ℕ), if s.2 ≤ m' then
            (((-1 : ℂ) ^ TauCeti.koszulExponent p (m' - s.2) s.2) *
              (∑ r : J, (get (M i r) z' ((d'.1, k') - s.1) (m' - s.2) *
                get (Q r j) 0 s.1 s.2))) else 0 := by
      intro i j d' m' k' z' hm
      exact hmat_mul M Q hQzero i j d' m' k' z' hm
    have hconv_goal : ∀ i j d m k z,
        euler d m * coef (M i j) d m k z =
          coef ((M * (cup + Q) - cup * M) i j) d m k (z + 1) := by
      intro i j d m k z
      exact isDescendantMatrixEvaluation_euler_conv
        (Y := Y) (b := b) (degree := degree) (p := p)
        (D := D) (energy := energy) (hpos := hpos) (hfin := hfin)
        (δ := δ) (M := M) (Q := Q) (cup := cup)
        (eta := eta) (xiClass := xiClass) (cupVal := cupVal)
        (alpha := alpha) (before := before) (mu := mu)
        (c := c) (out := out) (get := get)
        (hc_def := fun i' j' d' m' k' z' => rfl)
        (hbefore_def := fun a m' => rfl)
        (halpha_def := fun m' i' => rfl)
        (hget_def := fun a t l u => rfl)
        (hcupVal_def := fun i' j' => rfl)
        (hp_odd := hp_odd)
        (hηE := fun x hx k => by
          change E x = ((energy ⟨x, hx⟩ : ℝ) : ℂ)
          exact hηE x hx)
        (hout_coord := hout_coord)
        (hMpar := hMpar)
        (hzero_nonodd := hzero_nonodd)
        (hout_loop0 := hout_loop0)
        (hxi_out_coord := hxi_out_coord)
        (hsign_core := hsign_core)
        (hOS_mono := hOS_mono)
        (hsubadd := hsubadd)
        (hflc_before := hflc_before)
        (hbulk_step := hbulk_step)
        (hM_cup_coeff := hM_cup_coeff)
        (hcup_M_coeff := hcup_M_coeff)
        (hM_Q_coeff := hM_Q_coeff)
        (hbulk_j := hbulk_j)
        (hdiv_j := hdiv_j)
        (hQ := by simpa only [coef, euler] using hQ)
        i j d m k z
    exact hconv_goal i j d m k z
  · intro hEva chow rationalize cl mk ξ hHY R coef euler cup Q hQ i j d m k z
    exact (hJne ⟨i⟩).elim

end HodgeAtoms

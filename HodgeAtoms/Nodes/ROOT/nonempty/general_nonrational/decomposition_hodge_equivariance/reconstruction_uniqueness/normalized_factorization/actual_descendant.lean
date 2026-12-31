module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.triangular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.origin_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.origin_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.descendant_neg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The normalized descendant block matrix is a unit supported in nonpositive loop
degrees and specializes to the identity at the origin. -/
theorem iritaniActualDescendant
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleX : AmpleRealDivisorClass X.scheme)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (one : Fin N) (hOne : frame.basis one = 1)
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) :
    let K := Idx(ιX,ιZ,r)
    let _IX := Σ d, ιX d
    let _IZ := Σ d, ιZ d
    let DX := effectiveNumericalCurveClasses X.structureMap
    let e := (ampleCurveEnergy X.structureMap ampleX).comp DX.subtype
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let origin (a : R) : R := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let neg (A : Matrix K K R) := ∀ i j d m k (z : ℤ), 0 < z → coef (A i j) d m k z = 0
    let _deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    ∀ coords Ψ M, actual coords Ψ M →
    IsUnit M ∧ neg M ∧ M.map origin = 1 := by
  classical
  intro K IX IZ DX e p R origin coef neg deg actual coords Ψ M hAct
  dsimp only [actual] at hAct
  rw [HodgeAtoms.iritaniReconstructionInputSeries_def X I r hr codimension g
    ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt] at hAct
  obtain ⟨curve, hcurve, hSlice, hCompar, hBase⟩ := hAct
  obtain ⟨base, center, hbase, hcenter, MX, MZ, hMX, hMZ, hNormX, hNormZ,
    hMformula⟩ := hBase
  -- The ample curve energy is positive on nonzero classes and has finite sublevel sets.
  have hp : ∀ d : DX, d ≠ 0 → 0 < e d := fun d hd =>
    (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX).1 d hd
  have hfin : ∀ B : ℝ, {d : DX | e d < B}.Finite :=
    (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX).2
  -- Descendant blocks have no positive loop coefficients.
  have hMXneg : ∀ i j d m k z, 0 < z →
      ((((MX i j).coeff d).coeff m).coeff k).coeff z = 0 :=
    descendantMatrix_neg _ base deg p DX e _ _ _ MX hMX
  have hMZneg : ∀ (l : Fin (r - 1)) (i j : IZ) d m k z, 0 < z →
      (((((MZ l) i j).coeff d).coeff m).coeff k).coeff z = 0 :=
    fun l => descendantMatrix_neg _ center deg p DX e _ _ _ (MZ l) (hMZ l)
  have hOr0 : origin (0 : R) = 0 := by
    show TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ (((0 : R).coeff 0).coeff 0)) = 0
    rw [TauCeti.NovikovSeries.coeff_zero, TauCeti.SuperMvPowerSeries.coeff_zero,
      map_zero, TauCeti.NovikovSeries.single_zero]
  -- The origin projection packaged as a ring-like map.
  have ho_one : origin (1 : R) = 1 := by
    classical
    refine TauCeti.NovikovSeries.ext fun d =>
      TauCeti.SuperMvPowerSeries.ext (funext fun m => ?_)
    show ((TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ (((1 : R).coeff 0).coeff 0))).coeff d).coeff m
      = ((1 : R).coeff d).coeff m
    rw [TauCeti.NovikovSeries.coeff_one, ite_eq_left rfl,
      TauCeti.SuperMvPowerSeries.coeff_one, ite_eq_left rfl]
    by_cases hd : d = 0
    · subst hd
      rw [TauCeti.NovikovSeries.coeff_single_same, TauCeti.NovikovSeries.coeff_one,
        ite_eq_left rfl, TauCeti.SuperMvPowerSeries.coeff_C,
        TauCeti.SuperMvPowerSeries.coeff_one]
    · rw [TauCeti.NovikovSeries.coeff_single_of_ne hd, TauCeti.NovikovSeries.coeff_one,
        ite_eq_right hd]
  have ho_add : ∀ a b : R, origin (a + b) = origin a + origin b := by
    intro a b
    classical
    refine TauCeti.NovikovSeries.ext fun d =>
      TauCeti.SuperMvPowerSeries.ext (funext fun m => ?_)
    have ho : ∀ c : R, origin c =
        TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p _ ((c.coeff 0).coeff 0)) := fun _ => rfl
    rw [ho, ho, ho, TauCeti.NovikovSeries.coeff_add,
      TauCeti.SuperMvPowerSeries.coeff_add,
      TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add]
    by_cases hd : d = 0
    · subst hd
      rw [TauCeti.NovikovSeries.coeff_single_same, TauCeti.NovikovSeries.coeff_single_same,
        TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_C,
        TauCeti.SuperMvPowerSeries.coeff_C, TauCeti.SuperMvPowerSeries.coeff_C]
      split_ifs <;> simp
    · rw [TauCeti.NovikovSeries.coeff_single_of_ne hd,
        TauCeti.NovikovSeries.coeff_single_of_ne hd,
        TauCeti.NovikovSeries.coeff_single_of_ne hd,
        TauCeti.SuperMvPowerSeries.coeff_zero, add_zero]
  have ho_mul : ∀ a b : R, origin (a * b) = origin a * origin b := by
    intro a b
    classical
    refine TauCeti.NovikovSeries.ext fun d =>
      TauCeti.SuperMvPowerSeries.ext (funext fun m => ?_)
    have h0mul : ((a * b).coeff 0).coeff 0 = (a.coeff 0).coeff 0 * (b.coeff 0).coeff 0 := by
      rw [novikovSuper_coeff_zero_mul hp a b,
        superCoeff_mul _ _ (TauCeti.oddSquarefree_zero p)]
      simp
    have ho : ∀ c : R, origin c =
        TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p _ ((c.coeff 0).coeff 0)) := fun _ => rfl
    rw [ho, ho, ho, h0mul, TauCeti.NovikovSeries.coeff_single_zero_mul,
      TauCeti.SuperMvPowerSeries.coeff_C_mul]
    by_cases hd : d = 0
    · subst hd
      rw [TauCeti.NovikovSeries.coeff_single_same, TauCeti.NovikovSeries.coeff_single_same,
        TauCeti.SuperMvPowerSeries.coeff_C, TauCeti.SuperMvPowerSeries.coeff_C]
      split_ifs <;> simp
    · rw [TauCeti.NovikovSeries.coeff_single_of_ne hd,
        TauCeti.NovikovSeries.coeff_single_of_ne hd,
        TauCeti.SuperMvPowerSeries.coeff_zero, mul_zero]
  have ho_idem : ∀ a : R, origin (origin a) = origin a := by
    intro a
    have hA : ∀ b : R, origin b =
        TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p _ ((b.coeff 0).coeff 0)) := fun _ => rfl
    rw [hA, hA, TauCeti.NovikovSeries.coeff_single_same,
      TauCeti.SuperMvPowerSeries.coeff_zero_C]
  have hfo : ∀ (a : R) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      d ≠ 0 ∨ m ≠ 0 →
      ((((origin a).coeff d).coeff m).coeff k).coeff z = 0 := by
    intro a d m k z h
    rw [show origin a = TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0)) from rfl]
    by_cases hd : d = 0
    · subst hd
      have hm : m ≠ 0 := h.resolve_left (not_not.mpr rfl)
      rw [TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_C,
        ite_eq_right hm]
      simp
    · rw [TauCeti.NovikovSeries.coeff_single_of_ne hd]
      simp
  have horig : origin = fun a => TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0)) := rfl
  -- The origin-unit of the descendant blocks. `normalizes` carries the instance paths
  -- of the definition file; the products are instance-free, so `map` commutes up to the
  -- same definition of `origin` by `rfl`.
  -- TC-flavored copies for the instance-insensitive call sites inside the node file.
  have hNormXTC : IsUnit (MX.map origin) := by
    obtain ⟨u, hu⟩ := hNormX.1
    obtain ⟨val, invm, hv1C, hv2C⟩ := u
    have hv1 : val * invm = 1 := by
      ext i j
      have h := congrArg (fun Z : Matrix IX IX R => Z i j) hv1C
      rw [h]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.one_apply]
      · simp only [Matrix.one_apply, ite_eq_right hij]
    have hv2 : invm * val = 1 := by
      ext i j
      have h := congrArg (fun Z : Matrix IX IX R => Z i j) hv2C
      rw [h]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.one_apply]
      · simp only [Matrix.one_apply, ite_eq_right hij]
    exact ⟨⟨val, invm, hv1, hv2⟩, hu⟩
  have hNormZsTC : ∀ l : Fin (r - 1), IsUnit ((MZ l).map origin) := by
    intro l
    obtain ⟨u, hu⟩ := (hNormZ l).1
    obtain ⟨val, invm, hv1C, hv2C⟩ := u
    have hv1 : val * invm = 1 := by
      ext i j
      have h := congrArg (fun Z : Matrix IZ IZ R => Z i j) hv1C
      rw [h]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.one_apply]
      · simp only [Matrix.one_apply, ite_eq_right hij]
    have hv2 : invm * val = 1 := by
      ext i j
      have h := congrArg (fun Z : Matrix IZ IZ R => Z i j) hv2C
      rw [h]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.one_apply]
      · simp only [Matrix.one_apply, ite_eq_right hij]
    exact ⟨⟨val, invm, hv1, hv2⟩, hu⟩
  -- The origin-inverses of the descendant blocks have no positive loop coefficients.
  have hECX : (fun a b : IX => Classical.propDecidable (a = b)) =
      (fun a b : IX => (inferInstance : Decidable (a = b))) := Subsingleton.elim _ _
  have hInvMX : ∀ (i j : IX) (k z : ℤ), 0 < z →
      ((((Ring.inverse (MX.map origin) i j).coeff 0).coeff 0).coeff k).coeff z = 0 := by
    intro i j k z hz
    have h := (hNormX).2 i j k z.toNat
    rw [Int.toNat_of_nonneg (le_of_lt hz), ite_eq_right (not_le.mpr hz),
      ← horig, hECX] at h
    simpa using h
  have hECZ : (fun a b : IZ => Classical.propDecidable (a = b)) =
      (fun a b : IZ => (inferInstance : Decidable (a = b))) := Subsingleton.elim _ _
  have hInvMZ : ∀ (l : Fin (r - 1)) (i j : IZ) (k z : ℤ), 0 < z →
      ((((Ring.inverse ((MZ l).map origin) i j).coeff 0).coeff 0).coeff k).coeff z = 0 := by
    intro l i j k z hz
    have h := (hNormZ l).2 i j k z.toNat
    rw [Int.toNat_of_nonneg (le_of_lt hz), ite_eq_right (not_le.mpr hz),
      ← horig, hECZ] at h
    simpa using h
  have hMf := hMformula
  -- No positive loop coefficients in the inverse-times-block matrices.
  have hNegX := fun a b (d : DX) (m : K →₀ ℕ) (k z : ℤ) (hz : 0 < z) =>
    originMatrix_invMul_neg p e origin hOr0 ho_add ho_mul ho_one ho_idem hfo MX
      hMXneg hNormXTC hInvMX a b d m k z hz
  have hNegZ := fun l a b (d : DX) (m : K →₀ ℕ) (k z : ℤ) (hz : 0 < z) =>
    originMatrix_invMul_neg p e origin hOr0 ho_add ho_mul ho_one ho_idem hfo (MZ l)
      (hMZneg l) (hNormZsTC l) (hInvMZ l) a b d m k z hz
  have hMmap : M.map origin = 1 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply, Matrix.one_apply]
    rcases i with a | ⟨d, l, a⟩ <;> rcases j with b | ⟨d', l', b⟩ <;>
      rw [hMf _ _] <;> dsimp only []
    · by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl]
        have h := congrArg (fun Z : Matrix IX IX R => Z a a)
          (originMatrix_invMul_map_eq_one p e origin hOr0 ho_add ho_mul ho_one ho_idem
            MX hNormXTC)
        rwa [Matrix.map_apply, Matrix.one_apply, ite_eq_left rfl] at h
      · rw [ite_eq_right (by simp [hab])]
        have h := congrArg (fun Z : Matrix IX IX R => Z a b)
          (originMatrix_invMul_map_eq_one p e origin hOr0 ho_add ho_mul ho_one ho_idem
            MX hNormXTC)
        rwa [Matrix.map_apply, Matrix.one_apply, ite_eq_right hab] at h
    · rw [hOr0, ite_eq_right (by simp)]
    · rw [hOr0, ite_eq_right (by simp)]
    · by_cases hll : l = l'
      · subst hll
        by_cases hd0 : d = d'
        · subst hd0
          by_cases haa : a = b
          · subst haa
            rw [ite_eq_left rfl, ite_eq_left rfl]
            have h := congrArg (fun Z : Matrix IZ IZ R => Z ⟨d, a⟩ ⟨d, a⟩)
              (originMatrix_invMul_map_eq_one p e origin hOr0 ho_add ho_mul ho_one
              ho_idem (MZ l) (hNormZsTC l))
            rwa [Matrix.map_apply, Matrix.one_apply, ite_eq_left rfl] at h
          · rw [ite_eq_left rfl, ite_eq_right (by simp [haa])]
            have h := congrArg (fun Z : Matrix IZ IZ R => Z ⟨d, a⟩ ⟨d, b⟩)
              (originMatrix_invMul_map_eq_one p e origin hOr0 ho_add ho_mul ho_one
              ho_idem (MZ l) (hNormZsTC l))
            rwa [Matrix.map_apply, Matrix.one_apply, ite_eq_right (by simp [haa])] at h
        · rw [ite_eq_left rfl, ite_eq_right (by simp [hd0])]
          have h := congrArg (fun Z : Matrix IZ IZ R => Z ⟨d, a⟩ ⟨d', b⟩)
            (originMatrix_invMul_map_eq_one p e origin hOr0 ho_add ho_mul ho_one
              ho_idem (MZ l) (hNormZsTC l))
          rwa [Matrix.map_apply, Matrix.one_apply, ite_eq_right (by simp [hd0])] at h
      · rw [ite_eq_right hll, hOr0, ite_eq_right (by
          rintro h
          injection h with h'
          rcases Sigma.mk.inj_iff.mp h' with ⟨hd, hab⟩
          subst hd
          rw [heq_iff_eq] at hab
          exact hll (congrArg Prod.fst hab))]
  have hNegM : neg M := by
    intro i j d m k z hz
    rcases i with a | ⟨d0, l, a0⟩ <;> rcases j with b | ⟨d', l', b'⟩ <;>
      rw [hMf _ _] <;> dsimp only []
    · exact hNegX a b d m k z hz
    · change ((((0 : R).coeff d).coeff m).coeff k).coeff z = 0
      simp
    · change ((((0 : R).coeff d).coeff m).coeff k).coeff z = 0
      simp
    · by_cases hll : l = l'
      · subst hll
        rw [ite_eq_left rfl]
        exact hNegZ l ⟨d0, a0⟩ ⟨d', b'⟩ d m k z hz
      · rw [ite_eq_right hll]
        change ((((0 : R).coeff d).coeff m).coeff k).coeff z = 0
        simp
  have hUnitM : IsUnit M := originUnitMatrix_isUnit p e hp hfin M hMmap
  exact ⟨hUnitM, hNegM, hMmap⟩

end HodgeAtoms

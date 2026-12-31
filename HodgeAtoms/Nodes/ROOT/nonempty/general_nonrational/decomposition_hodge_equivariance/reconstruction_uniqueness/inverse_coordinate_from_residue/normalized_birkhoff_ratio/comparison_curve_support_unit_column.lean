module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.origin
public import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.api
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_comparison_columns.api
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_origin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.comparison_loop_origin_one
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.origin_matrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
public noncomputable section

open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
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

/-- The origin projection of a super Novikov series: the constant monomial of the class-zero,
bulk-zero coefficients. -/
private def curveSupportOrigin {K D : Type} [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (a : 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))) :
    𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ)) :=
  TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.C p
      (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ)))
      ((a.coeff 0).coeff 0))

/-- The origin projection preserves zero. -/
private theorem curveSupportOrigin_zero {K D : Type} [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ) :
    curveSupportOrigin p e (0 : 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))) = 0 := by
  show TauCeti.NovikovSeries.single 0 _ = 0
  rw [TauCeti.NovikovSeries.coeff_zero, TauCeti.SuperMvPowerSeries.coeff_zero, map_zero,
    TauCeti.NovikovSeries.single_zero]

/-- The origin projection preserves addition. -/
private theorem curveSupportOrigin_add {K D : Type} [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (a b : 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))) :
    curveSupportOrigin p e (a + b) = curveSupportOrigin p e a + curveSupportOrigin p e b := by
  unfold curveSupportOrigin
  rw [TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add, map_add,
    TauCeti.NovikovSeries.single_add]

/-- The origin projection preserves one. -/
private theorem curveSupportOrigin_one {K D : Type} [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ) :
    curveSupportOrigin p e
      (1 : 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))) = 1 := by
  unfold curveSupportOrigin
  rw [TauCeti.NovikovSeries.one_def, TauCeti.NovikovSeries.coeff_single_same,
    TauCeti.SuperMvPowerSeries.coeff_one, if_pos rfl, map_one,
    TauCeti.NovikovSeries.single_zero_one]

/-- The origin projection preserves multiplication when the energy is nonnegative. -/
private theorem curveSupportOrigin_mul {K : Type} [LinearOrder K]
    {D : Type} [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hpos : ∀ β : D, β ≠ 0 → 0 < e β)
    (a b : 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))) :
    curveSupportOrigin p e (a * b) = curveSupportOrigin p e a * curveSupportOrigin p e b := by
  have h0 (β : D) : 0 ≤ e β := by
    rcases eq_or_ne β 0 with rfl | h
    · rw [map_zero]
    · exact (hpos β h).le
  have hstep : (a * b).coeff 0 = a.coeff 0 * b.coeff 0 := by
    rw [TauCeti.NovikovSeries.coeff_mul_eq_sum (s := {((0 : D), (0 : D))})]
    · rw [Finset.sum_singleton]
    · intro q hq
      obtain rfl : q = ((0 : D), (0 : D)) := Finset.mem_singleton.mp hq
      exact zero_add 0
    · intro u v huv _ _
      have hadd : e u + e v = 0 := by
        have h4 := congrArg e huv
        rw [map_add, map_zero] at h4
        exact h4
      have hu : u = 0 := by
        by_contra hne
        have h6 := hpos u hne
        have h7 := h0 v
        have h8 : 0 < e u + e v := by linarith
        rw [hadd] at h8
        exact lt_irrefl 0 h8
      have hv : v = 0 := by
        by_contra hne
        have h6 := hpos v hne
        have h7 := h0 u
        have h8 : 0 < e u + e v := by linarith
        rw [hadd] at h8
        exact lt_irrefl 0 h8
      subst hu; subst hv
      exact Finset.mem_singleton_self _
  have hstep2 : ((a.coeff 0 * b.coeff 0 : TauCeti.SuperMvPowerSeries p
      (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
        (LaurentSeries (LaurentPolynomial ℂ)))).coeff 0) =
      (a.coeff 0).coeff 0 * (b.coeff 0).coeff 0 := by
    rw [TauCeti.SuperMvPowerSeries.coeff_mul _ _ (TauCeti.oddSquarefree_zero p),
      Finsupp.antidiagonal_zero, Finset.sum_singleton]
    have hk : TauCeti.koszulExponent p (0 : K →₀ ℕ) (0 : K →₀ ℕ) = 0 := by
      simp
    have ho : TauCeti.oddDegree p (0 : K →₀ ℕ) = 0 := map_zero _
    rw [hk, ho, pow_zero, pow_zero, AlgHom.one_apply, one_smul]
  unfold curveSupportOrigin
  rw [hstep, hstep2, map_mul, TauCeti.NovikovSeries.single_mul_single, zero_add]

/-- The coefficient of constant degree in a sum of super Novikov series is the sum of the
coefficients. -/
private theorem curveSupportOrigin_sum {K : Type} [LinearOrder K]
    {D : Type} [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (s : Finset K) (f : K → 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))) :
    curveSupportOrigin p e (∑ l ∈ s, f l) =
      ∑ l ∈ s, curveSupportOrigin p e (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [curveSupportOrigin_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, curveSupportOrigin_add, ih,
      Finset.sum_insert ha]

/-- Two super Novikov series with the same origin have equal constant coefficients. -/
private theorem curveSupportOrigin_inj {K D : Type} [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    {a b : 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))}
    (h : curveSupportOrigin p e a = curveSupportOrigin p e b) :
    (a.coeff 0).coeff 0 = (b.coeff 0).coeff 0 := by
  unfold curveSupportOrigin at h
  have key := congrArg
    (fun x : 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ)) => x.coeff (0 : D)) h
  rw [TauCeti.NovikovSeries.coeff_single_same,
    TauCeti.NovikovSeries.coeff_single_same] at key
  have key2 := congrArg
    (fun y : TauCeti.SuperMvPowerSeries p
      (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ))) =>
        y.coeff (0 : K →₀ ℕ)) key
  rw [TauCeti.SuperMvPowerSeries.coeff_zero_C,
    TauCeti.SuperMvPowerSeries.coeff_zero_C] at key2
  exact key2

/-- In every row and column the whole Laurent series at zero curve class and zero bulk
monomial agrees with the one before division and substitution. -/
theorem comparisonCurveSupport_origin_eq
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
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
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) :
    let K := Idx(ιX,ιZ,r)
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let uX := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uZ := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let Wdeg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
    let eW := masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
    let S₀W := 𝒮(p,eW,LaurentSeries ℂ)
    let RW := 𝒮(p,eW,LaurentSeries (LaurentPolynomial ℂ))
    let coefW (a : RW) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let sgn (m : K →₀ ℕ) (i : ℕ) : ℂ := (-1) ^ (TauCeti.oddDegree p m * i)
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ uX uZ i) →
    ∀ A B C, ∀ (Aθ Φθ ΨW : Matrix K K RW) (Tθ Vθ : K → S₀W),
    IritaniFiniteSliceComparisonColumns X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame P A B C →
    IsAdmissibleCoordinateInverse p eW Tθ Vθ →
    (∀ i j d m k z, coefW (Aθ i j) d m k z =
      if 0 ≤ z then sgn m (Sum.elim (fun a => a.1) (fun a => a.1) i) *
        bXt.repr ((A j d m k).coeff z.toNat) i else 0) →
    IsUnit Aθ →
    (∀ i j, IsLoopBulkSubstitution p eW Vθ ((Φθ * Ring.inverse Aθ) i j) (ΨW i j)) →
    ∀ i j, ((ΨW i j).coeff 0).coeff 0 = ((Φθ i j).coeff 0).coeff 0 := by
  intro K p uX uZ Wdeg eW S₀W RW coefW sgn hbXt A B C Aθ Φθ ΨW Tθ Vθ hcols hAdv hAθ hU hsub
  classical
  have hpos : ∀ β : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1,
      β ≠ 0 → 0 < masterEffectiveEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW β :=
    (masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ampleW).1
  have hV : ∀ a, ((Vθ a).coeff 0).coeff 0 = 0 :=
    fun a => ((Iff.mp (isAdmissibleCoordinateInverse_iff p eW Tθ Vθ) hAdv) a).1
  have hodd0 : TauCeti.oddDegree p (0 : K →₀ ℕ) = 0 := map_zero _
  have hsgn0 (i : ℕ) : sgn (0 : K →₀ ℕ) i = 1 := by
    show (-1 : ℂ) ^ (TauCeti.oddDegree p 0 * i) = 1
    rw [hodd0, zero_mul, pow_zero]
  -- The substitution fixes the constant coefficients at the origin (all loop degrees and all
  -- Laurent exponents).
  have h0 (i j : K) : ((ΨW i j).coeff 0).coeff 0 =
      (((Φθ * Ring.inverse Aθ) i j).coeff 0).coeff 0 := by
    apply HahnSeries.ext
    funext k
    apply LaurentPolynomial.ext
    intro z
    obtain ⟨az, bz, hsub', hsubz⟩ := (Iff.mp (isLoopBulkSubstitution_iff p eW Vθ ((Φθ * Ring.inverse Aθ) i j) (ΨW i j)) (hsub i j)) z
    have honz : (bz.coeff 0).coeff 0 = (az.coeff 0).coeff 0 :=
      novikovSuperSubstitution_origin hpos hV hsubz
    have hk := congrArg (fun s : LaurentSeries ℂ => s.coeff k) honz
    rw [(hsub' 0 0 k).2, (hsub' 0 0 k).1] at hk
    exact hk
  have horig (i j : K) :
      curveSupportOrigin p eW (ΨW i j) = curveSupportOrigin p eW ((Φθ * Ring.inverse Aθ) i j) := by
    unfold curveSupportOrigin
    rw [h0 i j]
  -- The inverse matrix becomes the identity at the origin.
  have hO0 := curveSupportOrigin_zero p eW
  have hO1 := curveSupportOrigin_one p eW
  have hOadd := curveSupportOrigin_add p eW
  have hOmul := curveSupportOrigin_mul p eW hpos
  have hAθ' (i j : K) (k z : ℤ) : ((((Aθ i j).coeff 0).coeff 0).coeff k).coeff z =
      if 0 ≤ z then sgn (0 : K →₀ ℕ) (Sum.elim (fun a => a.1) (fun a => a.1) i) *
        bXt.repr ((A j 0 0 k).coeff z.toNat) i else 0 := hAθ i j 0 0 k z
  have hAorigin : Aθ.map (curveSupportOrigin p eW) = 1 := by
    have hEntry : ∀ i j (k z : ℤ),
        ((((Aθ i j).coeff 0).coeff 0).coeff k).coeff z =
          if 0 ≤ z then bXt.repr
            (((if k = 0 then Polynomial.C (bXt j) else 0 : Polynomial
              (OrdinaryCohomologyRing
                (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))).coeff
              z.toNat) i
          else 0 := by
      intro i j k z
      have hbc : A j (0 : Wdeg) (0 : K →₀ ℕ) k =
          if k = 0 then Polynomial.C (bXt j) else 0 := by
        have hbo := IritaniFiniteSliceComparisonColumns.blowupOrigin X I r hr codimension g ampleW h
          bX bZ hUnitX hUnitZ frame one hOne P A B C hcols j k
        have hC : Polynomial.C (finiteSliceKirwanClasses X I r hr codimension g h bX bZ
            (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm)
            (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm) j)
            = Polynomial.C (bXt j) := congrArg Polynomial.C (hbXt j).symm
        by_cases hk : k = 0
        · rw [if_pos hk, hbo, if_pos hk, hC]
        · rw [if_neg hk, hbo, if_neg hk]
      rw [hAθ']
      by_cases hz : 0 ≤ z
      · simp only [if_pos hz, hsgn0, one_mul, hbc]
      · simp only [if_neg hz]
    have h := comparisonLoop_origin_one p eW bXt Aθ hEntry
    convert h using 1
    · ext a
      rfl
    · ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [Matrix.one_apply, hij]
  have hAinv : (Ring.inverse Aθ).map (curveSupportOrigin p eW) = 1 := by
    rw [originMatrix_map_inverse p eW (curveSupportOrigin p eW) hO0 hOadd hOmul hO1 Aθ hU,
      hAorigin, Ring.inverse_one]
  have hAinv' (l j' : K) : curveSupportOrigin p eW (Ring.inverse Aθ l j') =
      if l = j' then 1 else 0 := by
    have h := congrArg (fun M : Matrix K K RW => M l j') hAinv
    rwa [Matrix.map_apply, Matrix.one_apply] at h
  have hpsi (i j : K) : curveSupportOrigin p eW (ΨW i j) = curveSupportOrigin p eW (Φθ i j) := by
    rw [horig i j, Matrix.mul_apply, curveSupportOrigin_sum p eW]
    have hterm (l : K) : curveSupportOrigin p eW (Φθ i l * Ring.inverse Aθ l j) =
        if l = j then curveSupportOrigin p eW (Φθ i l) else 0 := by
      rw [hOmul, hAinv' l j]
      by_cases hlj : l = j
      · simp only [if_pos hlj, mul_one]
      · simp only [if_neg hlj, mul_zero]
    rw [Finset.sum_congr rfl (fun l _ => hterm l),
      Finset.sum_ite_eq' Finset.univ j (fun l => curveSupportOrigin p eW (Φθ i l)),
      if_pos (Finset.mem_univ j)]
  exact fun i j => curveSupportOrigin_inj p eW (hpsi i j)

/-- The constant coefficient of the reconstruction series of the base unit column is the unit of
the cohomology of the base. The rows of the reconstruction matrix `ΨW` at curve class `0`, bulk
monomial `0` and loop degree `0` pick out, in the base columns, the initial Fourier columns of
the base; the unit column gives the initial column of the unit class, that is `1`. This is the
span input of the minimal-bad-index induction of the normalized-Birkhoff-ratio comparison
argument. -/
theorem comparisonCurveSupport_unit_column
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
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
    let IX := Σ d, ιX d
    let IZ := Σ d, ιZ d
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let uX := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uZ := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let Wdeg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
    let eW := masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
    let S₀W := 𝒮(p,eW,LaurentSeries ℂ)
    let RW := 𝒮(p,eW,LaurentSeries (LaurentPolynomial ℂ))
    let coefW (a : RW) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let sgn (m : K →₀ ℕ) (i : ℕ) : ℂ := (-1) ^ (TauCeti.oddDegree p m * i)
    let L := (N₁[X.over] × (Fin 3 → ℤ)) × ℤ
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let φX (i : IX) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ uX uZ i) →
    ∀ A B C, ∀ (Aθ Φθ ΨW : Matrix K K RW) (Tθ Vθ : K → S₀W),
    IritaniFiniteSliceComparisonColumns X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame P A B C →
    IsAdmissibleCoordinateInverse p eW Tθ Vθ →
    (∀ i j d m k z, coefW (Aθ i j) d m k z =
      if 0 ≤ z then sgn m (Sum.elim (fun a => a.1) (fun a => a.1) i) *
        bXt.repr ((A j d m k).coeff z.toNat) i else 0) →
    (∀ (i : IX) j d m k z, coefW (Φθ (.inl i) j) d m k z =
      if 0 ≤ z then sgn m i.1 *
        (bX i.1).repr (((B j d m k).coeff z.toNat) i.1) i.2 else 0) →
    IsUnit Aθ →
    (∀ i j, IsLoopBulkSubstitution p eW Vθ ((Φθ * Ring.inverse Aθ) i j) (ΨW i j)) →
    let entry (i j : K) (q : ℕ) (l : L) (m : K →₀ ℕ) (n : ℕ) : ℂ :=
      if hl : l.1 ∈ Wdeg then sgn m q * coefW (ΨW i j) ⟨l.1, hl⟩ m l.2 n else 0
    ∀ (vX : K → L → (K →₀ ℕ) → Polynomial HX),
      (∀ j l m n, (vX j l m).coeff n = ∑ i : IX, entry (.inl i) j i.1 l m n • φX i) →
      ∃ i₀ : ιX 0, (vX (.inl ⟨(0 : ℕ), i₀⟩) (0 : L) (0 : K →₀ ℕ)).coeff 0 = 1 := by
  intro K IX IZ p uX uZ Wdeg eW S₀W RW coefW sgn L HX φX
    hbXt A B C Aθ Φθ ΨW Tθ Vθ hcols hAdv hAθ hΦθ hU hsub entry vX hvX
  classical
  obtain ⟨i₀, hi₀⟩ := hUnitX
  have hUX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)) := ⟨i₀, hi₀⟩
  refine ⟨i₀, ?_⟩
  have hodd0 : TauCeti.oddDegree p (0 : K →₀ ℕ) = 0 := map_zero _
  have hsgn0 (i : ℕ) : sgn (0 : K →₀ ℕ) i = 1 := by
    show (-1 : ℂ) ^ (TauCeti.oddDegree p 0 * i) = 1
    rw [hodd0, zero_mul, pow_zero]
  have hpsi := comparisonCurveSupport_origin_eq X I r hr codimension g ampleW h bX bZ
    hUX hUnitZ frame P one hOne bXt hbXt A B C Aθ Φθ ΨW Tθ Vθ hcols hAdv hAθ hU hsub
  have hcoef (i : IX) : coefW (ΨW (.inl i) (.inl ⟨(0 : ℕ), i₀⟩)) 0 0 0 0 =
      coefW (Φθ (.inl i) (.inl ⟨(0 : ℕ), i₀⟩)) 0 0 0 0 := by
    have h := hpsi (.inl i) (.inl ⟨(0 : ℕ), i₀⟩)
    show ((((ΨW (.inl i) (.inl ⟨(0 : ℕ), i₀⟩)).coeff 0).coeff (0 : K →₀ ℕ)).coeff (0 : ℤ)).coeff
        (0 : ℤ) =
      ((((Φθ (.inl i) (.inl ⟨(0 : ℕ), i₀⟩)).coeff 0).coeff (0 : K →₀ ℕ)).coeff (0 : ℤ)).coeff
        (0 : ℤ)
    rw [h]
  -- the base Fourier column of the unit class, at loop degree zero
  have hB0 : B (.inl ⟨(0 : ℕ), i₀⟩) (0 : Wdeg) (0 : K →₀ ℕ) (0 : ℤ) =
      Polynomial.C (φX ⟨(0 : ℕ), i₀⟩) := by
    obtain ⟨maps, word, hmaps, hword, hcols3⟩ :=
      (iritaniFiniteSliceComparisonColumns_iff X I r hr codimension g ampleW h bX bZ
        hUX hUnitZ frame P A B C).mp hcols
    have hz0 : (0 : ℤ) < ((ramification_index.ramificationIndex (r : ℤ)
        (by exact_mod_cast hr) : ℕ) : ℤ) := by
      exact_mod_cast ramification_index.ramificationIndex_pos (r : ℤ) (by exact_mod_cast hr)
    have hB := (fourierBCInitialColumns X I r hr codimension g ampleW h bX bZ hUX hUnitZ
      frame one hOne P hP maps word hmaps hword).1 ⟨(0 : ℕ), i₀⟩ 0 hz0
    rw [if_pos rfl] at hB
    have hBformula := (hcols3 (.inl ⟨0, i₀⟩) (0 : Wdeg) (0 : K →₀ ℕ) (0 : ℤ)).2.1
    rw [finiteSliceRestrictionCoefficient_zero] at hBformula
    rw [hBformula]
    exact hB
  have hBc : ((B (.inl ⟨(0 : ℕ), i₀⟩) (0 : Wdeg) (0 : K →₀ ℕ) (0 : ℤ)).coeff 0) =
      φX ⟨(0 : ℕ), i₀⟩ := by
    rw [hB0, Polynomial.coeff_C_zero]
  have hΦ (i : IX) : coefW (Φθ (.inl i) (.inl ⟨(0 : ℕ), i₀⟩)) 0 0 0 0 =
      (bX i.1).repr (((B (.inl ⟨(0 : ℕ), i₀⟩) (0 : Wdeg) (0 : K →₀ ℕ) (0 : ℤ)).coeff 0)
        i.1) i.2 := by
    have hΦ0 : coefW (Φθ (.inl i) (.inl ⟨(0 : ℕ), i₀⟩)) 0 0 0 0 =
        if 0 ≤ (0 : ℤ) then sgn (0 : K →₀ ℕ) i.1 *
          (bX i.1).repr (((B (.inl ⟨(0 : ℕ), i₀⟩) (0 : Wdeg) (0 : K →₀ ℕ) (0 : ℤ)).coeff
            (Int.toNat 0)) i.1) i.2 else 0 := hΦθ i (.inl ⟨(0 : ℕ), i₀⟩) 0 0 0 0
    rw [hΦ0, if_pos (le_refl 0), hsgn0, one_mul, Int.toNat_zero]
  -- the unit vector of the cohomology of the base
  have hφ1 : φX ⟨(0 : ℕ), i₀⟩ = 1 := by
    rw [one_ordinaryCohomologyRing (ComplexPoint X.over)]
    exact congrArg (DirectSum.of (fun n : ℕ =>
      ((TopCat.of (ComplexPoint X.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type _)) 0)
      (hi₀.trans (TopCat.singularCohomologyZeroOne_def _).symm)
  have hu0 : (φX ⟨(0 : ℕ), i₀⟩) 0 = bX 0 i₀ := by
    show (DirectSum.of (fun n : ℕ =>
      ((TopCat.of (ComplexPoint X.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type _)) 0 (bX 0 i₀)) 0 = bX 0 i₀
    rw [DirectSum.of_apply]
    simp
  have hcoefW (i : IX) : coefW (ΨW (.inl i) (.inl ⟨(0 : ℕ), i₀⟩)) 0 0 0 0 =
      (bX i.1).repr ((φX ⟨(0 : ℕ), i₀⟩) i.1) i.2 := by
    rw [hcoef i, hΦ i, hBc]
  have hentry (i : IX) : entry (.inl i) (.inl ⟨(0 : ℕ), i₀⟩) i.1 (0 : L) (0 : K →₀ ℕ) 0 =
      ((((ΨW (.inl i) (.inl ⟨(0 : ℕ), i₀⟩)).coeff 0).coeff (0 : K →₀ ℕ)).coeff (0 : ℤ)).coeff
        (0 : ℤ) := by
    show (if hl : (0 : L).1 ∈ Wdeg then sgn (0 : K →₀ ℕ) i.1 *
        coefW (ΨW (.inl i) (.inl ⟨(0 : ℕ), i₀⟩)) ⟨(0 : L).1, hl⟩ (0 : K →₀ ℕ) (0 : L).2 0
        else 0) = _
    have hmem : (0 : L).1 ∈ Wdeg := by
      simpa using AddSubmonoid.zero_mem Wdeg
    rw [dif_pos hmem, hsgn0, one_mul]
    rfl
  have hentry' (i : IX) : entry (.inl i) (.inl ⟨(0 : ℕ), i₀⟩) i.1 (0 : L) (0 : K →₀ ℕ) 0 =
      coefW (ΨW (.inl i) (.inl ⟨(0 : ℕ), i₀⟩)) 0 0 0 0 := by
    rw [hentry i]
  have hterm (i : IX) :
      entry (.inl i) (.inl ⟨(0 : ℕ), i₀⟩) i.1 (0 : L) (0 : K →₀ ℕ) 0 • φX i =
        (if i = ⟨(0 : ℕ), i₀⟩ then 1 else 0) := by
    rw [hentry' i, hcoefW i]
    by_cases hq : i.1 = 0
    · obtain ⟨q, i2⟩ := i
      simp only at hq
      subst q
      rw [hu0, Module.Basis.repr_self_apply]
      by_cases hi2 : i2 = i₀
      · subst hi2
        simpa using hφ1
      · have hne : (⟨(0 : ℕ), i2⟩ : Σ d, ιX d) ≠ ⟨(0 : ℕ), i₀⟩ := by
          intro h
          injection h with hq' hi2'
          exact hi2 hi2'
        simp [Ne.symm hi2, hne]
    · have hz : (φX ⟨(0 : ℕ), i₀⟩) i.1 = 0 := by
        show (DirectSum.of (fun n : ℕ =>
          ((TopCat.of (ComplexPoint X.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type _)) 0 (bX 0 i₀)) i.1 = 0
        exact DirectSum.of_eq_of_ne (β := fun n : ℕ =>
          ((TopCat.of (ComplexPoint X.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type _))
          (0 : ℕ) i.1 (bX 0 i₀) hq
      have hne : i ≠ ⟨(0 : ℕ), i₀⟩ := fun h => hq (by simp [h])
      simp [hz, hne]
  rw [hvX (.inl ⟨(0 : ℕ), i₀⟩ : K) (0 : L) (0 : K →₀ ℕ) 0,
    Finset.sum_eq_single ⟨(0 : ℕ), i₀⟩ (fun i _ hi => by rw [hterm i, if_neg hi])
      (fun h => absurd (Finset.mem_univ _) h)]
  show entry (.inl ⟨(0 : ℕ), i₀⟩) (.inl ⟨(0 : ℕ), i₀⟩) (Sigma.fst ⟨(0 : ℕ), i₀⟩)
      (0 : L) (0 : K →₀ ℕ) 0 • φX ⟨(0 : ℕ), i₀⟩ = 1
  rw [hterm ⟨(0 : ℕ), i₀⟩, if_pos rfl]

end HodgeAtoms

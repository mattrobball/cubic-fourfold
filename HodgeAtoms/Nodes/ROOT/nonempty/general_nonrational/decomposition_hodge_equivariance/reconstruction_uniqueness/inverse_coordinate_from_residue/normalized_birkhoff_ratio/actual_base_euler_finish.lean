module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series.api
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation.euler
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates.parity
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.inverse
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.center_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.section_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.origin_matrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.point_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_id
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_determinacy.pairing_pushforward_congr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.pairing_push
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_weight_op
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.origin_ratio
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.inverse_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.support_uniqueness.loop_support_matrix_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.descendant_neg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.cohomology_bases
import HodgeAtoms.Nodes.def.iritani.master_borel_support_restrictions.point_continuous_map_comp
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.triangular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.normalized_euler_transport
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

/-- Auxiliary form of the descendant Euler equation for the base and center blocks: the
normalized blocks satisfy the Euler equation with the cup matrices, and the reconstruction matrix
satisfies it when its origin, support and residue data are supplied. -/
theorem iritaniActualDescendant_euler_finish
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
    let DX := effectiveNumericalCurveClasses X.structureMap
    let e := (ampleCurveEnergy X.structureMap ampleX).comp DX.subtype
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let S₀ := 𝒮(p,e,LaurentSeries ℂ)
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let ux := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uz := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let origin (a : R) : R := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let scalar (a : LaurentSeries ℂ) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ a)
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let stride : ℤ := if Even r then 1 else 2
    let s := stride * ((r : ℤ) - 1)
    let ex := masterFourierNovikovExponents X I r hr codimension g
    -- `z⁻¹` is the variable of the power series: the solution of the blowup has for each power
    -- of `z` a bounded below Laurent support, but no bound uniform in the power.
    let Rpow := 𝒮(p,e,PowerSeries (LaurentSeries ℂ))
    let originPow (a : Rpow) : Rpow := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let coefPow (a : Rpow) d m k (n : ℕ) := (PowerSeries.coeff n ((a.coeff d).coeff m)).coeff k
    let blowSol := IsDescendantPowerSeriesEvaluation Xt bXt deg p DX e
      (fun d => ((ex.2.1 d).1, s * (ex.2.1 d).2 2)) (fun _ => 1)
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
    letI : IsProjective X.over.hom := X.projective
    letI : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.structureMap)
    letI : SecondCountableTopology (ComplexPoint X.over) := ComplexPoint.secondCountableTopology X.over
    let chow := (cycleClass (X := X.over.left) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup X.over.left ≤ cyclesOfDimension X.over.left 1 from
        fun _ hZ => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))
    let rationalize := (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom
    let cl := (projectiveCycleClass X.over 1).toAddMonoidHom.comp (rationalize.comp chow)
    let mk := QuotientAddGroup.mk' (⨅ L, (oneCyclePairing X.over.hom L).ker)
    ∀ ξ : Hℂ (TopCat.of (ComplexPoint X.over)) 2,
    (∀ β, ((ampleCurveEnergy X.structureMap ampleX (mk β) : ℝ) : ℂ) =
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ (cl β)) →
    let euler (d : DX) (m : K →₀ ℕ) : ℂ := (e d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ)
    let loopConst (C : Matrix K K R) := ∀ (i j : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      z ≠ 0 → coef (C i j) d m k z = 0
    let constMatrix (H : Matrix K K ℂ) : Matrix K K R := Matrix.of fun i j =>
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C (H i j))))
    let cupBase : Matrix K K ℂ := fun
      | .inl a, .inl b => (bX a.1).repr
          (((DirectSum.of _ 2 ξ * DirectSum.of _ b.1 (bX b.1 b.2) :
            OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)) a.1) a.2
      | .inr a, .inr b => if a.2.1 = b.2.1 then (bZ a.1).repr
          (((ordinaryCohomologyPullback ℂ (Point.continuousMap
              (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over)) (DirectSum.of _ 2 ξ) *
            DirectSum.of _ b.1 (bZ b.1 b.2.2) :
            OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ)) a.1) a.2.2 else 0
      | _, _ => 0
    ∀ (base : Module.Basis (Σ d, ιX d) ℂ (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
      (center : Module.Basis (Σ d, ιZ d) ℂ
        (OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ)),
      (∀ i, base i = DirectSum.of (fun n : ℕ => Hℂ (TopCat.of (ComplexPoint X.over)) n)
        i.1 (bX i.1 i.2)) →
      (∀ i, center i = ordinaryCohomologyPullback ℂ
        (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom)
        (DirectSum.of (fun n : ℕ => Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) n)
          i.1 (bZ i.1 i.2))) →
      let cn := masterCenterNormalData X I r hr codimension
      let incl : cn.1.scheme ⟶ X.scheme := cn.2.1.hom.left ≫ I.subschemeι
      let hcomm : incl ≫ X.structureMap = cn.1.structureMap := by
        rw [Category.assoc]
        exact Over.w cn.2.1.hom
      let ξZ : Hℂ (TopCat.of (ComplexPoint (cn.1).over)) 2 :=
        TopCat.singularCohomologyMap (complexAnalytification.map
          (Over.homMk incl hcomm : cn.1.over ⟶ X.over)) 2 ξ
      let HXcup : Matrix (Σ d, ιX d) (Σ d, ιX d) R :=
        Matrix.of fun i j => (TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C
            (base.repr ((DirectSum.of _ 2 ξ : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ) * base j) i)))) : R)
      let HZcup : Matrix (Σ d, ιZ d) (Σ d, ιZ d) R :=
        Matrix.of fun i j => (TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C
            (center.repr ((DirectSum.of _ 2 ξZ : OrdinaryCohomologyRing (ComplexPoint (cn.1).over) ℂ) * center j) i)))) : R)
      ∀ (MX : Matrix (Σ d, ιX d) (Σ d, ιX d) R)
        (MZ : Fin (r - 1) → Matrix (Σ d, ιZ d) (Σ d, ιZ d) R)
        (M : Matrix K K R) (Cs : Matrix K K R),
        (∀ i j, M i j = match i, j with
          | .inl a, .inl b => (Ring.inverse (MX.map origin) * MX) a b
          | .inr ⟨d, l, a⟩, .inr ⟨d', l', b⟩ =>
            if l = l' then (Ring.inverse ((MZ l).map origin) * MZ l) ⟨d, a⟩ ⟨d', b⟩ else 0
          | _, _ => 0) →
        (∀ i j d m k z, 0 < z → coef (MX i j) d m k z = 0) →
        (∀ l i j d m k z, 0 < z → coef (MZ l i j) d m k z = 0) →
        (∀ i j k z, 0 < z → coef (Ring.inverse (MX.map origin) i j) 0 0 k z = 0) →
        (∀ l i j k z, 0 < z → coef (Ring.inverse ((MZ l).map origin) i j) 0 0 k z = 0) →
        (∀ i j k, coef (Ring.inverse (MX.map origin) i j) 0 0 k 0 =
          if i = j ∧ k = 0 then (1 : ℂ) else 0) →
        (∀ l i j k, coef (Ring.inverse ((MZ l).map origin) i j) 0 0 k 0 =
          if i = j ∧ k = 0 then (1 : ℂ) else 0) →
        IsUnit (MX.map origin) →
        (∀ l, IsUnit ((MZ l).map origin)) →
        (∀ Q : Matrix (Σ d, ιX d) (Σ d, ιX d) R,
          (∀ i j d m k z, coef (Q i j) d m k z =
            if z = 0 then euler d m * coef (MX i j) d m k (-1) else 0) →
          ∀ i j d m k z, euler d m * coef (MX i j) d m k z =
            coef ((MX * (HXcup + Q) - HXcup * MX) i j) d m k (z + 1)) →
        (∀ l (Q : Matrix (Σ d, ιZ d) (Σ d, ιZ d) R),
          (∀ i j d m k z, coef (Q i j) d m k z =
            if z = 0 then euler d m * coef (MZ l i j) d m k (-1) else 0) →
          ∀ i j d m k z, euler d m * coef (MZ l i j) d m k z =
            coef ((MZ l * (HZcup + Q) - HZcup * MZ l) i j) d m k (z + 1)) →
        (loopConst Cs ∧ ∀ i j d m k, coef (Cs i j) d m k 0 = euler d m * coef (M i j) d m k (-1)) →
        ∀ (i j : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
          euler d m * coef (M i j) d m k z =
            coef ((M * (constMatrix cupBase + Cs) - constMatrix cupBase * M) i j) d m k (z + 1) := by
  classical
  intro K DX e p S₀ R ux uz origin scalar coef Xt deg stride s ex Rpow originPow coefPow blowSol
    chow rationalize cl mk ξ hxi euler loopConst constMatrix cupBase base center hbase hcenter
    cn incl hcomm ξZ HXcup HZcup MX MZ M Cs hMformula hMXneg hMZneg hInvMX hInvMZ hInvMXZero
    hInvMZZero hNormXTC hNormZsTC hEulerBase hEulerCenter hCs
  let IX := Σ d, ιX d
  let IZ := Σ d, ιZ d
  let Ctype := Σ q : ℕ, Fin (r - 1) × ιZ q
  letI : Fintype Ctype :=
    Fintype.ofInjective (fun c : Ctype => (Sum.inr c : K))
      (fun a b h => Sum.inr.inj h)
  let eC : Ctype ≃ Fin (r - 1) × IZ :=
    { toFun := fun c => (c.2.1, ⟨c.1, c.2.2⟩)
      invFun := fun x => ⟨x.2.1, x.1, x.2.2⟩
      left_inv := fun c => rfl
      right_inv := fun x => rfl }
  have hsum_sum (f : K → R) :
      (∑ x : K, f x) =
        (∑ a : IX, f (.inl a)) +
        (∑ b : Ctype, f (.inr b)) := by
    have hdisj : Disjoint (Finset.univ.image (fun a : IX => (Sum.inl a : K)))
        (Finset.univ.image (fun b : Ctype => (Sum.inr b : K))) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      rw [Finset.mem_image] at hx hy
      obtain ⟨a, -, rfl⟩ := hx
      obtain ⟨b, -, h⟩ := hy
      cases h
    have hunion : (Finset.univ.image (fun a : IX => (Sum.inl a : K))) ∪
        (Finset.univ.image (fun b : Ctype => (Sum.inr b : K))) = Finset.univ := by
      ext x
      cases x with
      | inl a => simp
      | inr b => simp
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · rw [Finset.sum_image]
      intro a _ b _ h
      exact Sum.inl.inj h
    · rw [Finset.sum_image]
      intro a _ b _ h
      exact Sum.inr.inj h
  have hpos : ∀ d : DX, d ≠ 0 → 0 < e d := fun d hd =>
    (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX).1 d hd
  let constMatJ : ∀ {J : Type}, Matrix J J ℂ → Matrix J J R :=
    fun {J} A => Matrix.of fun i j => TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C (A i j))))
  have hconstMatJ_apply : ∀ {J : Type} (A : Matrix J J ℂ) (i j : J),
      constMatJ A i j = TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C (A i j)))) :=
    fun {J} A i j => rfl
  have hconstMatJ_coeff : ∀ {J : Type} (A : Matrix J J ℂ) (i j : J) (d : DX)
      (m : K →₀ ℕ) (k z : ℤ),
      coef (constMatJ A i j) d m k z =
        if d = 0 ∧ m = 0 ∧ k = 0 ∧ z = 0 then A i j else 0 := by
    intro J A i j d m k z
    rw [hconstMatJ_apply]
    dsimp only [coef]
    by_cases hd : d = 0
    · subst hd
      rw [TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_C]
      by_cases hm : m = 0
      · subst hm
        rw [ite_eq_left rfl, HahnSeries.C_apply]
        by_cases hk : k = 0
        · subst hk
          rw [HahnSeries.coeff_single_same, LaurentPolynomial.C_apply]
          by_cases hz : z = 0 <;> simp [hz]
        · simp [hk]
      · simp [hm]
    · rw [TauCeti.NovikovSeries.coeff_single_of_ne hd]
      simp [hd]
  have hconstMatJ_loop : ∀ {J : Type} (A : Matrix J J ℂ) (i j : J) (d : DX)
      (m : K →₀ ℕ) (k z : ℤ), z ≠ 0 → coef (constMatJ A i j) d m k z = 0 := by
    intro J A i j d m k z hz
    rw [hconstMatJ_coeff]
    have hcond : ¬ (d = 0 ∧ m = 0 ∧ k = 0 ∧ z = 0) := by
      rintro ⟨-, -, -, hzz⟩
      exact hz hzz
    rw [ite_eq_right hcond]
  let HXc : Matrix IX IX ℂ := Matrix.of fun i j =>
    base.repr ((DirectSum.of _ 2 ξ : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ) * base j) i
  let HZc : Matrix IZ IZ ℂ := Matrix.of fun i j =>
    center.repr ((DirectSum.of _ 2 ξZ :
      OrdinaryCohomologyRing (ComplexPoint (cn.1).over) ℂ) * center j) i
  have hHXcomm : constMatJ HXc * (MX.map origin) = (MX.map origin) * constMatJ HXc := by
    have h := origin_commute_of_euler (J := IX) p e hpos
      MX (Matrix.of fun i j => HahnSeries.C (LaurentPolynomial.C (HXc i j)))
      (fun Q hQ i j d m k z => by
        have hh := hEulerBase Q hQ i j d m k z
        simpa only [HXcup, constMatJ, HXc, Matrix.of_apply] using hh)
    simpa only [constMatJ, Matrix.of_apply] using h
  have hHZcomm : ∀ l : Fin (r - 1),
      constMatJ HZc * ((MZ l).map origin) = ((MZ l).map origin) * constMatJ HZc := by
    intro l
    have h := origin_commute_of_euler (J := IZ) p e hpos
      (MZ l) (Matrix.of fun i j => HahnSeries.C (LaurentPolynomial.C (HZc i j)))
      (fun Q hQ i j d m k z => by
        have hh := hEulerCenter l Q hQ i j d m k z
        simpa only [HZcup, constMatJ, HZc, Matrix.of_apply] using hh)
    simpa only [constMatJ, Matrix.of_apply] using h
  have hTransX := normalized_euler_of_residue (J := IX) p e hpos
    MX (constMatJ HXc) (hconstMatJ_loop HXc)
    (fun Q hQ i j d m k z => by
      have hh := hEulerBase Q hQ i j d m k z
      simpa only [HXcup, constMatJ, HXc, Matrix.of_apply] using hh)
    hMXneg hInvMX hInvMXZero hNormXTC hHXcomm
  let nx : Matrix IX IX R := Ring.inverse (MX.map origin) * MX
  let nz : Fin (r - 1) → Matrix IZ IZ R := fun l => Ring.inverse ((MZ l).map origin) * MZ l
  have hTransZ : ∀ l : Fin (r - 1),
      ∀ (Qs : Matrix IZ IZ R),
        (∀ i j d m k z, coef (Qs i j) d m k z =
          if z = 0 then euler d m *
            coef ((nz l) i j) d m k (-1) else 0) →
        ∀ i j d m k z, euler d m * coef ((nz l) i j) d m k z =
          coef (((nz l) * (constMatJ HZc + Qs) - constMatJ HZc * (nz l)) i j) d m k (z + 1) := by
    intro l
    exact normalized_euler_of_residue (J := IZ) p e hpos
      (MZ l) (constMatJ HZc) (hconstMatJ_loop HZc)
      (fun Q hQ i j d m k z => by
        have hh := hEulerCenter l Q hQ i j d m k z
        simpa only [HZcup, constMatJ, HZc, Matrix.of_apply] using hh)
      (hMZneg l) (hInvMZ l) (hInvMZZero l) (hNormZsTC l) (hHZcomm l)
  have hM_inl_inl : ∀ a b : IX, M (.inl a) (.inl b) = nx a b := by
    intro a b
    rw [hMformula]
  have hM_inr_inr : ∀ (d0 d1 : ℕ) (l0 l1 : Fin (r - 1)) (a : ιZ d0) (b : ιZ d1),
      M (.inr ⟨d0, l0, a⟩) (.inr ⟨d1, l1, b⟩) =
        if l0 = l1 then nz l0 ⟨d0, a⟩ ⟨d1, b⟩ else 0 := by
    intro d0 d1 l0 l1 a b
    rw [hMformula]
  have hM_inl_inr : ∀ (a : IX) (b : Σ q, Fin (r - 1) × ιZ q),
      M (.inl a) (.inr b) = 0 := by
    intro a b
    rcases b with ⟨d0, l, idx⟩
    rw [hMformula]
  have hM_inr_inl : ∀ (a : Σ q, Fin (r - 1) × ιZ q) (b : IX),
      M (.inr a) (.inl b) = 0 := by
    intro a b
    rcases a with ⟨d0, l, idx⟩
    rw [hMformula]
  let CsX : Matrix IX IX R := Matrix.of fun a b => Cs (.inl a) (.inl b)
  have hCsX_coeff : ∀ a b d m k z, coef (CsX a b) d m k z =
      if z = 0 then euler d m * coef (nx a b) d m k (-1) else 0 := by
    intro a b d m k z
    change coef (Cs (.inl a) (.inl b)) d m k z =
      if z = 0 then euler d m * coef (nx a b) d m k (-1) else 0
    by_cases hz : z = 0
    · subst hz
      rw [hCs.2 (.inl a) (.inl b) d m k, hM_inl_inl a b]
      simp
    · rw [hCs.1 (.inl a) (.inl b) d m k z hz]
      simp [hz]
  have hEulerX := hTransX CsX hCsX_coeff
  let CsZ : Fin (r - 1) → Matrix IZ IZ R :=
    fun l => Matrix.of fun i j => Cs (.inr ⟨i.1, l, i.2⟩) (.inr ⟨j.1, l, j.2⟩)
  have hCsZ_coeff : ∀ l i j d m k z, coef (CsZ l i j) d m k z =
      if z = 0 then euler d m * coef (nz l i j) d m k (-1) else 0 := by
    intro l i j d m k z
    change coef (Cs (.inr ⟨i.1, l, i.2⟩) (.inr ⟨j.1, l, j.2⟩)) d m k z =
      if z = 0 then euler d m * coef (nz l i j) d m k (-1) else 0
    by_cases hz : z = 0
    · subst hz
      rw [hCs.2 (.inr ⟨i.1, l, i.2⟩) (.inr ⟨j.1, l, j.2⟩) d m k]
      congr 1
      rw [hM_inr_inr i.1 j.1 l l i.2 j.2, ite_eq_left rfl]
    · rw [hCs.1 (.inr ⟨i.1, l, i.2⟩) (.inr ⟨j.1, l, j.2⟩) d m k z hz]
      simp [hz]
  have hEulerZ : ∀ l, ∀ i j d m k z, euler d m * coef (nz l i j) d m k z =
      coef (((nz l) * (constMatJ HZc + CsZ l) - constMatJ HZc * (nz l)) i j) d m k (z + 1) :=
    fun l => hTransZ l (CsZ l) (hCsZ_coeff l)
  -- Identification of the cup matrix on the base and center blocks.
  have hbase_repr_apply : ∀ (x : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ) (a : IX),
      base.repr x a = (bX a.1).repr (x a.1) a.2 := by
    intro x a
    refine Module.Basis.repr_apply_eq base
      (fun x a => (bX a.1).repr (x a.1) a.2) ?_ ?_ ?_ x a
    · intro x y
      funext a
      show (bX a.1).repr ((x + y) a.1) a.2 =
        (bX a.1).repr (x a.1) a.2 + (bX a.1).repr (y a.1) a.2
      rw [DFinsupp.add_apply, map_add, Finsupp.add_apply]
    · intro c x
      funext a
      show (bX a.1).repr ((c • x) a.1) a.2 =
        c • (bX a.1).repr (x a.1) a.2
      rw [DFinsupp.smul_apply, map_smul, Finsupp.smul_apply]
    · intro i
      funext a
      rcases i with ⟨q, idx⟩
      rcases a with ⟨q', idx'⟩
      dsimp only
      rw [hbase ⟨q, idx⟩]
      dsimp only
      by_cases hq : q' = q
      · subst q'
        rw [DirectSum.of_eq_same, Module.Basis.repr_self, Finsupp.single_apply,
          Finsupp.single_apply]
        by_cases hidx : idx' = idx
        · subst idx'; simp
        · have hsig : (⟨q, idx'⟩ : IX) ≠ ⟨q, idx⟩ := by
            intro h; cases h; exact hidx rfl
          simp [hidx, hsig]
      · rw [DirectSum.of_eq_of_ne (β := fun n : ℕ =>
          Hℂ (TopCat.of (ComplexPoint X.over)) n) q q' (bX q idx) hq]
        rw [map_zero]
        simp [Finsupp.single_apply, hq]
  obtain ⟨BZ, hBZ_val, hBZ_repr⟩ := exists_directSum_basis
    (M := fun q : ℕ => Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q) bZ
  have hcenter_repr : ∀ (y : OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ) (i : IZ),
      center.repr (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom) y) i =
        BZ.repr y i := by
    intro y i
    have hy : y = ∑ j : IZ, BZ.repr y j •
        DirectSum.of (fun q : ℕ => Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q)
          j.1 (bZ j.1 j.2) := by
      calc y = ∑ j : IZ, BZ.repr y j • BZ j := (BZ.sum_repr y).symm
        _ = ∑ j : IZ, BZ.repr y j •
            DirectSum.of (fun q : ℕ => Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q)
              j.1 (bZ j.1 j.2) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hBZ_val j]
    have hpull_sum : ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom) y =
        ∑ j : IZ, BZ.repr y j • center j := by
      calc ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom) y
          = ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
              (∑ j : IZ, BZ.repr y j •
                DirectSum.of (fun q : ℕ => Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q)
                  j.1 (bZ j.1 j.2)) :=
            congrArg (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)) hy
        _ = ∑ j : IZ, BZ.repr y j • center j := by
          simp only [map_sum, map_smul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hcenter j]
    rw [hpull_sum]
    exact congrFun (Module.Basis.repr_sum_self center (fun j => BZ.repr y j)) i
  let ztoX : Z[X.over,I] ⟶ X.over := Over.homMk I.subschemeι rfl
  let fover : cn.1.over ⟶ X.over := Over.homMk incl hcomm
  have hfover_map : Point.continuousMap fover =
      (Point.continuousMap ztoX).comp (Point.continuousMap cn.2.1.hom) := by
    rw [← Point_continuousMap_comp cn.2.1.hom ztoX]
    ext z
    rfl
  have hξZ_pull :
      (DirectSum.of (fun q : ℕ => Hℂ (TopCat.of (ComplexPoint (cn.1).over)) q) 2 ξZ :
        OrdinaryCohomologyRing (ComplexPoint (cn.1).over) ℂ) =
      ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (ordinaryCohomologyPullback ℂ (Point.continuousMap ztoX) (DirectSum.of _ 2 ξ)) := by
    rw [← ordinaryCohomologyPullback_comp (Point.continuousMap cn.2.1.hom)
      (Point.continuousMap ztoX) (DirectSum.of _ 2 ξ)]
    rw [← hfover_map]
    rw [ordinaryCohomologyPullback_of (Point.continuousMap fover) 2 ξ]
    congr 1
  have hcupZ_entry : ∀ (d d' : ℕ) (l : Fin (r - 1)) (idx : ιZ d) (idx' : ιZ d'),
      (bZ d).repr
        (((ordinaryCohomologyPullback ℂ (Point.continuousMap ztoX) (DirectSum.of _ 2 ξ) *
          DirectSum.of (fun q : ℕ => Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q)
            d' (bZ d' idx')) d)) idx =
        HZc ⟨d, idx⟩ ⟨d', idx'⟩ := by
    intro d d' l idx idx'
    let y : OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ :=
      ordinaryCohomologyPullback ℂ (Point.continuousMap ztoX) (DirectSum.of _ 2 ξ) *
        DirectSum.of (fun q : ℕ => Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q)
          d' (bZ d' idx')
    have hprod_eq :
        (DirectSum.of (fun q : ℕ => Hℂ (TopCat.of (ComplexPoint (cn.1).over)) q) 2 ξZ :
          OrdinaryCohomologyRing (ComplexPoint (cn.1).over) ℂ) * center ⟨d', idx'⟩ =
        ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom) y := by
      rw [hξZ_pull, hcenter ⟨d', idx'⟩, ← map_mul]
    have h := congrArg (fun x => center.repr x ⟨d, idx⟩) hprod_eq
    rw [hcenter_repr y ⟨d, idx⟩, hBZ_repr y ⟨d, idx⟩] at h
    dsimp only [HZc]
    rw [Matrix.of_apply]
    exact h.symm
  have hcupX_entry : ∀ a b : IX, cupBase (.inl a) (.inl b) = HXc a b := by
    intro a b
    dsimp only [cupBase, HXc]
    rw [Matrix.of_apply, hbase b, hbase_repr_apply]
  have hcupZ_apply : ∀ (a b : Σ q, Fin (r - 1) × ιZ q),
      cupBase (.inr a) (.inr b) =
        if a.2.1 = b.2.1 then HZc ⟨a.1, a.2.2⟩ ⟨b.1, b.2.2⟩ else 0 := by
    intro a b
    rcases a with ⟨d, l, idx⟩
    rcases b with ⟨d', l', idx'⟩
    change cupBase (.inr ⟨d, l, idx⟩) (.inr ⟨d', l', idx'⟩) =
      if l = l' then HZc ⟨d, idx⟩ ⟨d', idx'⟩ else 0
    dsimp only [cupBase]
    by_cases hll : l = l'
    · subst l'
      simp only [↓reduceIte]
      exact hcupZ_entry d d' l idx idx'
    · simp [hll]
  have hcupBase_inl_inr : ∀ (a : IX) (b : Σ q, Fin (r - 1) × ιZ q),
      cupBase (.inl a) (.inr b) = 0 := by
    intro a b
    rcases b with ⟨d, l, idx⟩
    change cupBase (.inl a) (.inr ⟨d, l, idx⟩) = 0
    dsimp only [cupBase]
  have hcupBase_inr_inl : ∀ (a : Σ q, Fin (r - 1) × ιZ q) (b : IX),
      cupBase (.inr a) (.inl b) = 0 := by
    intro a b
    rcases a with ⟨d, l, idx⟩
    change cupBase (.inr ⟨d, l, idx⟩) (.inl b) = 0
    dsimp only [cupBase]
  have hconstMatrix_apply : ∀ (A : Matrix K K ℂ) (i j : K),
      constMatrix A i j = TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C (A i j)))) :=
    fun A i j => rfl
  have hConst_inl_inl : ∀ a b : IX,
      (constMatrix cupBase) (.inl a) (.inl b) = constMatJ HXc a b := by
    intro a b
    rw [hconstMatrix_apply, hconstMatJ_apply, hcupX_entry]
  have hConst_inr_inr : ∀ (a b : Σ q, Fin (r - 1) × ιZ q),
      (constMatrix cupBase) (.inr a) (.inr b) =
        if a.2.1 = b.2.1 then
          constMatJ HZc ⟨a.1, a.2.2⟩ ⟨b.1, b.2.2⟩ else 0 := by
    intro a b
    rcases a with ⟨d, l, idx⟩
    rcases b with ⟨d', l', idx'⟩
    change (constMatrix cupBase) (.inr ⟨d, l, idx⟩) (.inr ⟨d', l', idx'⟩) =
      if l = l' then constMatJ HZc ⟨d, idx⟩ ⟨d', idx'⟩ else 0
    rw [hconstMatrix_apply]
    by_cases hll : l = l'
    · subst l'
      rw [ite_eq_left rfl, hconstMatJ_apply]
      have hcb := hcupZ_apply ⟨d, l, idx⟩ ⟨d', l, idx'⟩
      rw [ite_eq_left rfl] at hcb
      rw [hcb]
    · rw [ite_eq_right hll]
      have hcb := hcupZ_apply ⟨d, l, idx⟩ ⟨d', l', idx'⟩
      rw [ite_eq_right hll] at hcb
      rw [hcb]
      simp
  have hConst_inl_inr : ∀ (a : IX) (b : Σ q, Fin (r - 1) × ιZ q),
      (constMatrix cupBase) (.inl a) (.inr b) = 0 := by
    intro a b
    rw [hconstMatrix_apply, show cupBase (.inl a) (.inr b) = 0 from
      hcupBase_inl_inr a b]
    simp
  have hConst_inr_inl : ∀ (a : Σ q, Fin (r - 1) × ιZ q) (b : IX),
      (constMatrix cupBase) (.inr a) (.inl b) = 0 := by
    intro a b
    rw [hconstMatrix_apply, show cupBase (.inr a) (.inl b) = 0 from
      hcupBase_inr_inl a b]
    simp
  have hCs_elem_zero : ∀ (a : R), (∀ d m k z, coef a d m k z = 0) → a = 0 := by
    intro a h
    apply TauCeti.NovikovSeries.ext
    intro d
    apply TauCeti.SuperMvPowerSeries.ext
    funext m
    apply HahnSeries.ext
    funext k
    apply LaurentPolynomial.ext
    intro z
    exact h d m k z
  have hCs_inl_inr_zero : ∀ (a : IX) (b : Σ q, Fin (r - 1) × ιZ q),
      Cs (.inl a) (.inr b) = 0 := by
    intro a b
    apply hCs_elem_zero
    intro d m k z
    by_cases hz : z = 0
    · subst hz
      rw [hCs.2 (.inl a) (.inr b) d m k, hM_inl_inr a b]
      have h0 : coef (0 : R) d m k (-1) = 0 := by dsimp only [coef]; simp
      rw [h0, mul_zero]
    · rw [hCs.1 (.inl a) (.inr b) d m k z hz]
  have hCs_inr_inl_zero : ∀ (a : Σ q, Fin (r - 1) × ιZ q) (b : IX),
      Cs (.inr a) (.inl b) = 0 := by
    intro a b
    apply hCs_elem_zero
    intro d m k z
    by_cases hz : z = 0
    · subst hz
      rw [hCs.2 (.inr a) (.inl b) d m k, hM_inr_inl a b]
      have h0 : coef (0 : R) d m k (-1) = 0 := by dsimp only [coef]; simp
      rw [h0, mul_zero]
    · rw [hCs.1 (.inr a) (.inl b) d m k z hz]
  have hCs_inr_off_zero : ∀ (d0 d1 : ℕ) (l0 l1 : Fin (r - 1))
      (a : ιZ d0) (b : ιZ d1), l0 ≠ l1 →
      Cs (.inr ⟨d0, l0, a⟩) (.inr ⟨d1, l1, b⟩) = 0 := by
    intro d0 d1 l0 l1 a b hne
    apply hCs_elem_zero
    intro d m k z
    by_cases hz : z = 0
    · subst hz
      rw [hCs.2 (.inr ⟨d0, l0, a⟩) (.inr ⟨d1, l1, b⟩) d m k,
        hM_inr_inr d0 d1 l0 l1 a b]
      rw [ite_eq_right hne]
      have h0 : coef (0 : R) d m k (-1) = 0 := by dsimp only [coef]; simp
      rw [h0, mul_zero]
    · rw [hCs.1 (.inr ⟨d0, l0, a⟩) (.inr ⟨d1, l1, b⟩) d m k z hz]
  -- Block entries of the matrix products.
  have hBlockBase : ∀ a b : IX,
      (M * (constMatrix cupBase + Cs) - constMatrix cupBase * M) (.inl a) (.inl b) =
        (nx * (constMatJ HXc + CsX) - constMatJ HXc * nx) a b := by
    intro a b
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    rw [hsum_sum (fun c : K => M (.inl a) c *
      (constMatrix cupBase + Cs) c (.inl b))]
    rw [hsum_sum (fun c : K => constMatrix cupBase (.inl a) c * M c (.inl b))]
    have hz1 : (∑ c : Ctype, M (.inl a) (.inr c) *
        (constMatrix cupBase + Cs) (.inr c) (.inl b)) = 0 :=
      Finset.sum_eq_zero fun c _ => by rw [hM_inl_inr a c, zero_mul]
    have hz2 : (∑ c : Ctype, constMatrix cupBase (.inl a) (.inr c) *
        M (.inr c) (.inl b)) = 0 :=
      Finset.sum_eq_zero fun c _ => by rw [hConst_inl_inr a c, zero_mul]
    rw [hz1, hz2, add_zero, add_zero]
    have hs1 : (∑ c : IX, M (.inl a) (.inl c) *
        (constMatrix cupBase + Cs) (.inl c) (.inl b)) =
        ∑ c : IX, nx a c * (constMatJ HXc + CsX) c b := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hM_inl_inl a c]
      change nx a c * ((constMatrix cupBase) (.inl c) (.inl b) + Cs (.inl c) (.inl b)) =
        nx a c * (constMatJ HXc c b + CsX c b)
      rw [hConst_inl_inl c b]
      rfl
    have hs2 : (∑ c : IX, constMatrix cupBase (.inl a) (.inl c) * M (.inl c) (.inl b)) =
        ∑ c : IX, constMatJ HXc a c * nx c b := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hConst_inl_inl a c, hM_inl_inl c b]
    rw [hs1, hs2, Matrix.mul_apply, Matrix.mul_apply]
  have hBlockCenter : ∀ (d0 d1 : ℕ) (l : Fin (r - 1)) (a : ιZ d0) (b : ιZ d1),
      (M * (constMatrix cupBase + Cs) - constMatrix cupBase * M)
        (.inr ⟨d0, l, a⟩) (.inr ⟨d1, l, b⟩) =
      (nz l * (constMatJ HZc + CsZ l) - constMatJ HZc * nz l) ⟨d0, a⟩ ⟨d1, b⟩ := by
    intro d0 d1 l a b
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    rw [hsum_sum (fun c : K => M (.inr ⟨d0, l, a⟩) c *
      (constMatrix cupBase + Cs) c (.inr ⟨d1, l, b⟩))]
    rw [hsum_sum (fun c : K => constMatrix cupBase (.inr ⟨d0, l, a⟩) c *
      M c (.inr ⟨d1, l, b⟩))]
    have hzL1 : (∑ c : IX, M (.inr ⟨d0, l, a⟩) (.inl c) *
        (constMatrix cupBase + Cs) (.inl c) (.inr ⟨d1, l, b⟩)) = 0 :=
      Finset.sum_eq_zero fun c _ => by rw [hM_inr_inl, zero_mul]
    have hzL2 : (∑ c : IX, constMatrix cupBase (.inr ⟨d0, l, a⟩) (.inl c) *
        M (.inl c) (.inr ⟨d1, l, b⟩)) = 0 :=
      Finset.sum_eq_zero fun c _ => by rw [hConst_inr_inl, zero_mul]
    rw [hzL1, hzL2, zero_add, zero_add]
    have hterm : ∀ c : Ctype,
        M (.inr ⟨d0, l, a⟩) (.inr c) *
          (constMatrix cupBase + Cs) (.inr c) (.inr ⟨d1, l, b⟩) =
        if c.2.1 = l then
          nz l ⟨d0, a⟩ ⟨c.1, c.2.2⟩ *
            (constMatJ HZc + CsZ l) ⟨c.1, c.2.2⟩ ⟨d1, b⟩ else 0 := by
      intro c
      rcases c with ⟨q, l', idx⟩
      change M (.inr ⟨d0, l, a⟩) (.inr ⟨q, l', idx⟩) *
          (constMatrix cupBase + Cs) (.inr ⟨q, l', idx⟩) (.inr ⟨d1, l, b⟩) =
        if l' = l then nz l ⟨d0, a⟩ ⟨q, idx⟩ *
          (constMatJ HZc + CsZ l) ⟨q, idx⟩ ⟨d1, b⟩ else 0
      by_cases hll : l' = l
      · subst l'
        rw [ite_eq_left rfl, hM_inr_inr d0 q l l a idx]
        simp only [↓reduceIte]
        change nz l ⟨d0, a⟩ ⟨q, idx⟩ *
            ((constMatrix cupBase) (.inr ⟨q, l, idx⟩) (.inr ⟨d1, l, b⟩) +
              Cs (.inr ⟨q, l, idx⟩) (.inr ⟨d1, l, b⟩)) =
          nz l ⟨d0, a⟩ ⟨q, idx⟩ *
            (constMatJ HZc ⟨q, idx⟩ ⟨d1, b⟩ + CsZ l ⟨q, idx⟩ ⟨d1, b⟩)
        rw [hConst_inr_inr]
        simp only [↓reduceIte]
        rfl
      · rw [ite_eq_right hll, hM_inr_inr d0 q l l' a idx]
        have hne : l ≠ l' := fun h => hll h.symm
        simp only [ite_eq_right hne, zero_mul]
    have hterm' : ∀ c : Ctype,
        constMatrix cupBase (.inr ⟨d0, l, a⟩) (.inr c) * M (.inr c) (.inr ⟨d1, l, b⟩) =
        if c.2.1 = l then
          constMatJ HZc ⟨d0, a⟩ ⟨c.1, c.2.2⟩ * nz l ⟨c.1, c.2.2⟩ ⟨d1, b⟩ else 0 := by
      intro c
      rcases c with ⟨q, l', idx⟩
      change (constMatrix cupBase) (.inr ⟨d0, l, a⟩) (.inr ⟨q, l', idx⟩) *
          M (.inr ⟨q, l', idx⟩) (.inr ⟨d1, l, b⟩) =
        if l' = l then constMatJ HZc ⟨d0, a⟩ ⟨q, idx⟩ *
          nz l ⟨q, idx⟩ ⟨d1, b⟩ else 0
      by_cases hll : l' = l
      · subst l'
        rw [ite_eq_left rfl, hM_inr_inr q d1 l l idx b, hConst_inr_inr]
        simp only [↓reduceIte]
      · rw [ite_eq_right hll, hM_inr_inr q d1 l' l idx b]
        simp only [ite_eq_right hll, mul_zero]
    have hs1 : (∑ c : Ctype, M (.inr ⟨d0, l, a⟩) (.inr c) *
        (constMatrix cupBase + Cs) (.inr c) (.inr ⟨d1, l, b⟩)) =
        ∑ i : IZ, nz l ⟨d0, a⟩ i * (constMatJ HZc + CsZ l) i ⟨d1, b⟩ := by
      calc (∑ c : Ctype, M (.inr ⟨d0, l, a⟩) (.inr c) *
            (constMatrix cupBase + Cs) (.inr c) (.inr ⟨d1, l, b⟩))
          = ∑ c : Ctype, if c.2.1 = l then
              nz l ⟨d0, a⟩ ⟨c.1, c.2.2⟩ *
                (constMatJ HZc + CsZ l) ⟨c.1, c.2.2⟩ ⟨d1, b⟩ else 0 :=
            Finset.sum_congr rfl fun c _ => hterm c
        _ = ∑ x : Fin (r - 1) × IZ, if x.1 = l then
              nz l ⟨d0, a⟩ x.2 * (constMatJ HZc + CsZ l) x.2 ⟨d1, b⟩ else 0 := by
            refine Fintype.sum_equiv eC _ _ ?_
            intro c
            rcases c with ⟨q, l', idx⟩
            rfl
        _ = ∑ i : IZ, nz l ⟨d0, a⟩ i * (constMatJ HZc + CsZ l) i ⟨d1, b⟩ := by
            rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [ite_eq_left rfl]
            · intro l' _ hne
              refine Finset.sum_eq_zero fun i _ => ?_
              rw [ite_eq_right hne]
            · intro hl
              exact (hl (Finset.mem_univ l)).elim
    have hs2 : (∑ c : Ctype, constMatrix cupBase (.inr ⟨d0, l, a⟩) (.inr c) *
        M (.inr c) (.inr ⟨d1, l, b⟩)) =
        ∑ i : IZ, constMatJ HZc ⟨d0, a⟩ i * nz l i ⟨d1, b⟩ := by
      calc (∑ c : Ctype, constMatrix cupBase (.inr ⟨d0, l, a⟩) (.inr c) *
            M (.inr c) (.inr ⟨d1, l, b⟩))
          = ∑ c : Ctype, if c.2.1 = l then
              constMatJ HZc ⟨d0, a⟩ ⟨c.1, c.2.2⟩ * nz l ⟨c.1, c.2.2⟩ ⟨d1, b⟩ else 0 :=
            Finset.sum_congr rfl fun c _ => hterm' c
        _ = ∑ x : Fin (r - 1) × IZ, if x.1 = l then
              constMatJ HZc ⟨d0, a⟩ x.2 * nz l x.2 ⟨d1, b⟩ else 0 := by
            refine Fintype.sum_equiv eC _ _ ?_
            intro c
            rcases c with ⟨q, l', idx⟩
            rfl
        _ = ∑ i : IZ, constMatJ HZc ⟨d0, a⟩ i * nz l i ⟨d1, b⟩ := by
            rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [ite_eq_left rfl]
            · intro l' _ hne
              refine Finset.sum_eq_zero fun i _ => ?_
              rw [ite_eq_right hne]
            · intro hl
              exact (hl (Finset.mem_univ l)).elim
    rw [hs1, hs2, Matrix.mul_apply, Matrix.mul_apply]
  have hBlockCenterOff : ∀ (d0 d1 : ℕ) (l0 l1 : Fin (r - 1))
      (a : ιZ d0) (b : ιZ d1), l0 ≠ l1 →
      (M * (constMatrix cupBase + Cs) - constMatrix cupBase * M)
        (.inr ⟨d0, l0, a⟩) (.inr ⟨d1, l1, b⟩) = 0 := by
    intro d0 d1 l0 l1 a b hne
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    rw [hsum_sum (fun c : K => M (.inr ⟨d0, l0, a⟩) c *
      (constMatrix cupBase + Cs) c (.inr ⟨d1, l1, b⟩))]
    rw [hsum_sum (fun c : K => constMatrix cupBase (.inr ⟨d0, l0, a⟩) c *
      M c (.inr ⟨d1, l1, b⟩))]
    have hzL1 : (∑ c : IX, M (.inr ⟨d0, l0, a⟩) (.inl c) *
        (constMatrix cupBase + Cs) (.inl c) (.inr ⟨d1, l1, b⟩)) = 0 :=
      Finset.sum_eq_zero fun c _ => by rw [hM_inr_inl, zero_mul]
    have hzL2 : (∑ c : IX, constMatrix cupBase (.inr ⟨d0, l0, a⟩) (.inl c) *
        M (.inl c) (.inr ⟨d1, l1, b⟩)) = 0 :=
      Finset.sum_eq_zero fun c _ => by rw [hConst_inr_inl, zero_mul]
    rw [hzL1, hzL2, zero_add, zero_add]
    have h1 : (∑ c : Ctype, M (.inr ⟨d0, l0, a⟩) (.inr c) *
        (constMatrix cupBase + Cs) (.inr c) (.inr ⟨d1, l1, b⟩)) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      rcases c with ⟨q, l', idx⟩
      by_cases hll : l' = l0
      · subst l'
        rw [hM_inr_inr d0 q l0 l0 a idx]
        simp only [↓reduceIte]
        have hCsz : Cs (.inr ⟨q, l0, idx⟩) (.inr ⟨d1, l1, b⟩) = 0 :=
          hCs_inr_off_zero q d1 l0 l1 idx b hne
        rw [Matrix.add_apply, hCsz, add_zero, hConst_inr_inr]
        simp [hne]
      · rw [hM_inr_inr d0 q l0 l' a idx]
        have hne' : l0 ≠ l' := fun h => hll h.symm
        simp only [ite_eq_right hne', zero_mul]
    have h2 : (∑ c : Ctype, constMatrix cupBase (.inr ⟨d0, l0, a⟩) (.inr c) *
        M (.inr c) (.inr ⟨d1, l1, b⟩)) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      rcases c with ⟨q, l', idx⟩
      by_cases hll : l' = l1
      · subst l'
        rw [hConst_inr_inr]
        have hne' : l0 ≠ l1 := hne
        simp only [ite_eq_right hne', zero_mul]
      · rw [hM_inr_inr q d1 l' l1 idx b]
        have hne' : l' ≠ l1 := hll
        simp only [ite_eq_right hne', mul_zero]
    rw [h1, h2]
    simp
  have hBlockInlInr : ∀ (a : IX) (b : Ctype),
      (M * (constMatrix cupBase + Cs) - constMatrix cupBase * M) (.inl a) (.inr b) = 0 := by
    intro a b
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    rw [hsum_sum (fun c : K => M (.inl a) c *
      (constMatrix cupBase + Cs) c (.inr b))]
    rw [hsum_sum (fun c : K => constMatrix cupBase (.inl a) c * M c (.inr b))]
    have h1 : (∑ c : IX, M (.inl a) (.inl c) *
        (constMatrix cupBase + Cs) (.inl c) (.inr b)) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [hM_inl_inl a c]
      change nx a c * ((constMatrix cupBase) (.inl c) (.inr b) + Cs (.inl c) (.inr b)) = 0
      rw [hConst_inl_inr, hCs_inl_inr_zero, add_zero, mul_zero]
    have h2 : (∑ c : Ctype, M (.inl a) (.inr c) *
        (constMatrix cupBase + Cs) (.inr c) (.inr b)) = 0 :=
      Finset.sum_eq_zero fun c _ => by rw [hM_inl_inr a c, zero_mul]
    have h3 : (∑ c : IX, constMatrix cupBase (.inl a) (.inl c) * M (.inl c) (.inr b)) = 0 :=
      Finset.sum_eq_zero fun c _ => by rw [hM_inl_inr c b, mul_zero]
    have h4 : (∑ c : Ctype, constMatrix cupBase (.inl a) (.inr c) * M (.inr c) (.inr b)) = 0 :=
      Finset.sum_eq_zero fun c _ => by rw [hConst_inl_inr a c, zero_mul]
    rw [h1, h2, h3, h4]
    simp
  have hBlockInrInl : ∀ (a : Ctype) (b : IX),
      (M * (constMatrix cupBase + Cs) - constMatrix cupBase * M) (.inr a) (.inl b) = 0 := by
    intro a b
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    rw [hsum_sum (fun c : K => M (.inr a) c *
      (constMatrix cupBase + Cs) c (.inl b))]
    rw [hsum_sum (fun c : K => constMatrix cupBase (.inr a) c * M c (.inl b))]
    have h1 : (∑ c : IX, M (.inr a) (.inl c) *
        (constMatrix cupBase + Cs) (.inl c) (.inl b)) = 0 :=
      Finset.sum_eq_zero fun c _ => by rw [hM_inr_inl a c, zero_mul]
    have h2 : (∑ c : Ctype, M (.inr a) (.inr c) *
        (constMatrix cupBase + Cs) (.inr c) (.inl b)) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      rcases a with ⟨d0, l0, idx0⟩
      rcases c with ⟨q, l', idx⟩
      change M (.inr ⟨d0, l0, idx0⟩) (.inr ⟨q, l', idx⟩) *
          (constMatrix cupBase (.inr ⟨q, l', idx⟩) (.inl b) +
            Cs (.inr ⟨q, l', idx⟩) (.inl b)) = 0
      rw [hConst_inr_inl, hCs_inr_inl_zero, add_zero, mul_zero]
    have h3 : (∑ c : IX, constMatrix cupBase (.inr a) (.inl c) * M (.inl c) (.inl b)) = 0 :=
      Finset.sum_eq_zero fun c _ => by rw [hConst_inr_inl a c, zero_mul]
    have h4 : (∑ c : Ctype, constMatrix cupBase (.inr a) (.inr c) * M (.inr c) (.inl b)) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      rcases a with ⟨d0, l0, idx0⟩
      rcases c with ⟨q, l', idx⟩
      change (constMatrix cupBase) (.inr ⟨d0, l0, idx0⟩) (.inr ⟨q, l', idx⟩) *
          M (.inr ⟨q, l', idx⟩) (.inl b) = 0
      rw [hM_inr_inl, mul_zero]
    rw [h1, h2, h3, h4]
    simp
  intro i j d m k z
  -- Final case analysis on the block indices.
  rcases i with a | ⟨d0, l0, a⟩
  · rcases j with b | ⟨d1, l1, b⟩
    · rw [hM_inl_inl a b, hBlockBase a b]
      exact hEulerX a b d m k z
    · rw [hM_inl_inr a ⟨d1, l1, b⟩, hBlockInlInr a ⟨d1, l1, b⟩]
      simp [coef]
  · rcases j with b | ⟨d1, l1, b⟩
    · rw [hM_inr_inl ⟨d0, l0, a⟩ b, hBlockInrInl ⟨d0, l0, a⟩ b]
      simp [coef]
    · by_cases hll : l0 = l1
      · subst l1
        rw [hM_inr_inr d0 d1 l0 l0 a b, ite_eq_left rfl,
          hBlockCenter d0 d1 l0 a b]
        exact hEulerZ l0 ⟨d0, a⟩ ⟨d1, b⟩ d m k z
      · rw [hM_inr_inr d0 d1 l0 l1 a b, ite_eq_right hll,
          hBlockCenterOff d0 d1 l0 l1 a b hll]
        simp [coef]



end HodgeAtoms

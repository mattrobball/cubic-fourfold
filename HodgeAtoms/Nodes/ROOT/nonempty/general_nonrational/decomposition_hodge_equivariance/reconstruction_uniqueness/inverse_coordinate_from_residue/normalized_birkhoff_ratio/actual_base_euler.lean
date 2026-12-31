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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.actual_base_euler_finish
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

/-- The normalized descendant matrix of the base and of the center branches in the reconstruction
input satisfies the Euler equation: the total bulk degree plus the ample energy multiplies its
coefficients as `z⁻¹` times the commutator with the cup product by the ample class, corrected by the
quantum terms, which are read off from the coefficient of `z⁻¹`. -/
theorem iritaniActualDescendant_euler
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
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    ∀ (coords : K → S₀) (Ψ M : Matrix K K R), actual coords Ψ M →
    let resBase (Cs : Matrix K K R) := loopConst Cs ∧
      ∀ i j d m k, coef (Cs i j) d m k 0 = euler d m * coef (M i j) d m k (-1)
    ∀ Cs, resBase Cs → ∀ (i j : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      euler d m * coef (M i j) d m k z =
        coef ((M * (constMatrix cupBase + Cs) - constMatrix cupBase * M) i j) d m k (z + 1) := by
  classical
  intro K DX e p S₀ R ux uz origin scalar coef Xt deg stride s ex Rpow originPow coefPow blowSol
  intro chow rationalize cl mk ξ hxi euler loopConst constMatrix cupBase actual hbasis coords Ψ M
    hActual resBase Cs hCs i j d m k z
  dsimp only [actual] at hActual
  rw [HodgeAtoms.iritaniReconstructionInputSeries_def X I r hr codimension g ampleX ampleW h bX bZ
    hUnitX hUnitZ frame P one hOne hP bXt] at hActual
  obtain ⟨curve, hcurve, hSlice, hCompar, hBase⟩ := hActual
  obtain ⟨base, center, hbase, hcenter, MX, MZ, hMX, hMZ, hNormX, hNormZ, hMformula⟩ := hBase
  let IX := Σ d, ιX d
  let IZ := Σ d, ιZ d
  have hpoint := translatedSlice_point_order X I r hr codimension g ampleX ampleW h bX bZ
    hUnitX hUnitZ frame P one hOne hP bXt hbasis curve coords hcurve hSlice
  let gen (i : K) : S₀ := TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.X p
      (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
  let emb (v : LaurentSeries ℂ) : S₀ := TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.C p
      (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) v)
  let c (i : K) := ((coords i).coeff 0).coeff 0
  let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ ux uz N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW
  let Wdeg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
  let eW := masterEffectiveEnergy X.over I r hr codimension g
    (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
  let target := Sum.elim maps.2.1 (fun i : Σ d, Fin (r - 1) × ιZ d =>
    maps.2.2 i.2.1 ⟨i.1, i.2.2⟩)
  let grading := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
  let sliceDeg : K → ℤ := Sum.elim (fun i : Σ q, ιX q => (i.1 : ℤ))
    (fun i : Σ q, Fin (r - 1) × ιZ q => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
  have hhom := finiteSliceNormalizedSeries_homogeneous X I r hr codimension g h bX bZ ux uz N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hbasis ampleW
  obtain ⟨-, V₀, -, huniq, -, -, -, hsub⟩ :=
    finiteSliceNormalizedSeries_blowup_inverse X I r hr codimension g h bX bZ ux uz N
      frame.basis one frame.degree hOne frame.homogeneous P hP bXt hbasis ampleW
  obtain ⟨V, U, hV, hSub, hcoords, hf⟩ :=
    (isTranslatedSliceCoordinateFamily_iff _ _ _ _ _ _ _ _ _).mp hSlice
  have hcoords_stride : ∀ (α : K) (d : DX) (m : K →₀ ℕ) (k : ℤ),
      (((coords α).coeff d).coeff m).coeff k =
        if stride ∣ k then (((U α).coeff (curve d)).coeff m).coeff (k / stride) else 0 := by
    intro α d m k
    rw [hcoords α d m k]
    have hs : (((if Even r then 1 else 2 : ℕ) : ℤ)) = stride := by
      dsimp only [stride]
      split_ifs <;> simp
    rw [hs]
  have hinv : ∀ (V' : K → 𝒮(p,eW,LaurentSeries ℂ)),
      IsAdmissibleCoordinateInverse p eW maps.1 V' →
      ∀ (δ : ℤ) (a b : 𝒮(p,eW,LaurentSeries ℂ)),
        (∀ (d : Wdeg) (n : K →₀ ℕ) (k : ℤ),
          grading d.val - 2 * k + n.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) ≠ δ →
            ((a.coeff d).coeff n).coeff k = 0) →
        NovikovSuperSubstitution p eW V' a b →
        ∀ (d : Wdeg) (n : K →₀ ℕ) (k : ℤ),
          grading d.val - 2 * k + n.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) ≠ δ →
            ((b.coeff d).coeff n).coeff k = 0 := by
    intro V' hV' δ a b ha hsubst
    have hVV : V' = V₀ := huniq V' fun α =>
      ((isAdmissibleCoordinateInverse_iff _ _ _ _).mp hV' α).2.2
    subst hVV
    exact hsub δ a b ha hsubst
  have hstride12 : stride = 1 ∨ stride = 2 := by
    dsimp only [stride]
    split <;> simp
  have hstride_pos : (0 : ℤ) < stride := by
    rcases hstride12 with h | h <;> omega
  have hcBaseOdd : ∀ (i : IX), (i.1 : ZMod 2) ≠ 0 → c (.inl i) = 0 := by
    intro i hodd
    apply HahnSeries.ext
    funext k
    rw [HahnSeries.coeff_zero]
    show (((coords (.inl i)).coeff 0).coeff 0).coeff k = 0
    rw [hcoords_stride (.inl i) 0 0 k]
    split_ifs with hdiv
    · have hne : grading (curve 0).val - 2 * (k / stride) +
          (0 : K →₀ ℕ).sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) ≠ 2 - (i.1 : ℤ) := by
        rw [show (curve 0).val = (0 : _ × (Fin 3 → ℤ)) from hcurve 0]
        have hg0 : grading (0 : _ × (Fin 3 → ℤ)) = 0 := map_zero grading
        rw [hg0, Finsupp.sum_zero_index]
        simp only [add_zero, zero_sub]
        intro heq
        have hi : (i.1 : ℤ) = 2 * (k / stride) + 2 := by omega
        apply hodd
        have hcast : ((i.1 : ℤ) : ZMod 2) = (i.1 : ZMod 2) := by norm_num
        rw [hi] at hcast
        have hz : (((2 * (k / stride) + 2 : ℤ)) : ZMod 2) = 0 := by
          push_cast
          have h2 : (2 : ZMod 2) = 0 := by decide
          rw [h2, zero_mul, zero_add]
        exact hcast.symm.trans hz
      exact hinv V hV (2 - (i.1 : ℤ)) (maps.2.1 i) (U (.inl i))
        (fun d n k h => hhom.2.1 i d n k h) (hSub (.inl i)) (curve 0) 0
        (k / stride) hne
    · rfl
  have hcCenterOdd : ∀ (jj : Fin (r - 1)) (i : IZ),
      (i.1 : ZMod 2) ≠ 0 → c (.inr ⟨i.1, jj, i.2⟩) = 0 := by
    intro jj i hodd
    apply HahnSeries.ext
    funext k
    rw [HahnSeries.coeff_zero]
    show (((coords (.inr ⟨i.1, jj, i.2⟩)).coeff 0).coeff 0).coeff k = 0
    rw [hcoords_stride (.inr ⟨i.1, jj, i.2⟩) 0 0 k]
    split_ifs with hdiv
    · have hne : grading (curve 0).val - 2 * (k / stride) +
          (0 : K →₀ ℕ).sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) ≠ 2 - (i.1 : ℤ) := by
        rw [show (curve 0).val = (0 : _ × (Fin 3 → ℤ)) from hcurve 0]
        have hg0 : grading (0 : _ × (Fin 3 → ℤ)) = 0 := map_zero grading
        rw [hg0, Finsupp.sum_zero_index]
        simp only [add_zero, zero_sub]
        intro heq
        have hi : (i.1 : ℤ) = 2 * (k / stride) + 2 := by omega
        apply hodd
        have hcast : ((i.1 : ℤ) : ZMod 2) = (i.1 : ZMod 2) := by norm_num
        rw [hi] at hcast
        have hz : (((2 * (k / stride) + 2 : ℤ)) : ZMod 2) = 0 := by
          push_cast
          have h2 : (2 : ZMod 2) = 0 := by decide
          rw [h2, zero_mul, zero_add]
        exact hcast.symm.trans hz
      exact hinv V hV (2 - (i.1 : ℤ)) (maps.2.2 jj i)
        (U (.inr ⟨i.1, jj, i.2⟩))
        (fun d n k h => hhom.2.2 jj i d n k h) (hSub (.inr ⟨i.1, jj, i.2⟩))
        (curve 0) 0 (k / stride) hne
    · rfl
  let t (i : IX) : S₀ := gen (.inl i) + emb (c (.inl i))
  let strideN : ℕ := if Even r then 1 else 2
  let s0 (jj : Fin (r - 1)) (i : IZ) : S₀ :=
    gen (.inr ⟨i.1, jj, i.2⟩) +
      emb (c (.inr ⟨i.1, jj, i.2⟩) +
        HahnSeries.single (-((strideN : ℕ) : ℤ))
          ((((r - 1 : ℕ) : ℂ) * lambdaPhase r jj.val) * (center.repr 1 i)) -
        HahnSeries.single 0 (center.repr (ordinaryCohomologyPullback ℂ
          (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom)
          (masterCenterBranchShift X I r hr codimension jj)) i))
  have hgen_coeff (i : K) (d : DX) (m : K →₀ ℕ) :
      ((gen i).coeff d).coeff m =
        if d = 0 ∧ m = Finsupp.single i 1 then (1 : LaurentSeries ℂ) else 0 := by
    by_cases hd : d = 0
    · subst hd
      dsimp only [gen]
      rw [TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_X]
      by_cases hm : m = Finsupp.single i 1
      · subst hm
        simp
      · simp [hm]
    · dsimp only [gen]
      rw [TauCeti.NovikovSeries.coeff_single_of_ne hd]
      simp [hd]
  have hemb_coeff (v : LaurentSeries ℂ) (d : DX) (m : K →₀ ℕ) :
      ((emb v).coeff d).coeff m =
        if d = 0 ∧ m = 0 then v else 0 := by
    by_cases hd : d = 0
    · subst hd
      dsimp only [emb]
      rw [TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_C]
      by_cases hm : m = 0
      · subst hm
        simp
      · simp [hm]
    · dsimp only [emb]
      rw [TauCeti.NovikovSeries.coeff_single_of_ne hd]
      simp [hd]
  have hsingle_ne_zero (x : K) : (Finsupp.single x 1 : K →₀ ℕ) ≠ 0 := by
    intro h
    have hx : (Finsupp.single x 1 : K →₀ ℕ) x = (0 : K →₀ ℕ) x := by rw [h]
    simp at hx
  have ht_coeff (a : IX) (d : DX) (m : K →₀ ℕ) :
      ((t a).coeff d).coeff m =
        (if d = 0 ∧ m = Finsupp.single (.inl a) 1 then (1 : LaurentSeries ℂ) else 0) +
        (if d = 0 ∧ m = 0 then c (.inl a) else 0) := by
    dsimp only [t]
    rw [TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add,
      hgen_coeff, hemb_coeff]
  have hs_coeff (jj : Fin (r - 1)) (i : IZ) (d : DX) (m : K →₀ ℕ) :
      ((s0 jj i).coeff d).coeff m =
        (if d = 0 ∧ m = Finsupp.single (.inr ⟨i.1, jj, i.2⟩) 1 then
          (1 : LaurentSeries ℂ) else 0) +
        (if d = 0 ∧ m = 0 then
          c (.inr ⟨i.1, jj, i.2⟩) +
            HahnSeries.single (-((strideN : ℕ) : ℤ))
              ((((r - 1 : ℕ) : ℂ) * lambdaPhase r jj.val) * (center.repr 1 i)) -
            HahnSeries.single 0 (center.repr (ordinaryCohomologyPullback ℂ
              (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom)
              (masterCenterBranchShift X I r hr codimension jj)) i)
        else 0) := by
    dsimp only [s0]
    rw [TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add,
      hgen_coeff, hemb_coeff]
  have hPointBase : ∀ (i : IX) (k : ℤ), k ≤ 0 → (c (.inl i)).coeff k = 0 := by
    intro i k hk
    exact hpoint.1 i k hk
  have hPointCenter : ∀ (jj : Fin (r - 1)) (i : IZ) (k : ℤ), k ≤ 0 →
      (c (.inr ⟨i.1, jj, i.2⟩) +
        HahnSeries.single (-((strideN : ℕ) : ℤ))
          ((((r - 1 : ℕ) : ℂ) * lambdaPhase r jj.val) * (center.repr 1 i)) -
        HahnSeries.single 0 (center.repr (ordinaryCohomologyPullback ℂ
          (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom)
          (masterCenterBranchShift X I r hr codimension jj)) i)).coeff k = 0 := by
    intro jj i k hk
    exact hpoint.2 center hcenter jj i k hk
  have hparBase : ∀ a : IX, ∃ (q : ℕ) (x : _), base a = DirectSum.of _ q x ∧
      ∀ d m, ((t a).coeff d).coeff m ≠ 0 →
        (TauCeti.oddDegree p m : ZMod 2) = (q : ZMod 2) := by
    intro a
    refine ⟨a.1, bX a.1 a.2, ?_, ?_⟩
    · rw [hbase a]
    · intro d m hne
      rw [ht_coeff] at hne
      by_cases h1 : d = 0 ∧ m = Finsupp.single (.inl a) 1
      · have hm : m = Finsupp.single (.inl a) 1 := h1.2
        rw [hm]
        rw [inverseAction_oddDegree_single]
        show p (.inl a) = (a.1 : ZMod 2)
        rfl
      · have h2 : d = 0 ∧ m = 0 := by
          by_contra h2
          have hsum : ((if d = 0 ∧ m = Finsupp.single (.inl a) 1 then
              (1 : LaurentSeries ℂ) else 0) +
              (if d = 0 ∧ m = 0 then c (.inl a) else 0)) = 0 := by
            rw [if_neg h1, if_neg h2, add_zero]
          exact hne hsum
        have hsum : ((if d = 0 ∧ m = Finsupp.single (.inl a) 1 then
            (1 : LaurentSeries ℂ) else 0) +
            (if d = 0 ∧ m = 0 then c (.inl a) else 0)) = c (.inl a) := by
          rw [if_neg h1, if_pos h2, zero_add]
        have hwne : c (.inl a) ≠ 0 := by
          intro h0
          exact hne (hsum.trans h0)
        rw [h2.2]
        have hodd0 : (a.1 : ZMod 2) = 0 := by
          by_contra hodd
          exact hwne (hcBaseOdd a hodd)
        rw [hodd0]
        show ((TauCeti.oddDegree p (0 : K →₀ ℕ) : ℕ) : ZMod 2) = 0
        simp [TauCeti.oddDegree_apply]
  have hpull_apply (x : OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ) (n : ℕ) :
      (ordinaryCohomologyPullback ℂ
        (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom)) x n =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap
          (masterCenterNormalData X I r hr codimension).2.1.hom)) n).hom (x n) := by
    have h := HodgeAtoms.Stack.ordinaryCohomologyPullback_apply ℂ
      (TopCat.ofHom (Point.continuousMap
        (masterCenterNormalData X I r hr codimension).2.1.hom)) x n
    rwa [TopCat.hom_ofHom] at h
  have hpull_of (q : ℕ) (y : Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q) :
      ordinaryCohomologyPullback ℂ
        (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom)
        (DirectSum.of _ q y) =
      DirectSum.of _ q (ordinaryCohomologyPullback ℂ
        (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom)
        (DirectSum.of _ q y) q) := by
    apply DirectSum.ext
    intro n
    by_cases hn : n = q
    · subst hn
      rw [DirectSum.of_eq_same]
    · rw [hpull_apply]
      have h0 : (DirectSum.of (fun n : ℕ =>
          ((TopCat.of (ComplexPoint Z[X.over,I])).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) q y :
          OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ) n = 0 :=
        DirectSum.of_eq_of_ne
          (β := fun n : ℕ => ((TopCat.of (ComplexPoint Z[X.over,I])).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) q n y hn
      have hR : (DirectSum.of
          (fun n : ℕ => ((TopCat.of (ComplexPoint
            (masterCenterNormalData X I r hr codimension).1.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) q
          (ordinaryCohomologyPullback ℂ
            (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom)
            (DirectSum.of _ q y) q) :
            OrdinaryCohomologyRing (ComplexPoint
              (masterCenterNormalData X I r hr codimension).1.over) ℂ) n = 0 :=
        DirectSum.of_eq_of_ne
          (β := fun n : ℕ => ((TopCat.of (ComplexPoint
            (masterCenterNormalData X I r hr codimension).1.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) q n _ hn
      rw [h0, hR]
      simp
  have hparCenter : ∀ (jj : Fin (r - 1)) (i : IZ),
      ∃ (q : ℕ) (x : _), center i = DirectSum.of _ q x ∧
        ∀ d m, ((s0 jj i).coeff d).coeff m ≠ 0 →
          (TauCeti.oddDegree p m : ZMod 2) = (q : ZMod 2) := by
    intro jj i
    refine ⟨i.1, ordinaryCohomologyPullback ℂ
        (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom)
        (DirectSum.of _ i.1 (bZ i.1 i.2)) i.1, ?_, ?_⟩
    · rw [hcenter i]
      exact hpull_of i.1 (bZ i.1 i.2)
    · intro d m hne
      rw [hs_coeff] at hne
      by_cases h1 : d = 0 ∧ m = Finsupp.single (.inr ⟨i.1, jj, i.2⟩) 1
      · have hm : m = Finsupp.single (.inr ⟨i.1, jj, i.2⟩) 1 := h1.2
        rw [hm]
        rw [inverseAction_oddDegree_single]
        show p (.inr ⟨i.1, jj, i.2⟩) = (i.1 : ZMod 2)
        rfl
      · have h2 : d = 0 ∧ m = 0 := by
          by_contra h2
          have hsum : ((if d = 0 ∧ m = Finsupp.single (.inr ⟨i.1, jj, i.2⟩) 1 then
              (1 : LaurentSeries ℂ) else 0) +
              (if d = 0 ∧ m = 0 then
                c (.inr ⟨i.1, jj, i.2⟩) +
                  HahnSeries.single (-((strideN : ℕ) : ℤ))
                    ((((r - 1 : ℕ) : ℂ) * lambdaPhase r jj.val) * (center.repr 1 i)) -
                  HahnSeries.single 0 (center.repr (ordinaryCohomologyPullback ℂ
                    (Point.continuousMap
                      (masterCenterNormalData X I r hr codimension).2.1.hom)
                    (masterCenterBranchShift X I r hr codimension jj)) i)
              else 0)) = 0 := by
            rw [if_neg h1, if_neg h2, add_zero]
          exact hne hsum
        by_cases hodd : (i.1 : ZMod 2) = 0
        · rw [h2.2, hodd]
          show ((TauCeti.oddDegree p (0 : K →₀ ℕ) : ℕ) : ZMod 2) = 0
          simp [TauCeti.oddDegree_apply]
        · have hwzero : c (.inr ⟨i.1, jj, i.2⟩) +
              HahnSeries.single (-((strideN : ℕ) : ℤ))
                ((((r - 1 : ℕ) : ℂ) * lambdaPhase r jj.val) * (center.repr 1 i)) -
              HahnSeries.single 0 (center.repr (ordinaryCohomologyPullback ℂ
                (Point.continuousMap
                  (masterCenterNormalData X I r hr codimension).2.1.hom)
                (masterCenterBranchShift X I r hr codimension jj)) i) = 0 := by
            apply HahnSeries.ext
            funext k
            rw [HahnSeries.coeff_zero]
            by_cases hk : k ≤ 0
            · exact hPointCenter jj i k hk
            · have hkpos : 0 < k := lt_of_not_ge hk
              have hc0 : (c (.inr ⟨i.1, jj, i.2⟩)).coeff k = 0 := by
                have hcz := hcCenterOdd jj i hodd
                rw [hcz]
                simp
              have hs1 : (HahnSeries.single (-((strideN : ℕ) : ℤ))
                  ((((r - 1 : ℕ) : ℂ) * lambdaPhase r jj.val) *
                    (center.repr 1 i)) : LaurentSeries ℂ).coeff k = 0 := by
                rw [HahnSeries.coeff_single]
                have hstrNpos : (0 : ℤ) < ((strideN : ℕ) : ℤ) := by
                  dsimp only [strideN]
                  split_ifs <;> norm_num
                have hne : k ≠ -((strideN : ℕ) : ℤ) := by omega
                simp [hne]
              have hs2 : (HahnSeries.single 0 (center.repr (ordinaryCohomologyPullback ℂ
                  (Point.continuousMap
                    (masterCenterNormalData X I r hr codimension).2.1.hom)
                  (masterCenterBranchShift X I r hr codimension jj)) i) :
                    LaurentSeries ℂ).coeff k = 0 := by
                rw [HahnSeries.coeff_single]
                have hne : k ≠ 0 := by omega
                simp [hne]
              rw [HahnSeries.coeff_sub, HahnSeries.coeff_add, hc0, hs1, hs2]
              simp
          have hsum : ((if d = 0 ∧ m = Finsupp.single (.inr ⟨i.1, jj, i.2⟩) 1 then
              (1 : LaurentSeries ℂ) else 0) +
              (if d = 0 ∧ m = 0 then
                c (.inr ⟨i.1, jj, i.2⟩) +
                  HahnSeries.single (-((strideN : ℕ) : ℤ))
                    ((((r - 1 : ℕ) : ℂ) * lambdaPhase r jj.val) * (center.repr 1 i)) -
                  HahnSeries.single 0 (center.repr (ordinaryCohomologyPullback ℂ
                    (Point.continuousMap
                      (masterCenterNormalData X I r hr codimension).2.1.hom)
                    (masterCenterBranchShift X I r hr codimension jj)) i)
              else 0)) = 0 := by
            rw [if_neg h1, if_pos h2, zero_add, hwzero]
          exact (hne hsum).elim
  have hp_deg : ∀ k : K, (deg k : ZMod 2) = p k := by
    intro k
    cases k with
    | inl i => simp [deg, p]
    | inr i => simp [deg, p]
  have hpos : ∀ x : DX, x ≠ 0 → 0 < e x := fun x hx =>
    (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX).1 x hx
  have hfin : ∀ B : ℝ, {x : DX | e x < B}.Finite := fun B =>
    (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX).2 B
  have ht_origin (a : IX) : ((t a).coeff 0).coeff 0 = c (.inl a) := by
    rw [ht_coeff a 0 0]
    have hne : (0 : K →₀ ℕ) ≠ Finsupp.single (.inl a) 1 :=
      (hsingle_ne_zero (.inl a)).symm
    simp [hne]
  have hdescBase : IsDescendantMatrixEvaluation X base deg p DX e
      (fun d : DX => (d.val, (0 : ℤ))) (fun _ => (1 : ℂ)) t MX := hMX
  have hexpD_base : ∀ d : DX,
      ((fun d : DX => (d.val, (0 : ℤ))) d).1 ∈ DX := fun d => d.property
  have hexp_base : ∀ x : (oneCycleGroup X.over.left ⧸
      (⨅ L, (oneCyclePairing X.over.hom L).ker)),
      {d : DX | ((fun d : DX => (d.val, (0 : ℤ))) d).1 = x}.Finite := by
    intro x
    by_cases hx : ∃ d : DX, d.val = x
    · obtain ⟨d0, hd0⟩ := hx
      refine Set.Finite.subset (Set.finite_singleton d0) ?_
      intro d hd
      simp only [Set.mem_setOf_eq] at hd
      exact Set.mem_singleton_iff.mpr (Subtype.ext (hd.trans hd0.symm))
    · have hset : {d : DX | ((fun d : DX => (d.val, (0 : ℤ))) d).1 = x} = ∅ := by
        ext d
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro hd
        exact hx ⟨d, hd⟩
      rw [hset]
      exact Set.finite_empty
  have hexpAdd_base : ∀ d d' : DX,
      ((fun d : DX => (d.val, (0 : ℤ))) (d + d')) =
        ((fun d : DX => (d.val, (0 : ℤ))) d) +
          ((fun d : DX => (d.val, (0 : ℤ))) d') := by
    intro d d'
    exact Prod.ext rfl (by simp)
  have h00_base : ((fun d : DX => (d.val, (0 : ℤ))) 0) = 0 := rfl
  have h0_base : ∀ d : DX, ((fun d : DX => (d.val, (0 : ℤ))) d).1 = 0 → d = 0 := by
    intro d hd
    exact Subtype.ext hd
  have huBase : ∀ a k, k ≤ 0 → (((t a).coeff 0).coeff 0).coeff k = 0 := by
    intro a k hk
    rw [ht_origin a]
    exact hPointBase a k hk
  have hxiBase : ∀ (β : oneCycleGroup X.over.left)
      (hβ : mk β ∈ effectiveNumericalCurveClasses X.structureMap),
      ((e ⟨((fun d : DX => (d.val, (0 : ℤ)))
          ⟨mk β, hβ⟩).1, hexpD_base _⟩ : ℝ) : ℂ) =
        mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ (cl β) := by
    intro β hβ
    exact hxi β
  have hEulerBase := (isDescendantMatrixEvaluation_euler
    (J := IX) (K := K) (Λ := _)
    X base deg p hp_deg DX e hpos hfin
    (fun d : DX => (d.val, (0 : ℤ))) hexpD_base hexp_base hexpAdd_base h00_base h0_base
    (fun _ : DX => (1 : ℂ)) (by intros; norm_num) rfl
    t huBase hparBase MX hdescBase) ξ hxiBase
  let cn := masterCenterNormalData X I r hr codimension
  let incl : cn.1.scheme ⟶ X.scheme := cn.2.1.hom.left ≫ I.subschemeι
  have hCI : IsClosedImmersion incl := by
    dsimp only [incl]
    infer_instance
  have hcomm : incl ≫ X.structureMap = cn.1.structureMap := by
    rw [Category.assoc]
    exact Over.w cn.2.1.hom
  let exZ (j : Fin (r - 1)) :
      effectiveNumericalCurveClasses (cn.1).structureMap →
        (oneCycleGroup X.over.left ⧸
          (⨅ L, (oneCyclePairing X.over.hom L).ker)) × ℤ :=
    fun d => ((ex.2.2 d).1.1, ((strideN : ℕ) : ℤ) * (ex.2.2 d).2)
  let charZ (j : Fin (r - 1))
      (d : effectiveNumericalCurveClasses (cn.1).structureMap) : ℂ :=
    Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ))
  have hexpD_center : ∀ (j : Fin (r - 1))
      (d : effectiveNumericalCurveClasses (cn.1).structureMap),
      (exZ j d).1 ∈ DX := by
    intro j d
    have hf := congrArg Prod.fst
      (masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d)
    dsimp only [exZ]
    rw [hf]
    exact (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numericalInclusionPushforward
      incl hcomm d).property
  have hexp_center : ∀ (j : Fin (r - 1)),
      ∀ x : (oneCycleGroup X.over.left ⧸
          (⨅ L, (oneCyclePairing X.over.hom L).ker)),
        {d : effectiveNumericalCurveClasses (cn.1).structureMap | (exZ j d).1 = x}.Finite := by
    intro j x
    by_cases hx : ∃ d : effectiveNumericalCurveClasses (cn.1).structureMap,
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numericalInclusionPushforward
          incl hcomm d).val = x
    · obtain ⟨d0, hd0⟩ := hx
      refine (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.finitePushforwardFibers
        incl hcomm
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numericalInclusionPushforward
          incl hcomm d0)).subset ?_
      intro d hd
      simp only [Set.mem_setOf_eq] at hd ⊢
      have hf := congrArg Prod.fst
        (masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d)
      have hpd : (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numericalInclusionPushforward
          incl hcomm d).val = x := by
        dsimp only [exZ] at hd
        rw [hf] at hd
        exact hd
      exact Subtype.ext (hpd.trans hd0.symm)
    · have hset : {d : effectiveNumericalCurveClasses (cn.1).structureMap |
          (exZ j d).1 = x} = ∅ := by
        ext d
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro hd
        apply hx
        refine ⟨d, ?_⟩
        have hf := congrArg Prod.fst
          (masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d)
        dsimp only [exZ] at hd
        rw [hf] at hd
        exact hd
      rw [hset]
      exact Set.finite_empty
  have hexpAdd_center : ∀ (j : Fin (r - 1))
      (d d' : effectiveNumericalCurveClasses (cn.1).structureMap),
      exZ j (d + d') = exZ j d + exZ j d' := by
    intro j d d'
    have h := masterFourierNovikovExponents_center_add X I r hr codimension g d d'
    dsimp only [exZ]
    apply Prod.ext
    · exact congrArg (fun p => p.1.1) h
    · rw [Prod.snd_add]
      rw [congrArg (fun p => p.2) h]
      exact mul_add _ _ _
  have h00_center : ∀ (j : Fin (r - 1)),
      exZ j 0 = 0 := by
    intro j
    have h := (masterFourierNovikovExponents_center_eq_zero X I r hr codimension g).1
    dsimp only [exZ]
    apply Prod.ext
    · exact congrArg (fun p => p.1.1) h
    · rw [congrArg (fun p => p.2) h]
      simp
  have h0_center : ∀ (j : Fin (r - 1))
      (d : effectiveNumericalCurveClasses (cn.1).structureMap),
      (exZ j d).1 = 0 → d = 0 := by
    intro j d hd
    have hf := masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d
    dsimp only [exZ] at hd
    have h1 : (ex.2.2 d).1 = 0 := by
      apply Prod.ext
      · exact hd
      · rw [congrArg (fun p => p.2) hf]
        rfl
    exact (masterFourierNovikovExponents_center_eq_zero X I r hr codimension g).2 d h1
  have hcharAdd_center : ∀ (j : Fin (r - 1))
      (d d' : effectiveNumericalCurveClasses (cn.1).structureMap),
      charZ j (d + d') = charZ j d * charZ j d' := by
    intro j d d'
    have h := congrArg (fun p => p.2)
      (masterFourierNovikovExponents_center_add X I r hr codimension g d d')
    dsimp only [charZ]
    rw [Prod.snd_add] at h
    rw [h]
    rw [show hScalar r j.val * (((ex.2.2 d).2 + (ex.2.2 d').2 : ℤ) : ℂ) =
      hScalar r j.val * ((ex.2.2 d).2 : ℂ) + hScalar r j.val * ((ex.2.2 d').2 : ℂ) by
        push_cast; ring]
    rw [Complex.exp_add]
  have hchar0_center : ∀ (j : Fin (r - 1)), charZ j 0 = 1 := by
    intro j
    have h := congrArg (fun p => p.2)
      (masterFourierNovikovExponents_center_eq_zero X I r hr codimension g).1
    dsimp only [charZ]
    rw [h]
    simp
  have hs_origin (j : Fin (r - 1)) (i : IZ) :
      ((s0 j i).coeff 0).coeff 0 =
        c (.inr ⟨i.1, j, i.2⟩) +
          HahnSeries.single (-((strideN : ℕ) : ℤ))
            ((((r - 1 : ℕ) : ℂ) * lambdaPhase r j.val) * (center.repr 1 i)) -
          HahnSeries.single 0 (center.repr (ordinaryCohomologyPullback ℂ
            (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.hom)
            (masterCenterBranchShift X I r hr codimension j)) i) := by
    rw [hs_coeff]
    have hne : (0 : K →₀ ℕ) ≠ Finsupp.single (.inr ⟨i.1, j, i.2⟩) 1 :=
      (hsingle_ne_zero (.inr ⟨i.1, j, i.2⟩)).symm
    simp [hne]
  have huCenter : ∀ (j : Fin (r - 1)) (a : IZ) (k : ℤ), k ≤ 0 →
      (((s0 j a).coeff 0).coeff 0).coeff k = 0 := by
    intro j a k hk
    rw [hs_origin j a]
    exact hPointCenter j a k hk
  have hdescCenter : ∀ (j : Fin (r - 1)),
      IsDescendantMatrixEvaluation (cn.1) center deg p DX e (exZ j) (charZ j) (s0 j) (MZ j) := by
    intro j
    exact hMZ j
  letI : AlgebraicGeometry.IsIntegral (cn.1).over.left := (cn.1).isIntegral
  letI : IsLocallyNoetherian (cn.1).over.left :=
    inferInstanceAs (IsLocallyNoetherian (cn.1).scheme)
  letI : IsProjective (cn.1).over.hom := (cn.1).projective
  letI : LocallyOfFiniteType ((cn.1).over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (cn.1).structureMap)
  letI : SecondCountableTopology (ComplexPoint (cn.1).over) :=
    ComplexPoint.secondCountableTopology (cn.1).over
  let ξZ := TopCat.singularCohomologyMap (complexAnalytification.map
    (Over.homMk incl hcomm : cn.1.over ⟶ X.over)) 2 ξ
  let chowZ := (cycleClass (X := (cn.1).over.left) (k := 1)).comp
    (AddSubgroup.inclusion (show oneCycleGroup (cn.1).over.left ≤
      cyclesOfDimension (cn.1).over.left 1 from
      fun _ hZ => mem_cyclesOfDimension_iff.mpr
        (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))
  let rationalizeZ := (TensorProduct.mk ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup (cn.1).over.left 1) 1).toAddMonoidHom
  let clZ := (projectiveCycleClass (cn.1).over 1).toAddMonoidHom.comp (rationalizeZ.comp chowZ)
  have hpairCenter : ∀ (j : Fin (r - 1)),
      ∀ (β : oneCycleGroup (cn.1).over.left)
        (hβ : QuotientAddGroup.mk' (⨅ L, (oneCyclePairing (cn.1).over.hom L).ker) β ∈
          effectiveNumericalCurveClasses (cn.1).structureMap),
        ((e ⟨(exZ j ⟨QuotientAddGroup.mk' (⨅ L, (oneCyclePairing (cn.1).over.hom L).ker) β,
            hβ⟩).1, hexpD_center j _⟩ : ℝ) : ℂ) =
          mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (cn.1).over)) 2 ξZ (clZ β) := by
    intro j β hβ
    let KX : AddSubgroup (oneCycleGroup X.over.left) :=
      ⨅ L, (oneCyclePairing X.over.hom L).ker
    let KZ : AddSubgroup (oneCycleGroup (cn.1).over.left) :=
      ⨅ L, (oneCyclePairing (cn.1).over.hom L).ker
    let zX : oneCycleGroup X.over.left :=
      ⟨AlgebraicCycle.map incl (fun x : (cn.1).over.left => Order.height x)
        (fun y : X.over.left => Order.height y) β.1,
        HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.properCycleMap_support
          incl hcomm β⟩
    have hProper : IsProper incl :=
      (AlgebraicGeometry.IsClosedImmersion.iff_isProper_and_mono incl).mp hCI |>.1
    haveI : IsProper incl := hProper
    let fover : cn.1.over ⟶ X.over := Over.homMk incl hcomm
    haveI : IsProper (Over.Hom.left fover) := hProper
    have hPushEq : (exZ j ⟨QuotientAddGroup.mk' KZ β, hβ⟩).1 =
        QuotientAddGroup.mk' KX zX := by
      dsimp only [exZ]
      have hf := congrArg Prod.fst
        (masterFourierNovikovExponents_center_fst_apply X I r hr codimension g
          ⟨QuotientAddGroup.mk' KZ β, hβ⟩)
      rw [hf]
      have hcoe := HodgeAtoms.BlowupCoefficientRings.numericalInclusionPushforward_coe
        incl hcomm ⟨QuotientAddGroup.mk' KZ β, hβ⟩
      rw [hcoe]
      have hmk := HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.properNumericalCurvePushforward_mk
        incl hcomm β
      exact hmk
    have hEnergy : ((e ⟨(exZ j ⟨QuotientAddGroup.mk' KZ β, hβ⟩).1,
          hexpD_center j _⟩ : ℝ) : ℂ) =
        ((ampleCurveEnergy X.structureMap ampleX (QuotientAddGroup.mk' KX zX) : ℝ) : ℂ) := by
      have hsub : (⟨(exZ j ⟨QuotientAddGroup.mk' KZ β, hβ⟩).1,
          hexpD_center j _⟩ : DX).val = QuotientAddGroup.mk' KX zX := hPushEq
      simp only [e, AddMonoidHom.comp_apply, AddSubmonoid.subtype_apply]
      rw [hPushEq]
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : IsLocallyNoetherian X.over.left :=
      inferInstanceAs (IsLocallyNoetherian X.scheme)
    letI : IsProjective X.over.hom := X.projective
    letI : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.structureMap)
    letI : T2Space (ComplexPoint X.over) :=
      AlgebraicGeometry.IsProjective.complexPoint_t2Space (X := X.over)
    letI : SecondCountableTopology (ComplexPoint X.over) :=
      ComplexPoint.secondCountableTopology X.over
    letI : T2Space (ComplexPoint (cn.1).over) :=
      AlgebraicGeometry.IsProjective.complexPoint_t2Space (X := (cn.1).over)
    have hXnum := (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numericalPairing
      X.over (TopologicalSpace.dim X.over.left)).2.choose_spec.1 ξ zX
    have hZnum := (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numericalPairing
      (cn.1).over (TopologicalSpace.dim (cn.1).over.left)).2.choose_spec.1 ξZ β
    have hPushNum := numericalPairing_proper_pushforward (cn.1).over X.over
      (TopologicalSpace.dim (cn.1).over.left) (TopologicalSpace.dim X.over.left)
      fover ξ (QuotientAddGroup.mk' KZ β)
    -- hPushNum relates proper pushforward to ξZ; rewrite pushforward using hmk
    have hmk := HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.properNumericalCurvePushforward_mk
      incl hcomm β
    have hPushNum' : (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numericalPairing
        X.over (TopologicalSpace.dim X.over.left)).2.choose ξ (QuotientAddGroup.mk' KX zX) =
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numericalPairing
        (cn.1).over (TopologicalSpace.dim (cn.1).over.left)).2.choose ξZ
          (QuotientAddGroup.mk' KZ β) := by
      have hcomm_over : incl ≫ X.over.hom = (cn.1).over.hom := by
        simpa using hcomm
      have harg : HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.properNumericalCurvePushforward
          (Over.Hom.left fover) (Over.w fover) (QuotientAddGroup.mk' KZ β) =
          QuotientAddGroup.mk' KX zX := by
        have hleft : Over.Hom.left fover = incl := rfl
        have hmk' := HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.properNumericalCurvePushforward_mk
          (v := (cn.1).over.hom) (w := X.over.hom)
          (Over.Hom.left fover) (Over.w fover) β
        simpa only [hleft, KX, KZ, zX, QuotientAddGroup.coe_mk'] using hmk'
      rw [harg] at hPushNum
      exact hPushNum
    rw [hEnergy]
    rw [hxi zX, hXnum.symm, hPushNum', hZnum]
  have hEulerCenter : ∀ (j : Fin (r - 1)),
      let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
      let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
      let euler (d : DX) (m : K →₀ ℕ) : ℂ := (e d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ)
      let cup : Matrix IZ IZ R := Matrix.of fun i j =>
        TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p _
            (HahnSeries.C (LaurentPolynomial.C
              (center.repr ((DirectSum.of _ 2 ξZ :
                OrdinaryCohomologyRing (ComplexPoint (cn.1).over) ℂ) * center j) i))))
      ∀ Q : Matrix IZ IZ R,
        (∀ i j' d m k z, coef (Q i j') d m k z =
          if z = 0 then euler d m * coef (MZ j i j') d m k (-1) else 0) →
        ∀ i j' d m k z, euler d m * coef (MZ j i j') d m k z =
          coef ((MZ j * (cup + Q) - cup * MZ j) i j') d m k (z + 1) := by
    intro j
    exact (isDescendantMatrixEvaluation_euler
      (J := IZ) (K := K) (Λ := _)
      (cn.1) center deg p hp_deg DX e hpos hfin
      (exZ j) (hexpD_center j) (hexp_center j) (hexpAdd_center j) (h00_center j) (h0_center j)
      (charZ j) (hcharAdd_center j) (hchar0_center j)
      (s0 j) (huCenter j) (hparCenter j) (MZ j) (hdescCenter j)) ξZ (hpairCenter j)
  have hMXneg : ∀ i j d m k z, 0 < z → coef (MX i j) d m k z = 0 :=
    fun i j d m k z hz => descendantMatrix_neg _ base deg p DX e _ _ _ MX hMX i j d m k z hz
  have hMZneg : ∀ l (i j : IZ) d m k z, 0 < z → coef (MZ l i j) d m k z = 0 :=
    fun l i j d m k z hz =>
      descendantMatrix_neg _ center deg p DX e _ _ _ (MZ l) (hMZ l) i j d m k z hz
  have horig : origin = fun a => TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0)) := rfl
  have hECX : (fun a b : IX => Classical.propDecidable (a = b)) =
      (fun a b : IX => (inferInstance : Decidable (a = b))) := Subsingleton.elim _ _
  have hECZ : (fun a b : IZ => Classical.propDecidable (a = b)) =
      (fun a b : IZ => (inferInstance : Decidable (a = b))) := Subsingleton.elim _ _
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
  have hInvMX : ∀ (i j : IX) (k z : ℤ), 0 < z →
      coef (Ring.inverse (MX.map origin) i j) 0 0 k z = 0 := by
    intro i j k z hz
    have h := (hNormX).2 i j k z.toNat
    rw [Int.toNat_of_nonneg (le_of_lt hz), ite_eq_right (not_le.mpr hz),
      ← horig, hECX] at h
    exact h
  have hInvMZ : ∀ (l : Fin (r - 1)) (i j : IZ) (k z : ℤ), 0 < z →
      coef (Ring.inverse ((MZ l).map origin) i j) 0 0 k z = 0 := by
    intro l i j k z hz
    have h := (hNormZ l).2 i j k z.toNat
    rw [Int.toNat_of_nonneg (le_of_lt hz), ite_eq_right (not_le.mpr hz),
      ← horig, hECZ] at h
    exact h
  have hInvMXZero : ∀ (i j : IX) k,
      coef (Ring.inverse (MX.map origin) i j) 0 0 k 0 =
        if i = j ∧ k = 0 then (1 : ℂ) else 0 := by
    intro i j k
    have h := (hNormX).2 i j k 0
    rw [← horig, hECX] at h
    rw [ite_eq_left (le_refl (0 : ℤ))] at h
    dsimp only [coef] at h ⊢
    rw [h]
    simp only [neg_zero, Int.toNat_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply, if_pos rfl, HahnSeries.coeff_one]
      by_cases hk : k = 0 <;> simp [hk]
    · rw [Matrix.one_apply, ite_eq_right hij]
      simp [hij]
  have hInvMZZero : ∀ (l : Fin (r - 1)) (i j : IZ) k,
      coef (Ring.inverse ((MZ l).map origin) i j) 0 0 k 0 =
        if i = j ∧ k = 0 then (1 : ℂ) else 0 := by
    intro l i j k
    have h := (hNormZ l).2 i j k 0
    rw [← horig, hECZ] at h
    rw [ite_eq_left (le_refl (0 : ℤ))] at h
    dsimp only [coef] at h ⊢
    rw [h]
    simp only [neg_zero, Int.toNat_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply, if_pos rfl, HahnSeries.coeff_one]
      by_cases hk : k = 0 <;> simp [hk]
    · rw [Matrix.one_apply, ite_eq_right hij]
      simp [hij]
  exact iritaniActualDescendant_euler_finish
    X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    ξ hxi base center hbase hcenter MX MZ M Cs hMformula hMXneg hMZneg hInvMX hInvMZ
    hInvMXZero hInvMZZero hNormXTC hNormZsTC hEulerBase hEulerCenter hCs i j d m k z

end HodgeAtoms


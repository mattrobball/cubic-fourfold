module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.inverse
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.center_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.point_order
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_mk
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.triangular
import HodgeAtoms.Nodes.def.iritani.translated_slice_coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.coordinate_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_divisor_translated_block
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_bulk_center_star
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.pairing_push
public import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.cohomology_bases
import HodgeAtoms.Nodes.def.iritani.master_borel_support_restrictions.point_continuous_map_comp
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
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

/-- The pullback of the ample divisor to the center pairs with each center
curve by the energy of the first Fourier coordinate. -/
@[blueprint "HodgeAtoms.slice_center_divisor_pairing"]
theorem slice_center_divisor_pairing
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleX : AmpleRealDivisorClass X.scheme) :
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
    let cn := masterCenterNormalData X I r hr codimension
    let stride : ℕ := if Even r then 1 else 2
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let L := N₁[X.over] × ℤ
    ∀ wt : L →+ ℂ, (∀ l, wt l = (ampleCurveEnergy X.structureMap ampleX l.1 : ℂ)) →
    let HZ := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let G : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (ordinaryCohomologyPullback ℂ (Point.continuousMap
        (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over)) (DirectSum.of _ 2 ξ))
    ∃ ξZ : Hℂ (TopCat.of (ComplexPoint cn.1.over)) 2, G = DirectSum.of _ 2 ξZ ∧
      (letI : IsLocallyNoetherian cn.1.over.left := inferInstanceAs (IsLocallyNoetherian cn.1.scheme)
       letI : LocallyOfFiniteType (cn.1.over.left ↘ Spec (CommRingCat.of ℂ)) :=
         inferInstanceAs (LocallyOfFiniteType cn.1.structureMap)
       letI : SecondCountableTopology (ComplexPoint cn.1.over) := ComplexPoint.secondCountableTopology cn.1.over
       letI : SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left) cn.1.over.hom :=
         SmoothOfRelativeDimension.of_isIntegral cn.1.over.hom
       ∀ q : effectiveNumericalCurveClasses cn.1.structureMap,
         wt ((ex.2.2 q).1.1, (stride : ℤ) * (ex.2.2 q).2) =
           (numericalPairing cn.1.over (TopologicalSpace.dim cn.1.over.left)).2.choose ξZ q.val) := by
  intro chow rationalize cl mk ξ hξ cn stride ex L wt hwt HZ G
  let incl : cn.1.scheme ⟶ X.scheme := cn.2.1.hom.left ≫ I.subschemeι
  have hCI : IsClosedImmersion incl := by
    dsimp only [incl]
    infer_instance
  have hcomm : incl ≫ X.structureMap = cn.1.structureMap := by
    rw [Category.assoc]
    exact Over.w cn.2.1.hom
  let ztoX : Z[X.over,I] ⟶ X.over := Over.homMk I.subschemeι rfl
  let fover : cn.1.over ⟶ X.over := Over.homMk incl hcomm
  let ξZ := TopCat.singularCohomologyMap (complexAnalytification.map fover) 2 ξ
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
  have hG : G = (DirectSum.of _ 2 ξZ : HZ) := hξZ_pull.symm
  refine ⟨ξZ, hG, ?_⟩
  · intro q
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
    letI : IsProjective X.over.hom := X.projective
    letI : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.structureMap)
    letI : SecondCountableTopology (ComplexPoint X.over) := ComplexPoint.secondCountableTopology X.over
    letI : T2Space (ComplexPoint X.over) := inferInstance
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom := inferInstance
    letI : AlgebraicGeometry.IsIntegral cn.1.over.left := cn.1.isIntegral
    letI : IsLocallyNoetherian cn.1.over.left := inferInstanceAs (IsLocallyNoetherian cn.1.scheme)
    letI : IsProjective cn.1.over.hom := cn.1.projective
    letI : LocallyOfFiniteType (cn.1.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType cn.1.structureMap)
    letI : SecondCountableTopology (ComplexPoint cn.1.over) := ComplexPoint.secondCountableTopology cn.1.over
    letI : T2Space (ComplexPoint cn.1.over) := inferInstance
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left) cn.1.over.hom := inferInstance
    letI : IsProper incl := (IsClosedImmersion.iff_isProper_and_mono incl).mp hCI |>.1
    letI : IsProper fover.left := inferInstanceAs (IsProper incl)
    have hnum (y : N₁[X.over]) : (ampleCurveEnergy X.structureMap ampleX y : ℂ) =
        (numericalPairing X.over (TopologicalSpace.dim X.over.left)).2.choose ξ y := by
      refine QuotientAddGroup.induction_on y ?_
      intro z
      exact (hξ z).trans (((numericalPairing X.over (TopologicalSpace.dim X.over.left)).2.choose_spec.1 ξ z).symm)
    rw [hwt,hnum]
    have he : (ex.2.2 q).1.1 = HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.properNumericalCurvePushforward
        fover.left (Over.w fover) q.val := by
      have hfst := congrArg Prod.fst
        (masterFourierNovikovExponents_center_fst_apply X I r hr codimension g q)
      rw [hfst,BlowupCoefficientRings.numericalInclusionPushforward_coe incl hcomm q]
      rfl
    dsimp only
    rw [he]
    exact numericalPairing_proper_pushforward cn.1.over X.over
      (TopologicalSpace.dim cn.1.over.left) (TopologicalSpace.dim X.over.left) fover ξ q.val

/-- At the origin the ramified Laurent coordinates of an odd center class vanish. -/
@[blueprint "HodgeAtoms.iritaniActualComparison_center_odd_origin"]
theorem iritaniActualComparison_center_odd_origin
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
    let IZ := Σ q, ιZ q
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    ∀ (coords : K → S₀) (Ψ M : Matrix K K R), actual coords Ψ M →
    ∀ (jj : Fin (r - 1)) (i : IZ), (i.1 : ZMod 2) ≠ 0 →
      ((coords (.inr ⟨i.1, jj, i.2⟩)).coeff 0).coeff 0 = 0 := by
  intro K DX e p S₀ R ux uz IZ actual hbasis coords Ψ M hActual
  let stride : ℤ := if Even r then 1 else 2
  dsimp only [actual] at hActual
  rw [HodgeAtoms.iritaniReconstructionInputSeries_def X I r hr codimension g ampleX ampleW h bX bZ
    hUnitX hUnitZ frame P one hOne hP bXt] at hActual
  obtain ⟨curve, hcurve, hSlice, hCompar, hBase⟩ := hActual
  let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ ux uz N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW
  let Wdeg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
  let eW := masterEffectiveEnergy X.over I r hr codimension g
    (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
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

/-- Each center branch carries the pulled-back cup matrix and the energy
derivative of the normalized translated first coefficient. -/
@[blueprint "HodgeAtoms.sliceDivisor_center_star"]
theorem sliceDivisor_center_star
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
    let scalar (a : LaurentSeries ℂ) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ a)
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let IZ := Σ q, ιZ q
    let cn := masterCenterNormalData X I r hr codimension
    let stride : ℕ := if Even r then 1 else 2
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let L := N₁[X.over] × ℤ
    let HZ := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let φZ (i : IZ) : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (DirectSum.of _ i.1 (bZ i.1 i.2))
    let δ : K → ℕ := Sum.elim (fun i => i.1) (fun i => i.1)
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    ∀ (coords : K → S₀) (Ψ M : Matrix K K R), actual coords Ψ M →
    let point (i : K) (l : L) (m : K →₀ ℕ) : ℂ :=
      if hd : l.1 ∈ DX then
        (((coords i).coeff ⟨l.1,hd⟩).coeff m).coeff l.2 else 0
    let τZ (t : Fin (r - 1)) (l : L) (m : K →₀ ℕ) : HZ :=
      ∑ i : IZ, point (.inr ⟨i.1, t, i.2⟩) l m • φZ i +
        (if l = (0, -(stride : ℤ)) ∧ m = 0 then
          (((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • 1 else 0) -
        (if l = 0 ∧ m = 0 then ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (masterCenterBranchShift X I r hr codimension t) else 0)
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
    ∀ wt : L →+ ℂ, (∀ l, wt l = (ampleCurveEnergy X.structureMap ampleX l.1 : ℂ)) →
    let G : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (ordinaryCohomologyPullback ℂ (Point.continuousMap
        (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over)) (DirectSum.of _ 2 ξ))
    let f (i : K) : S₀ := coords i - scalar (((coords i).coeff 0).coeff 0)
    ∀ T₁ : Matrix K K R, loopConst T₁ →
      (∀ i j d m k, coef (T₁ i j) d m k 0 = coef (M i j) d m k (-1)) →
    ∀ T : Matrix K K R, (∀ i j, IsLoopBulkSubstitution p e f (T₁ i j) (T i j)) →
    let energyD (U V : Matrix K K R) := ∀ i j d m k z,
      coef (V i j) d m k z = (e d : ℂ) * coef (U i j) d m k z
    ∀ T' : Matrix K K R, energyD T T' →
    ∀ (t : Fin (r - 1)),
    let entry (i : IZ) (j : K) (l : L) (m : K →₀ ℕ) (n : ℕ) : ℂ :=
      if hd : l.1 ∈ DX then
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * i.1) *
          (((((Ψ (.inr ⟨i.1, t, i.2⟩) j).coeff ⟨l.1,hd⟩).coeff m).coeff l.2).coeff n) else 0
    let exZ (d : effectiveNumericalCurveClasses cn.1.structureMap) : L :=
      ((ex.2.2 d).1.1, (stride : ℤ) * (ex.2.2 d).2)
    let chZ (d : effectiveNumericalCurveClasses cn.1.structureMap) : ℂ :=
      Complex.exp (hScalar r t.val * ((ex.2.2 d).2 : ℂ))
    (∀ (i : IZ) (j : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      coef (Ψ (.inr ⟨i.1,t,i.2⟩) j) d m k z ≠ 0 →
        (TauCeti.oddDegree p m : ZMod 2) = i.1 + (δ j : ZMod 2)) →
    ∀ (base : Module.Basis IZ ℂ HZ), (∀ i, base i = φZ i) →
    ∀ (v : K → L → (K →₀ ℕ) → Polynomial HZ),
      (∀ j l m n, (v j l m).coeff n = ∑ i : IZ, entry i j l m n • φZ i) →
    ∀ (nX : ℕ) (cX : Module.Basis (Fin nX) ℂ HZ) (dX : Fin nX → ℕ)
      (BX : HZ ≃ₗ[ℂ] Module.Dual ℂ HZ)
      (corX : effectiveNumericalCurveClasses cn.1.structureMap → ℕ → List HZ → Module.Dual ℂ HZ),
      (∀ i, ∃ x, cX i = DirectSum.of _ (dX i) x) →
      OrdinaryFundamentalSolutionInputs cn.1 BX corX →
    ∀ (i : IZ) (j : K) (d : DX) (m : K →₀ ℕ) (k : ℤ) (w : ℕ), TauCeti.OddSquarefree p m →
      base.repr ((bulkStarFamily cn.1 deg exZ chZ cX dX BX corX (τZ t) 0
        (divisorLetterFamily wt G (τZ t)) (v j) (d.val,k) m).coeff w) i =
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * i.1) *
          coef (((constMatrix cupBase + T') * Ψ) (.inr ⟨i.1,t,i.2⟩) j) d m k w := by
  intro K DX e p S₀ R ux uz scalar coef deg IZ cn strideN ex L HZ φZ δ actual
    hbasis coords Ψ M hActual point τZ chow rationalize cl mk ξ hξ loopConst constMatrix cupBase
    wt hwt G f T₁ hT₁ hx T hs energyD T' hd t entry ex₀ ch₀ hΨ
    center hb v hv nX cX dX BX corX hcX hIn i j d m k w hm
  have hfpar := reconstructionCoordinate_parity X I r hr codimension g ampleX ampleW h bX bZ
    hUnitX hUnitZ frame P one hOne hP bXt hbasis coords Ψ M hActual
  have hcCenterOdd := iritaniActualComparison_center_odd_origin X I r hr codimension g ampleX ampleW
    h bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis coords Ψ M hActual
  dsimp only [actual] at hActual
  rw [HodgeAtoms.iritaniReconstructionInputSeries_def X I r hr codimension g ampleX ampleW h bX bZ
    hUnitX hUnitZ frame P one hOne hP bXt] at hActual
  obtain ⟨curve, hcurve, hSlice, hCompar, hBase⟩ := hActual
  obtain ⟨base, center₀, hbase, hcenter₀, MX, MZ, hMX, hMZ, hNormX, hNormZ, hMformula⟩ := hBase
  have he : center₀ = center := Module.Basis.eq_of_apply_eq fun r => (hcenter₀ r).trans (hb r).symm
  subst center₀
  have hpoint := translatedSlice_point_order X I r hr codimension g ampleX ampleW h bX bZ
    hUnitX hUnitZ frame P one hOne hP bXt hbasis curve coords hcurve hSlice
  let c (i : K) := ((coords i).coeff 0).coeff 0
  have hp_deg : ∀ k : K, (deg k : ZMod 2) = p k := by
    intro k
    cases k with
    | inl i => simp [deg, p]
    | inr i => simp [deg, p]
  have hpos : ∀ x : DX, x ≠ 0 → 0 < e x := fun x hx =>
    (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX).1 x hx
  have hfin : ∀ B : ℝ, {x : DX | e x < B}.Finite := fun B =>
    (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX).2 B
  let exZ (j : Fin (r - 1)) :
      effectiveNumericalCurveClasses (cn.1).structureMap →
        (oneCycleGroup X.over.left ⧸
          (⨅ L, (oneCyclePairing X.over.hom L).ker)) × ℤ :=
    fun d => ((ex.2.2 d).1.1, ((strideN : ℕ) : ℤ) * (ex.2.2 d).2)
  let charZ (j : Fin (r - 1))
      (d : effectiveNumericalCurveClasses (cn.1).structureMap) : ℂ :=
    Complex.exp (hScalar r j.val * ((ex.2.2 d).2 : ℂ))
  obtain ⟨hexpD_center,hexp_center,hexpAdd_center,h00_center,h0_center,hcharAdd_center,hchar0_center⟩ :=
    slice_center_exponent_facts X I r hr codimension g
  have : Nonempty IZ := ⟨i⟩
  have : IsProper (cn.1.over.left ↘ Spec (.of Complex)) :=
    AlgebraicGeometry.IsProjective.isProper (f := cn.1.structureMap) (h := cn.1.projective)
  have : SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left) cn.1.structureMap :=
    SmoothOfRelativeDimension.of_isIntegral (f := cn.1.structureMap)
  have : Smooth (cn.1.over.left ↘ Spec (.of Complex)) := cn.1.smooth
  have : SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left)
      (cn.1.over.left ↘ Spec (.of Complex)) :=
    SmoothOfRelativeDimension.of_isIntegral (f := cn.1.over.left ↘ Spec (.of Complex))
  have hf0 (r : K) : ((f r).coeff 0).coeff 0 = 0 := by
    unfold f scalar
    rw [TauCeti.NovikovSeries.coeff_sub,TauCeti.SuperMvPowerSeries.coeff_sub,
      TauCeti.NovikovSeries.coeff_single_same,TauCeti.SuperMvPowerSeries.coeff_zero_C,sub_self]
  let pick (q : IZ) : K := .inr ⟨q.1,t,q.2⟩
  have hinj : Function.Injective pick := by
    rintro ⟨q,x⟩ ⟨s,y⟩ he
    have he₁ := Sum.inr.inj he
    cases he₁; rfl
  let phase := (((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val)
  let Ht : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
    (masterCenterBranchShift X I r hr codimension t)
  let ct (q : IZ) := c (pick q) + HahnSeries.single (-(strideN : ℤ)) (phase * center.repr 1 q) -
    HahnSeries.single 0 (center.repr Ht q)
  let u (q : IZ) := f (pick q) + scalar (ct q)
  have hct (q : IZ) (l : ℤ) (hl : l ≤ 0) : (ct q).coeff l = 0 :=
    hpoint.2 center hb t q l hl
  have hu0 (q : IZ) : ((u q).coeff 0).coeff 0 = ct q := by
    unfold u scalar
    rw [TauCeti.NovikovSeries.coeff_add,TauCeti.SuperMvPowerSeries.coeff_add,hf0,
      TauCeti.NovikovSeries.coeff_single_same,TauCeti.SuperMvPowerSeries.coeff_zero_C,zero_add]
  have hpar (q : IZ) (d : DX) (n : K →₀ ℕ) (l : ℤ) (hn : (((u q).coeff d).coeff n).coeff l ≠ 0) :
      (q.1 : ZMod 2) = TauCeti.oddDegree p n := by
    by_contra hneq
    have hz : ((f (pick q)).coeff d).coeff n = 0 :=
      Classical.byContradiction fun h => hneq (hfpar (pick q) d n h).symm
    apply hn
    by_cases h0 : d = 0 ∧ n = 0
    · obtain ⟨rfl,rfl⟩ := h0
      rw [hu0]
      by_cases hl : l ≤ 0
      · exact hct q l hl
      have ho : (q.1 : ZMod 2) ≠ 0 := by simpa using hneq
      have hn : l ≠ -(strideN : ℤ) := by omega
      have hl0 : l ≠ 0 := by omega
      simp [ct,pick,c,hcCenterOdd t q ho,hn,hl0]
    unfold u scalar
    rw [TauCeti.NovikovSeries.coeff_add,TauCeti.SuperMvPowerSeries.coeff_add,hz,zero_add]
    by_cases hd : d = 0
    · subst d
      rw [TauCeti.NovikovSeries.coeff_single_same,
        TauCeti.SuperMvPowerSeries.coeff_C_of_ne_zero (fun h => h0 ⟨rfl,h⟩),HahnSeries.coeff_zero]
    rw [TauCeti.NovikovSeries.coeff_single_of_ne hd,TauCeti.SuperMvPowerSeries.coeff_zero,
      HahnSeries.coeff_zero]
  have hτ : τZ t = fun (l : L) (n : K →₀ ℕ) =>
      if h : l.1 ∈ DX then ∑ q : IZ, ((((u q).coeff ⟨l.1,h⟩).coeff n).coeff l.2) •
        center q else 0 := by
    funext l n
    have hbe : φZ = ⇑center := funext fun q => (hb q).symm
    unfold τZ
    rw [hbe]
    exact translated_point_branch_shift DX e p center (fun q => coords (pick q)) 1 Ht
      (-(strideN : ℤ)) phase l n
  have hδ (q : IZ) : ∃ x, center q = DirectSum.of _ q.1 x := by
    rw [hb q]
    exact ⟨_,ordinaryCohomologyPullback_of (Point.continuousMap cn.2.1.hom) q.1 (bZ q.1 q.2)⟩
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
          rw [hb j]
    rw [hpull_sum]
    exact congrFun (Module.Basis.repr_sum_self center (fun j => BZ.repr y j)) i
  obtain ⟨ξZ,hG,hpair⟩ := slice_center_divisor_pairing X I r hr codimension g ampleX ξ hξ wt hwt
  have hcup (a b : IZ) : cupBase (pick a) (pick b) =
      center.repr ((DirectSum.of _ 2 ξZ : HZ) * center b) a := by
    obtain ⟨q,i⟩ := a
    obtain ⟨q',i'⟩ := b
    rw [← hG,hb]
    unfold φZ
    rw [← map_mul,hcenter_repr,hBZ_repr]
    simp only [cupBase,pick,↓reduceIte]
  have hcoff (a : IZ) (r : K) (hr : r ∉ Set.range pick) : cupBase (pick a) r = 0 := by
    obtain ⟨q,i⟩ := a
    rcases r with b | ⟨s,t',j⟩
    · rfl
    have hne : t ≠ t' := fun he => hr ⟨⟨s,j⟩,by simp [pick,he]⟩
    simp [cupBase,pick,hne]
  have hdec : (fun i j : IZ => Classical.propDecidable (i = j)) =
      (inferInstance : DecidableEq IZ) := Subsingleton.elim _ _
  have hNorm := hNormZ t
  dsimp only at hNorm
  rw [hdec] at hNorm
  have hrule := sliceDivisor_translated_block cn.1 center δ (fun q => q.1) hδ deg p
    (fun r => by rw [← ZMod.intCast_eq_one_iff_odd,hp_deg]) DX (ampleCurveEnergy X.structureMap ampleX)
    e rfl hpos hfin (exZ t) (hexpD_center t) (charZ t) pick hinj (fun _ => rfl) (fun _ => rfl)
    ct f hf0 hfpar (MZ t) (hMZ t) (h00_center t) (hchar0_center t) hNorm.1
  rw [hτ,show G = (DirectSum.of _ 2 ξZ : HZ) from hG]
  refine hrule ?_ ?_ (fun q k hk => by change (((u q).coeff 0).coeff 0).coeff k = 0; rw [hu0]; exact hct q k hk)
    hpar (hexp_center t) (h0_center t) (hexpAdd_center t) (hcharAdd_center t)
    wt ξZ hwt hpair cupBase hcup hcoff T₁ T T' Ψ hT₁ ?_ ?_ hs hd hΨ cX dX hcX BX corX hIn
    j (v j) ?_ i d m k w hm
  · intro i j k z hz
    have h := hNorm.2 i j k z.toNat
    rw [Int.toNat_of_nonneg (le_of_lt hz),ite_eq_right (not_le.mpr hz)] at h
    exact h
  · intro i j k
    have h := hNorm.2 i j k 0
    dsimp only [coef] at h ⊢
    rw [h]
    by_cases hij : i = j <;> simp [hij,HahnSeries.coeff_one]
  · rintro ⟨q,i⟩ ⟨s,j⟩ d m k
    apply (hx (.inr ⟨q,t,i⟩) (.inr ⟨s,t,j⟩) d m k).trans
    rw [hMformula]
    simp only [↓reduceIte,coef]
    rfl
  · intro i r hr d m k
    apply (hx (pick i) r d m k).trans
    obtain ⟨q,i⟩ := i
    rcases r with b | ⟨s,t',j⟩
    · simp [pick,hMformula,coef]
    have hne : t ≠ t' := fun he => hr ⟨⟨s,j⟩,by simp [pick,he]⟩
    simp [pick,hMformula,hne,coef]
  · intro l m n
    simp only [hv,entry,hb,pick]
end HodgeAtoms

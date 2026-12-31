module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import Mathlib.Algebra.MonoidAlgebra.Grading
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.parameters
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.basis_lifts
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.exists
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.enumeration.nontrivial
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.affine
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.linear
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.support
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.series_support
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.primary_zero
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.lambda_directions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.cone_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.homogeneous_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.slice_restrictions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.child3_r_two_q_unsplit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.child3_r_two_q_lambda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.exceptional_ray.split
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.LinearAlgebra.Basis.Basic
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- In codimension two, at `Q_W = 0` and `ϑ = 0`, the cohomological degree-zero component
of the `𝔮¹`-coefficient of the actual normalized blowup mirror map `P.blowup.primary` vanishes.
Here `𝔮¹` is the lattice exponent `qExp = qExponent NX`, where
`NX = oneCycleGroup X.over.left ⧸ (⨅ L, (oneCyclePairing X.over.hom L).ker)` is the
master-curve group `N₁(X)`: in `(d,k,l,m)` coordinates (exponents of `x`, `y`, `S` after `d`)
`qExp = (0,0,1,-1)`, i.e. zero master-curve exponent and `𝔮 = y S⁻¹` to the first power. -/
@[blueprint "blowup_map_taylor_child3_r_two_q"]
theorem blowupMapTaylor_child3_rTwoQ
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + 2 : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    let qExp : NX × (Fin 3 → ℤ) := qExponent NX
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I 2 le_rfl codimension g (bulk degree)),
        GeometricFourierUnitFactorization X I 2 le_rfl codimension g N b one degree P →
        (P.blowup.primary qExp 0) 0 = 0 := by
  dsimp only
  intro b one degree hone hdeg P hP
  classical
  suffices hq0 : P.blowup.primary (qExponent _) 0 = 0 by rw [hq0]; rfl
  haveI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  haveI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  haveI : ConnectedSpace X.over.left := inferInstance
  haveI : Smooth X.over.hom := X.smooth
  haveI : IsProjective X.over.hom := X.projective
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul _
  letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul _
  letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul _
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  obtain ⟨ampleW⟩ := (masterBlowup_exists_ample X.over I).2
  obtain ⟨h⟩ := masterFourierBlowupBasisLifts_nonempty_hyperplaneClasses X I 2 le_rfl codimension g
  let frame : MasterEquivariantFrame X I g N := ⟨b, degree, hdeg⟩
  -- the two inputs: the unit and the equivariant parameter
  let v0 : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 0 :=
    GradedMonoid.GOne.one (A := fun k : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) k : Type))
  have hv0eq : DirectSum.of (fun k =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) k : Type)) 0 v0 =
      (1 : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) := (DirectSum.one_def _).symm
  let v2 : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2 :=
    borelLambda (ComplexPoint W[X.over,I]) ℂ 2
  have hv2eq : DirectSum.of (fun k =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) k : Type)) 2 v2 =
      borelLambda (ComplexPoint W[X.over,I]) ℂ :=
    of_borelLambda_two (ComplexPoint W[X.over,I]) ℂ
  have hdone : degree one = 0 := by
    by_contra hne
    haveI : Nonempty (ComplexPoint W[X.over,I]) :=
      (inferInstance : Nonempty (ComplexPoint (masterEquivariantTarget X I).over))
    haveI : Nontrivial (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
      borelCohomologyRing_nontrivial _
    have h0 := hdeg one 0 (Ne.symm hne)
    rw [hone, ← hv0eq, DirectSum.of_eq_same] at h0
    exact one_ne_zero (α := BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)
      (by rw [← hv0eq, h0, map_zero])
  have hrepr1 : b.repr (1 : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) =
      Finsupp.single one 1 := by
    rw [← hone, b.repr_self]
  have hXone : (Polynomial.X : Polynomial ℂ) • (1 : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) =
      borelLambda (ComplexPoint W[X.over,I]) ℂ := by
    show (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ))
      (Polynomial.X : Polynomial ℂ) * 1 = _
    rw [Polynomial.aeval_X, mul_one]
  have hreprL : b.repr (borelLambda (ComplexPoint W[X.over,I]) ℂ) =
      Finsupp.single one Polynomial.X := by
    refine (congrArg b.repr hXone.symm).trans ?_
    rw [map_smul, hrepr1, Finsupp.smul_single, smul_eq_mul, mul_one]
  let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
  let J := Fin N ×ₗ ℕ
  let θ (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
  let p (c : Polynomial ℂ) (d : D) (m : J →₀ ℕ) : (Fin N × ℕ) →₀ Polynomial ℂ :=
    if d = 0 ∧ m = 0 then Finsupp.single (one, 0) c else 0
  have hp : ∀ (u : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) (c : Polynomial ℂ),
      b.repr u = Finsupp.single one c → (fun (d : D) (m : J →₀ ℕ) => if d = 0 ∧ m = 0 then
        Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (b.repr u) else 0) = p c := by
    intro u c hu
    funext d m
    simp only [p, hu, Finsupp.mapDomain_single]
  let lat :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice ℂ X.over I 2 le_rfl codimension _ g
  let wt (d : D) : ℤ := lat.1.2.2.2 (lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val))
  have hwt0 : wt 0 = 0 := by
    simp only [wt, ZeroMemClass.coe_zero, map_zero]
  have hpos : ∀ (w : ℤ) (c : Polynomial ℂ), (∀ k, c.coeff k ≠ 0 → 2 * (k : ℤ) = w) →
      FourierPositiveInputWeight wt θ degree w (p c) := by
    intro w c hc
    refine (fourierPositiveInputWeight_iff _ _ _ _ _).mpr ⟨?_, ?_⟩
    · rintro d m ⟨j, -, hj⟩
      have hm : m ≠ 0 := by
        rintro rfl
        simp at hj
      exact if_neg fun h => hm h.2
    · intro d m a z k hk
      simp only [p] at hk
      split_ifs at hk with hdm
      swap
      · simp at hk
      obtain ⟨rfl, rfl⟩ := hdm
      rw [Finsupp.single_apply] at hk
      split_ifs at hk with haz
      swap
      · simp at hk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj haz
      rw [hwt0, hdone, Finsupp.sum_zero_index]
      have := hc k hk
      omega
  have hw0 : FourierPositiveInputWeight wt θ degree 0 (p 1) := by
    refine hpos 0 1 fun k hk => ?_
    rw [Polynomial.coeff_one] at hk
    split_ifs at hk with h0
    · simp [h0]
    · exact absurd rfl hk
  have hw2 : FourierPositiveInputWeight wt θ degree 2 (p Polynomial.X) := by
    refine hpos 2 _ fun k hk => ?_
    rw [Polynomial.coeff_X] at hk
    split_ifs at hk with h1
    · simp [← h1]
    · exact absurd rfl hk
  obtain ⟨R1, hR1⟩ := exists_masterFourierHomogeneousInput X I 2 le_rfl codimension g ampleW N
    b degree hdeg 0 (p 1) hw0
  obtain ⟨RL, hRL⟩ := exists_masterFourierHomogeneousInput X I 2 le_rfl codimension g ampleW N
    b degree hdeg 2 (p Polynomial.X) hw2
  obtain ⟨vxf, vtf, uzf, hfam, hval⟩ := masterFourierHomogeneousInput_values X I 2 le_rfl codimension g
    ampleW N b one degree hone hdeg P hP
  obtain ⟨bx1, bt1, cz1, vx1, vt1, uz1, himg1, -, hst1, -, -, hgt1, -⟩ := hval 0 (p 1) R1 hR1
  obtain ⟨bxL, btL, czL, vxL, vtL, uzL, himgL, -⟩ := hval 2 (p Polynomial.X) RL hRL
  -- the two vanishing statements of the Fourier images
  have hBases : ∃ (ιX ιZ : ℕ → Type)
      (bX : ∀ d, Module.Basis (ιX d) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) d))
      (bZ : ∀ d, Module.Basis (ιZ d) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) d)),
      (∃ i, bX 0 i = (TopCat.of (ComplexPoint X.over)).singularCohomologyZeroOne (k := ℂ)) ∧
      (∃ i, bZ 0 i = (TopCat.of (ComplexPoint Z[X.over,I])).singularCohomologyZeroOne (k := ℂ)) := by
    have basisWithUnit (B : TopCat) (x : B) :
        ∃ (idx : ℕ → Type) (b : ∀ d, Module.Basis (idx d) ℂ (Hℂ B d)),
          ∃ i, b 0 i = B.singularCohomologyZeroOne (k := ℂ) := by
      have hu : (show Hℂ B 0 from B.singularCohomologyZeroOne (k := ℂ)) ≠ 0 := by
        intro hzero
        have he : (TauCeti.singularCohomologyZeroEval (k := ℂ) x)
            (show Hℂ B 0 from B.singularCohomologyZeroOne (k := ℂ)) = 1 :=
          TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne (k := ℂ) x
        rw [hzero, map_zero] at he
        exact zero_ne_one he
      obtain ⟨ι0, b0, i0, hi0⟩ := Module.Basis.exists_apply_eq_of_ne_zero (K := ℂ) (V := Hℂ B 0) hu
      let idx (d : ℕ) : Type :=
        if d = 0 then ι0 else ↥(Module.Basis.ofVectorSpaceIndex ℂ (Hℂ B d))
      let b : ∀ d, Module.Basis (idx d) ℂ (Hℂ B d) := by
        intro d
        by_cases hd : d = 0
        · subst d
          simpa [idx] using b0
        · simpa [idx, hd] using Module.Basis.ofVectorSpace ℂ (Hℂ B d)
      let i : idx 0 := by simpa [idx] using i0
      refine ⟨idx, b, i, ?_⟩
      simpa [b, i, idx] using hi0
    haveI : AlgebraicGeometry.IsIntegral (Z[X.over,I]).left :=
      (inferInstance : AlgebraicGeometry.IsIntegral I.subscheme)
    haveI : LocallyOfFiniteType (Z[X.over,I]).hom := by
      change LocallyOfFiniteType (I.subschemeι ≫ X.over.hom)
      infer_instance
    obtain ⟨ιX, bX, iX, hiX⟩ := basisWithUnit (TopCat.of (ComplexPoint X.over))
      (Classical.choice (inferInstance : Nonempty (ComplexPoint X.over)))
    obtain ⟨ιZ, bZ, iZ, hiZ⟩ := basisWithUnit (TopCat.of (ComplexPoint Z[X.over,I]))
      (Classical.choice (inferInstance : Nonempty (ComplexPoint Z[X.over,I])))
    exact ⟨ιX, ιZ, bX, bZ, ⟨iX, hiX⟩, ⟨iZ, hiZ⟩⟩
  obtain ⟨ιX, ιZ, bX, bZ, hUnitX, hUnitZ⟩ := hBases
  obtain ⟨eZ, heZX, heZC, hAmb, hExc⟩ :=
    iritaniColumns_slice_restrictions X I 2 le_rfl codimension g h bX bZ hUnitX hUnitZ
  have hCone := iritaniColumns_cone_properties X I 2 le_rfl codimension g ampleW
  have hvan := iritaniColumns_homogeneous_bt_vanish X I 2 le_rfl codimension g ampleW h
    bX bZ hUnitX hUnitZ frame one hone P eZ heZX heZC hAmb hExc hCone.2.1
  have hdeg1 : (eZ.symm ((masterBorelRestriction (R := ℂ) X.over I g
      (DirectSum.of (fun k =>
        (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) k : Type)) 0 v0)).2.1)).natDegree ≤
      2 - 1 := by
    have h1 : (masterBorelRestriction (R := ℂ) X.over I g 1).2.1 = 1 :=
      congrArg (fun x => x.2.1) (map_one (masterBorelRestriction (R := ℂ) X.over I g))
    rw [hv0eq, h1, map_one, Polynomial.natDegree_one]
    exact Nat.zero_le _
  have hdegL : (eZ.symm ((masterBorelRestriction (R := ℂ) X.over I g
      (DirectSum.of (fun k =>
        (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) k : Type)) 2 v2)).2.1)).natDegree ≤
      2 - 1 := by
    have h1 : (masterBorelRestriction (R := ℂ) X.over I g
        (borelLambda (ComplexPoint W[X.over,I]) ℂ)).2.1 =
        borelLambda (ComplexPoint Z[X.over,I]) ℂ :=
      (congrArg (fun q => q.2.1) (masterBorelRestriction_apply (R := ℂ) X.over I g
        (borelLambda (ComplexPoint W[X.over,I]) ℂ))).trans (borelCohomologyRingPullback_lambda _ _)
    rw [hv2eq, h1, ← heZX, RingEquiv.symm_apply_apply]
    exact Polynomial.natDegree_X_le
  have hin1 : (fun (d : D) (m : J →₀ ℕ) => if d = 0 ∧ m = 0 then
      Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (b.repr (DirectSum.of (fun k =>
        (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) k : Type)) 0 v0))
      else 0) = p 1 := hp _ _ (by rw [hv0eq]; exact hrepr1)
  have hinL : (fun (d : D) (m : J →₀ ℕ) => if d = 0 ∧ m = 0 then
      Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (b.repr (DirectSum.of (fun k =>
        (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) k : Type)) 2 v2))
      else 0) = p Polynomial.X := hp _ _ (by rw [hv2eq]; exact hreprL)
  have hb1 := hvan 0 v0 hdeg1 R1 bx1 bt1 cz1 (by convert hR1 using 1) himg1
  have hbL := hvan 2 v2 hdegL RL bxL btL czL (by convert hRL using 1) himgL
  -- the input of the second is `λ` times the input of the first
  have hpX : p Polynomial.X = (Polynomial.X : Polynomial ℂ) • p 1 := by
    funext d m
    simp only [p, Pi.smul_apply]
    split_ifs
    · rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    · rw [smul_zero]
  have hD1 := masterFourierHomogeneousInput_dressed X I 2 le_rfl codimension g ampleW N b degree
    0 (p 1) R1 hR1
  have hDL := masterFourierHomogeneousInput_dressed X I 2 le_rfl codimension g ampleW N b degree
    2 (p Polynomial.X) RL hRL
  rw [hpX] at hDL
  have hmul := masterFourierDressedSeries_X_smul X I g N b degree (p 1) _ _ hD1 hDL
  have haff := masterFourierImages_affine X I 2 le_rfl codimension g (J →₀ ℕ) (J →₀ ℕ)
    _ bx1 bt1 cz1 himg1 id (fun _ => localizedLambda (ComplexPoint W[X.over,I])) (fun _ _ => 0)
    (fun l _ => (l.2 2 : ℂ)) (fun l _ => (l.2 2 : ℂ)) (fun _ _ => 0) (fun _ => 1) (fun _ => 1)
    (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
  have hS : ∀ d : D, (lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)).2 2 = 0 := fun d =>
    (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice_lambda_directions
      ℂ X.over I 2 le_rfl codimension _ g).2 (masterBlowupCurveEquiv X.over I d.val)
  have haff' := haff
    (fun _ => by
      rw [(masterBorelRestrictionHom_affine_mul X I g).1]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        exact ((congrArg₂ (· + ·) (map_zero _) (one_smul ℂ _)).trans (zero_add _)).symm)
    (fun _ => by
      rw [map_zero]
      exact Subalgebra.zero_mem _)
    (fun d k _ => by
      simp only [Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply]
      simp
      exact hS d)
    (fun d k _ => by
      simp only [Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply]
      simp
      exact hS d)
    (fun _ _ => rfl)
  have hbt : ∀ (l : _) (m : J →₀ ℕ) (n : ℤ), btL l m n =
      (l.2 2 : ℂ) • bt1 l m (n - 1) + ((0 : OrdinaryCohomologyRing
        (ComplexPoint (smoothCenterBlowupVariety X I 2 le_rfl codimension).over) ℂ) + (1 : ℂ) •
          (show OrdinaryCohomologyRing
            (ComplexPoint (smoothCenterBlowupVariety X I 2 le_rfl codimension).over) ℂ from
            (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g) :
              OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ))) * bt1 l m n := by
    have h1 := himgL
    have h2 := haff'
    rw [masterFourierImages_def] at h1 h2
    obtain ⟨e1, he1, -, hXt1, -⟩ := h1
    obtain ⟨e2, he2, -, hXt2, -⟩ := h2
    have he : e1 = e2 := Subtype.ext (he1.trans he2.symm)
    subst he
    intro l m n
    refine fixedDivisorFourierImage_unique _ _ _ _ hXt1 hXt2 (m := m) (m' := m) (fun d => ?_) l n
    simp only [id_eq, zero_smul, zero_add]
    rw [hmul d m, localizedLambda_def]
  have hq : qExponent (oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) =
      (0, ![0, 1, -1]) := by
    apply Prod.ext
    · simp [qExponent]
    · funext i
      fin_cases i <;> simp [qExponent]
  set q := qExponent (oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) with hqdef
  have hz : bt1 q 0 (-1) = 0 := by
    have h1 := hb1 1 0
    have h2 := hbL 1 0
    rw [if_neg (by omega), Nat.cast_one, one_zsmul, Nat.cast_zero] at h1 h2
    have h3 := hbt q 0 0
    have hq2 : (q.2 2 : ℂ) = -1 := by
      rw [hq]
      simp
    rw [h2, h1] at h3
    erw [mul_zero, add_zero] at h3
    rw [hq2, zero_sub, neg_one_smul] at h3
    exact neg_eq_zero.mp h3.symm
  -- the cone facts
  have hinj := iritaniColumns_blowup_cone_inj X I 2 le_rfl codimension g
  set Ct := lat.2.1.2.2 with hCt
  have hsplit : ∀ a ∈ Ct, ∀ c ∈ Ct, ∀ k : ℕ, a + c = k • q →
      ∃ i j : ℕ, a = i • q ∧ c = j • q ∧ i + j = k :=
    blowupCone_exceptionalRay_split X I 2 le_rfl codimension g
  have hC0 : ∀ a ∈ Ct, ∀ c ∈ Ct, a + c = 0 → a = 0 ∧ c = 0 := by
    intro a ha c hc hac
    obtain ⟨i, j, hi, hj, hij⟩ := hsplit a ha c hc 0 (by rw [zero_nsmul]; exact hac)
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hij
    exact ⟨by rw [hi, zero_nsmul], by rw [hj, zero_nsmul]⟩
  have hprim : ∀ a ∈ Ct, ∀ c ∈ Ct, a + c = q → a = 0 ∨ c = 0 := by
    intro a ha c hc hac
    obtain ⟨i, j, hi, hj, hij⟩ := hsplit a ha c hc 1 (by rw [one_nsmul]; exact hac)
    rcases (by omega : i = 0 ∨ j = 0) with h0 | h0
    · exact Or.inl (by rw [hi, h0, zero_nsmul])
    · exact Or.inr (by rw [hj, h0, zero_nsmul])
  have hq0 : q ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x => x.2 1) (hq.symm.trans h0)
    simp at h1
  have hτ : ∀ l m, l ∉ Ct → P.blowup.primary l m = 0 := fun l m hl =>
    (P.blowup.support l m (Or.inl hl)).1
  have hvt : ∀ l m, l ∉ Ct → vt1 l m = 0 := fun l m hl =>
    (polynomialSeries_support_and_weight hgt1).1 l m (Or.inl hl)
  have hbtsupp : ∀ l m, l ∉ Ct → vt1 l m = 0 ∧ ∀ z, bt1 l m z = 0 := fun l m hl =>
    ⟨hvt l m hl, fun z => ordinaryFourierSolutionValue_eq_zero_of_not_mem _ _ Ct _ hinj.1 _ _
      hτ _ hvt _ hst1 l m z hl⟩
  have hκ : masterKirwanMapTotal X.over I g h
      (DirectSum.of (fun k =>
        (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) k : Type)) 0 v0) = 1 := by
    obtain ⟨hD, eXt, _, _, heval⟩ := masterBorelKirwanEvaluation X.over I 2 le_rfl codimension g h
    rw [hv0eq, heval 1]
    have h1 : (masterBorelRestriction (R := ℂ) X.over I g 1).2.2 = 1 :=
      congrArg (fun x => x.2.2) (map_one (masterBorelRestriction (R := ℂ) X.over I g))
    rw [h1, map_one, map_one]
  have hvt1 := hCone.2.2.2 _ P.blowup.primary vt1 bt1 _ (fun l m hl => hτ l m hl) hbtsupp hst1 hb1
  have hv00 : vt1 0 0 = 1 := by
    have h1 := hvt1 0
    rw [zero_zsmul, if_pos rfl, hκ] at h1
    exact h1.trans Polynomial.C_1
  have hvq : vt1 q 0 = 0 := by
    have h1 := hvt1 1
    rwa [one_zsmul, if_neg one_ne_zero] at h1
  have hτ0 : P.blowup.primary 0 0 = 0 :=
    (geometricFourierUnitFactorization_primary_zero X I 2 le_rfl codimension g ampleW N b one
      degree hdeg P hP).2.1
  have hmain := ordinaryFourierSolutionValue_unsplittable _ _ _ _ _ _ _ hst1 Ct hC0 q hq0 hprim
    hinj.1 hinj.2.1 hinj.2.2 rfl (fun l hl => hτ l 0 hl) (fun l hl => hvt l 0 hl) hτ0 hv00 hvq
  rw [← hmain, hz]

end HodgeAtoms

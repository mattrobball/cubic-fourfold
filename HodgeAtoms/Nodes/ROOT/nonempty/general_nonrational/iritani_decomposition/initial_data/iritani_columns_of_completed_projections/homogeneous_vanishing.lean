module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.api
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.borelLoopPullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivial_borel_loop_base_change
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.masterNormalChernClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.kirwan_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.fixed_locus_shifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.shift_iteration

public noncomputable section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj TensorProduct Manifold ContDiff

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
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

attribute [local irreducible] masterFourierSourceFiltration CompletedFourierProjections

open scoped Classical in
/-- For a class `vd` on the master blowup whose `(0, 0)`-slice of a master Fourier input equals
`1 ⊗ₜ Polynomial.C vd`, the `k = 0` blowup Fourier image satisfies
`bt 0 0 z = if z = 0 then masterKirwanMapTotal vd else 0`. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.0.HodgeAtoms.iritaniColumns_homogeneous_bt_zero"]
private theorem iritaniColumns_homogeneous_bt_zero
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N) (hOne : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ))) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : ConnectedSpace X.over.left := inferInstance
    letI : Smooth X.over.hom := X.smooth
    let D := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses (W[X.over,I]).hom
    let J := Fin N ×ₗ ℕ
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Zc := (masterCenterNormalData X I r hr codimension).1
    ∀ (sliceR : D → (J →₀ ℕ) → LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ)
      (bx : (_ × (Fin 3 → ℤ)) → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
      (bt : (_ × (Fin 3 → ℤ)) → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
      (cz : Fin (r - 1) → ((_ × (Fin 3 → ℤ)) × ℤ) → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Zc.over) ℂ)
      (vd : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ),
      sliceR 0 0 = (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C vd →
      MasterFourierImages X I r hr codimension g (J →₀ ℕ) sliceR bx bt cz →
      ∀ z : ℕ, bt 0 0 (z : ℤ) = if z = 0 then masterKirwanMapTotal X.over I g h vd else 0 := by
  classical
  dsimp only
  have : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (Torus).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  have : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  have : ConnectedSpace X.over.left := inferInstance
  have : ConnectedSpace I.subscheme := inferInstance
  have : Smooth X.over.hom := X.smooth
  have : IsProjective X.over.hom := X.projective
  let : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  intro sliceR bx bt cz vd hSlice00 hImg z
  let Ft := ComplexPoint Bl[X.over,I]
  let HT := OrdinaryCohomologyRing Ft ℂ
  let restriction := masterBorelRestrictionHom X.over I g
  let ρ := masterBorelRestriction (R := ℂ) X.over I g
  have hImg0 := hImg
  obtain ⟨exceptional, hexp_val, _, hFixXt, _⟩ := hImg0
  let D := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses (W[X.over,I]).hom
  let F := ComplexPoint W[X.over,I]
  let lat := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice
    ℂ X.over I r hr codimension _ g
  let coord (δ : D) : lat.2.1.1 :=
    ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I δ.val),
      ⟨masterBlowupCurveEquiv X.over I δ.val,
        masterBlowupCurveEquiv_mem_effective X.over I δ.property, rfl⟩⟩
  obtain ⟨unitsXt, mode, hunitsXt, hModeReg, hModeSum⟩ :=
    (fixedDivisorFourierImage_def Ft (fun δ : D => (coord δ).val) (0, ![0, 0, 1]) false
      exceptional (masterNormalFactorXt X.over I g)
      (fun δ m => (restriction (sliceR δ m)).2.2) bt).mp hFixXt
  have hcoord_z2 : ∀ δ : D, (coord δ).val.2 2 = 0 := fun _ => rfl
  have hcoord_inj : Function.Injective (fun δ : D => (coord δ).val) := by
    intro δ₁ δ₂ heq
    have h1 := BlowupCoefficientRings.blowupCurveCoordinate_injective ℂ X.over I r hr codimension _ g heq
    exact Subtype.ext ((masterBlowupCurveEquiv X.over I).injective h1)
  have hcoord0 : (coord 0).val = 0 := by
    change lat.1.2.1 (masterBlowupCurveEquiv X.over I 0) = (0 : _ × (Fin 3 → ℤ))
    rw [(masterBlowupCurveEquiv X.over I).map_zero, lat.1.2.1.map_zero]
  have hbt00 : ∀ w : ℤ, bt 0 0 w = (mode 0 0 0).coeff w := by
    intro w
    have hbt_sum := (hModeSum 0 0 w).2
    rw [hbt_sum]
    refine (finsum_eq_single _ (0, 0) ?_).trans ?_
    · rintro ⟨δ, j⟩ hne
      dsimp only
      refine if_neg fun hmatch => hne ?_
      have hj : j = 0 := by
        have h2 := congrFun (congrArg Prod.snd hmatch) 2
        rw [Prod.snd_add, Pi.add_apply, hcoord_z2 δ] at h2
        simpa using h2
      have hδ : δ = 0 := by
        apply hcoord_inj
        show (coord δ).val = (coord 0).val
        rw [hcoord0]
        have hsub := eq_sub_of_add_eq hmatch
        rw [hj] at hsub
        rw [hsub, zero_zsmul, sub_zero]
      exact Prod.ext hδ hj
    · dsimp only
      refine if_pos ?_
      simp [hcoord0]
  have hReg : RegularFixedDivisorKirwanValue Ft exceptional
      (restriction (sliceR 0 0)).2.2 (mode 0 0 0) := by
    have h0 := hModeReg 0 0 0
    have heq : (iritaniChernMultiplier
        (R := Subring.center (LocalizedBorelLoopCohomology Ft ℂ)) unitsXt
        (if false then -(0 : ℤ) else (0 : ℤ))).1.1 *
        localizedBorelTranslate Ft (fun _ _ => rfl) (-(0 : ℤ))
          (restriction (sliceR 0 0)).2.2 =
        (restriction (sliceR 0 0)).2.2 := by
      have htr := (trivialActionLocalizedHom_spec Ft (fun _ _ => rfl)).2.2.2.1
        ((restriction (sliceR 0 0)).2.2)
      simp [iritaniChernMultiplier, htr]
    rw [heq] at h0
    exact h0
  have hbdd : ∃ N : ℤ, ∀ i > N, (fun i => if i = 0 then vd else 0) i = 0 :=
    ⟨0, fun i hi => if_neg (ne_of_gt hi)⟩
  have hpres : sliceR 0 0 = Localization.mk (1 : MvPolynomial Bool ℂ)
      (1 : Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}) ⊗ₜ[MvPolynomial Bool ℂ]
        Polynomial.C vd := by
    rw [hSlice00]
    congr 1
    simp [Localization.mk_one_eq_algebraMap]
  have hconv : ∀ i : ℤ,
      ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)
        ((1 : Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}).val)).sum
          fun j c => c * (fun i => if i = 0 then vd else 0) (i - (j : ℤ))) =
        if 0 ≤ i then (Polynomial.C vd).coeff i.toNat else 0 := by
    intro i
    have h1 : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)
        ((1 : Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}).val) =
        Polynomial.C 1 := by
      simp
    rw [h1, Polynomial.sum_C_index (by simp)]
    simp only [Nat.cast_zero, one_mul, sub_zero]
    by_cases hi : i = 0
    · subst hi
      simp
    · by_cases hnn : 0 ≤ i
      · have hpos : 0 < i := lt_of_le_of_ne hnn (Ne.symm hi)
        have hne : i.toNat ≠ 0 := by omega
        simp [hi, hnn, hne, Polynomial.coeff_C]
      · simp [hi, hnn]
  have hκ : (mode 0 0 0).coeff (z : ℤ) =
      masterKirwanMapTotal X.over I g h ((fun i => if i = 0 then vd else 0) (z : ℤ)) :=
    iritaniColumns_shift_xt_kirwan X I r hr codimension g h (sliceR 0 0) 1
      (Polynomial.C vd) (fun i => if i = 0 then vd else 0) hbdd hpres hconv
      exceptional hexp_val (mode 0 0 0) hReg z
  rw [hbt00, hκ]
  by_cases hz : z = 0
  · subst hz
    simp only [Nat.cast_zero, ↓reduceIte]
    rfl
  · simp only [Int.natCast_ne_zero.mpr hz, ↓reduceIte, hz, map_zero]
    rfl

open scoped Classical in
/-- For a homogeneous class `v` of degree `d` whose center restriction has `λ`-degree at most
`r - 1`, the blowup Fourier image `bt` of its dressed input satisfies
`bt (k • q) 0 z = if k = 0 ∧ z = 0 then masterKirwanMapTotal (DirectSum.of d v) else 0`
for all natural numbers `k, z`. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.0.HodgeAtoms.iritaniColumns_homogeneous_bt_vanish"]
theorem iritaniColumns_homogeneous_bt_vanish
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleW : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = (TopCat.of (ComplexPoint X.over)).singularCohomologyZeroOne (k := ℂ))
    (hUnitZ : ∃ i, bZ 0 i = (TopCat.of (ComplexPoint Z[X.over,I])).singularCohomologyZeroOne (k := ℂ))
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N) (hOne : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ))) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : ConnectedSpace X.over.left := inferInstance
    letI : Smooth X.over.hom := X.smooth
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
      Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
    let lat := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice
      ℂ X.over I r hr codimension _ g
    let q := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.qExponent _
    let D := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses (W[X.over,I]).hom
    let J := Fin N ×ₗ ℕ
    let bulk (a : J) : ℤ := 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Zc := (masterCenterNormalData X I r hr codimension).1
    let hUnitX' := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)
    let hUnitZ' := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)
    let c := actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension g h bX bZ hUnitX' hUnitZ'
    let H := BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ
    let cX (i : Σ d, ιX d) : H := DirectSum.of _ i.1 (c.1 i.1 i.2)
    let cZ (i : Σ d, Fin (r - 1) × ιZ d) : H :=
      DirectSum.of _ (2 * i.2.1.val + i.1 + 2) (c.2.1 i.1 i.2.1 i.2.2)
    let φX (i : Σ d, ιX d) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
    let φZ (i : Σ d, ιZ d) : HZ := DirectSum.of _ i.1 (bZ i.1 i.2)
    let inclZ : Z[X.over,I] ⟶ X.over := Over.homMk I.subschemeι rfl
    let restrictZ : HX →ₐ[ℂ] HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap inclZ)
    let κX : H →ₗ[ℂ] HX := DirectSum.toModule ℂ ℕ _ fun d =>
      (DirectSum.lof ℂ ℕ _ d).comp (kirwanMapX g d).hom
    let coord (δ : D) : lat.2.1.1 :=
      ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I δ.val),
        ⟨masterBlowupCurveEquiv X.over I δ.val,
          masterBlowupCurveEquiv_mem_effective X.over I δ.property, rfl⟩⟩
    ∀ (eZ : Polynomial HZ ≃+* BorelCohomologyRing (ComplexPoint Z[X.over,I]) ℂ),
        eZ Polynomial.X = borelLambda (ComplexPoint Z[X.over,I]) ℂ →
        (∀ a, eZ (Polynomial.C a) = ordinaryToBorelCohomology (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) a) →
        (∀ i : Σ d, ιX d, κX (cX i) = φX i ∧
          (masterBorelRestriction (R := ℂ) X.over I g (cX i)).2.1 = eZ (Polynomial.C (restrictZ (φX i)))) →
        (∀ i : Σ d, Fin (r - 1) × ιZ d, κX (cZ i) = 0 ∧
          (masterBorelRestriction (R := ℂ) X.over I g (cZ i)).2.1 =
            eZ (((-1 : ℂ) ^ i.2.1.val) •
              (Polynomial.C (φZ ⟨i.1, i.2.2⟩) * Polynomial.X ^ (i.2.1.val + 1)))) →
        (∀ k : ℕ, 1 ≤ k → ((0, ![-(k : ℤ), (k : ℤ), 0]) : _ × (Fin 3 → ℤ)) ∉ lat.2.1.1) →
        ∀ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) d)),
          (eZ.symm ((masterBorelRestriction (R := ℂ) X.over I g
            (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) k : Type)) d v)).2.1)).natDegree ≤ r - 1 →
          ∀ (R : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ampleW)
            (bx : (_ × (Fin 3 → ℤ)) → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
            (bt : (_ × (Fin 3 → ℤ)) → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
            (cz : Fin (r - 1) → ((_ × (Fin 3 → ℤ)) × ℤ) → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Zc.over) ℂ),
            let p (δ : D) (m : J →₀ ℕ) :=
              if δ = 0 ∧ m = 0 then
                Finsupp.mapDomain (fun i => (i, (0 : ℕ)))
                  (frame.basis.repr (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) k : Type)) d v))
              else 0
            MasterFourierHomogeneousInput X I r hr codimension g ampleW N frame.basis frame.degree d p R →
            MasterFourierImages X I r hr codimension g (J →₀ ℕ)
              (fun δ m => (localizedRationalGiventalToSeries X.over I r hr codimension g ampleW (R m)).coeff (coord δ))
              bx bt cz →
            ∀ (k z : ℕ), bt ((k : ℤ) • q) 0 (z : ℤ) =
              if k = 0 ∧ z = 0 then
                masterKirwanMapTotal X.over I g h
                  (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) k : Type)) d v)
              else 0 := by
  classical
  dsimp only
  have : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (Torus).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  have : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  have : ConnectedSpace X.over.left := inferInstance
  have : ConnectedSpace I.subscheme := inferInstance
  have : Smooth X.over.hom := X.smooth
  have : IsProjective X.over.hom := X.projective
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  intro eZ heZX heZC hAmb hExc hNotQW d v hvDeg R bx bt cz hR hImg k z
  let F := ComplexPoint W[X.over,I]
  let FX := ComplexPoint X.over
  let FZ := ComplexPoint Z[X.over,I]
  let Ft := ComplexPoint Bl[X.over,I]
  let H := BorelCohomologyRing F ℂ
  let HT := OrdinaryCohomologyRing Ft ℂ
  let D := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses (W[X.over,I]).hom
  let J := Fin N ×ₗ ℕ
  let M := J →₀ ℕ
  let NX := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left,
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing X.over.hom L).ker)
  let Λ := NX × (Fin 3 → ℤ)
  let L0 := masterOrdinaryCoordinateSubgroup NX
  let lat := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice
    ℂ X.over I r hr codimension _ g
  let QW := lat.2.1.1
  let q : Λ := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.qExponent NX
  have hq_eq : q = (0, ![0, 1, -1]) := by
    ext
    · rfl
    · rename_i i; fin_cases i <;> rfl
  let coord (δ : D) : QW :=
    ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I δ.val),
      ⟨masterBlowupCurveEquiv X.over I δ.val,
        masterBlowupCurveEquiv_mem_effective X.over I δ.property, rfl⟩⟩
  let slice (R' : M → localizedRationalGiventalSpace X.over I r hr codimension g ampleW)
      (δ : D) (m : M) : LocalizedBorelLoopCohomology F ℂ :=
    (localizedRationalGiventalToSeries X.over I r hr codimension g ampleW (R' m)).coeff (coord δ)
  let vd : H := DirectSum.of (fun n => (borelCohomology (ModuleCat.of ℂ ℂ) F n : Type)) d v
  let restriction := masterBorelRestrictionHom X.over I g
  let ρ := masterBorelRestriction (R := ℂ) X.over I g
  -- Step A: Identify `slice R 0 0 = 1 ⊗ₜ Polynomial.C vd`.
  have hSlice00 : slice R 0 0 =
      (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C vd := by
    have hDressed := masterFourierHomogeneousInput_dressed X I r hr codimension g ampleW N
      frame.basis frame.degree d _ R hR
    have hExp00 := (masterFourierDressedSeries_def X I g N frame.basis frame.degree _ _ hDressed).2
    have hval00 : (fun i : ℤ =>
        (if (0 : D) = 0 ∧ (0 : M) = 0 then
          Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (frame.basis.repr vd)
        else 0).sum fun term c => if (term.2 : ℤ) = i then c • frame.basis term.1 else 0) =
        fun i : ℤ => if i = 0 then vd else 0 := by
      funext i
      simp only [and_self, ↓reduceIte]
      rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp [add_smul])]
      by_cases hi : i = 0
      · subst hi
        simp only [Nat.cast_zero, ↓reduceIte]
        exact frame.basis.linearCombination_repr vd
      · rw [if_neg hi, Finsupp.sum]
        refine Finset.sum_eq_zero fun _ _ => ?_
        simp [Ne.symm hi]
    rw [hval00] at hExp00
    obtain ⟨_, s0, p0, _, hR00, hconv00⟩ := (borelLoopExpansionAtInfinity_iff F ℂ (slice R 0 0) _).mp hExp00
    have hp0_eq : p0 = algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ) s0.val *
        Polynomial.C vd := by
      apply Polynomial.ext
      intro n
      have hc := hconv00 (n : ℤ)
      simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at hc
      rw [← hc]
      have hsum : ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)) s0.val).sum
          (fun j c => c * (if (n : ℤ) - (j : ℤ) = 0 then vd else 0)) =
          ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)) s0.val).coeff n * vd := by
        dsimp only [Polynomial.sum]
        by_cases hn : n ∈ ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)) s0.val).support
        · rw [Finset.sum_eq_single n]
          · simp
          · intro j _ hjn
            rw [if_neg (by omega), mul_zero]
          · intro hnot; exact (hnot hn).elim
        · rw [Polynomial.notMem_support_iff.mp hn, zero_mul]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjn : j ≠ n := fun h => hn (h ▸ hj)
          rw [if_neg (by omega), mul_zero]
      rw [hsum, Polynomial.coeff_mul_C]
    rw [hR00, hp0_eq, ← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    congr 1
    rw [Algebra.smul_def, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
      mul_one, one_mul, Localization.mk_self]
  -- Step B: Handle `k = 0` via `iritaniColumns_homogeneous_bt_zero`.
  by_cases hk0 : k = 0
  · subst hk0
    simp only [true_and, Nat.cast_zero, zero_zsmul]
    exact iritaniColumns_homogeneous_bt_zero X I r hr codimension g h frame one hOne P
      (slice R) bx bt cz vd hSlice00 hImg z
  -- Step C: Handle `k ≥ 1`.
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
  rw [if_neg (by simp [hk0])]
  -- Step C1: Extract `FixedDivisorFourierImage` for `bt` from `hImg`.
  have hImg1 := hImg
  obtain ⟨exceptional, hexp_val, _, hFixXt, _⟩ := hImg1
  obtain ⟨unitsXt, mode, hunitsXt, hModeReg, hModeSum⟩ :=
    (fixedDivisorFourierImage_def Ft (fun δ : D => (coord δ).val) (0, ![0, 0, 1]) false
      exceptional (masterNormalFactorXt X.over I g)
      (fun δ m => (restriction (slice R δ m)).2.2) bt).mp hFixXt
  let xSub (j : ℤ) : L0 := ⟨(0, ![j, 0, 0]), rfl⟩
  let ySub (j : ℤ) : L0 := ⟨(0, ![0, j, 0]), rfl⟩
  have hbt_sum := (hModeSum ((k : ℤ) • q) 0 (z : ℤ)).2
  have hcoord_z2 : ∀ δ : D, (coord δ).val.2 2 = 0 := fun _ => rfl
  have hcoord_inj : Function.Injective (fun δ : D => (coord δ).val) := by
    intro δ₁ δ₂ heq
    have h1 := BlowupCoefficientRings.blowupCurveCoordinate_injective ℂ X.over I r hr codimension _ g heq
    exact Subtype.ext ((masterBlowupCurveEquiv X.over I).injective h1)
  have hkq_snd : ((k : ℤ) • q).2 = ![0, (k : ℤ), -(k : ℤ)] := by
    rw [hq_eq]
    funext i; fin_cases i
    · change (k : ℤ) * 0 = 0; ring
    · change (k : ℤ) * 1 = (k : ℤ); ring
    · change (k : ℤ) * (-1) = -(k : ℤ); ring
  have hkq_fst : ((k : ℤ) • q).1 = 0 := by rw [hq_eq]; exact zsmul_zero (k : ℤ)
  have hcoord_of_match : ∀ (δ : D) (j : ℤ),
      (coord δ).val + j • ((0, ![0, 0, 1]) : Λ) = (k : ℤ) • q →
      j = -(k : ℤ) ∧ (coord δ).val = (ySub (k : ℤ)).val := by
    intro δ j hmatch
    have hj : j = -(k : ℤ) := by
      have h2 := congrFun (congrArg Prod.snd hmatch) 2
      rw [Prod.snd_add, Pi.add_apply, hcoord_z2 δ, zero_add, hkq_snd] at h2
      change j * 1 = -(k : ℤ) at h2
      omega
    refine ⟨hj, ?_⟩
    subst hj
    have hsub := eq_sub_of_add_eq hmatch
    rw [hsub]
    ext
    · rw [Prod.fst_sub, hkq_fst]
      change (0 : NX) - (-(k : ℤ)) • (0 : NX) = 0
      rw [zsmul_zero, sub_zero]
    · rename_i i
      rw [Prod.snd_sub, Pi.sub_apply, hkq_snd]
      fin_cases i
      · change (0 : ℤ) - (-(k : ℤ)) * 0 = 0; ring
      · change (k : ℤ) - (-(k : ℤ)) * 0 = (k : ℤ); ring
      · change -(k : ℤ) - (-(k : ℤ)) * 1 = 0; ring
  by_cases hexists_δ : ∃ δ₀ : D, (coord δ₀).val = (ySub (k : ℤ)).val
  · obtain ⟨δ₀, hδ₀⟩ := hexists_δ
    have hbt_single : bt ((k : ℤ) • q) 0 (z : ℤ) = (mode δ₀ 0 (-(k : ℤ))).coeff (z : ℤ) := by
      rw [hbt_sum]
      refine (finsum_eq_single _ (δ₀, -(k : ℤ)) ?_).trans ?_
      · rintro ⟨δ, j⟩ hne
        dsimp only
        refine if_neg fun hmatch => hne ?_
        obtain ⟨hj, hδ_eq⟩ := hcoord_of_match δ j hmatch
        exact Prod.ext (hcoord_inj (hδ_eq.trans hδ₀.symm)) hj
      · dsimp only
        refine if_pos ?_
        rw [hδ₀]
        ext
        · rw [Prod.fst_add, hkq_fst]
          change (0 : NX) + (-(k : ℤ)) • (0 : NX) = 0
          rw [zsmul_zero, add_zero]
        · rename_i i
          rw [Prod.snd_add, Pi.add_apply, hkq_snd]
          fin_cases i
          · change (0 : ℤ) + (-(k : ℤ)) * 0 = 0; ring
          · change (k : ℤ) + (-(k : ℤ)) * 0 = (k : ℤ); ring
          · change (0 : ℤ) + (-(k : ℤ)) * 1 = -(k : ℤ); ring
    rw [hbt_single]
    -- Step C2: Iterate the `(0, 1)`-shift `k` times using `iritaniColumns_shift_iter`.
    let factorZNeg (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology FZ ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit
    let factorZPos (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology FZ ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.1.choose_spec.unit
    let factorXt (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology Ft ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.2.choose_spec.unit
    let multZ (j : ℤ) : LocalizedBorelLoopCohomology FZ ℂ :=
      (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FZ ℂ)) factorZNeg j *
       iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FZ ℂ)) factorZPos (-j)).1.1
    obtain ⟨p_k, R_k, hRk, hRes_k⟩ := iritaniColumns_shift_iter X I r hr codimension g ampleW h
      frame P d _ R hR k
    -- Step C3: Expand `g_k := slice R_k δ₀ 0` and apply our modular `X`/`Z`/`X̃` helpers.
    let g_k : LocalizedBorelLoopCohomology F ℂ := slice R_k δ₀ 0
    have hgk_eq : (intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ampleW (R_k 0)).coeff (ySub (k : ℤ)) = g_k := by
      rw [intoAmbientLocalizedGiventalSpace_coeff X.over I r hr codimension g ampleW (R_k 0) (ySub (k : ℤ))]
      have hmem : (ySub (k : ℤ)).val ∈ QW := by rw [← hδ₀]; exact (coord δ₀).property
      rw [dif_pos hmem]
      have hsub : (⟨(ySub (k : ℤ)).val, hmem⟩ : QW) = coord δ₀ := Subtype.ext hδ₀.symm
      rw [hsub]
    have hDressed_k := masterFourierHomogeneousInput_dressed X I r hr codimension g ampleW N
      frame.basis frame.degree ((d : ℤ) + 2 * (k : ℤ)) p_k R_k hRk
    obtain ⟨cSeq, hcExp⟩ :=
      (masterFourierDressedSeries_def X I g N frame.basis frame.degree p_k _ hDressed_k).1 δ₀ 0
    obtain ⟨hcBdd, sK, pK, _, hgk_pres, hgk_conv⟩ :=
      (borelLoopExpansionAtInfinity_iff F ℂ g_k cSeq).mp hcExp
    have hgk_res := hRes_k (ySub (k : ℤ))
    rw [hgk_eq] at hgk_res
    have hresX0 : (restriction g_k).1 = 0 := by
      have hnotQW : (ySub (k : ℤ) - xSub (k : ℤ)).val ∉ QW := by
        have hval : (ySub (k : ℤ) - xSub (k : ℤ)).val = (0, ![-(k : ℤ), (k : ℤ), 0]) := by
          ext
          · simp [xSub, ySub]
          · rename_i i; fin_cases i <;> simp [xSub, ySub]
        rw [hval]; exact hNotQW k hk_pos
      have hcoeff0 : (intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ampleW (R 0)).coeff
          (ySub (k : ℤ) - xSub (k : ℤ)) = 0 := by
        rw [intoAmbientLocalizedGiventalSpace_coeff]; exact dif_neg hnotQW
      rw [hgk_res.1, hcoeff0, map_zero, Prod.fst_zero, map_zero, mul_zero]
    have hresZ_eq : (restriction g_k).2.1 =
        multZ (k : ℤ) * localizedBorelTranslate FZ (fun _ _ => rfl) (k : ℤ)
          ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
            Polynomial.C ((ρ vd).2.1)) := by
      have hcoeff00 : (intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ampleW (R 0)).coeff
          (ySub (k : ℤ) - ySub (k : ℤ)) = slice R 0 0 := by
        rw [sub_self, intoAmbientLocalizedGiventalSpace_coeff]
        have hmem0 : ((0 : L0).val : Λ) ∈ QW := QW.zero_mem
        rw [dif_pos hmem0]
        have hsub0 : (⟨(0 : L0).val, hmem0⟩ : QW) = coord 0 := by
          apply Subtype.ext
          change (0 : Λ) = lat.1.2.1 (masterBlowupCurveEquiv X.over I 0)
          rw [(masterBlowupCurveEquiv X.over I).map_zero, lat.1.2.1.map_zero]
        rw [hsub0]
      have hresZ00 : (restriction (slice R 0 0)).2.1 =
          (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C ((ρ vd).2.1) := by
        rw [hSlice00, masterBorelRestrictionHom_apply]
        dsimp only
        have hpb := congrFun (localizedBorelPullback_eq_lTensor (R := ℂ) (Point.continuousMap g.centerComponent)
          (masterFixedInclusion_equivariant g Limits.coprod.inr
            (iF := g.centerComponent) (by simp))) ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C vd)
        refine hpb.trans ?_
        rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]
        congr 1
        refine (borelLoopPullback_apply (R := ℂ) (Point.continuousMap g.centerComponent)
          (masterFixedInclusion_equivariant g Limits.coprod.inr
            (iF := g.centerComponent) (by simp)) (Polynomial.C vd)).trans ?_
        rw [Polynomial.map_C]
        congr 1
        exact (congrArg (fun x => x.2.1) (masterBorelRestriction_apply (R := ℂ) X.over I g vd)).symm
      rw [hgk_res.2.1, hcoeff00, hresZ00]
    obtain ⟨hcSeq_X0, hcSeq_Z0⟩ :=
      iritaniColumns_shift_x_z_vanish X I r hr codimension g eZ heZX heZC vd hvDeg k hk_pos
        g_k sK pK cSeq hcBdd hgk_pres hgk_conv hresX0 hresZ_eq
    have hReg_gk : RegularFixedDivisorKirwanValue Ft exceptional (restriction g_k).2.2 (mode δ₀ 0 (-(k : ℤ))) := by
      have hreg := hModeReg δ₀ 0 (-(k : ℤ))
      have hinput_eq :
          (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology Ft ℂ))
            unitsXt (if false then -(-(k : ℤ)) else -(k : ℤ))).1.1 *
          localizedBorelTranslate Ft (fun _ _ => rfl) (-(-(k : ℤ))) (restriction (slice R δ₀ 0)).2.2 =
          (restriction g_k).2.2 := by
        rw [hgk_res.2.2, neg_neg]
        have hcoeff_δ₀ : (intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ampleW (R 0)).coeff (ySub (k : ℤ)) =
            slice R δ₀ 0 := by
          rw [intoAmbientLocalizedGiventalSpace_coeff]
          have hmem : (ySub (k : ℤ)).val ∈ QW := by rw [← hδ₀]; exact (coord δ₀).property
          rw [dif_pos hmem]
          have hsub : (⟨(ySub (k : ℤ)).val, hmem⟩ : QW) = coord δ₀ := Subtype.ext hδ₀.symm
          rw [hsub]
        rw [hcoeff_δ₀]
        congr 1
        have hu_eq : unitsXt = factorXt := by
          funext c
          apply Units.ext; apply Subtype.ext
          rw [hunitsXt c]
          exact (congrArg Subtype.val ((masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.2.choose_spec.unit_spec)).symm
        rw [hu_eq]; rfl
      rw [hinput_eq] at hreg
      exact hreg
    have hmode_eq_κT : (mode δ₀ 0 (-(k : ℤ))).coeff (z : ℤ) = masterKirwanMapTotal X.over I g h (cSeq (z : ℤ)) :=
      iritaniColumns_shift_xt_kirwan X I r hr codimension g h g_k sK pK cSeq hcBdd hgk_pres hgk_conv
        exceptional hexp_val (mode δ₀ 0 (-(k : ℤ))) hReg_gk z
    rw [hmode_eq_κT]
    exact iritaniColumns_kirwan_kernel_of_restrictions_zero X I r hr codimension g h bX bZ
      hUnitX hUnitZ eZ heZX heZC hAmb hExc (cSeq (z : ℤ)) (hcSeq_X0 (z : ℤ)) (hcSeq_Z0 z)
  · -- No `δ : D` has `(coord δ).val = (ySub k).val`, so the `finsum` is empty -> `0`!
    rw [hbt_sum]
    refine finsum_eq_zero_of_forall_eq_zero fun ⟨δ, j⟩ => ?_
    dsimp only
    exact if_neg fun hmatch => hexists_δ ⟨δ, (hcoord_of_match δ j hmatch).2⟩

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_poly_series_coeff_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.super_poly_series_coeff_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.base_map_taylor_spec_term
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.is_base_map_taylor_specialization
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.cohomology_basis_index_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import Hironaka.Algebra.Local.PowerSeriesRegular
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Data.Sum.Interval
public import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
public import Mathlib.Order.Sum.Lattice
public import Mathlib.RingTheory.PowerSeries.Ideal
import HodgeAtoms.Blueprint.Attr

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj TensorProduct Classical
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- The `𝔮⁰` even-coefficient extraction of the finite-slice coordinate series
`kappaSeries = Σ_{α even} κ_X(c_α) ϑ^α + Σ_{β odd} κ_X(c_β) ϑ^β`, where `κ_X` is
the native restriction map `kirwanMapX` applied to the finite-slice classes, is
the sum of the odd exterior generators for the empty even multi-index, the
single-variable class `κ_X(c_α)` for the even multi-index `single α 1`, and `0`
otherwise. Step of `base_map_taylor.child2`. -/
theorem superPolySeriesCoeffMap_zero_kappaSeries
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ) :
    letI : IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTarget_continuousSMul g
    let F := ComplexPoint (masterEquivariantTarget X I).over
    let H := BorelCohomologyRing F ℂ
    let slice := finiteSliceBasis X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ
      (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
      (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
    let Index := (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)
    let wSlice : Index → ℤ := fun α => (slice.2.2.2 α).1
    let EvenIdx := {α : Index // Even (wSlice α)}
    let OddIdx := {α : Index // Odd (wSlice α)}
    let OddAlg := ExteriorAlgebra ℂ (OddIdx →₀ ℂ)
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let kappaTotal : H →ₗ[ℂ] HX :=
      DirectSum.toModule ℂ ℕ _ fun k =>
        (DirectSum.lof ℂ ℕ _ k).comp (kirwanMapX g k).hom
    let kappaAlpha : Index → HX := fun α => kappaTotal (slice.1 α).1
    let kappaSeries : HX ⊗[ℂ] (MvPowerSeries EvenIdx (Polynomial ℂ) ⊗[ℂ] OddAlg) :=
      (∑ᶠ α : EvenIdx, kappaAlpha α.val ⊗ₜ[ℂ]
        ((MvPowerSeries.X α : MvPowerSeries EvenIdx (Polynomial ℂ)) ⊗ₜ[ℂ] (1 : OddAlg))) +
      (∑ᶠ β : OddIdx, kappaAlpha β.val ⊗ₜ[ℂ]
        ((1 : MvPowerSeries EvenIdx (Polynomial ℂ)) ⊗ₜ[ℂ]
          (ExteriorAlgebra.ι ℂ (Finsupp.single β 1))))
    ∀ e : EvenIdx →₀ ℕ,
      superPolySeriesCoeffMap ℂ HX wSlice 0 e kappaSeries =
        (if e = 0 then ∑ᶠ β : OddIdx, kappaAlpha β.val ⊗ₜ[ℂ]
          ExteriorAlgebra.ι ℂ (Finsupp.single β 1) else 0) +
        ∑ᶠ α : EvenIdx,
          (if e = Finsupp.single α 1 then kappaAlpha α.val ⊗ₜ[ℂ] (1 : OddAlg) else 0) := by
  dsimp only
  intro e
  classical
  let slice := finiteSliceBasis X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
    g h bX bZ
    (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
    (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
  let Index := (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)
  let wSlice : Index → ℤ := fun α => (slice.2.2.2 α).1
  let EvenIdx := {α : Index // Even (wSlice α)}
  let OddIdx := {α : Index // Odd (wSlice α)}
  let OddAlg := ExteriorAlgebra ℂ (OddIdx →₀ ℂ)
  let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
  letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTarget_continuousSMul g
  let F := ComplexPoint (masterEquivariantTarget X I).over
  let H := BorelCohomologyRing F ℂ
  let kappaTotal : H →ₗ[ℂ] HX :=
    DirectSum.toModule ℂ ℕ _ fun k =>
      (DirectSum.lof ℂ ℕ _ k).comp (kirwanMapX g k).hom
  let kappaAlpha : Index → HX := fun α => kappaTotal (slice.1 α).1
  let kappaSeries : HX ⊗[ℂ] (MvPowerSeries EvenIdx (Polynomial ℂ) ⊗[ℂ] OddAlg) :=
    (∑ᶠ α : EvenIdx, kappaAlpha α.val ⊗ₜ[ℂ]
      ((MvPowerSeries.X α : MvPowerSeries EvenIdx (Polynomial ℂ)) ⊗ₜ[ℂ] (1 : OddAlg))) +
    (∑ᶠ β : OddIdx, kappaAlpha β.val ⊗ₜ[ℂ]
      ((1 : MvPowerSeries EvenIdx (Polynomial ℂ)) ⊗ₜ[ℂ]
        (ExteriorAlgebra.ι ℂ (Finsupp.single β 1))))
  haveI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  haveI : Smooth X.over.hom := X.smooth
  haveI : IsProjective X.over.hom := X.projective
  haveI : Finite (Σ q, ιX q) := cohomologyBasisIndexFinite X.over bX
  haveI : AlgebraicGeometry.IsIntegral (Over.mk (I.subschemeι ≫ X.over.hom)).left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral I.subscheme)
  haveI : Smooth (Over.mk (I.subschemeι ≫ X.over.hom)).hom :=
    inferInstanceAs (Smooth (I.subschemeι ≫ X.over.hom))
  haveI : ConnectedSpace (Over.mk (I.subschemeι ≫ X.over.hom)).left :=
    inferInstanceAs (ConnectedSpace I.subscheme)
  haveI : IsProjective (Over.mk (I.subschemeι ≫ X.over.hom)).hom := by
    obtain ⟨P⟩ := X.projective.nonempty_presentation
    have : IsClosedImmersion P.immersion := P.isClosedImmersion
    exact ⟨⟨{
      ambientDimension := P.ambientDimension
      immersion := I.subschemeι ≫ P.immersion
      isClosedImmersion := inferInstance
      immersion_toBase := by
        change (I.subschemeι ≫ P.immersion) ≫ _ = I.subschemeι ≫ X.over.hom
        rw [Category.assoc, P.immersion_toBase]
        rfl
    }⟩⟩
  haveI : Finite (Σ q, ιZ q) :=
    cohomologyBasisIndexFinite (Over.mk (I.subschemeι ≫ X.over.hom)) bZ
  haveI : Finite (Σ q, Fin (r - 1) × ιZ q) :=
    Finite.of_equiv (Fin (r - 1) × Σ q, ιZ q)
      { toFun := fun p => ⟨p.2.1, (p.1, p.2.2)⟩
        invFun := fun p => (p.2.1, ⟨p.1, p.2.2⟩)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  haveI : Finite Index := inferInstance
  haveI : Fintype Index := Fintype.ofFinite _
  haveI : Fintype EvenIdx := Fintype.ofFinite _
  haveI : Fintype OddIdx := Fintype.ofFinite _
  have hX : ∀ α : EvenIdx,
      (MvPowerSeries.coeff e
        (MvPowerSeries.X α : MvPowerSeries EvenIdx (Polynomial ℂ))).coeff 0 =
        if e = Finsupp.single α 1 then 1 else 0 := by
    intro α
    rw [MvPowerSeries.coeff_X]
    by_cases h : e = Finsupp.single α 1
    · rw [if_pos h, if_pos h, Polynomial.coeff_one_zero]
    · rw [if_neg h, Polynomial.coeff_zero, if_neg h]
  have hOne : (MvPowerSeries.coeff e (1 : MvPowerSeries EvenIdx (Polynomial ℂ))).coeff 0 =
      if e = 0 then 1 else 0 := by
    rw [MvPowerSeries.coeff_one]
    by_cases h : e = 0
    · rw [if_pos h, if_pos h, Polynomial.coeff_one_zero]
    · rw [if_neg h, Polynomial.coeff_zero, if_neg h]
  have hEven : ∀ α : EvenIdx,
      superPolySeriesCoeffMap ℂ HX wSlice 0 e
        (kappaAlpha α.val ⊗ₜ[ℂ]
          ((MvPowerSeries.X α : MvPowerSeries EvenIdx (Polynomial ℂ)) ⊗ₜ[ℂ] (1 : OddAlg))) =
        (if e = Finsupp.single α 1 then kappaAlpha α.val ⊗ₜ[ℂ] (1 : OddAlg) else 0) := by
    intro α
    rw [superPolySeriesCoeffMap_tmul, hX]
    by_cases h : e = Finsupp.single α 1
    · rw [if_pos h, if_pos h, one_smul]
    · rw [if_neg h, if_neg h, zero_smul, TensorProduct.tmul_zero]
  have hOdd : ∀ β : OddIdx,
      superPolySeriesCoeffMap ℂ HX wSlice 0 e
        (kappaAlpha β.val ⊗ₜ[ℂ]
          ((1 : MvPowerSeries EvenIdx (Polynomial ℂ)) ⊗ₜ[ℂ]
            (ExteriorAlgebra.ι ℂ (Finsupp.single β 1)))) =
        (if e = 0 then kappaAlpha β.val ⊗ₜ[ℂ]
          ExteriorAlgebra.ι ℂ (Finsupp.single β 1) else 0) := by
    intro β
    rw [superPolySeriesCoeffMap_tmul, hOne]
    by_cases h : e = 0
    · rw [if_pos h, if_pos h, one_smul]
    · rw [if_neg h, if_neg h, zero_smul, TensorProduct.tmul_zero]
  show superPolySeriesCoeffMap ℂ HX wSlice 0 e
      ((∑ᶠ α : EvenIdx, kappaAlpha α.val ⊗ₜ[ℂ]
        ((MvPowerSeries.X α : MvPowerSeries EvenIdx (Polynomial ℂ)) ⊗ₜ[ℂ] (1 : OddAlg))) +
      (∑ᶠ β : OddIdx, kappaAlpha β.val ⊗ₜ[ℂ]
        ((1 : MvPowerSeries EvenIdx (Polynomial ℂ)) ⊗ₜ[ℂ]
          (ExteriorAlgebra.ι ℂ (Finsupp.single β 1))))) =
    (if e = 0 then ∑ᶠ β : OddIdx, kappaAlpha β.val ⊗ₜ[ℂ]
      ExteriorAlgebra.ι ℂ (Finsupp.single β 1) else 0) +
    ∑ᶠ α : EvenIdx,
      (if e = Finsupp.single α 1 then kappaAlpha α.val ⊗ₜ[ℂ] (1 : OddAlg) else 0)
  simp only [finsum_eq_sum_of_fintype]
  rw [map_add, map_sum, map_sum,
    Finset.sum_congr rfl (fun α _ => hEven α),
    Finset.sum_congr rfl (fun β _ => hOdd β)]
  by_cases h : e = 0
  · simp only [if_pos h]
    exact add_comm _ _
  · simp only [if_neg h, Finset.sum_const_zero, add_zero, zero_add]

end HodgeAtoms


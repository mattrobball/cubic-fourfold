module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.exceptional_ray.homogeneous_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.exceptional_ray.regular_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.exceptional_ray.frame_words
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.exceptional_ray.split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.exceptional_ray.linear_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.cone_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.child3
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.unique
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.blowup_linear
import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations.of_images
import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_data
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading_exponent

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- The first-order part of the blowup unit image along a homogeneous class `c` whose center
restriction has `λ`-degree at most `r - 1`: on the exceptional ray, shifted by one loop exponent,
it is the Kirwan image of `c` at `k = 0` and loop exponent `0`. The coefficients `x` read `c` in the
frame. -/
@[blueprint "blowup_unit_image_first_order_exceptional_ray"]
theorem blowupUnitImage_firstOrder_exceptional_ray
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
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
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N) (hOne : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one
      frame.degree P) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let q : Λ := qExponent N₁[X.over]
    ∀ (c : H) (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)),
      c = DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) d v →
      (∀ eZ : Polynomial (OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ) ≃+*
          BorelCohomologyRing (ComplexPoint Z[X.over,I]) ℂ,
        eZ Polynomial.X = borelLambda (ComplexPoint Z[X.over,I]) ℂ →
        (∀ a, eZ (Polynomial.C a) =
          ordinaryToBorelCohomology (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) a) →
        (eZ.symm (masterBorelRestriction (R := ℂ) X.over I g c).2.1).natDegree ≤ r - 1) →
      ∃ (x : (Fin N ×ₗ ℕ) →₀ ℂ)
        (bt : Λ → ((Fin N ×ₗ ℕ) →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ),
        (∀ (M : Type) [AddCommGroup M] [Module ℂ M] (φ : Fin N ×ₗ ℕ → M),
          ((frame.basis.repr c).sum fun i p => p.sum fun n a => a • φ (toLex (i, n))) =
            x.sum fun j a => a • φ j) ∧
        OrdinaryFourierSolutionValue Xt
          (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ))
          (masterFourierNovikovExponents X I r hr codimension g).2.1 (fun _ => 1)
          P.blowup.primary P.blowup.regular bt ∧
        ∀ k z : ℕ, x.sum (fun j a => a • bt (k • q) (Finsupp.single j 1) ((z : ℤ) - 1)) =
          if k = 0 ∧ z = 0 then masterKirwanMapTotal X.over I g h c else 0 := by
  classical
  dsimp only
  have : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  intro c d v hc hdeg
  obtain ⟨f, bx, bt, cz, hD, hI, -, hT, -⟩ := geometricFourierUnitFactorization_images X I r hr
    codimension g N frame.basis one frame.degree P hP
  obtain ⟨f', bx', bt', cz', hD', hI', hval⟩ := blowupFourierImage_homogeneous_class X I r hr
    codimension g h bX bZ hUnitX hUnitZ frame one hOne P hP c d v hc hdeg
  obtain ⟨x, hx, hword⟩ := exists_finsupp_frame_words (frame.basis.repr c)
  refine ⟨x, bt, fun M _ _ φ => hx M φ, hT, fun k z => ?_⟩
  let bulk : Fin N ×ₗ ℕ → ℤ := fun a => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)
  have : Nonempty (Fin N ×ₗ ℕ) := ⟨toLex (one, 0)⟩
  have hder := fun a => masterFourierDressedSeries_bulk_derivative X I g N frame.basis one
    frame.degree hOne frame.homogeneous f hD a
  have hsum := masterFourierDressedSeries_finset_sum X I g N frame.basis frame.degree x.support x
    _ _ hder
  have hff := masterFourierDressedSeries_unique X I g N frame.basis frame.degree _ _ _ hD' (by
    convert hsum using 1
    funext δ m
    simp only [Finset.sum_apply, Pi.smul_apply]
    by_cases hz : δ = 0 ∧ m = 0
    · simp only [ite_eq_left hz]
      exact hword
    · simp only [ite_eq_right hz, smul_zero, Finset.sum_const_zero])
  have hflat := ((masterFourierFlatEquations_iff X I r hr codimension g h bulk 0 f bx bt cz).mp
    (masterFourierFlatEquations_of_images X I r hr codimension g h bulk 0 f bx bt cz hI)).1
  have hlin := masterFourierImages_blowup_linear X I r hr codimension g _ _ x.support x
    _ _ _ _ f' bx' bt' cz' hflat hI' 0 0 (fun δ => congrFun (congrFun hff δ) 0)
    (k • qExponent N₁[X.over]) z
  rw [← hval k z, hlin]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fourierLeftBulkCoefficient_zero, one_smul, zero_add]

/-- The first-order part of the primary parameter of the blowup along a homogeneous class `c` whose
center restriction has `λ`-degree at most `r - 1`: on the exceptional ray it is the Kirwan image of
`c` at `k = 0`, and vanishes at every other `k`. -/
@[blueprint "blowup_primary_first_order_exceptional_ray"]
theorem blowupPrimary_firstOrder_exceptional_ray
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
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
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N) (hOne : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one
      frame.degree P) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let q : Λ := qExponent N₁[X.over]
    ∀ (c : H) (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)),
      c = DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) d v →
      (∀ eZ : Polynomial (OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ) ≃+*
          BorelCohomologyRing (ComplexPoint Z[X.over,I]) ℂ,
        eZ Polynomial.X = borelLambda (ComplexPoint Z[X.over,I]) ℂ →
        (∀ a, eZ (Polynomial.C a) =
          ordinaryToBorelCohomology (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) a) →
        (eZ.symm (masterBorelRestriction (R := ℂ) X.over I g c).2.1).natDegree ≤ r - 1) →
      ∀ k : ℤ, ((frame.basis.repr c).sum fun i p => p.sum fun n a =>
          a • P.blowup.primary (k • q) (Finsupp.single (toLex (i, n)) 1)) =
        if k = 0 then masterKirwanMapTotal X.over I g h c else 0 := by
  classical
  dsimp only
  have : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  intro c d v hc hdeg k
  obtain ⟨x, bt, hx, hT, hval⟩ := blowupUnitImage_firstOrder_exceptional_ray X I r hr codimension g
    h bX bZ hUnitX hUnitZ frame one hOne P hP c d v hc hdeg
  refine (hx _ fun j => P.blowup.primary (k • qExponent N₁[X.over]) (Finsupp.single j 1)).trans ?_
  obtain ⟨ampleW⟩ := (masterBlowup_exists_ample X.over I).2
  have hneg := (iritaniColumns_cone_properties X I r hr codimension g ampleW).1 k
  have hmem := masterFourierNovikovExponents_blowup_mem_ct X I r hr codimension g
  have hτ := blowupMapTaylor_child3 X I r hr codimension g h bX bZ hUnitX hUnitZ N frame.basis one
    frame.degree hOne frame.homogeneous P hP
  have hv := blowupRegular_exceptional_ray X I r hr codimension g h bX bZ hUnitX hUnitZ frame one
    hOne P hP
  obtain hk | hk := lt_or_ge k 0
  · rw [ite_eq_right hk.ne]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h0 := (P.blowup.support (k • qExponent N₁[X.over]) (Finsupp.single j 1)
      (Or.inl (hneg hk))).1
    exact (congrArg (x j • ·) h0).trans (smul_zero _)
  · lift k to ℕ using hk
    have hray := ordinaryFourierSolution_ray_linear_parameter _ _ _ _ _ _ _ hT
      (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.2 (qExponent N₁[X.over])
      (blowupCone_exceptionalRay_split X I r hr codimension g) hmem.1 hmem.2.1 hmem.2.2 rfl
      (fun l m hl => P.blowup.support l m (Or.inl hl))
      (fun i => (congrArg (fun l => P.blowup.primary l 0) (natCast_zsmul _ i).symm).trans (hτ i))
      (fun i => (congrArg (fun l => P.blowup.regular l 0) (natCast_zsmul _ i).symm).trans
        ((hv i).trans (by simp only [Nat.cast_eq_zero])))
      x (fun k n => by
        have h1 := hval k (n + 1)
        rw [ite_eq_right (by omega)] at h1
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h1
        exact h1) k
    simp only [natCast_zsmul, Nat.cast_eq_zero]
    refine hray.trans ?_
    have h0 := hval k 0
    simp only [Nat.cast_zero, zero_sub, and_true] at h0
    exact h0

end HodgeAtoms

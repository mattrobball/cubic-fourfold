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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.cone_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.homogeneous_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.slice_restrictions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.normalized_fourier_columns.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.degreewise_completion_continuity
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projection_formula.api
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.input_data.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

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

open scoped Classical in
/-- The Fourier image on the blowup of the dressed series of a homogeneous class `c` whose center
restriction has `λ`-degree at most `r - 1`: on the exceptional ray `k • q` with `k ≥ 0`, at the
trivial bulk monomial and at nonnegative loop exponents, it is the Kirwan image of `c`, placed at
`k = 0` and loop exponent `0`. -/
@[blueprint "blowup_fourier_image_homogeneous_class"]
theorem blowupFourierImage_homogeneous_class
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
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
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
      ∃ (f : D → ((Fin N ×ₗ ℕ) →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ)
        (bx : Λ → ((Fin N ×ₗ ℕ) →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
        (bt : Λ → ((Fin N ×ₗ ℕ) →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
        (cz : Fin (r - 1) → (Λ × ℤ) → ((Fin N ×ₗ ℕ) →₀ ℕ) → ℤ →
          OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
        MasterFourierDressedSeries X I g N frame.basis frame.degree
          (fun δ m => if δ = 0 ∧ m = 0 then
            Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (frame.basis.repr c) else 0) f ∧
        MasterFourierImages X I r hr codimension g ((Fin N ×ₗ ℕ) →₀ ℕ) f bx bt cz ∧
        ∀ k z : ℕ, bt (k • q) 0 (z : ℤ) =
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
  rintro c d v rfl hdeg
  obtain ⟨ampleW⟩ := (masterBlowup_exists_ample X.over I).2
  have hCol := (iritaniNormalizedFourierColumns_iff X I r hr codimension g h bX bZ _ _ frame P).mp
    (iritaniColumnsOfCompletedProjections X I r hr codimension g h bX bZ hUnitX hUnitZ frame one
      hOne P hP (completedFourierProjectionFormula_intro X I r hr codimension g h N frame.basis
        frame.degree P fun ω => (degreewiseCompletionContinuity X I r hr codimension g h ω N
          frame.basis one frame.degree hOne frame.homogeneous P hP).1)) ampleW
  obtain ⟨maps, hMaps, word, hWord, -⟩ := hCol
  obtain ⟨R, hR, -⟩ := hWord d v
  obtain ⟨-, -, bx, bt, cz, -, -, -, hImg, -⟩ :=
    completedFourierProjections_input_data X I r hr codimension g ampleW h N
      frame.basis frame.degree P maps hMaps d _ R hR
  obtain ⟨eZ, heZX, heZC, hAmb, hExc⟩ :=
    iritaniColumns_slice_restrictions X I r hr codimension g h bX bZ hUnitX hUnitZ
  have hCone := iritaniColumns_cone_properties X I r hr codimension g ampleW
  have hval := iritaniColumns_homogeneous_bt_vanish X I r hr codimension g ampleW h
    bX bZ hUnitX hUnitZ frame one hOne P eZ heZX heZC hAmb hExc hCone.2.1 d v
    (hdeg eZ heZX heZC) R bx bt cz hR hImg
  refine ⟨_, bx, bt, cz, masterFourierHomogeneousInput_dressed X I r hr codimension g ampleW N
    frame.basis frame.degree d _ R hR, hImg, fun k z => ?_⟩
  rw [← natCast_zsmul]
  exact hval k z

end HodgeAtoms

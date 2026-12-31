module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.input_data.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.projected_columns

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

attribute [local irreducible] masterFourierSourceFiltration CompletedFourierProjections

/-- The Laurent exponents of the base and center projections of the lifted word of a homogeneous
class: multiplied by the degree of the exceptional variable they are even for the base, and have
the parity of the codimension `r` for the centers. -/
theorem word_projection_exponent_even
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
      complexPoint_continuousSMul W[X.over,I]
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let weight (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : ConnectedSpace X.over.left := inferInstance
    letI : Smooth X.over.hom := X.smooth
    let b := frame.basis
    let degree := frame.degree
    let chamber (l : Λ × ℤ) := l.1 ∈ lat.2.1.2.2 ∧ l.2 = 0
    let laurent (l : Λ × ℤ) := l.1 ∈ lat.2.1.1
    let chamberDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1
    let laurentDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
    let V := masterOrdinaryCoordinateSubgroup N₁[X.over] →
      (J →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ
    let Filtration := Σ' (carrier : ℤ → Submodule ℂ V)
      (levels : ∀ w, ℕ → Submodule ℂ (carrier w)), ∀ w, Antitone (levels w)
    let ProjectionMaps (G : Filtration) := FourierProjectionMaps G
      (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree (weight degree))
      (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree (weight degree))
      (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree (weight degree)) r
    let G := masterFourierSourceFiltration X I r hr codimension g ampleW N b degree
    let tower (w : ℤ) : TauCeti.ModuleTower ℂ :=
      TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
      ∀ P : MasterFourierParameterSpace X I r hr codimension g
        (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)),
      ∀ maps : ProjectionMaps G,
        CompletedFourierProjections X I r hr codimension g ampleW h N b degree P maps →
        ∀ word : ∀ d : ℕ, ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d) → G.1 d,
          (∀ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)),
            ∃ R : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ampleW,
              let p (δ : effectiveNumericalCurveClasses (W[X.over,I]).hom) (m : J →₀ ℕ) :=
                if δ = 0 ∧ m = 0 then
                  Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (b.repr (DirectSum.of _ d v))
                else 0
              MasterFourierHomogeneousInput X I r hr codimension g ampleW N b degree d p R ∧
              (word d v).val = masterShiftedFourierWord X I r hr codimension g ampleW 0 0 R) →
          ∀ embed : (∀ w : ℤ, (G.1 w) →ₗ[ℂ] (tower w).lim), (∀ w, embed w =
            TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)) →
          ∀ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)) (l : Λ) (k : ℤ) (m : J →₀ ℕ),
            (baseColumn maps embed d (word d v) (l, k) m ≠ 0 →
              Even (k * (if Even (r : ℤ) then (-2 : ℤ) else -1))) ∧
            ∀ a, centerColumn maps embed a d (word d v) (l, k) m ≠ 0 →
              Even (k * (if Even (r : ℤ) then (-2 : ℤ) else -1) + r) := by
  dsimp only
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  intro P maps hmaps word hword embed hembed d v l k m
  simp only [baseColumn_def, centerColumn_def]
  rw [hembed]
  by_cases he : Even (r : ℤ)
  · have h1 : Even (k * (if Even (r : ℤ) then (-2 : ℤ) else -1)) := by
      rw [ite_eq_left he]
      exact (even_neg.2 even_two).mul_left k
    exact ⟨fun _ => h1, fun _ _ => h1.add he⟩
  have hodd : Odd (r : ℤ) := Int.not_even_iff_odd.1 he
  have hr1 : (r : ℤ) - 1 ≠ 0 := by omega
  have hram : ((ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℕ) : ℤ) = 2 * ((r : ℤ) - 1) := by
    rw [ramificationIndex_natCast, ite_eq_right he]
  have hdu : (if Even (r : ℤ) then (-2 : ℤ) else -1) = -1 := ite_eq_right he
  obtain ⟨R, hR, hw⟩ := hword d v
  obtain ⟨-, -, bx, bt, cz, vx, _vt, uz, -, -, -, -, -, -, -, hRe⟩ :=
    completedFourierProjections_input_data X I r hr codimension g ampleW h N
      frame.basis frame.degree P maps hmaps d _ R hR
  obtain ⟨hv0, -, hReX, hReZ⟩ := hRe 0 0
  let G := masterFourierSourceFiltration X I r hr codimension g ampleW N frame.basis frame.degree
  let em (w : ℤ) (x : G.1 w) := TauCeti.ModuleTower.toLimQuotients (R := ℂ)
    (M := G.1 w) (G.2.1 w) (G.2.2 w) x
  have read_congr {w w' : ℤ} (hw : w = w') (x : G.1 w) (y : G.1 w') (hxy : x.val = y.val) :
      (maps.base w (em w x)).val = (maps.base w' (em w' y)).val ∧
        ∀ a, (maps.center a w (em w x)).val = (maps.center a w' (em w' y)).val := by
    subst w'
    obtain rfl : x = y := Subtype.ext hxy
    exact ⟨rfl, fun _ => rfl⟩
  have hxe : masterShiftedFourierWord X I r hr codimension g ampleW
      ((0 : ℕ) • (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]))
      (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) R = (word d v).val := by
    rw [show (0 : ℕ) • (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) = 0
      from zero_nsmul _, show ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = 0 by simp]
    exact hw.symm
  obtain ⟨hB, hC⟩ := read_congr (by simp) ⟨_, hv0⟩ (word d v) hxe
  refine ⟨fun hne => ?_, fun a hne => ?_⟩
  · by_contra hcon
    refine hne ((congrFun (congrFun hB.symm (l, k)) m).trans
      (fourierCoefficientReindex_eq_zero hReX (l, k) m fun x hx => absurd ?_ hcon))
    have h2 := congrArg Prod.snd hx
    dsimp only at h2
    rw [blowupSubstitution_snd_apply, hram] at h2
    rw [hdu, ← h2, show ∀ t : ℤ, 2 * ((r : ℤ) - 1) * t * -1 = 2 * (-(((r : ℤ) - 1) * t)) by
      intro t; ring]
    exact even_two_mul _
  · by_contra hcon
    refine hne ((congrFun (congrFun (hC a).symm (l, k)) m).trans
      (fourierCoefficientReindex_eq_zero (hReZ a) (l, k) m fun x hx => absurd ?_ hcon))
    have h2 := congrArg Prod.snd hx
    dsimp only at h2
    rw [zero_nsmul, zero_nsmul, add_zero, map_zero, add_zero, hram,
      Int.mul_ediv_cancel _ hr1,
      show (r : ℤ) * (2 * ((r : ℤ) - 1)) = r * (2 * ((r : ℤ) - 1)) from rfl,
      Int.mul_ediv_cancel _ (mul_ne_zero two_ne_zero hr1)] at h2
    rw [hdu, ← h2, show (2 * x.2 + (r : ℤ)) * -1 + r = 2 * (-x.2) by ring]
    exact even_two_mul _

end HodgeAtoms

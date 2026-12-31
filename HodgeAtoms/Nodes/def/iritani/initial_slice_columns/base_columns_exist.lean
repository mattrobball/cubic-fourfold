module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.initial_slice_columns.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.carrier_words
import HodgeAtoms.Nodes.«def».iritani.initial_slice_columns.homogeneous_input_repr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.degreewise_completion_continuity

public noncomputable section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I

/-- The lifted slice column classes exist: for a normalized Fourier parameter space the
completed projections produce the columns of `IritaniInitialSliceColumns`.
The ramified and loop coefficients of the resulting columns are read off the completed
projections at the actual geometric words. -/
theorem iritaniInitialSliceColumns_exists
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    (ampleW : AmpleRealDivisorClass C[X.over, I].blowUp)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ ((TopCat.of (ComplexPoint X.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ ((TopCat.of (ComplexPoint
      (Over.mk (I.subschemeι ≫ X.over.hom)))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q))
    (hUnitX : ∃ i, bX 0 i = (TopCat.of (ComplexPoint X.over)).singularCohomologyZeroOne (k := ℂ))
    (hUnitZ : ∃ i, bZ 0 i = (TopCat.of (ComplexPoint
      (Over.mk (I.subschemeι ≫ X.over.hom)))).singularCohomologyZeroOne (k := ℂ))
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N)
    (hOne : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one
      frame.degree P) :
    ∃ (B : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ℤ →
        Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
      (C : Fin (r - 1) → ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ℤ →
        Polynomial (OrdinaryCohomologyRing (ComplexPoint
          (masterCenterNormalData X I r hr codimension).1.over) ℂ)),
      IritaniInitialSliceColumns X I r hr codimension g ampleW h bX bZ
        (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
        (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
        frame P B C := by
  classical
  letI : IsProjective (W[X.over, I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X W[X.over, I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over, I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over, I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over, I]) :=
    complexPoint_continuousSMul W[X.over, I]
  let F := ComplexPoint W[X.over, I]
  let H := BorelCohomologyRing F ℂ
  letI : Module (Polynomial ℂ) H :=
    Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  let J := Fin N ×ₗ ℕ
  let G := masterFourierSourceFiltration X I r hr codimension g ampleW N frame.basis frame.degree
  obtain ⟨maps, hCFP⟩ :=
    (degreewiseCompletionContinuity X I r hr codimension g h ampleW N frame.basis one
      frame.degree hOne frame.homogeneous P hP).1
  let hUX := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)
  let hUZ := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)
  let Z := Over.mk (I.subschemeι ≫ X.over.hom)
  let cn := masterCenterNormalData X I r hr codimension
  let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
  let HCenter := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : ConnectedSpace X.over.left := inferInstance
  letI : Smooth X.over.hom := X.smooth
  letI : MulAction ℂˣ (ComplexPoint Z) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z)
  let c := actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
    g h bX bZ hUX hUZ
  let cX (i : Σ d, ιX d) : H := DirectSum.of _ i.1 (c.1 i.1 i.2)
  let cZ (i : Σ d, Fin (r - 1) × ιZ d) : H :=
    DirectSum.of _ (2 * i.2.1.val + i.1 + 2) (c.2.1 i.1 i.2.1 i.2.2)
  -- the word of a class, valued in the source filtration
  choose R hRinput using fun (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)) =>
    exists_masterFourierHomogeneousInput_of_repr X I r hr codimension g ampleW frame d v
  have hmem : ∀ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)),
      masterShiftedFourierWord X I r hr codimension g ampleW 0 0 (R d v) ∈ G.1 d := by
    intro d v
    refine (mem_masterFourierSourceFiltration_carrier X I r hr codimension g ampleW N
      frame.basis frame.degree (d : ℤ) _).mpr (Submodule.subset_span ?_)
    refine ⟨0, R d v, ⟨fourierInputOfReprHomogeneous frame.basis v, ?_⟩, by simp⟩
    rw [show (d : ℤ) - 2 * ((r : ℤ) - 1) * ((0 : ℕ) : ℤ) = (d : ℤ) by push_cast; ring]
    exact hRinput d v
  let word : ∀ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)), G.1 d :=
    fun d v => ⟨masterShiftedFourierWord X I r hr codimension g ampleW 0 0 (R d v), hmem d v⟩
  let tower (w : ℤ) : TauCeti.ModuleTower ℂ :=
    TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
  let embed (w : ℤ) : (G.1 w) →ₗ[ℂ] (tower w).lim :=
    TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
  let B₀ (v : H) (k : ℤ) : Polynomial HX :=
    ∑ d ∈ v.support, (maps.base d (embed d (word d (v d)))).val (0, k) 0
  let C₀ (j : Fin (r - 1)) (v : H) (k : ℤ) : Polynomial HCenter :=
    ∑ d ∈ v.support, (maps.center j d (embed d (word d (v d)))).val (0, k) 0
  let B : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ℤ → Polynomial HX :=
    fun i k => B₀ (Sum.elim cX cZ i) k
  let C : Fin (r - 1) → ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ℤ →
      Polynomial HCenter :=
    fun j i k => C₀ j (Sum.elim cX cZ i) k
  -- the columns exist by the API of `IritaniInitialSliceColumns`
  refine ⟨B, C, ?_⟩
  refine (iritaniInitialSliceColumns_iff X I r hr codimension g ampleW h bX bZ hUX hUZ
    frame P B C).mpr ?_
  refine ⟨maps, word, hCFP, ?_, fun _ _ => rfl, fun _ _ _ => rfl⟩
  intro d v
  let D0 := effectiveNumericalCurveClasses (W[X.over, I]).hom
  have hpEq : fourierInputOfReprHomogeneous (D := D0) (J := Fin N ×ₗ ℕ) frame.basis v =
      (fun (δ : D0) (m : (Fin N ×ₗ ℕ) →₀ ℕ) => if δ = 0 ∧ m = 0 then
        Finsupp.mapDomain (fun i => (i, (0 : ℕ)))
          (frame.basis.repr (DirectSum.of _ d v)) else 0) := by
    funext δ m
    unfold fourierInputOfReprHomogeneous
    by_cases h : δ = 0 ∧ m = 0 <;> simp [h]
  refine ⟨R d v, ?_, rfl⟩
  exact hpEq ▸ hRinput d v

end HodgeAtoms


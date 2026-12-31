module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child2.operators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child3.operators

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open scoped TensorProduct
namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- Any master family with Fourier images on the three fixed components satisfies the master Fourier
flat equations, for every weight: the bulk, divisor and grading operators pass to the images. -/
@[blueprint "master_fourier_flat_equations_of_images"]
theorem masterFourierFlatEquations_of_images (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {J : Type} [LinearOrder J] (bulk : J → ℤ) (w : ℤ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    ∀ (f : D → (J →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ)
      (bx : Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
      (bt : Λ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)
      (cz : Fin (r-1) → (Λ × ℤ) → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
      MasterFourierImages X I r hr codimension g (J →₀ ℕ) f bx bt cz →
        MasterFourierFlatEquations X I r hr codimension g h bulk w f bx bt cz := by
  refine fun f bx bt cz him => ?_
  have hkey : ∀ p q l m t : ℂ, p - q * l / t - q * m / t = p - q * (l + m) / t := by
    intro p q l m t
    ring
  refine (masterFourierFlatEquations_iff X I r hr codimension g h bulk w f bx bt cz).mpr
    ⟨fun a => ?_, fun ξ => ?_, ?_⟩
  · exact masterFourierImages_bulk_shift X I r hr codimension g _ _ f bx bt cz him
      (fun m => m + Finsupp.single a 1) (fun m => fourierLeftBulkCoefficient bulk a m)
  · obtain ⟨χ, h1, h2⟩ := masterFourierImages_degree_two_mul X I r hr codimension g h ξ
    refine ⟨χ, h1, ?_⟩
    simpa only [hkey] using h2 _ f bx bt cz him
  · exact masterFourierImages_z_connection X I r hr codimension g (J →₀ ℕ)
      (fun m => m.sum (fun a e => (e : ℤ) * bulk a)) w f bx bt cz him

end HodgeAtoms

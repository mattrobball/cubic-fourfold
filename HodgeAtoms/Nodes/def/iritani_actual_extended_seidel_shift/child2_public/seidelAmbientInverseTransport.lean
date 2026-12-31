module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.abstract_lattice_and_formal_monomials
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.localization_map_public.gradedNovikovBulkLocalizationMap
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates_public.masterCocharacter
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_localization_public.seidelFibreLocalizationModule
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport_symm_degree
public import Mathlib.RingTheory.RegularLocalRing.Polynomial

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj LinearAlgebra.Projectivization
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (M : Type) [AddCommMonoid M] [IsCancelAdd M] (degM : M →+ ℤ) (wt : M →+ ℝ)
  (hwt : ∀ m, 0 ≤ wt m) (d : {a : ℕ // 0 < a} → ℕ)


/-- The ambient inverse fibre transport `Φ_k⁻¹` on the Novikov-localized completed fibre
modules. -/
@[blueprint "seidel_ambient_inverse_transport"]
def seidelAmbientInverseTransport :
    seidelFibreLocalization k Y M degM wt d hwt →ₗ[AddMonoidAlgebra ℂ M]
      seidelFibreLocalization 0 Y M degM wt d hwt :=
  gradedNovikovBulkLocalizationMap ℂ (seidelFibreGrading k Y) M degM wt hwt d
    (seidelFibreGrading 0 Y) (seidelTransport k Y).symm.toLinearMap
    (seidelTransport_symm_degree k Y)

end

/-- The cocharacter `k = -β̄` of the Seidel fibration of an equivariant curve class of the master
blowup. -/
def masterSeidelCocharacter (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (β : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over) : ℤ :=
  -masterCocharacter (masterCurveCoordinates X.over I r hr hcodim g β)

/-- The cocharacter `k = -β̄` of the Seidel fibration is minus the cocharacter
coordinate of `β` in master curve coordinates. -/
theorem masterSeidelCocharacter_eq (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (β : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over) :
    masterSeidelCocharacter X I r hr hcodim g β
      = -masterCocharacter (masterCurveCoordinates X.over I r hr hcodim g β) :=
  rfl




end HodgeAtoms

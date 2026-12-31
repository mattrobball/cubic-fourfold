module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.chern
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The factor of the shift operator at the centre is formed from the Chern classes of the algebraic
normal bundle. -/
@[blueprint "master_center_normal_factor_eq"]
theorem masterCenterNormalFactor_eq (c : ℤ) :
    ((masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit).1.1 =
      masterNormalFactorZNeg (ComplexPoint Z[X.over,I]) r
        (fun i => algebraicBundleChernClass (masterCenterNormalData X I r hr codimension).1.over r
          (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1 ℂ
          (i.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) c := by
  obtain ⟨a⟩ := exists_topologicalVectorBundleOnPointsAtlas Z[X.over,I] r
    (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1
  have h := masterNormalChernClass_normalSpace_eq_algebraic X.over I r hr codimension
    (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1
    (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.2.1 a ℂ
  exact (congrArg Subtype.val
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit_spec).trans
    (congrArg (fun ch : Fin (Module.finrank ℂ (Fin r → ℂ) + 1) → OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ =>
      masterNormalFactorZNeg (ComplexPoint Z[X.over,I]) r
        (fun i => ch (i.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) c) h)

end HodgeAtoms

module

public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.parameter_laurent_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.homogeneity_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.jacobian_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.reconstruction_link.is_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.slice_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.slice_matrices
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_point
public import HodgeAtoms.Nodes.«def».iritani.kirwan_slice_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.master_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.operator_coefficients
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_kappa_z.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas.pulled_back_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas.vertical_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.class_of_weight_key
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_global_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX.ordinary_value.api
import HodgeAtoms.Nodes.def.chow.proper_pushforward_public.map.api
import HodgeAtoms.Nodes.«def».iritani.master_degree_two_components
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.special_geometry
import HodgeAtoms.Nodes.«def».normalized_blow_up.universal_property
import HodgeAtoms.Nodes.«def».normalized_blow_up.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.lattice_independent_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
import Hironaka.Scheme.BlowUpSequence.RestrictDivisors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n


local notation "Center[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "HCat" => fun (U : TopCat) n =>
  U.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n

local notation "HT" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClassT" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))
local notation "KIdx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e
local notation "Zsub[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

variable (X : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
  (ℓX : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓX : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓX x)
  (hiX : ℓX ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.1, 0 ≤ f c.val})
  (ℓXt : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓXt x)
  (hiXt : ℓXt ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.2, 0 ≤ f c.val})
  (db : {a : ℕ // 0 < a} → ℕ)

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1

local notation "X̃" => smoothCenterBlowupVariety X I r hr hcodim

local notation "cn" => masterCenterNormalData X I r hr hcodim

set_option cleanup.letToHave false in
/-- Every additive weight of the statement of the comparison comes from one equivariant divisor class:
on the classes of the base through a class `ξ`, arbitrary on the two auxiliary curve coordinates, and
zero on the Laurent variable. Its three images are the pullbacks of `ξ`. -/
theorem exists_equivariantClass_of_weight
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (hg : g = masterDegenerationGeometryStandard gKir) :
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
    letI : IsProjective X.over.hom := X.projective
    letI : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.structureMap)
    letI : SecondCountableTopology (ComplexPoint X.over) := ComplexPoint.secondCountableTopology X.over
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    let Λ := NX × (Fin 3 → ℤ)
    let chow := (TauCeti.AlgebraicGeometry.Chow.cycleClass (X := X.over.left) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup X.over.left ≤
          TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X.over.left 1 from
        fun _ hZ => TauCeti.AlgebraicGeometry.Chow.mem_cyclesOfDimension_iff.mpr
          (fun x hx => TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))
    let rationalize := (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom
    let cl := (projectiveCycleClass X.over 1).toAddMonoidHom.comp (rationalize.comp chow)
    let mk := QuotientAddGroup.mk' (⨅ L, (oneCyclePairing X.over.hom L).ker)
    let Ξ : Type :=
      letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
      letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
      letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI := complexPoint_continuousSMul W[X.over,I]
      borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2
    let w4 := divisorChild4Weights X I r hr hcodim g gKir
    ∀ (ξ : HT (TopCat.of (ComplexPoint X.over)) 2) (χ : NX →+ ℂ),
    (∀ β, χ (mk β) = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ (cl β)) →
    ∀ wt : Λ × ℤ →+ ℂ, (∀ l, wt ((l, 0), 0) = χ l) → (∀ k, wt (0, k) = 0) →
    let ξX : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ := DirectSum.of _ 2 ξ
    ∃ ζ : Ξ, (∀ l : Λ × ℤ, l.1 ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g).2.1.1 →
        wt l = w4.1 ζ l.1 + (l.2 : ℂ) * w4.2.2 ζ) ∧
      ConcreteCategory.hom (kirwanMapX gKir 2) ζ = ξ ∧
      DirectSum.of (fun q => HT (TopCat.of (ComplexPoint Bl[X.over,I])) q) 2
          (ConcreteCategory.hom (kirwanMapXTilde hKir 2) ζ) =
        ordinaryCohomologyPullback ℂ (Point.continuousMap
          (Over.homMk I.blowUpπ rfl : Bl[X.over,I] ⟶ X.over)) ξX ∧
      ∀ D : OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ,
        D = ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (ordinaryCohomologyPullback ℂ (Point.continuousMap
            (Over.homMk I.subschemeι rfl : Center[X.over,I] ⟶ X.over)) ξX) →
        (
          letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
          letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
            CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
          letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
            MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
          letI := complexPoint_continuousSMul W[X.over,I]
          letI : SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left) cn.1.over.hom :=
            inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left)
              cn.1.over.hom)
          letI : SecondCountableTopology (ComplexPoint cn.1.over) :=
            AlgebraicGeometry.ComplexPoint.secondCountableTopology (X := cn.1.over)
          ∃ hfix, D = DirectSum.of _ 2 (ConcreteCategory.hom (kappaZ cn.1.over W[X.over,I]
            (cn.2.1.hom ≫ gKir.centerComponent) hfix
            (complexIntegralClass (TopCat.of (ComplexPoint cn.1.over)) 2
              (algebraicVectorBundleFirstChernClass cn.1.over (TopologicalSpace.dim cn.1.over.left)
                r cn.2.2.2.2.2.2.1)) r hr) ζ)) := by
  subst hg
  classical
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
  letI : AlgebraicGeometry.IsNoetherian X.over.left :=
    inferInstanceAs (AlgebraicGeometry.IsNoetherian X.scheme)
  letI : IsProjective X.over.hom := X.projective
  letI : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType X.structureMap)
  letI : SecondCountableTopology (ComplexPoint X.over) := ComplexPoint.secondCountableTopology X.over
  letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zover[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zover[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zover[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zover[X.over,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  letI : AlgebraicGeometry.IsIntegral Zover[X.over,I].left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral I.subscheme)
  letI : Smooth Zover[X.over,I].hom :=
    inferInstanceAs (Smooth (I.subschemeι ≫ X.over.hom))
  letI : AlgebraicGeometry.IsLocallyNoetherian Zover[X.over,I].left :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian Zover[X.over,I].hom
  letI : Smooth Bl[X.over,I].hom :=
    AlgebraicGeometry.smooth_blowUpπ_comp_of_smooth' X.over.hom I
  have hsupp : I.support ≠ ⊤ :=
    HodgeAtoms.support_ne_top_of_codim (X := X.scheme) I r hr hcodim
  have hne_supp : (I.support : Set X.scheme) ≠ Set.univ := by
    intro h
    apply hsupp
    ext x
    simp [h]
  have hxexists : ∃ x, x ∉ (I.support : Set X.scheme) := by
    by_contra h
    apply hne_supp
    apply Set.eq_univ_of_forall
    intro x
    by_contra hx
    exact h ⟨x, hx⟩
  obtain ⟨x₀, hx₀⟩ := hxexists
  have hnorm := HodgeAtoms.exists_isNormalizedBlowUp (K := ℂ) (X := X.scheme)
    X.structureMap (I := I) hx₀
  obtain ⟨X', f, hf⟩ := hnorm
  letI : AlgebraicGeometry.IsIntegral Bl[X.over,I].left :=
    HodgeAtoms.IsNormalizedBlowUp.isIntegral_blowUp hf
  letI : AlgebraicGeometry.IsLocallyNoetherian Bl[X.over,I].left :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian Bl[X.over,I].hom
  haveI hPCX : PathConnectedSpace (ComplexPoint X.over) :=
    (AlgebraicGeometry.ComplexPoint.pathConnectedSpace_iff_connectedSpace X.over).mpr
      (AlgebraicGeometry.ComplexPoint.connectedSpace X.over)
  haveI hPCZ : PathConnectedSpace (ComplexPoint Zover[X.over,I]) :=
    (AlgebraicGeometry.ComplexPoint.pathConnectedSpace_iff_connectedSpace Zover[X.over,I]).mpr
      (AlgebraicGeometry.ComplexPoint.connectedSpace Zover[X.over,I])
  haveI hPCBl : PathConnectedSpace (ComplexPoint Bl[X.over,I]) :=
    (AlgebraicGeometry.ComplexPoint.pathConnectedSpace_iff_connectedSpace Bl[X.over,I]).mpr
      (AlgebraicGeometry.ComplexPoint.connectedSpace Bl[X.over,I])
  intro NX Λ chow rationalize cl mk Ξ w4 ξ χ hχ wt hwt_curve hwt_last ξX
  let NXk := NX
  have hinf_eq : ∀ (t : ℂˣ) (x : ComplexPoint X.over),
      Point.continuousMap gKir.infinityComponent (t • x) =
        t • Point.continuousMap gKir.infinityComponent x :=
    masterFixedInclusion_equivariant gKir (coprod.inl ≫ coprod.inl)
      (iF := gKir.infinityComponent) (by simp)
  have hcen_eq : ∀ (t : ℂˣ) (z : ComplexPoint Zover[X.over,I]),
      Point.continuousMap gKir.centerComponent (t • z) =
        t • Point.continuousMap gKir.centerComponent z :=
    masterFixedInclusion_equivariant gKir coprod.inr
      (iF := gKir.centerComponent) (by simp)
  have hspe_eq : ∀ (t : ℂˣ) (x : ComplexPoint Bl[X.over,I]),
      Point.continuousMap gKir.special (t • x) =
        t • Point.continuousMap gKir.special x :=
    masterFixedInclusion_equivariant gKir (coprod.inr ≫ coprod.inl)
      (iF := gKir.special) (by simp)
  let Wbl : Over Base := Bl[X.over ⊗ Pline, DeformationCenter[X.over,I]]
  let actBl : ModObj (Grp.X Ttor) Wbl :=
    letI := gKir.action
    letI : IsMonHom (Iso.refl (Grp.X Ttor)).hom :=
      show IsMonHom (𝟙 (Grp.X Ttor)) from inferInstance
    ModObj.ofIso (Iso.refl (Grp.X Ttor)) (masterBlowupIso X.over I)
  letI : ModObj (Grp.X Ttor) Wbl := actBl
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint Wbl) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint Wbl) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint Wbl) := complexPoint_continuousSMul Wbl
  let core := topologicalLineBundleOnPoints Wbl
    (gKir.deformationCartier.toInvertibleSheaf.dual).obj
    (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
      (gKir.deformationCartier.toInvertibleSheaf.dual).obj)
  let classDBl : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Wbl) 2 :=
    equivariantFirstChernClass (ComplexPoint Wbl) core.Fiber
      hKir.analyticDivisor.lift hKir.analyticDivisor.lift_one
      hKir.analyticDivisor.lift_mul hKir.analyticDivisor.lift_continuous
  let heqIso : ∀ (t : ℂˣ) (w : ComplexPoint W[X.over,I]),
      Point.continuousMap (masterBlowupIso X.over I).hom (t • w) =
        t • Point.continuousMap (masterBlowupIso X.over I).hom w := by
    intro t w
    change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ gKir.action.smul) ≫
        (masterBlowupIso X.over I).hom =
      lift (ClosedPointAction.pointsEquiv.symm t)
          (w ≫ (masterBlowupIso X.over I).hom) ≫
        ((𝟙 (Grp.X Ttor) ⊗ₘ (masterBlowupIso X.over I).inv) ≫
          gKir.action.smul ≫ (masterBlowupIso X.over I).hom)
    rw [Category.assoc, ← Category.assoc (lift _ (w ≫ _))]
    congr 1
    rw [lift_map, Category.comp_id, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let classD : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2 :=
    ConcreteCategory.hom
      (borelRestriction (ModuleCat.of ℂ ℂ)
        (Point.continuousMap (masterBlowupIso X.over I).hom) heqIso 2)
      classDBl
  let lam : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2 :=
    (borelLambda (ComplexPoint W[X.over,I]) ℂ) 2
  have hξ := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.divisorDirections_child1_xi_weight
    X I r hr hcodim gKir hKir
  dsimp only at hξ
  obtain ⟨ξX1, hξX1rX, hξX1rZ, hξX1rXt, hξX1weq⟩ := hξ
  have hlamw := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.divisorDirections_child1_lam_weight
    X I r hr hcodim gKir hKir
  dsimp only at hlamw
  have hlamweq := hlamw
  have hchild2 := HodgeAtoms.divisorDirections_child2 X.over I r hr hcodim gKir hKir 0
  dsimp only at hchild2
  obtain ⟨ξX2, hξX2rX, hξX2rZ, hξX2rXt, hξX2kx, hξX2kxt, hξX2kz,
    hlamkx, hlamkxt, hlamkz⟩ := hchild2
  let p : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2 :=
    pulledBackClass X.over I r hr hcodim gKir ξ
  let dir1 : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2 := ξX1
  let dir2 : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2 := lam - classD
  let v1 : Fin 3 → ℤ := ![1, 0, 0]
  let v2 : Fin 3 → ℤ := ![0, 1, 0]
  let x : ℂ := wt (((0 : NXk), v1), (0 : ℤ))
  let y : ℂ := wt (((0 : NXk), v2), (0 : ℤ))
  let ζ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2 :=
    p + x • dir1 + y • dir2
  have hχ' : ∀ β : oneCycleGroup X.over.left,
      χ (QuotientAddGroup.mk'
          (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker) β) =
        mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ
          (curveCycleClass X β) := by
    intro β
    exact hχ β
  have hw_add : ∀ (a b : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2)
      (d : NXk × (Fin 3 → ℤ)),
      w4.1 (a + b) d = w4.1 a d + w4.1 b d := by
    intro a b d
    rw [divisorChild4Weights_fst X I r hr hcodim
        (masterDegenerationGeometryStandard gKir) gKir (a + b),
      divisorChild4Weights_fst X I r hr hcodim
        (masterDegenerationGeometryStandard gKir) gKir a,
      divisorChild4Weights_fst X I r hr hcodim
        (masterDegenerationGeometryStandard gKir) gKir b]
    exact masterWeight_add X.over I r hr hcodim gKir hKir a b d
  have hw_smul : ∀ (c : ℂ)
      (a : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2)
      (d : NXk × (Fin 3 → ℤ)),
      w4.1 (c • a) d = c * w4.1 a d := by
    intro c a d
    rw [divisorChild4Weights_fst X I r hr hcodim
        (masterDegenerationGeometryStandard gKir) gKir (c • a),
      divisorChild4Weights_fst X I r hr hcodim
        (masterDegenerationGeometryStandard gKir) gKir a]
    exact masterWeight_smul X.over I r hr hcodim gKir hKir c a d
  have hw_zeta : ∀ d : NXk × (Fin 3 → ℤ),
      w4.1 ζ d = w4.1 p d + x * w4.1 dir1 d + y * w4.1 dir2 d := by
    intro d
    have hζ : ζ = (p + x • dir1) + y • dir2 := rfl
    rw [hζ, hw_add, hw_add, hw_smul, hw_smul]
  have hp_w0 : ∀ d : NXk, w4.1 p (d, (0 : Fin 3 → ℤ)) = χ d :=
    fun d => pullbackClass_masterWeight_eq_pairing X I r hr hcodim
      (masterDegenerationGeometryStandard gKir) gKir hKir ξ χ hχ' d
  have hp_vert : ∀ v : Fin 3 → ℤ, w4.1 p ((0 : NXk), v) = 0 := by
    intro v
    rw [divisorChild4Weights_fst X I r hr hcodim
      (masterDegenerationGeometryStandard gKir) gKir p]
    exact (pulledBackClass_kirwan X.over I r hr hcodim gKir hKir ξ).2.2 v
  have hp_weight : ∀ (d : NXk) (v : Fin 3 → ℤ), w4.1 p (d, v) = χ d := by
    intro d v
    have hdecomp : ((d, v) : NXk × (Fin 3 → ℤ)) =
        (d, (0 : Fin 3 → ℤ)) + ((0 : NXk), v) := by
      ext <;> simp
    rw [hdecomp, map_add, hp_w0 d, hp_vert v, add_zero]
  have hdir1_w : ∀ d : NXk × (Fin 3 → ℤ),
      w4.1 dir1 d = ((d.2 0 : ℤ) : ℂ) := by
    intro d
    rw [divisorChild4Weights_fst X I r hr hcodim
      (masterDegenerationGeometryStandard gKir) gKir dir1]
    exact hξX1weq d
  have hdir2_w : ∀ d : NXk × (Fin 3 → ℤ),
      w4.1 dir2 d = (((d.2 1 + d.2 2 : ℤ)) : ℂ) := by
    intro d
    rw [divisorChild4Weights_fst X I r hr hcodim
      (masterDegenerationGeometryStandard gKir) gKir dir2]
    exact hlamweq d
  have hw4w_zeta : w4.2.2 ζ = 0 := by
    have hw4w := (divisorChild4Weights_chi_w X I r hr hcodim
      (masterDegenerationGeometryStandard gKir) gKir ζ).2
    rw [hw4w]
    have hnum : ((masterNumericalCharacter W[X.over,I] ζ
          (masterNumericalPairingKernel X.over I r hr hcodim gKir ζ)).comp
        ((masterCurveCoordinates X.over I r hr hcodim gKir).symm.toAddMonoidHom.comp
          (MasterCurveCoordinate.finAddEquiv NXk).symm.toAddMonoidHom))
        ((0 : NXk), (![0, -1, 1] : Fin 3 → ℤ)) =
        w4.1 ζ ((0 : NXk), (![0, -1, 1] : Fin 3 → ℤ)) := by
      symm
      rw [divisorChild4Weights_fst X I r hr hcodim
        (masterDegenerationGeometryStandard gKir) gKir ζ]
    rw [hnum]
    rw [hw_zeta ((0 : NXk), (![0, -1, 1] : Fin 3 → ℤ))]
    have hp0 : w4.1 p ((0 : NXk), (![0, -1, 1] : Fin 3 → ℤ)) = 0 := by
      rw [hp_weight 0]
      simp
    have hd1 : w4.1 dir1 ((0 : NXk), (![0, -1, 1] : Fin 3 → ℤ)) = 0 := by
      rw [hdir1_w]; simp
    have hd2 : w4.1 dir2 ((0 : NXk), (![0, -1, 1] : Fin 3 → ℤ)) = 0 := by
      rw [hdir2_w]; norm_num
    rw [hp0, hd1, hd2]
    simp
  have hweight_cond : ∀ l : (NXk × (Fin 3 → ℤ)) × ℤ,
      l.1 ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base)
        (masterDegenerationGeometryStandard gKir)).2.1.1 →
      wt l = w4.1 ζ l.1 + (l.2 : ℂ) * w4.2.2 ζ := by
    intro l hl
    rcases l with ⟨⟨d, v⟩, m⟩
    have hv2 : v 2 = 0 := by
      exact equivariantCurveLattice_qW_snd_two_eq_zero
        (K := ℂ) (R := ℂ) X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base)
        (masterDegenerationGeometryStandard gKir) hl
    rw [hw4w_zeta, mul_zero, add_zero]
    have hwt_l : wt (((d, v), m)) = χ d + (v 0 : ℂ) * x + (v 1 : ℂ) * y := by
      have hdecomp : (((d, v), m) : (NXk × (Fin 3 → ℤ)) × ℤ) =
          (((d, (0 : Fin 3 → ℤ)), (0 : ℤ)) +
            (v 0) • ((((0 : NXk), v1), (0 : ℤ))) +
            (v 1) • ((((0 : NXk), v2), (0 : ℤ))) +
            m • ((((0 : NXk), (0 : Fin 3 → ℤ)), (1 : ℤ)))) := by
        apply Prod.ext
        · apply Prod.ext
          · simp
          · funext i
            fin_cases i <;> simp [v1, v2, hv2]
        · simp
      calc
        wt (((d, v), m))
            = wt ((((d, (0 : Fin 3 → ℤ)), (0 : ℤ)) +
                (v 0) • ((((0 : NXk), v1), (0 : ℤ))) +
                (v 1) • ((((0 : NXk), v2), (0 : ℤ))) +
                m • ((((0 : NXk), (0 : Fin 3 → ℤ)), (1 : ℤ))))) := by
              rw [← hdecomp]
        _ = wt (((d, (0 : Fin 3 → ℤ)), (0 : ℤ))) +
              wt ((v 0) • ((((0 : NXk), v1), (0 : ℤ)))) +
              wt ((v 1) • ((((0 : NXk), v2), (0 : ℤ)))) +
              wt (m • ((((0 : NXk), (0 : Fin 3 → ℤ)), (1 : ℤ)))) := by
              rw [map_add, map_add, map_add]
        _ = χ d + (v 0 : ℂ) * x + (v 1 : ℂ) * y := by
              have hlast : wt ((((0 : NXk), (0 : Fin 3 → ℤ)), (1 : ℤ))) = 0 := by
                have h := hwt_last (1 : ℤ)
                change wt ((((0 : NXk), (0 : Fin 3 → ℤ)), (1 : ℤ))) = 0 at h
                exact h
              rw [map_zsmul, map_zsmul, map_zsmul, hwt_curve d, hlast]
              simp only [x, y, zsmul_eq_mul, mul_zero, add_zero]
    rw [hwt_l]
    rw [hw_zeta (d, v), hp_weight d v, hdir1_w (d, v), hdir2_w (d, v)]
    dsimp only
    rw [hv2]
    push_cast
    ring
  have hkx_add : ∀ (a b : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2),
      (kirwanMapX gKir 2).hom (a + b) =
        (kirwanMapX gKir 2).hom a + (kirwanMapX gKir 2).hom b := by
    intro a b
    exact map_add (kirwanMapX gKir 2).hom a b
  have hkx_smul : ∀ (c : ℂ)
      (a : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2),
      (kirwanMapX gKir 2).hom (c • a) = c • (kirwanMapX gKir 2).hom a := by
    intro c a
    exact map_smul (kirwanMapX gKir 2).hom c a
  have hkxt_add : ∀ (a b : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2),
      (kirwanMapXTilde hKir 2).hom (a + b) =
        (kirwanMapXTilde hKir 2).hom a + (kirwanMapXTilde hKir 2).hom b := by
    intro a b
    exact map_add (kirwanMapXTilde hKir 2).hom a b
  have hkxt_smul : ∀ (c : ℂ)
      (a : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2),
      (kirwanMapXTilde hKir 2).hom (c • a) = c • (kirwanMapXTilde hKir 2).hom a := by
    intro c a
    exact map_smul (kirwanMapXTilde hKir 2).hom c a
  have hkx_p : (kirwanMapX gKir 2).hom p = ξ :=
    (pulledBackClass_kirwan X.over I r hr hcodim gKir hKir ξ).1
  have hkx_dir1 : (kirwanMapX gKir 2).hom dir1 = 0 := by
    have hρ := masterBorelRestriction_apply (R := ℂ) X.over I gKir
      (DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint W[X.over,I]) k : Type)) 2 ξX1)
    have hresDirect : DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint X.over) k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ)
          (Point.continuousMap gKir.infinityComponent) hinf_eq 2).hom ξX1) =
        -borelLambda (ComplexPoint X.over) ℂ := by
      refine (borelCohomologyRingPullback_apply_of (R := ℂ)
        (Point.continuousMap gKir.infinityComponent) hinf_eq 2 ξX1).symm.trans
        ((congrArg Prod.fst hρ).symm.trans (hξX1rX.trans ?_))
      rfl
    have hEq : DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint X.over) k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ)
          (Point.continuousMap gKir.infinityComponent) hinf_eq 2).hom ξX1) =
        ordinaryToBorelCohomology (ComplexPoint X.over) (fun _ _ => rfl)
          (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint X.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 0) +
          (-1 : ℂ) • borelLambda (ComplexPoint X.over) ℂ := by
      simpa using hresDirect
    exact kirwanMapX_of_restriction X.over I gKir hinf_eq ξX1 0 (-1) hEq
  have hkx_dir2 : (kirwanMapX gKir 2).hom dir2 = 0 := by
    have h := hlamkx
    dsimp only [dir2, lam, classD, classDBl, core, Wbl] at h ⊢
    exact h
  have hkx_zeta : (kirwanMapX gKir 2).hom ζ = ξ := by
    have hζ : ζ = (p + x • dir1) + y • dir2 := rfl
    rw [hζ, hkx_add, hkx_add, hkx_smul, hkx_smul, hkx_p, hkx_dir1, hkx_dir2]
    let ξF : ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
        (Opposite.op (TopCat.of (ComplexPoint X.over)))) := ξ
    change ξF + x • (0 : ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
        (Opposite.op (TopCat.of (ComplexPoint X.over))))) +
      y • (0 : ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
        (Opposite.op (TopCat.of (ComplexPoint X.over))))) = ξF
    rw [smul_zero, smul_zero, add_zero, add_zero]
  let iBl : Bl[X.over,I] ⟶ X.over := Over.homMk I.blowUpπ rfl
  have hkxt_p : (kirwanMapXTilde hKir 2).hom p =
      (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap iBl)) 2).hom ξ :=
    (pulledBackClass_kirwan X.over I r hr hcodim gKir hKir ξ).2.1
  have hkxt_dir1 : (kirwanMapXTilde hKir 2).hom dir1 = 0 := by
    have hρ := masterBorelRestriction_apply (R := ℂ) X.over I gKir
      (DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint W[X.over,I]) k : Type)) 2 ξX1)
    have hresDirect : DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint Bl[X.over,I]) k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ)
          (Point.continuousMap gKir.special) hspe_eq 2).hom ξX1) = 0 :=
      (borelCohomologyRingPullback_apply_of (R := ℂ)
        (Point.continuousMap gKir.special) hspe_eq 2 ξX1).symm.trans
        ((congrArg (fun q => q.2.2) hρ).symm.trans hξX1rXt)
    have hEq : DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint Bl[X.over,I]) k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ)
          (Point.continuousMap gKir.special) hspe_eq 2).hom ξX1) =
        ordinaryToBorelCohomology (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl)
          (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint Bl[X.over,I])).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 0) +
          (0 : ℂ) • borelLambda (ComplexPoint Bl[X.over,I]) ℂ := by
      rw [hresDirect]
      have hz : ordinaryToBorelCohomology (ComplexPoint Bl[X.over,I]) (fun _ _ => rfl)
          (0 : OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ) = 0 := map_zero _
      simpa using hz.symm
    have h := kirwanMapXTilde_of_restriction X.over I r hr hcodim gKir hKir
      hspe_eq ξX1 0 0 hEq
    simpa using h
  have hkxt_dir2 : (kirwanMapXTilde hKir 2).hom dir2 = 0 := by
    have h := hlamkxt
    dsimp only [dir2, lam, classD, classDBl, core, Wbl] at h ⊢
    exact h
  have hkxt_zeta : (kirwanMapXTilde hKir 2).hom ζ =
      (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap iBl)) 2).hom ξ := by
    have hζ : ζ = (p + x • dir1) + y • dir2 := rfl
    rw [hζ, hkxt_add, hkxt_add, hkxt_smul, hkxt_smul,
      hkxt_p, hkxt_dir1, hkxt_dir2]
    simp
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left) cn.1.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left)
      cn.1.over.hom)
  letI : SecondCountableTopology (ComplexPoint cn.1.over) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology (X := cn.1.over)
  letI : MulAction ℂˣ (ComplexPoint cn.1.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint cn.1.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint cn.1.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint cn.1.over)
  let ρ := complexIntegralClass (TopCat.of (ComplexPoint cn.1.over)) 2
    (algebraicVectorBundleFirstChernClass cn.1.over
      (TopologicalSpace.dim cn.1.over.left) r cn.2.2.2.2.2.2.1)
  have hfix_cn : ∀ (t : ℂˣ) (z : ComplexPoint cn.1.over),
      t • Point.map (cn.2.1.hom ≫ gKir.centerComponent) z =
        Point.map (cn.2.1.hom ≫ gKir.centerComponent) z := by
    intro t z
    have hcen := masterFixedInclusion_equivariant gKir coprod.inr
      (iF := gKir.centerComponent) (by simp)
    change t • Point.continuousMap gKir.centerComponent
        (Point.map cn.2.1.hom z) =
      Point.continuousMap gKir.centerComponent (Point.map cn.2.1.hom z)
    rw [← hcen t (Point.map cn.2.1.hom z)]
  let iZ : cn.1.over ⟶ W[X.over,I] := cn.2.1.hom ≫ gKir.centerComponent
  have hf_iZ : ∀ (t : ℂˣ) (z : ComplexPoint cn.1.over),
      Point.continuousMap iZ (t • z) = t • Point.continuousMap iZ z := by
    intro t z
    rw [show t • z = z from rfl]
    exact (hfix_cn t z).symm
  have hkz_p : ConcreteCategory.hom (kappaZ cn.1.over W[X.over,I] iZ hfix_cn ρ r hr) p =
      (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap
        (cn.2.1.hom ≫ (Over.homMk I.subschemeι rfl : Zover[X.over,I] ⟶ X.over)))) 2).hom ξ := by
    have h := pulledBackClass_kappaZ X.over I r hr hcodim gKir hKir
      ξ cn.1.over cn.2.1 ρ hfix_cn
    dsimp only [iZ, p, ρ] at h ⊢
    exact h
  have hresZ_dir1 : (borelRestriction (ModuleCat.of ℂ ℂ)
      (Point.continuousMap gKir.centerComponent) hcen_eq 2).hom dir1 = 0 := by
    have hρ := masterBorelRestriction_apply (R := ℂ) X.over I gKir
      (DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint W[X.over,I]) k : Type)) 2 ξX1)
    have hdirect : DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ)
        (ComplexPoint Zover[X.over,I]) k : Type)) 2
        ((borelRestriction (ModuleCat.of ℂ ℂ)
          (Point.continuousMap gKir.centerComponent) hcen_eq 2).hom ξX1) = 0 :=
      (borelCohomologyRingPullback_apply_of (R := ℂ)
        (Point.continuousMap gKir.centerComponent) hcen_eq 2 ξX1).symm.trans
        ((congrArg (fun q => q.2.1) hρ).symm.trans hξX1rZ)
    apply DirectSum.of_injective (β := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ)
      (ComplexPoint Zover[X.over,I]) k : Type)) 2
    rw [map_zero]
    exact hdirect
  have hDres := HodgeAtoms.divisorRestrictionClassD_special_center
    X.over I r hr gKir hKir 0
  dsimp only at hDres
  have hclassD_centerBl := hDres.2.2
  have hcn_eq : ∀ (t : ℂˣ) (z : ComplexPoint cn.1.over),
      Point.continuousMap cn.2.1.hom (t • z) =
        t • Point.continuousMap cn.2.1.hom z := by
    intro t z
    rfl
  have hclassD_center : (borelRestriction (ModuleCat.of ℂ ℂ)
      (Point.continuousMap gKir.centerComponent) hcen_eq 2).hom classD =
      borelLambda (ComplexPoint Zover[X.over,I]) ℂ 2 := by
    have hmap : (Point.continuousMap (masterBlowupIso X.over I).hom).comp
        (Point.continuousMap gKir.centerComponent) =
        Point.continuousMap (gKir.centerComponent ≫ (masterBlowupIso X.over I).hom) :=
      (Point_continuousMap_comp gKir.centerComponent (masterBlowupIso X.over I).hom).symm
    refine HodgeAtoms.borelRestriction_eq_of_comp
      (f := Point.continuousMap (masterBlowupIso X.over I).hom) (hf := heqIso)
      (g := Point.continuousMap gKir.centerComponent) (hg := hcen_eq)
      (h := Point.continuousMap (gKir.centerComponent ≫ (masterBlowupIso X.over I).hom))
      (hh := fun t z => by
        rw [Point_continuousMap_comp]
        simp only [ContinuousMap.comp_apply]
        rw [hcen_eq t z, heqIso t (Point.continuousMap gKir.centerComponent z)])
      (ξ := classDBl) (c := borelLambda (ComplexPoint Zover[X.over,I]) ℂ 2)
      ?_ hmap
    dsimp only [classDBl, core, Wbl]
    exact hclassD_centerBl
  have hresZ2 : (borelRestriction (ModuleCat.of ℂ ℂ)
      (Point.continuousMap gKir.centerComponent) hcen_eq 2).hom dir2 = 0 := by
    have hlamz : (borelRestriction (ModuleCat.of ℂ ℂ)
        (Point.continuousMap gKir.centerComponent) hcen_eq 2).hom lam =
        borelLambda (ComplexPoint Zover[X.over,I]) ℂ 2 :=
      borelRestriction_borelLambda_two (Point.continuousMap gKir.centerComponent) hcen_eq
    have hsub : dir2 = lam - classD := rfl
    rw [hsub, map_sub, hlamz, hclassD_center, sub_self]
  have hres_iZ : ∀ (a : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2),
      (borelRestriction (ModuleCat.of ℂ ℂ)
        (Point.continuousMap gKir.centerComponent) hcen_eq 2).hom a = 0 →
      (borelRestriction (ModuleCat.of ℂ ℂ)
        (Point.continuousMap iZ) hf_iZ 2).hom a = 0 := by
    intro a ha
    have hmap : (Point.continuousMap gKir.centerComponent).comp
        (Point.continuousMap cn.2.1.hom) = Point.continuousMap iZ :=
      (Point_continuousMap_comp cn.2.1.hom gKir.centerComponent).symm
    have hcomp := HodgeAtoms.borelRestriction_comp_apply
      (f := Point.continuousMap gKir.centerComponent) hcen_eq
      (g := Point.continuousMap cn.2.1.hom) hcn_eq
      (h := Point.continuousMap iZ) hf_iZ hmap 2 a
    rw [ha, map_zero] at hcomp
    exact hcomp.symm
  have hkz_dir1 : ConcreteCategory.hom (kappaZ cn.1.over W[X.over,I] iZ hfix_cn ρ r hr) dir1 = 0 :=
    kappaZ_hom_eq_zero_of_borelRestriction_eq_zero cn.1.over W[X.over,I]
      iZ hfix_cn ρ r hr dir1 (hres_iZ dir1 hresZ_dir1)
  have hkz_dir2 : ConcreteCategory.hom (kappaZ cn.1.over W[X.over,I] iZ hfix_cn ρ r hr) dir2 = 0 :=
    kappaZ_hom_eq_zero_of_borelRestriction_eq_zero cn.1.over W[X.over,I]
      iZ hfix_cn ρ r hr dir2 (hres_iZ dir2 hresZ2)
  have hkz_zeta : ConcreteCategory.hom (kappaZ cn.1.over W[X.over,I] iZ hfix_cn ρ r hr) ζ =
      (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap
        (cn.2.1.hom ≫ (Over.homMk I.subschemeι rfl : Zover[X.over,I] ⟶ X.over)))) 2).hom ξ := by
    have hζ : ζ = (p + x • dir1) + y • dir2 := rfl
    rw [hζ, map_add, map_add, map_smul, map_smul, hkz_p, hkz_dir1, hkz_dir2]
    let etaVal : ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
        (Opposite.op (TopCat.of (ComplexPoint cn.1.over)))) :=
      (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap
        (cn.2.1.hom ≫ (Over.homMk I.subschemeι rfl : Zover[X.over,I] ⟶ X.over)))) 2).hom ξ
    change etaVal + x • (0 : ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
        (Opposite.op (TopCat.of (ComplexPoint cn.1.over))))) +
      y • (0 : ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).obj
        (Opposite.op (TopCat.of (ComplexPoint cn.1.over))))) = etaVal
    rw [smul_zero, smul_zero, add_zero, add_zero]
  have hcenter : ∀ D : OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ,
      D = ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (ordinaryCohomologyPullback ℂ (Point.continuousMap
          (Over.homMk I.subschemeι rfl : Center[X.over,I] ⟶ X.over)) ξX) →
      ∃ hfix, D = DirectSum.of _ 2 (ConcreteCategory.hom (kappaZ cn.1.over W[X.over,I]
        (cn.2.1.hom ≫ gKir.centerComponent) hfix ρ r hr) ζ) := by
    intro D hD
    refine ⟨hfix_cn, ?_⟩
    have hpull := ordinaryCohomologyPullback_comp
      (Point.continuousMap cn.2.1.hom)
      (Point.continuousMap (Over.homMk I.subschemeι rfl : Center[X.over,I] ⟶ X.over))
      ξX
    have hmap : (Point.continuousMap (Over.homMk I.subschemeι rfl : Center[X.over,I] ⟶ X.over)).comp
        (Point.continuousMap cn.2.1.hom) =
        Point.continuousMap (cn.2.1.hom ≫
          (Over.homMk I.subschemeι rfl : Zover[X.over,I] ⟶ X.over)) :=
      (Point_continuousMap_comp cn.2.1.hom
        (Over.homMk I.subschemeι rfl : Center[X.over,I] ⟶ X.over)).symm
    rw [hD]
    have hDpull : ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (ordinaryCohomologyPullback ℂ (Point.continuousMap
          (Over.homMk I.subschemeι rfl : Center[X.over,I] ⟶ X.over)) ξX) =
        ordinaryCohomologyPullback ℂ (Point.continuousMap (cn.2.1.hom ≫
          (Over.homMk I.subschemeι rfl : Zover[X.over,I] ⟶ X.over))) ξX := by
      rw [← hmap]
      exact hpull.symm
    rw [hDpull]
    have hξXeq : ξX = DirectSum.of (fun q : ℕ =>
        (TopCat.of (ComplexPoint X.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q) 2 ξ := rfl
    rw [hξXeq, ordinaryCohomologyPullback_of, hkz_zeta]
  refine ⟨ζ, hweight_cond, hkx_zeta, ?_, hcenter⟩
  rw [ordinaryCohomologyPullback_of]
  have h : (kirwanMapXTilde hKir 2).hom ζ =
      (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap iBl)) 2).hom ξ := hkxt_zeta
  exact congrArg (DirectSum.of (fun q => HT (TopCat.of (ComplexPoint Bl[X.over,I])) q) 2) h

end

end HodgeAtoms


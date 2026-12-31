module

public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.parameter_laurent_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.homogeneity_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.jacobian_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.reconstruction_link.is_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause.iff.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_operators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.bulk_projections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.blowup_projection.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_z_connection.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.normal_chern
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.cohomology_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_iso_transport.quantum_poincare_basis_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.tangent_chern_class_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.kappa_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.complex_points_connected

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

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] degreewiseBulkCoordinateCompletion
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] masterCenterNormalData
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

variable (X Z : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
  (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
  (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
    (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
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

set_option profiler true in
/-- The total cohomology equivalence expands degree by degree along the centre isomorphism. -/
theorem centerTransport_degreewise_equiv
    (ε : Hℂ[cn.1] ≃ₗ[ℂ] Hℂ[Z])
    (hε : ∀ y, ε.symm y = DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n
      (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv)))) y) :
    ∃ eDeg : ∀ n, Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) n ≃ₗ[ℂ]
        Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n,
      ∀ n (x : Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) n),
        ε (DirectSum.of (fun k => Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) k) n x) =
          DirectSum.of (fun k => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) k) n (eDeg n x) := by
  let E : cn.1.over ≅ Z.over := cn.2.1 ≪≫ eZ.symm
  have hEhom : E.hom = cn.2.1.hom ≫ eZ.inv := by
    simp [E]
  let fTopHom : TopCat.of (ComplexPoint cn.1.over) ⟶ TopCat.of (ComplexPoint Z.over) :=
    TopCat.ofHom (Point.continuousMap E.hom)
  let gTopHom : TopCat.of (ComplexPoint Z.over) ⟶ TopCat.of (ComplexPoint cn.1.over) :=
    TopCat.ofHom (Point.continuousMap E.inv)
  have hεE : ∀ y, ε.symm y = DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n fTopHom) y := by
    intro y
    dsimp only [fTopHom]
    rw [hε y, hEhom]
  have hfg : fTopHom ≫ gTopHom = 𝟙 (TopCat.of (ComplexPoint cn.1.over)) := by
    dsimp [fTopHom, gTopHom]
    rw [← TopCat.ofHom_comp]
    have hcont : (Point.continuousMap E.inv).comp (Point.continuousMap E.hom) =
        ContinuousMap.id (ComplexPoint cn.1.over) := by
      ext z
      show Over.Hom.left ((z ≫ E.hom) ≫ E.inv) = Over.Hom.left z
      rw [Category.assoc, E.hom_inv_id, Category.comp_id]
    rw [hcont, TopCat.ofHom_id]
  have hgf : gTopHom ≫ fTopHom = 𝟙 (TopCat.of (ComplexPoint Z.over)) := by
    dsimp [fTopHom, gTopHom]
    rw [← TopCat.ofHom_comp]
    have hcont : (Point.continuousMap E.hom).comp (Point.continuousMap E.inv) =
        ContinuousMap.id (ComplexPoint Z.over) := by
      ext z
      show Over.Hom.left ((z ≫ E.inv) ≫ E.hom) = Over.Hom.left z
      rw [Category.assoc, E.inv_hom_id, Category.comp_id]
    rw [hcont, TopCat.ofHom_id]
  let eDeg : ∀ n, Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) n ≃ₗ[ℂ]
      Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n := fun n =>
    { toFun := Singular.cohomologyMap ℂ n gTopHom
      invFun := Singular.cohomologyMap ℂ n fTopHom
      map_add' := (Singular.cohomologyMap ℂ n gTopHom).map_add
      map_smul' := (Singular.cohomologyMap ℂ n gTopHom).map_smul
      left_inv := fun x => by
        have hcompn : (Singular.cohomologyMap ℂ n fTopHom).comp
            (Singular.cohomologyMap ℂ n gTopHom) = LinearMap.id := by
          rw [← Singular.cohomologyMap_comp, hfg, Singular.cohomologyMap_id]
        exact LinearMap.congr_fun hcompn x
      right_inv := fun x => by
        have hcompn : (Singular.cohomologyMap ℂ n gTopHom).comp
            (Singular.cohomologyMap ℂ n fTopHom) = LinearMap.id := by
          rw [← Singular.cohomologyMap_comp, hgf, Singular.cohomologyMap_id]
        exact LinearMap.congr_fun hcompn x }
  have hε_deg : ∀ n (x : Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) n),
      ε (DirectSum.of (fun k => Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) k) n x) =
        DirectSum.of (fun k => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) k) n
          (eDeg n x) := by
    intro n x
    have hsymm := hεE (DirectSum.of
      (fun k => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) k) n (eDeg n x))
    rw [DirectSum.lmap_of] at hsymm
    have hx : (Singular.cohomologyMap ℂ n fTopHom) (eDeg n x) = x :=
      (eDeg n).left_inv x
    rw [hx] at hsymm
    calc ε (DirectSum.of (fun k => Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) k) n x)
        = ε (ε.symm (DirectSum.of (fun k => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) k) n (eDeg n x))) := by
          rw [hsymm]
      _ = DirectSum.of (fun k => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) k) n (eDeg n x) :=
          LinearEquiv.apply_symm_apply ε _
  exact ⟨eDeg, hε_deg⟩

set_option profiler true in
/-- The complex Poincare basis of `cn.1` is carried by `ε` to that of `Z`. -/
theorem centerTransport_quantumPoincareBasis
    (LZ : ℕ)
    (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (φZ' : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)))
    (hφrel : ∀ i, φZ' i = DirectSum.lmap (fun n => Singular.cohomologyMap ℚ n
      (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv)))) (φZ i))
    (ε : Hℂ[cn.1] ≃ₗ[ℂ] Hℂ[Z])
    (hε : ∀ y, ε.symm y = DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n
      (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv)))) y) :
    ∀ i, (quantumPoincareBasis Z φZ).1 i = ε ((quantumPoincareBasis cn.1 φZ').1 i) := by
  let E : cn.1.over ≅ Z.over := cn.2.1 ≪≫ eZ.symm
  have hEhom : E.hom = cn.2.1.hom ≫ eZ.inv := by
    simp [E]
  let eScheme : cn.1.scheme ≅ Z.scheme :=
    (CategoryTheory.Over.forget (Spec (CommRingCat.of ℂ))).mapIso E
  have he : eScheme.hom ≫ Z.structureMap = cn.1.structureMap := by
    change E.hom.left ≫ Z.over.hom = cn.1.over.hom
    exact CategoryTheory.Over.w E.hom
  have hmap_eq : complexAnalytification.map (Over.homMk eScheme.hom he) =
      TopCat.ofHom (Point.continuousMap E.hom) := by
    have h1 : (Over.homMk eScheme.hom he : cn.1.over ⟶ Z.over) = E.hom :=
      CategoryTheory.Over.homMk_eta E.hom he
    rw [h1]
    rfl
  have hφrel_an : ∀ i, φZ' i = DirectSum.lmap (fun n => Singular.cohomologyMap ℚ n
      (complexAnalytification.map (Over.homMk eScheme.hom he))) (φZ i) := by
    intro i
    rw [hφrel i, hmap_eq]
    rfl
  have hb := quantumPoincareBasis_iso_pullback cn.1 Z eScheme he φZ φZ' hφrel_an
  let fTopHom : TopCat.of (ComplexPoint cn.1.over) ⟶ TopCat.of (ComplexPoint Z.over) :=
    TopCat.ofHom (Point.continuousMap E.hom)
  have hεE : ∀ y, ε.symm y = DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n fTopHom) y := by
    intro y
    dsimp only [fTopHom]
    rw [hε y, hEhom]
  intro i
  have hsymm : ε.symm ((quantumPoincareBasis Z φZ).1 i) =
      (quantumPoincareBasis cn.1 φZ').1 i := by
    have hq : (quantumPoincareBasis cn.1 φZ').1 i =
        DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n
          (complexAnalytification.map (Over.homMk eScheme.hom he)))
          ((quantumPoincareBasis Z φZ).1 i) := hb i
    rw [hεE, hq]
    dsimp only [fTopHom]
    rw [← hmap_eq]
    rfl
  calc (quantumPoincareBasis Z φZ).1 i
      = ε (ε.symm ((quantumPoincareBasis Z φZ).1 i)) :=
        (LinearEquiv.apply_symm_apply ε _).symm
    _ = ε ((quantumPoincareBasis cn.1 φZ').1 i) := by rw [hsymm]

set_option profiler true in
/-- The complexified tangent Chern class of `cn.1` is carried by `ε` to that of `Z`. -/
theorem centerTransport_tangentChernClass
    (ε : Hℂ[cn.1] ≃ₗ[ℂ] Hℂ[Z])
    (hε : ∀ y, ε.symm y = DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n
      (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv)))) y) :
    DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n) 2
        (complexifiedTangentChernClass Z) =
      ε (DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) n) 2
        (complexifiedTangentChernClass cn.1)) := by
  let E : cn.1.over ≅ Z.over := cn.2.1 ≪≫ eZ.symm
  have hEhom : E.hom = cn.2.1.hom ≫ eZ.inv := by
    simp [E]
  let eScheme : cn.1.scheme ≅ Z.scheme :=
    (CategoryTheory.Over.forget (Spec (CommRingCat.of ℂ))).mapIso E
  have he : eScheme.hom ≫ Z.structureMap = cn.1.structureMap := by
    change E.hom.left ≫ Z.over.hom = cn.1.over.hom
    exact CategoryTheory.Over.w E.hom
  have hmap_eq : complexAnalytification.map (Over.homMk eScheme.hom he) =
      TopCat.ofHom (Point.continuousMap E.hom) := by
    have h1 : (Over.homMk eScheme.hom he : cn.1.over ⟶ Z.over) = E.hom :=
      CategoryTheory.Over.homMk_eta E.hom he
    rw [h1]
    rfl
  let fTopHom : TopCat.of (ComplexPoint cn.1.over) ⟶ TopCat.of (ComplexPoint Z.over) :=
    TopCat.ofHom (Point.continuousMap E.hom)
  have hεE : ∀ y, ε.symm y = DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n fTopHom) y := by
    intro y
    dsimp only [fTopHom]
    rw [hε y, hEhom]
  have htan : Singular.cohomologyMap ℂ 2 fTopHom (complexifiedTangentChernClass Z) =
      complexifiedTangentChernClass cn.1 := by
    have h := complexifiedTangentChernClass_iso_invariance cn.1 Z eScheme he
    dsimp only at h
    rwa [hmap_eq] at h
  have hsymm : ε.symm (DirectSum.of
      (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n) 2
      (complexifiedTangentChernClass Z)) =
      DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) n) 2
        (complexifiedTangentChernClass cn.1) := by
    rw [hεE, DirectSum.lmap_of]
    rw [htan]
  calc DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n) 2
        (complexifiedTangentChernClass Z)
      = ε (ε.symm (DirectSum.of
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n) 2
          (complexifiedTangentChernClass Z))) :=
        (LinearEquiv.apply_symm_apply ε _).symm
    _ = ε (DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) n) 2
        (complexifiedTangentChernClass cn.1)) := by rw [hsymm]

set_option profiler true in
/-- The dimensions of `cn.1` and `Z` agree. -/
theorem centerTransport_dim_eq
    (e : cn.1.over ≅ Z.over) :
    TopologicalSpace.dim Z.over.left = TopologicalSpace.dim cn.1.over.left := by
  let eScheme : cn.1.scheme ≅ Z.scheme :=
    (CategoryTheory.Over.forget (Spec (CommRingCat.of ℂ))).mapIso e
  have hhomeo : cn.1.scheme ≃ₜ Z.scheme := eScheme.hom.homeomorph
  change TopologicalSpace.dim Z.scheme = TopologicalSpace.dim cn.1.scheme
  unfold TopologicalSpace.dim
  have hk := IsHomeomorph.topologicalKrullDim_eq hhomeo hhomeo.isHomeomorph
  rw [hk]

set_option profiler true in
/-- The explicit centre Kirwan maps of `cn.1` and `Z` are carried by `ε` to one another. -/
theorem centerTransport_kappaZ
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
    (ε : Hℂ[cn.1] ≃ₗ[ℂ] Hℂ[Z])
    (hε : ∀ y, ε.symm y = DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n
      (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv)))) y) :
    letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
      complexPoint_continuousSMul W[X.over,I]
    let dZcn := TopologicalSpace.dim cn.1.over.left
    letI : SmoothOfRelativeDimension dZcn cn.1.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left) cn.1.over.hom)
    letI : SecondCountableTopology (ComplexPoint cn.1.over) :=
      AlgebraicGeometry.ComplexPoint.secondCountableTopology (X := cn.1.over)
    let dZz := TopologicalSpace.dim Z.over.left
    letI : SmoothOfRelativeDimension dZz Z.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom)
    letI : SecondCountableTopology (ComplexPoint Z.over) :=
      AlgebraicGeometry.ComplexPoint.secondCountableTopology (X := Z.over)
    let Ξ : Type := borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2
    ∃ (κZcn : Ξ → Hℂ[cn.1]) (κZz : Ξ → Hℂ[Z]),
      κZcn = (fun ξ => DirectSum.of _ 2
        ((cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) 2).inv.hom
          (ConcreteCategory.hom (kappaZ cn.1.over W[X.over,I]
            (cn.2.1.hom ≫ gKir.centerComponent)
            (fun t z => (masterFixedInclusion_equivariant gKir (cn.2.1.hom ≫ coprod.inr)
              (iF := cn.2.1.hom ≫ gKir.centerComponent)
              (by simp only [Category.assoc, coprod.inr_desc]) t z).symm)
            (complexIntegralClass (TopCat.of (ComplexPoint cn.1.over)) 2
              (algebraicVectorBundleFirstChernClass cn.1.over dZcn r cn.2.2.2.2.2.2.1)) r hr) ξ))) ∧
      κZz = (fun ξ => DirectSum.of _ 2
        ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Z.over)) 2).inv.hom
          (ConcreteCategory.hom (kappaZ Z.over W[X.over,I]
            (eZ.hom ≫ gKir.centerComponent)
            (fun t z => (masterFixedInclusion_equivariant gKir (eZ.hom ≫ coprod.inr)
              (iF := eZ.hom ≫ gKir.centerComponent)
              (by simp only [Category.assoc, coprod.inr_desc]) t z).symm)
            (complexIntegralClass (TopCat.of (ComplexPoint Z.over)) 2
              (algebraicVectorBundleFirstChernClass Z.over dZz r N)) r hr) ξ))) ∧
      (∀ ξ : Ξ, κZz ξ = ε (κZcn ξ)) := by
  letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  let Ξ : Type := borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2
  let dZcn := TopologicalSpace.dim cn.1.over.left
  letI : SmoothOfRelativeDimension dZcn cn.1.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left) cn.1.over.hom)
  letI : SecondCountableTopology (ComplexPoint cn.1.over) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology (X := cn.1.over)
  let ρcn := complexIntegralClass (TopCat.of (ComplexPoint cn.1.over)) 2
    (algebraicVectorBundleFirstChernClass cn.1.over dZcn r cn.2.2.2.2.2.2.1)
  let iZcn : cn.1.over ⟶ W[X.over,I] := cn.2.1.hom ≫ gKir.centerComponent
  have hfixcn : ∀ (t : ℂˣ) (z : ComplexPoint cn.1.over),
      t • Point.map iZcn z = Point.map iZcn z := fun t z =>
    (masterFixedInclusion_equivariant gKir (cn.2.1.hom ≫ coprod.inr) (iF := iZcn)
      (by simp only [iZcn, Category.assoc, coprod.inr_desc]) t z).symm
  let κZcn : Ξ → Hℂ[cn.1] := fun ξ => DirectSum.of _ 2
    ((cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) 2).inv.hom
      (ConcreteCategory.hom (kappaZ cn.1.over W[X.over,I] iZcn hfixcn ρcn r hr) ξ))
  let dZz := TopologicalSpace.dim Z.over.left
  letI : SmoothOfRelativeDimension dZz Z.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom)
  letI : SecondCountableTopology (ComplexPoint Z.over) :=
    AlgebraicGeometry.ComplexPoint.secondCountableTopology (X := Z.over)
  let ρz := complexIntegralClass (TopCat.of (ComplexPoint Z.over)) 2
    (algebraicVectorBundleFirstChernClass Z.over dZz r N)
  let iZz : Z.over ⟶ W[X.over,I] := eZ.hom ≫ gKir.centerComponent
  have hfixz : ∀ (t : ℂˣ) (z : ComplexPoint Z.over),
      t • Point.map iZz z = Point.map iZz z := fun t z =>
    (masterFixedInclusion_equivariant gKir (eZ.hom ≫ coprod.inr) (iF := iZz)
      (by simp only [iZz, Category.assoc, coprod.inr_desc]) t z).symm
  let κZz : Ξ → Hℂ[Z] := fun ξ => DirectSum.of _ 2
    ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Z.over)) 2).inv.hom
      (ConcreteCategory.hom (kappaZ Z.over W[X.over,I] iZz hfixz ρz r hr) ξ))
  let E : cn.1.over ≅ Z.over := cn.2.1 ≪≫ eZ.symm
  have hEhom : E.hom = cn.2.1.hom ≫ eZ.inv := by
    simp [E]
  have hi : iZcn = E.hom ≫ iZz := by
    rw [hEhom]
    simp [iZcn, iZz, Category.assoc]
  let fTopHom : TopCat.of (ComplexPoint cn.1.over) ⟶ TopCat.of (ComplexPoint Z.over) :=
    TopCat.ofHom (Point.continuousMap E.hom)
  have hεE : ∀ y, ε.symm y = DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n fTopHom) y := by
    intro y
    dsimp only [fTopHom]
    rw [hε y, hEhom]
  haveI : ConnectedSpace (ComplexPoint cn.1.over) := complexPoint_connectedSpace cn.1.over
  haveI : PathConnectedSpace (ComplexPoint cn.1.over) :=
    (AlgebraicGeometry.ComplexPoint.pathConnectedSpace_iff_connectedSpace cn.1.over).mpr inferInstance
  haveI : ConnectedSpace (ComplexPoint Z.over) := complexPoint_connectedSpace Z.over
  haveI : PathConnectedSpace (ComplexPoint Z.over) :=
    (AlgebraicGeometry.ComplexPoint.pathConnectedSpace_iff_connectedSpace Z.over).mpr inferInstance
  have hNcn : Nonempty (cn.2.2.2.2.2.2.1.1.obj ≅ (AlgebraicGeometry.Scheme.Hom.conormal
      (E.hom.left ≫ (eZ.hom.left ≫ I.subschemeι))).obj.dual) := by
    have hcomp : E.hom.left ≫ (eZ.hom.left ≫ I.subschemeι) =
        cn.2.1.hom.left ≫ I.subschemeι := by
      rw [hEhom]
      simp [Category.assoc]
    have key : ∀ (f : cn.1.scheme ⟶ X.scheme) [AlgebraicGeometry.IsImmersion f],
        f = (cn.2.1.hom.left ≫ I.subschemeι) →
        (f.conormal : TauCeti.AlgebraicGeometry.QuasicoherentSheaf cn.1.scheme) =
        (cn.2.1.hom.left ≫ I.subschemeι).conormal := by
      intro f hf heq
      subst heq
      rfl
    have hcon_eq := key (E.hom.left ≫ (eZ.hom.left ≫ I.subschemeι)) hcomp
    rw [hcon_eq]
    exact ⟨cn.2.2.2.2.2.2.2.1⟩
  have hnorm := algebraicVectorBundleFirstChernClass_normal_iso_pullback cn.1 Z E
    (eZ.hom.left ≫ I.subschemeι) r cn.2.2.2.2.2.2.1 N hNcn hN dZcn dZz
  have hρ : ρcn = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) fTopHom 2).hom ρz := by
    dsimp only [ρcn, ρz, fTopHom]
    rw [complexIntegralClass_singularCohomologyMap (TopCat.ofHom (Point.continuousMap E.hom)) 2
      (algebraicVectorBundleFirstChernClass Z.over dZz r N)]
    have hrep : Singular.cohomologyMap ℤ 2 (TopCat.ofHom (Point.continuousMap E.hom))
        (algebraicVectorBundleFirstChernClass Z.over dZz r N) =
        algebraicVectorBundleFirstChernClass cn.1.over dZcn r cn.2.2.2.2.2.2.1 := hnorm.symm
    rw [hrep]
  have hκ : ∀ ξ : Ξ, κZz ξ = ε (κZcn ξ) := by
    intro ξ
    have hk := kappaZ_center_iso_transport cn.1.over Z.over E W[X.over,I] iZz hfixz ρz
      r hr iZcn hi hfixcn ρcn hρ ε hεE ξ
    calc κZz ξ = ε (ε.symm (κZz ξ)) := (LinearEquiv.apply_symm_apply ε (κZz ξ)).symm
      _ = ε (κZcn ξ) := by rw [hk]
  exact ⟨κZcn, κZz, rfl, rfl, hκ⟩

set_option profiler true in
/-- Cohomology, basis, Chern-class, dimension and centre-Kirwan transport along the centre
isomorphism. -/
theorem centerTransport_geometry_facts
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (LZ : ℕ)
    (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (φZ' : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)))
    (hφrel : ∀ i, φZ' i = DirectSum.lmap (fun n => Singular.cohomologyMap ℚ n
      (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv)))) (φZ i))
    (ε : Hℂ[cn.1] ≃ₗ[ℂ] Hℂ[Z])
    (hε : ∀ y, ε.symm y = DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n
      (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv)))) y)
    (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj)) :
    letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
      complexPoint_continuousSMul W[X.over,I]
    let dZcn := TopologicalSpace.dim cn.1.over.left
    letI : SmoothOfRelativeDimension dZcn cn.1.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim cn.1.over.left) cn.1.over.hom)
    letI : SecondCountableTopology (ComplexPoint cn.1.over) :=
      AlgebraicGeometry.ComplexPoint.secondCountableTopology (X := cn.1.over)
    let dZz := TopologicalSpace.dim Z.over.left
    letI : SmoothOfRelativeDimension dZz Z.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom)
    letI : SecondCountableTopology (ComplexPoint Z.over) :=
      AlgebraicGeometry.ComplexPoint.secondCountableTopology (X := Z.over)
    let Ξ : Type := borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2
    (TopologicalSpace.dim Z.over.left = TopologicalSpace.dim cn.1.over.left) ∧
    (∃ eDeg : ∀ n, Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) n ≃ₗ[ℂ]
        Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n,
      ∀ n (x : Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) n),
        ε (DirectSum.of (fun k => Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) k) n x) =
          DirectSum.of (fun k => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) k) n (eDeg n x)) ∧
    (∀ i, (quantumPoincareBasis Z φZ).1 i = ε ((quantumPoincareBasis cn.1 φZ').1 i)) ∧
    (DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Z.over)) n) 2
        (complexifiedTangentChernClass Z) =
      ε (DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) n) 2
        (complexifiedTangentChernClass cn.1))) ∧
    (∃ (κZcn : Ξ → Hℂ[cn.1]) (κZz : Ξ → Hℂ[Z]),
      κZcn = (fun ξ => DirectSum.of _ 2
        ((cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) 2).inv.hom
          (ConcreteCategory.hom (kappaZ cn.1.over W[X.over,I]
            (cn.2.1.hom ≫ gKir.centerComponent)
            (fun t z => (masterFixedInclusion_equivariant gKir (cn.2.1.hom ≫ coprod.inr)
              (iF := cn.2.1.hom ≫ gKir.centerComponent)
              (by simp only [Category.assoc, coprod.inr_desc]) t z).symm)
            (complexIntegralClass (TopCat.of (ComplexPoint cn.1.over)) 2
              (algebraicVectorBundleFirstChernClass cn.1.over dZcn r cn.2.2.2.2.2.2.1)) r hr) ξ))) ∧
      κZz = (fun ξ => DirectSum.of _ 2
        ((cochainModelComparison ℂ (TopCat.of (ComplexPoint Z.over)) 2).inv.hom
          (ConcreteCategory.hom (kappaZ Z.over W[X.over,I]
            (eZ.hom ≫ gKir.centerComponent)
            (fun t z => (masterFixedInclusion_equivariant gKir (eZ.hom ≫ coprod.inr)
              (iF := eZ.hom ≫ gKir.centerComponent)
              (by simp only [Category.assoc, coprod.inr_desc]) t z).symm)
            (complexIntegralClass (TopCat.of (ComplexPoint Z.over)) 2
              (algebraicVectorBundleFirstChernClass Z.over dZz r N)) r hr) ξ))) ∧
      (∀ ξ : Ξ, κZz ξ = ε (κZcn ξ))) := by
  letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  let dZcn := TopologicalSpace.dim cn.1.over.left
  let dZz := TopologicalSpace.dim Z.over.left
  let Ξ : Type := borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2
  obtain ⟨eDeg, hε_deg⟩ := centerTransport_degreewise_equiv
    (X := X) (Z := Z) (I := I) (eZ := eZ) (r := r) (hr := hr) (hcodim := hcodim)
    (ε := ε) (hε := hε)
  have hbasis := centerTransport_quantumPoincareBasis
    (X := X) (Z := Z) (I := I) (eZ := eZ) (r := r) (hr := hr) (hcodim := hcodim)
    (LZ := LZ) (φZ := φZ) (φZ' := φZ') (hφrel := hφrel) (ε := ε) (hε := hε)
  have hc₁ := centerTransport_tangentChernClass
    (X := X) (Z := Z) (I := I) (eZ := eZ) (r := r) (hr := hr) (hcodim := hcodim)
    (ε := ε) (hε := hε)
  have hdim := centerTransport_dim_eq
    (X := X) (Z := Z) (I := I) (r := r) (hr := hr) (hcodim := hcodim)
    (e := cn.2.1 ≪≫ eZ.symm)
  obtain ⟨κZcn, κZz, hκZcn_eq, hκZz_eq, hκ⟩ := centerTransport_kappaZ
    (X := X) (Z := Z) (I := I) (eZ := eZ) (r := r) (hr := hr) (hcodim := hcodim) (N := N)
    (gKir := gKir) (hN := hN) (ε := ε) (hε := hε)
  exact ⟨hdim, ⟨eDeg, hε_deg⟩, hbasis, hc₁, κZcn, κZz, hκZcn_eq, hκZz_eq, hκ⟩

end

end HodgeAtoms

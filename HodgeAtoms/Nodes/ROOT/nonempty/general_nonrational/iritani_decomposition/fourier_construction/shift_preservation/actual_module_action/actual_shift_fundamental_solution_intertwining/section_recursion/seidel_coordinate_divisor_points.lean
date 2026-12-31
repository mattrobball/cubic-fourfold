module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.marked_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.projected_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_spine_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.master_degree
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stable_map_point
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates.api
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_class_intro.api
import TauCeti.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_of_map_to_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_of_map_to_line.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serretwist.api

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import HodgeAtoms.Nodes.def.iritani.seidel_space.space.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.coordinates

public import HodgeAtoms.Nodes.def.iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_points
public import HodgeAtoms.Nodes.def.iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.equivariant_projective_completion.projective_closure.diagProjActionMorphism

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.complex_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.descent

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_coordinate_divisor_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_coordinate_divisor_aux
public import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_coordinate_divisor_glue
import HodgeAtoms.Nodes.def.iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_chart

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open AlgebraicGeometry.ComplexProjectiveSpace AlgebraicGeometry.ComplexPoint CategoryTheory.Limits
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Pn[" d "]" => Over.mk (ProjectiveSpace.toBase (Fin (d+1)) S)
local notation "Dc[" i "]" =>
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X i)
local notation "UE[" π ", " i "]" =>
  (π).left ⁻¹ᵁ ((standardProjectiveComparison 1).inv ⁻¹ᵁ Dc[i])
attribute [local instance high] SubMulAction.mulAction
attribute [local instance] MvPolynomial.gradedAlgebra

local notation "Od[" d "]" => (sdcdO1 d).obj
local notation "rc[" π ", " i ", " j "]" =>
  Scheme.Hom.appLE ((Scheme.Opens.ι UE[π, i]) ≫ (π).left ≫ (standardProjectiveComparison 1).inv)
    Dc[i] ⊤ (fun x _ => x.2)
    (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X i)
      (TauCeti.MvPolynomial.awayXRatio i j))

/-- Membership in the nonvanishing locus of a section given on a chart by a rescaled coordinate
section, read off from the coordinate of the point. -/
theorem sdcd_chart_section_mem {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y) (π : E.variety.over ⟶ P₁)
    (hπ : ∀ z : ComplexPoint E.variety.over, Point.map π z =
      projectivizationToComplexPoint (n := 1)
        (seidelProjection k (ComplexPoint Y.over) (E.points.symm z)))
    (d : ℕ) (u : ComplexPoint Y.over → CoordinateSpace d) (hu : ∀ z, u z ≠ 0)
    (m : Fin (d + 1) → ℤ) (i : Fin 2) (Φ : openScheme E.variety.over UE[π, i] ⟶ Pn[d])
    (hΦ : ∀ (z : ComplexPoint (openScheme E.variety.over UE[π, i])) (v : SeidelVector)
        (a : ComplexPoint Y.over),
        z ≫ openInclusion E.variety.over UE[π, i] = E.points (seidelMk k v a) →
        v.val i ≠ 0 ∧ ∀ (w' : CoordinateSpace d) (hw' : w' ≠ 0),
          (∀ j, w' j = (v.val i)⁻¹ ^ m j * u a j) →
          z ≫ Φ = vectorToComplexPoint (n := d) w' hw')
    (L : InvertibleSheaf E.variety.scheme)
    (e : (Scheme.Modules.pullback (Scheme.Opens.ι UE[π, i])).obj L.obj ≅
      (Scheme.Modules.pullback Φ.left).obj Od[d])
    (T : Γ(L.obj, ⊤)) (j : Fin (d + 1)) (f : Γ((UE[π, i]).toScheme, ⊤))
    (hT : (Scheme.Opens.ι UE[π, i]).pullbackSectionsLE L.obj ⊤ ⊤
        (Scheme.Opens.ι UE[π, i]).preimage_top.ge T =
      e.inv.app ⊤ (f • Φ.left.pullbackSectionsLE Od[d] ⊤ ⊤ Φ.left.preimage_top.ge
        (sdcdCoordSection d j)))
    (v : SeidelVector) (a : ComplexPoint Y.over) (hvi : v.val i ≠ 0) :
    (f = 1 → u a j ≠ 0 →
        (E.points (seidelMk k v a)).left (default : S) ∈ L.obj.nonvanishingLocus T) ∧
      (u a j = 0 →
        (E.points (seidelMk k v a)).left (default : S) ∉ L.obj.nonvanishingLocus T) := by
  obtain ⟨z, hz⟩ : ∃ z : ComplexPoint E.variety.over, z = E.points (seidelMk k v a) := ⟨_, rfl⟩
  rw [← hz]
  have hbase : z ≫ π = vectorToComplexPoint (n := 1) v.val v.property := by
    refine (hπ z).trans ?_
    rw [hz, Homeomorph.symm_apply_apply, seidelProjection_mk]
    exact projectivizationToComplexPoint_mk v.val v.property
  have hmem : z.left (default : S) ∈ UE[π, i] := by
    have h := (sdcd_vector_mem_chart_iff v.val v.property i).mpr hvi
    rw [← hbase] at h
    exact h
  haveI : IsOpenImmersion (openInclusion E.variety.over UE[π, i]).left :=
    inferInstanceAs (IsOpenImmersion (UE[π, i]).ι)
  obtain ⟨p, hp⟩ := SeidelVarietyHelpers.exists_factor_point
    (openInclusion E.variety.over UE[π, i]) z (default : S) (by
      show z.left (default : S) ∈ Set.range (UE[π, i]).ι
      rw [Scheme.Opens.range_ι]
      exact hmem)
  obtain ⟨-, hval⟩ := hΦ p v a (hp.trans hz)
  obtain ⟨w', hw'⟩ : ∃ w' : CoordinateSpace d, ∀ l, w' l = (v.val i)⁻¹ ^ m l * u a l :=
    ⟨fun l => (v.val i)⁻¹ ^ m l * u a l, fun _ => rfl⟩
  have hne : w' ≠ 0 := by
    obtain ⟨l, hl⟩ := exists_coordinate_ne_zero (u a) (hu a)
    intro h0
    have h1 : w' l = 0 := congrFun h0 l
    rw [hw'] at h1
    exact mul_ne_zero (zpow_ne_zero (m l) (inv_ne_zero hvi)) hl h1
  have hpm : p.left ≫ Φ.left = vectorToProjectiveSpace w' hne :=
    congrArg Over.Hom.left (hval w' hne hw')
  have hNV : Scheme.Opens.ι UE[π, i] ⁻¹ᵁ L.obj.nonvanishingLocus T =
      Φ.left ⁻¹ᵁ (sdcdO1 d).obj.nonvanishingLocus (sdcdCoordSection d j) ⊓
        (UE[π, i]).toScheme.basicOpen f := by
    refine (sdcd_preimage_nonvanishingLocus UE[π, i] L
      ((InvertibleSheaf.pullback Φ.left).obj (sdcdO1 d)) e T
      (f • Φ.left.pullbackSectionsLE Od[d] ⊤ ⊤ Φ.left.preimage_top.ge
        (sdcdCoordSection d j)) hT).trans ?_
    refine (Scheme.Modules.nonvanishingLocus_smul _ _).trans ?_
    rw [inf_comm]
    refine congrArg (· ⊓ (UE[π, i]).toScheme.basicOpen f) ?_
    refine (Scheme.Hom.nonvanishingLocus_pullbackSectionsLE Φ.left Φ.left.preimage_top.ge
      (sdcdCoordSection d j)).trans ?_
    rw [top_inf_eq]
  have hpt : (Scheme.Opens.ι UE[π, i]) (p.left (default : S)) = z.left (default : S) := by
    rw [← hp]
    rfl
  have hcoord : Φ.left (p.left (default : S)) ∈
      (sdcdO1 d).obj.nonvanishingLocus (sdcdCoordSection d j) ↔ w' j ≠ 0 := by
    change (p.left ≫ Φ.left) (default : S) ∈ _ ↔ _
    rw [hpm, sdcd_vector_mem_coord_iff]
  have hmemT : z.left (default : S) ∈ L.obj.nonvanishingLocus T ↔
      p.left (default : S) ∈ Φ.left ⁻¹ᵁ
          (sdcdO1 d).obj.nonvanishingLocus (sdcdCoordSection d j) ⊓
        (UE[π, i]).toScheme.basicOpen f := by
    rw [← hNV, ← hpt]
    exact Iff.rfl
  refine ⟨fun hf hua => ?_, fun hua h => ?_⟩
  · rw [hmemT, hf, Scheme.basicOpen_of_isUnit _ isUnit_one, inf_top_eq]
    refine hcoord.mpr ?_
    rw [hw']
    exact mul_ne_zero (zpow_ne_zero _ (inv_ne_zero hvi)) hua
  · refine hcoord.mp (hmemT.mp h).1 ?_
    rw [hw', hua, mul_zero]

/-- The chart morphisms of the Seidel space differ on the overlap by powers of the coordinate of
the line, giving the transition isomorphism of the pulled back twisting sheaves. -/
theorem sdcd_exists_chart_transition {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y) (π : E.variety.over ⟶ P₁)
    (hπ : ∀ z : ComplexPoint E.variety.over, Point.map π z =
      projectivizationToComplexPoint (n := 1)
        (seidelProjection k (ComplexPoint Y.over) (E.points.symm z)))
    (d : ℕ) (u : ComplexPoint Y.over → CoordinateSpace d) (hu : ∀ z, u z ≠ 0)
    (m : Fin (d + 1) → ℤ)
    (Φ : ∀ i : Fin 2, openScheme E.variety.over UE[π, i] ⟶ Pn[d])
    (hΦ : ∀ (i : Fin 2) (z : ComplexPoint (openScheme E.variety.over UE[π, i]))
        (v : SeidelVector) (a : ComplexPoint Y.over),
        z ≫ openInclusion E.variety.over UE[π, i] = E.points (seidelMk k v a) →
        v.val i ≠ 0 ∧ ∀ (w' : CoordinateSpace d) (hw' : w' ≠ 0),
          (∀ j, w' j = (v.val i)⁻¹ ^ m j * u a j) →
          z ≫ Φ i = vectorToComplexPoint (n := d) w' hw') :
    ∃ g : Γ((UE[π, 0] ⊓ UE[π, 1]).toScheme, ⊤)ˣ,
      Scheme.Hom.appTop (E.variety.scheme.homOfLE
          (inf_le_right : UE[π, 0] ⊓ UE[π, 1] ≤ UE[π, 1])) (rc[π, 1, 0]) =
        (g : Γ((UE[π, 0] ⊓ UE[π, 1]).toScheme, ⊤)) ∧
      Scheme.Hom.appTop (E.variety.scheme.homOfLE
          (inf_le_left : UE[π, 0] ⊓ UE[π, 1] ≤ UE[π, 0])) (rc[π, 0, 1]) =
        ((g⁻¹ : Γ((UE[π, 0] ⊓ UE[π, 1]).toScheme, ⊤)ˣ) :
          Γ((UE[π, 0] ⊓ UE[π, 1]).toScheme, ⊤)) ∧
      ∃ α : ((Scheme.Modules.pullback (Φ 1).left).obj Od[d]).restrict
            (E.variety.scheme.homOfLE (inf_le_right : UE[π, 0] ⊓ UE[π, 1] ≤ UE[π, 1])) ≅
          ((Scheme.Modules.pullback (Φ 0).left).obj Od[d]).restrict
            (E.variety.scheme.homOfLE (inf_le_left : UE[π, 0] ⊓ UE[π, 1] ≤ UE[π, 0])),
        ∀ j, α.hom.app ⊤
            (((Scheme.Modules.restrictFunctorIsoPullback (E.variety.scheme.homOfLE
                  (inf_le_right : UE[π, 0] ⊓ UE[π, 1] ≤ UE[π, 1]))).inv.app
                ((Scheme.Modules.pullback (Φ 1).left).obj Od[d])).app ⊤
              ((E.variety.scheme.homOfLE
                  (inf_le_right : UE[π, 0] ⊓ UE[π, 1] ≤ UE[π, 1])).pullbackSectionsLE _ ⊤ ⊤
                (E.variety.scheme.homOfLE
                  (inf_le_right : UE[π, 0] ⊓ UE[π, 1] ≤ UE[π, 1])).preimage_top.ge
                ((Φ 1).left.pullbackSectionsLE Od[d] ⊤ ⊤ (Φ 1).left.preimage_top.ge
                  (sdcdCoordSection d j)))) =
          ((g ^ m j : Γ((UE[π, 0] ⊓ UE[π, 1]).toScheme, ⊤)ˣ) :
              Γ((UE[π, 0] ⊓ UE[π, 1]).toScheme, ⊤)) •
            ((Scheme.Modules.restrictFunctorIsoPullback (E.variety.scheme.homOfLE
                  (inf_le_left : UE[π, 0] ⊓ UE[π, 1] ≤ UE[π, 0]))).inv.app
                ((Scheme.Modules.pullback (Φ 0).left).obj Od[d])).app ⊤
              ((E.variety.scheme.homOfLE
                  (inf_le_left : UE[π, 0] ⊓ UE[π, 1] ≤ UE[π, 0])).pullbackSectionsLE _ ⊤ ⊤
                (E.variety.scheme.homOfLE
                  (inf_le_left : UE[π, 0] ⊓ UE[π, 1] ≤ UE[π, 0])).preimage_top.ge
                ((Φ 0).left.pullbackSectionsLE Od[d] ⊤ ⊤ (Φ 0).left.preimage_top.ge
                  (sdcdCoordSection d j))) := by
  let WO : Over S := openScheme E.variety.over (UE[π, 0] ⊓ UE[π, 1])
  haveI : Smooth E.variety.over.hom := E.variety.smooth
  haveI : Smooth WO.hom :=
    inferInstanceAs (Smooth ((UE[π, 0] ⊓ UE[π, 1]).ι ≫ E.variety.over.hom))
  let j0 : WO.left ⟶ (UE[π, 0]).toScheme :=
    E.variety.scheme.homOfLE (inf_le_left : UE[π, 0] ⊓ UE[π, 1] ≤ UE[π, 0])
  let j1 : WO.left ⟶ (UE[π, 1]).toScheme :=
    E.variety.scheme.homOfLE (inf_le_right : UE[π, 0] ⊓ UE[π, 1] ≤ UE[π, 1])
  haveI : IsOpenImmersion j0 := by
    dsimp only [j0]
    infer_instance
  haveI : IsOpenImmersion j1 := by
    dsimp only [j1]
    infer_instance
  have hj0ι : j0 ≫ (UE[π, 0]).ι = (UE[π, 0] ⊓ UE[π, 1]).ι := Scheme.homOfLE_ι _ _
  have hj1ι : j1 ≫ (UE[π, 1]).ι = (UE[π, 0] ⊓ UE[π, 1]).ι := Scheme.homOfLE_ι _ _
  let GW : WO.left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) :=
    (UE[π, 0] ⊓ UE[π, 1]).ι ≫ π.left ≫ (standardProjectiveComparison 1).inv
  have hGW0 : (⊤ : WO.left.Opens) ≤ GW ⁻¹ᵁ Dc[0] := fun x _ => x.2.1
  have hGW1 : (⊤ : WO.left.Opens) ≤ GW ⁻¹ᵁ Dc[1] := fun x _ => x.2.2
  have h01 : (⊤ : WO.left.Opens) ≤ GW ⁻¹ᵁ (Dc[0] ⊓ Dc[1]) := le_inf hGW0 hGW1
  have hr : ∀ (i : Fin 2) (hW : (⊤ : WO.left.Opens) ≤ GW ⁻¹ᵁ Dc[i])
      (hi : Dc[0] ⊓ Dc[1] ≤ Dc[i])
      (r : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ), Dc[i])),
      GW.appLE Dc[i] ⊤ hW r = GW.appLE (Dc[0] ⊓ Dc[1]) ⊤ h01
        ((Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)).presheaf.map (homOfLE hi).op r) :=
    fun i hW hi r =>
      (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE GW h01 (homOfLE hi).op) r).symm
  obtain ⟨g, hg, hginv⟩ : ∃ g : Γ(WO.left, ⊤)ˣ,
      (g : Γ(WO.left, ⊤)) = GW.appLE Dc[1] ⊤ hGW1
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X 1)
          (TauCeti.MvPolynomial.awayXRatio 1 0)) ∧
      ((g⁻¹ : Γ(WO.left, ⊤)ˣ) : Γ(WO.left, ⊤)) = GW.appLE Dc[0] ⊤ hGW0
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X 0)
          (TauCeti.MvPolynomial.awayXRatio 0 1)) := by
    have hmul : GW.appLE Dc[1] ⊤ hGW1
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X 1)
            (TauCeti.MvPolynomial.awayXRatio 1 0)) *
        GW.appLE Dc[0] ⊤ hGW0
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X 0)
            (TauCeti.MvPolynomial.awayXRatio 0 1)) = 1 := by
      rw [hr 1 hGW1 inf_le_right, hr 0 hGW0 inf_le_left, ← map_mul]
      refine (congrArg _ (sdcd_ratio_mul_ratio 0 1 _ inf_le_left inf_le_right)).trans
        (map_one _)
    exact ⟨Units.mkOfMulEqOne _ _ hmul, rfl, rfl⟩
  have hap : ∀ (i : Fin 2) (jj : WO.left ⟶ (UE[π, i]).toScheme)
      (_ : jj ≫ (UE[π, i]).ι = (UE[π, 0] ⊓ UE[π, 1]).ι)
      (hW : (⊤ : WO.left.Opens) ≤ GW ⁻¹ᵁ Dc[i]) (l : Fin 2),
      Scheme.Hom.appTop jj (rc[π, i, l]) = GW.appLE Dc[i] ⊤ hW
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X i)
          (TauCeti.MvPolynomial.awayXRatio i l)) := by
    intro i jj hjj hW l
    have hcomp : jj ≫ (UE[π, i]).ι ≫ π.left ≫ (standardProjectiveComparison 1).inv = GW := by
      rw [← Category.assoc, hjj]
      rfl
    refine (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app jj) _).symm.trans ?_
    exact sdcd_appLE_appLE_of_comp jj _ GW hcomp _ _ _ _ _ hW _
  refine ⟨g, (hap 1 j1 hj1ι hGW1 0).trans hg.symm, (hap 0 j0 hj0ι hGW0 1).trans hginv.symm, ?_⟩
  let jO0 : WO ⟶ openScheme E.variety.over UE[π, 0] := Over.homMk j0 (by
    show j0 ≫ (UE[π, 0]).ι ≫ E.variety.over.hom =
      (UE[π, 0] ⊓ UE[π, 1]).ι ≫ E.variety.over.hom
    rw [← Category.assoc, hj0ι])
  let jO1 : WO ⟶ openScheme E.variety.over UE[π, 1] := Over.homMk j1 (by
    show j1 ≫ (UE[π, 1]).ι ≫ E.variety.over.hom =
      (UE[π, 0] ⊓ UE[π, 1]).ι ≫ E.variety.over.hom
    rw [← Category.assoc, hj1ι])
  have hjO0 : jO0 ≫ openInclusion E.variety.over UE[π, 0] =
      openInclusion E.variety.over (UE[π, 0] ⊓ UE[π, 1]) := Over.OverMorphism.ext hj0ι
  have hjO1 : jO1 ≫ openInclusion E.variety.over UE[π, 1] =
      openInclusion E.variety.over (UE[π, 0] ⊓ UE[π, 1]) := Over.OverMorphism.ext hj1ι
  have hcoordgen : ⨆ j, (sdcdO1 d).obj.nonvanishingLocus (sdcdCoordSection d j) = ⊤ := by
    simp only [sdcd_nonvanishingLocus_coordSection]
    refine (Scheme.Hom.preimage_iSup _ _).symm.trans ?_
    refine (congrArg ((standardProjectiveComparison d).inv ⁻¹ᵁ ·) ?_).trans
      (Scheme.Hom.preimage_top _)
    apply Proj.iSup_basicOpen_X_eq_top
  let cW : ℂ →+* Γ(WO.left, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ WO.hom.appTop).hom
  have hcW : WO.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom cW) = WO.hom := by
    change WO.left.toSpecΓ ≫ Spec.map
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ WO.hom.appTop) = _
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
    simp
  let sW : Fin (d + 1) →
      Γ(((InvertibleSheaf.pullback (j0 ≫ (Φ 0).left)).obj (sdcdO1 d)).obj, ⊤) := fun j =>
    ((g ^ m j : Γ(WO.left, ⊤)ˣ) : Γ(WO.left, ⊤)) •
      (j0 ≫ (Φ 0).left).pullbackSectionsLE (sdcdO1 d).obj ⊤ ⊤
        (j0 ≫ (Φ 0).left).preimage_top.ge (sdcdCoordSection d j)
  have hsW : ⨆ j, ((InvertibleSheaf.pullback (j0 ≫ (Φ 0).left)).obj
      (sdcdO1 d)).obj.nonvanishingLocus (sW j) = ⊤ := by
    have e : ∀ j, ((InvertibleSheaf.pullback (j0 ≫ (Φ 0).left)).obj
          (sdcdO1 d)).obj.nonvanishingLocus (sW j) =
        (j0 ≫ (Φ 0).left) ⁻¹ᵁ (sdcdO1 d).obj.nonvanishingLocus (sdcdCoordSection d j) := by
      intro j
      refine (Scheme.Modules.nonvanishingLocus_smul _ _).trans ?_
      rw [Scheme.basicOpen_of_isUnit _ (Units.isUnit _), top_inf_eq]
      refine (Scheme.Hom.nonvanishingLocus_pullbackSectionsLE (j0 ≫ (Φ 0).left)
        (j0 ≫ (Φ 0).left).preimage_top.ge (sdcdCoordSection d j)).trans ?_
      rw [top_inf_eq]
    rw [iSup_congr e, ← Scheme.Hom.preimage_iSup, hcoordgen, Scheme.Hom.preimage_top]
  have hover : (((InvertibleSheaf.pullback (j0 ≫ (Φ 0).left)).obj
        (sdcdO1 d)).projectiveMap sW cW hsW ≫ (standardProjectiveComparison d).hom) ≫
      ProjectiveSpace.toBase (Fin (d + 1)) S = WO.hom := by
    refine (Category.assoc _ _ _).trans
      ((congrArg _ (standardProjectiveComparison_hom_toBase d)).trans ?_)
    have h0 := ((InvertibleSheaf.pullback (j0 ≫ (Φ 0).left)).obj
      (sdcdO1 d)).projectiveMap_toSpecCoeff sW cW hsW
    rw [Proj.toSpecCoeff_def] at h0
    exact h0.trans hcW
  haveI : IsProper (Pn[d]).hom := ProjectiveSpace.toBaseProper _ _
  have hΦW : j1 ≫ (Φ 1).left = ((InvertibleSheaf.pullback (j0 ≫ (Φ 0).left)).obj
      (sdcdO1 d)).projectiveMap sW cW hsW ≫ (standardProjectiveComparison d).hom := by
    let g' : WO ⟶ Pn[d] := Over.homMk (((InvertibleSheaf.pullback (j0 ≫ (Φ 0).left)).obj
        (sdcdO1 d)).projectiveMap sW cW hsW ≫ (standardProjectiveComparison d).hom) hover
    have h : jO1 ≫ Φ 1 = g' := by
      apply SeidelVarietyHelpers.hom_ext_points
      intro x
      obtain ⟨⟨v, a⟩, hva⟩ : ∃ q : SeidelVector × ComplexPoint Y.over,
          x ≫ openInclusion E.variety.over (UE[π, 0] ⊓ UE[π, 1]) =
            E.points (seidelMk k q.1 q.2) := by
        obtain ⟨q, hq⟩ := Quotient.exists_rep
          (E.points.symm (x ≫ openInclusion E.variety.over (UE[π, 0] ⊓ UE[π, 1])))
        exact ⟨q, (E.points.apply_symm_apply _).symm.trans (congrArg E.points hq.symm)⟩
      obtain ⟨hv0, hval0⟩ := hΦ 0 (x ≫ jO0) v a (by rw [Category.assoc, hjO0]; exact hva)
      obtain ⟨hv1, hval1⟩ := hΦ 1 (x ≫ jO1) v a (by rw [Category.assoc, hjO1]; exact hva)
      have hne : ∀ i : Fin 2, v.val i ≠ 0 →
          (fun l => (v.val i)⁻¹ ^ m l * u a l) ≠ (0 : CoordinateSpace d) := by
        intro i hi h0
        obtain ⟨l, hl⟩ := exists_coordinate_ne_zero (u a) (hu a)
        exact mul_ne_zero (zpow_ne_zero (m l) (inv_ne_zero hi)) hl (congrFun h0 l)
      obtain ⟨w0, hw0⟩ : ∃ w0 : CoordinateSpace d, ∀ l, w0 l = (v.val 0)⁻¹ ^ m l * u a l :=
        ⟨fun l => (v.val 0)⁻¹ ^ m l * u a l, fun _ => rfl⟩
      obtain ⟨w1, hw1⟩ : ∃ w1 : CoordinateSpace d, ∀ l, w1 l = (v.val 1)⁻¹ ^ m l * u a l :=
        ⟨fun l => (v.val 1)⁻¹ ^ m l * u a l, fun _ => rfl⟩
      have hw0ne : w0 ≠ 0 := by
        rw [show w0 = fun l => (v.val 0)⁻¹ ^ m l * u a l from funext hw0]
        exact hne 0 hv0
      have hw1ne : w1 ≠ 0 := by
        rw [show w1 = fun l => (v.val 1)⁻¹ ^ m l * u a l from funext hw1]
        exact hne 1 hv1
      have hlhs : x ≫ jO1 ≫ Φ 1 = vectorToComplexPoint (n := d) w1 hw1ne :=
        (Category.assoc _ _ _).symm.trans (hval1 w1 hw1ne hw1)
      have hpw : (x.left : S ⟶ WO.left) ≫ j0 ≫ (Φ 0).left =
          vectorToProjectiveSpace w0 hw0ne :=
        (Category.assoc _ _ _).symm.trans (congrArg Over.Hom.left (hval0 w0 hw0ne hw0))
      have hxπ : (x ≫ openInclusion E.variety.over (UE[π, 0] ⊓ UE[π, 1])) ≫ π =
          vectorToComplexPoint (n := 1) v.val v.property := by
        rw [hva]
        refine (hπ _).trans ?_
        rw [Homeomorph.symm_apply_apply, seidelProjection_mk]
        exact projectivizationToComplexPoint_mk v.val v.property
      have hxG : (x.left : S ⟶ WO.left) ≫ GW =
          Spec.map (CommRingCat.ofHom (sdcdAwayEval v.val 1 hv1)) ≫
            Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X 1)
              ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
                (MvPolynomial.isHomogeneous_X ℂ 1)) one_pos := by
        have h2 : (x.left : S ⟶ WO.left) ≫ (UE[π, 0] ⊓ UE[π, 1]).ι ≫ π.left =
            vectorToProjectiveSpace v.val v.property :=
          (Category.assoc _ _ _).symm.trans (congrArg Over.Hom.left hxπ)
        show (x.left : S ⟶ WO.left) ≫ (UE[π, 0] ⊓ UE[π, 1]).ι ≫ π.left ≫
          (standardProjectiveComparison 1).inv = _
        refine Eq.trans ?_ (sdcd_inv_vectorToProjectiveSpace v.val v.property 1 hv1)
        rw [← h2]
        simp only [Category.assoc]
      have evg : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          (Scheme.Hom.appTop (x.left : S ⟶ WO.left) (g : Γ(WO.left, ⊤))) =
          v.val 0 * (v.val 1)⁻¹ := by
        have hh : (⊤ : (S).Opens) ≤ (Spec.map (CommRingCat.ofHom
              (sdcdAwayEval v.val 1 hv1)) ≫
            Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X 1)
              ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
                (MvPolynomial.isHomogeneous_X ℂ 1)) one_pos) ⁻¹ᵁ Dc[1] := by
          intro t _
          rw [Subsingleton.elim t (default : S)]
          exact (sdcd_chart_mem_basicOpen_iff v.val 1 1 hv1).mpr hv1
        have h4 := sdcd_appLE_appLE_of_comp (x.left : S ⟶ WO.left) GW _ hxG Dc[1] ⊤ ⊤
          hGW1 le_top hh (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)
            (MvPolynomial.X 1) (TauCeti.MvPolynomial.awayXRatio 1 0))
        have h3 : Scheme.Hom.appTop (x.left : S ⟶ WO.left) (g : Γ(WO.left, ⊤)) =
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (v.val 0 * (v.val 1)⁻¹) := by
          rw [hg]
          refine (ConcreteCategory.congr_hom
            (Scheme.Hom.appLE_eq_app (x.left : S ⟶ WO.left)) _).symm.trans ?_
          exact h4.trans (sdcd_appLE_awayEval_chart v.val 1 0 hv1 hh)
        rw [h3]
        exact Iso.inv_hom_id_apply _ _
      let ψ : Γ(WO.left, ⊤) →+* ℂ :=
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom.comp
          (Scheme.Hom.appTop (x.left : S ⟶ WO.left)).hom
      have haw : ∀ j, w1 j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          (Scheme.Hom.appTop x.left ((g ^ m j : Γ(WO.left, ⊤)ˣ) : Γ(WO.left, ⊤))) * w0 j := by
        intro j
        have ha : ψ ((g ^ m j : Γ(WO.left, ⊤)ˣ) : Γ(WO.left, ⊤)) =
            (v.val 0 * (v.val 1)⁻¹) ^ m j := by
          have h2 := congrArg Units.val (map_zpow (Units.map (ψ : Γ(WO.left, ⊤) →* ℂ)) g (m j))
          exact (h2.trans (Units.val_zpow_eq_zpow_val _ _)).trans (congrArg (· ^ m j) evg)
        have hbase : v.val 0 * (v.val 1)⁻¹ * (v.val 0)⁻¹ = (v.val 1)⁻¹ := by
          rw [mul_comm (v.val 0), mul_assoc, mul_inv_cancel₀ hv0, mul_one]
        refine Eq.trans ?_ (congrArg (· * w0 j) ha.symm)
        rw [hw1 j, hw0 j, ← mul_assoc, ← mul_zpow, hbase]
      have hrhs : x ≫ g' = vectorToComplexPoint (n := d) w1 hw1ne :=
        Over.OverMorphism.ext (sdcd_point_projectiveMap_smul (Z := WO) (j0 ≫ (Φ 0).left)
          cW hcW (fun j => g ^ m j) sW (fun _ => rfl) hsW x w0 w1 hw0ne hw1ne hpw haw)
      exact hlhs.trans hrhs.symm
    exact congrArg Over.Hom.left h
  exact sdcd_exists_transition j0 j1 (Φ 0).left (Φ 1).left
    (fun j => g ^ m j) cW sW (fun _ => rfl) hsW hΦW

end HodgeAtoms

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

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import HodgeAtoms.Nodes.def.iritani.seidel_space.space.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.coordinates

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_coordinate_divisor_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_coordinate_divisor_glue
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open AlgebraicGeometry.ComplexProjectiveSpace AlgebraicGeometry.ComplexPoint
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "Pt" => Spec (CommRingCat.of ℂ)
local notation "pt₀" => Over.mk (𝟙 Pt)
local notation "evAt[" Y ", " f ", " j "]" =>
  (f).toStableMap.obj.of.obj.ev (j) ≫ Limits.pullback.fst (Y).structureMap (𝟙 Pt)
local notation "Fc[" g ", " j "]" =>
  seidelMasterComponent g ((![MasterFixedComponent.X, .Z, .Xt] : Fin 3 → MasterFixedComponent) j)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Dc[" i "]" =>
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X i)
local notation "UE[" π ", " i "]" =>
  (π).left ⁻¹ᵁ ((standardProjectiveComparison 1).inv ⁻¹ᵁ Dc[i])
local notation "Od[" d "]" => (sdcdO1 d).obj
local notation "rc[" π ", " i ", " j "]" =>
  Scheme.Hom.appLE ((Scheme.Opens.ι UE[π, i]) ≫ (π).left ≫ (standardProjectiveComparison 1).inv)
    Dc[i] ⊤ (fun x _ => x.2)
    (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X i)
      (TauCeti.MvPolynomial.awayXRatio i j))
attribute [local instance high] SubMulAction.mulAction
attribute [local instance] MvPolynomial.gradedAlgebra

theorem seidelCoordinateDivisor {k : ℤ} (hk : k = -1 ∨ k = 1)
    (Y : SmoothProjectiveComplexVariety) [MulAction ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) (π : E.variety.over ⟶ P₁)
    (hπ : ∀ z : ComplexPoint E.variety.over, Point.map π z =
      projectivizationToComplexPoint (n := 1) (seidelProjection k (ComplexPoint Y.over) (E.points.symm z)))
    (x y : ComplexPoint Y.over) (hx : ∀ t : ℂˣ, t • x = x) (hy : ∀ t : ℂˣ, t • y = y)
    (c : P₁ ⟶ E.variety.over)
    (hc : ∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
      E.points (seidelMk k v x))
    (hw : ∀ w : ComplexPoint Y.over, w ≠ x →
      ∃ (d : ℕ) (emb : Y.over ⟶ Over.mk (ProjectiveSpace.toBase (Fin (d+1)) S))
        (b : Fin (d+1) → ℤ) (u : ComplexPoint Y.over → CoordinateSpace d)
        (hu : ∀ z, u z ≠ 0),
        (∀ z, Point.map emb z = vectorToComplexPoint (n := d) (u z) (hu z)) ∧
        (∀ (t : ℂˣ) z, ∃ a : ℂˣ, ∀ i,
          u (t • z) i = (a : ℂ) * ((t ^ b i : ℂˣ) : ℂ) * u z i) ∧
        (∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧
        (∀ i, b i ≠ 0 → u x i = 0 ∧ u y i = 0) ∧
        u w 0 ≠ 0 ∧ u x 0 = 0)
    (v : SeidelVector) (z : ComplexPoint E.variety.over)
    (hz : Point.map π z = vectorToComplexPoint (n := 1) v.val v.property)
    (hne : z ≠ E.points (seidelMk k v x)) :
    letI : (P₁).left.Over S := ⟨(P₁).hom⟩
    ∃ (L : InvertibleSheaf E.variety.scheme) (u : L.obj.presheaf.obj (Opposite.op ⊤)),
      (∀ z : E.variety.scheme, ∃ (U : (P₁).left.Opens)
        (a : L.obj.presheaf.obj (Opposite.op (π.left ⁻¹ᵁ U))),
        z ∈ L.obj.nonvanishingLocus a) ∧
      z.left (default : Pt) ∈ L.obj.nonvanishingLocus u ∧
      (E.points (seidelFibreZero k (ComplexPoint Y.over) x)).left (default : Pt) ∉
        L.obj.nonvanishingLocus u ∧
      let d := InvertibleSheaf.eulerDegree ℂ ((InvertibleSheaf.pullback c.left).obj L)
      d ≤ 0 ∨ (d ≤ 1 ∧
        (E.points (seidelFibreInfinity k (ComplexPoint Y.over) y)).left (default : Pt) ∉
          L.obj.nonvanishingLocus u) := by
  -- A representative of `z` over the given vector.
  obtain ⟨w, hwz, hwne⟩ : ∃ w, z = E.points (seidelMk k v w) ∧ w ≠ x := by
    obtain ⟨v', w', hv'w'⟩ : ∃ v' w', seidelMk k v' w' = E.points.symm z := by
      obtain ⟨q, hq⟩ := Quotient.exists_rep (E.points.symm z)
      exact ⟨q.1, q.2, hq⟩
    have hproj : projectivizationToComplexPoint (n := 1) (Projectivization.mk' ℂ v') =
        vectorToComplexPoint (n := 1) v.val v.property := by
      have h1 := hπ z
      rw [hz, ← hv'w', seidelProjection_mk] at h1
      exact h1.symm
    obtain ⟨eh, he⟩ := projectiveLineCoordinateHomeomorph 1
    have hmk : Projectivization.mk' ℂ v' = Projectivization.mk' ℂ v := by
      apply eh.injective
      rw [he, he]
      exact hproj.trans (projectivizationToComplexPoint_mk v.val v.property).symm
    obtain ⟨s, hs⟩ := (Projectivization.mk'_eq_mk'_iff ℂ v' v).mp hmk
    have hz_eq : seidelMk k v ((s ^ k)⁻¹ • w') = E.points.symm z := by
      rw [← seidelMk_smul k s v ((s ^ k)⁻¹ • w'), smul_inv_smul, ← hv'w']
      congr 1
    have hz2 : z = E.points (seidelMk k v ((s ^ k)⁻¹ • w')) := by
      conv_lhs => rw [← E.points.apply_symm_apply z]
      rw [hz_eq]
    exact ⟨(s ^ k)⁻¹ • w', hz2,
      fun hwx => hne (hz2.trans (congrArg (fun t => E.points (seidelMk k v t)) hwx))⟩
  obtain ⟨d, emb, b, u, hu, hemb, hact, hb1, hbx, huw0, hux0⟩ := hw w hwne
  -- The twist exponents making the descended coordinates of degree zero or one along `c`.
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = if k * b 0 = 1 then b 0 else 0 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : Fin (d + 1) → ℤ, ∀ j, m j = k * (b j - n) :=
    ⟨fun j => k * (b j - n), fun _ => rfl⟩
  have hm0 : m 0 = 0 ∨ m 0 = -1 := by
    rw [hm, hn]
    split_ifs with h
    · left
      simp
    · have := hb1 0
      rcases hk with rfl | rfl <;> omega
  choose Φ hΦ using fun i : Fin 2 =>
    sdcd_exists_chart_map E π hπ i d emb u hu hemb b hact n m hm
  obtain ⟨g, hg1, hg0, α, hα⟩ := sdcd_exists_chart_transition E π hπ d u hu m Φ hΦ
  have hU : UE[π, 0] ⊔ UE[π, 1] = ⊤ := by
    apply eq_top_iff.mpr
    intro pt _
    have h : (standardProjectiveComparison 1).inv (π.left pt) ∈
        (⨆ i : Fin 2, Dc[i]) := by
      have h' : (⨆ i : Fin 2, Dc[i]) = ⊤ := by apply Proj.iSup_basicOpen_X_eq_top
      rw [h']
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  obtain ⟨L, e, hglue⟩ := sdcd_exists_glued_bundle (fun i : Fin 2 => UE[π, i]) hU
    (fun i => (InvertibleSheaf.pullback (Φ i).left).obj (sdcdO1 d))
    (fun i j => (Φ i).left.pullbackSectionsLE Od[d] ⊤ ⊤ (Φ i).left.preimage_top.ge
      (sdcdCoordSection d j))
    (fun j => ((g ^ m j : Γ((UE[π, 0] ⊓ UE[π, 1]).toScheme, ⊤)ˣ) :
      Γ((UE[π, 0] ⊓ UE[π, 1]).toScheme, ⊤))) α hα
  have hS : ∀ (j : Fin (d + 1)) (f0 : Γ((UE[π, 0]).toScheme, ⊤))
      (f1 : Γ((UE[π, 1]).toScheme, ⊤)),
      Scheme.Hom.appTop (E.variety.scheme.homOfLE
          (inf_le_right : UE[π, 0] ⊓ UE[π, 1] ≤ UE[π, 1])) f1 *
        ((g ^ m j : Γ((UE[π, 0] ⊓ UE[π, 1]).toScheme, ⊤)ˣ) :
          Γ((UE[π, 0] ⊓ UE[π, 1]).toScheme, ⊤)) =
        Scheme.Hom.appTop (E.variety.scheme.homOfLE
          (inf_le_left : UE[π, 0] ⊓ UE[π, 1] ≤ UE[π, 0])) f0 →
      ∃ σ : Γ(L.obj, ⊤),
        (Scheme.Opens.ι UE[π, 0]).pullbackSectionsLE L.obj ⊤ ⊤
            (Scheme.Opens.ι UE[π, 0]).preimage_top.ge σ =
          (e 0).inv.app ⊤ (f0 • (Φ 0).left.pullbackSectionsLE Od[d] ⊤ ⊤
            (Φ 0).left.preimage_top.ge (sdcdCoordSection d j)) ∧
        (Scheme.Opens.ι UE[π, 1]).pullbackSectionsLE L.obj ⊤ ⊤
            (Scheme.Opens.ι UE[π, 1]).preimage_top.ge σ =
          (e 1).inv.app ⊤ (f1 • (Φ 1).left.pullbackSectionsLE Od[d] ⊤ ⊤
            (Φ 1).left.preimage_top.ge (sdcdCoordSection d j)) := by
    intro j f0 f1 h
    obtain ⟨σ, hσ⟩ := hglue j (fun i => match i with
      | 0 => f0
      | 1 => f1) h
    exact ⟨σ, hσ 0, hσ 1⟩
  have hA : ∀ j : Fin (d + 1), m j = 0 → ∃ σ : Γ(L.obj, ⊤), ∀ i : Fin 2,
      (Scheme.Opens.ι UE[π, i]).pullbackSectionsLE L.obj ⊤ ⊤
          (Scheme.Opens.ι UE[π, i]).preimage_top.ge σ =
        (e i).inv.app ⊤ ((1 : Γ((UE[π, i]).toScheme, ⊤)) •
          (Φ i).left.pullbackSectionsLE Od[d] ⊤ ⊤ (Φ i).left.preimage_top.ge
            (sdcdCoordSection d j)) := by
    intro j h
    obtain ⟨σ, h0, h1⟩ := hS j 1 1 (by
      rw [h, zpow_zero, Units.val_one, mul_one, map_one, map_one])
    refine ⟨σ, fun i => ?_⟩
    fin_cases i
    exacts [h0, h1]
  have hB : ∀ j : Fin (d + 1), m j = -1 → ∀ i0 : Fin 2, ∃ σ : Γ(L.obj, ⊤), ∀ i : Fin 2,
      (Scheme.Opens.ι UE[π, i]).pullbackSectionsLE L.obj ⊤ ⊤
          (Scheme.Opens.ι UE[π, i]).preimage_top.ge σ =
        (e i).inv.app ⊤ ((if i = i0 then 1 else rc[π, i, i0]) •
          (Φ i).left.pullbackSectionsLE Od[d] ⊤ ⊤ (Φ i).left.preimage_top.ge
            (sdcdCoordSection d j)) := by
    intro j h i0
    have h0 : i0 = 0 ∨ i0 = 1 := by
      fin_cases i0
      exacts [Or.inl rfl, Or.inr rfl]
    rcases h0 with rfl | rfl
    · obtain ⟨σ, h0, h1⟩ := hS j 1 (rc[π, 1, 0]) (by
        rw [h, zpow_neg_one, hg1, map_one]
        exact g.mul_inv)
      refine ⟨σ, fun i => ?_⟩
      fin_cases i
      exacts [h0, h1]
    · obtain ⟨σ, h0, h1⟩ := hS j (rc[π, 0, 1]) 1 (by
        rw [h, zpow_neg_one, map_one, one_mul, hg0])
      refine ⟨σ, fun i => ?_⟩
      fin_cases i
      exacts [h0, h1]
  -- The section: on the chart containing `z` it is the zeroth coordinate itself.
  obtain ⟨i0, hi0⟩ : ∃ i : Fin 2, v.val i ≠ 0 := by
    by_contra h
    push Not at h
    exact v.property (funext h)
  obtain ⟨uS, fc, hfc, huS⟩ : ∃ σ : Γ(L.obj, ⊤),
      ∃ fc : ∀ i : Fin 2, Γ((UE[π, i]).toScheme, ⊤), fc i0 = 1 ∧ ∀ i : Fin 2,
        (Scheme.Opens.ι UE[π, i]).pullbackSectionsLE L.obj ⊤ ⊤
            (Scheme.Opens.ι UE[π, i]).preimage_top.ge σ =
          (e i).inv.app ⊤ (fc i • (Φ i).left.pullbackSectionsLE Od[d] ⊤ ⊤
            (Φ i).left.preimage_top.ge (sdcdCoordSection d 0)) := by
    rcases hm0 with h | h
    · obtain ⟨σ, hσ⟩ := hA 0 h
      exact ⟨σ, fun _ => 1, rfl, hσ⟩
    · obtain ⟨σ, hσ⟩ := hB 0 h i0
      exact ⟨σ, fun i => if i = i0 then 1 else rc[π, i, i0], if_pos rfl, hσ⟩
  have hmem := fun (i : Fin 2) (σ : Γ(L.obj, ⊤)) (j : Fin (d + 1))
      (f : Γ((UE[π, i]).toScheme, ⊤)) hσ (v' : SeidelVector) (a : ComplexPoint Y.over)
      (hvi : v'.val i ≠ 0) =>
    sdcd_chart_section_mem E π hπ d u hu m i (Φ i) (hΦ i) L (e i) σ j f hσ v' a hvi
  have hcoordgen : ⨆ j, (sdcdO1 d).obj.nonvanishingLocus (sdcdCoordSection d j) = ⊤ := by
    simp only [sdcd_nonvanishingLocus_coordSection]
    refine (Scheme.Hom.preimage_iSup _ _).symm.trans ?_
    refine (congrArg ((standardProjectiveComparison d).inv ⁻¹ᵁ ·) ?_).trans
      (Scheme.Hom.preimage_top _)
    apply Proj.iSup_basicOpen_X_eq_top
  letI : (P₁).left.Over S := ⟨(P₁).hom⟩
  refine ⟨L, uS, ?_, ?_, ?_, ?_⟩
  · -- relative generation
    intro z0
    have hz0 : z0 ∈ UE[π, 0] ⊔ UE[π, 1] := hU.symm ▸ trivial
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, z0 ∈ UE[π, i] := by
      rcases hz0 with h | h
      exacts [⟨0, h⟩, ⟨1, h⟩]
    have hgen : ⨆ j, ((InvertibleSheaf.pullback (Φ i).left).obj (sdcdO1 d)).obj.nonvanishingLocus
        ((Φ i).left.pullbackSectionsLE Od[d] ⊤ ⊤ (Φ i).left.preimage_top.ge
          (sdcdCoordSection d j)) = ⊤ := by
      have h1 : ∀ j, ((InvertibleSheaf.pullback (Φ i).left).obj (sdcdO1 d)).obj.nonvanishingLocus
            ((Φ i).left.pullbackSectionsLE Od[d] ⊤ ⊤ (Φ i).left.preimage_top.ge
              (sdcdCoordSection d j)) =
          (Φ i).left ⁻¹ᵁ (sdcdO1 d).obj.nonvanishingLocus (sdcdCoordSection d j) := by
        intro j
        refine (Scheme.Hom.nonvanishingLocus_pullbackSectionsLE (Φ i).left
          (Φ i).left.preimage_top.ge (sdcdCoordSection d j)).trans ?_
        rw [top_inf_eq]
      rw [iSup_congr h1, ← Scheme.Hom.preimage_iSup, hcoordgen, Scheme.Hom.preimage_top]
    have h2 : (⟨z0, hi⟩ : (UE[π, i]).toScheme) ∈
        (⊤ : (UE[π, i]).toScheme.Opens) := trivial
    rw [← hgen] at h2
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp h2
    obtain ⟨a, ha⟩ := sdcd_exists_local_section UE[π, i] L
      ((InvertibleSheaf.pullback (Φ i).left).obj (sdcdO1 d)) (e i) _ ⟨z0, hi⟩ hj
    exact ⟨(standardProjectiveComparison 1).inv ⁻¹ᵁ Dc[i], a, ha⟩
  · rw [hwz]
    exact (hmem i0 uS 0 (fc i0) (huS i0) v w hi0).1 hfc huw0
  · rw [seidelFibreZero_apply]
    exact (hmem 0 uS 0 (fc 0) (huS 0) seidelZeroVector x (by
      rw [seidelZeroVector_val_zero]
      exact one_ne_zero)).2 hux0
  · intro dd
    haveI : SmoothOfRelativeDimension 1 (P₁).hom := projective_space_smooth_relative_dimension 1
    haveI : Smooth (P₁).hom := SmoothOfRelativeDimension.smooth 1 _
    haveI : IsProper (P₁).hom := ProjectiveSpace.toBaseProper _ _
    have hpts : ∀ q : ComplexPoint P₁, ∃ v' : SeidelVector,
        q = vectorToComplexPoint (n := 1) v'.val v'.property := by
      intro q
      obtain ⟨eh, he⟩ := projectiveLineCoordinateHomeomorph 1
      refine ⟨⟨(eh.symm q).rep, (eh.symm q).rep_nonzero⟩, ?_⟩
      rw [← projectivizationToComplexPoint_mk, Projectivization.mk_rep, ← he,
        eh.apply_symm_apply]
    have hcπ : c ≫ π = 𝟙 (P₁) := by
      apply SeidelVarietyHelpers.hom_ext_points
      intro q
      obtain ⟨v', rfl⟩ := hpts q
      rw [Category.comp_id, ← Category.assoc]
      have h1 : vectorToComplexPoint (n := 1) v'.val v'.property ≫ c =
          E.points (seidelMk k v' x) := hc v'
      rw [h1]
      refine (hπ _).trans ?_
      rw [Homeomorph.symm_apply_apply, seidelProjection_mk]
      exact projectivizationToComplexPoint_mk v'.val v'.property
    have hGc : c.left ≫ π.left ≫ (standardProjectiveComparison 1).inv =
        (standardProjectiveComparison 1).inv := by
      have h1 : c.left ≫ π.left = 𝟙 _ := congrArg Over.Hom.left hcπ
      rw [← Category.assoc, h1]
      exact Category.id_comp _
    have hle : ∀ (V W : (P₁).left.Opens),
        (∀ q : ComplexPoint P₁, q.left (default : Pt) ∈ V → q.left (default : Pt) ∈ W) →
        V ≤ W := by
      intro V W h
      have h1 : V = V ⊓ W := sdcd_opens_eq_of_complexPoints (Z := P₁)
        (fun q => ⟨fun hq => ⟨hq, h q hq⟩, fun hq => hq.1⟩)
      calc V = V ⊓ W := h1
        _ ≤ W := inf_le_right
    have hcpt : ∀ (σ : Γ(L.obj, ⊤)) (v' : SeidelVector),
        (E.points (seidelMk k v' x)).left (default : Pt) ∈ L.obj.nonvanishingLocus σ →
        (vectorToComplexPoint (n := 1) v'.val v'.property).left (default : Pt) ∈
          c.left ⁻¹ᵁ L.obj.nonvanishingLocus σ := by
      intro σ v' h
      rw [← hc v'] at h
      exact h
    obtain ⟨l, hl⟩ := exists_coordinate_ne_zero (u x) (hu x)
    have hbl : b l = 0 := by
      by_contra h
      exact hl (hbx l h).1
    by_cases h : k * b 0 = 1
    · right
      have hml : m l = -1 := by
        rw [hm, hbl, hn, if_pos h, zero_sub, mul_neg, h]
      choose σ hσ using fun j : Fin 2 => hB l hml j
      have h1 : dd = 1 := by
        refine sdcd_eulerDegree_pullback_eq_one
          (π.left ≫ (standardProjectiveComparison 1).inv) c.left hGc L σ ?_ ?_
        · intro i j hij
          have hi : (Scheme.Opens.ι UE[π, i]).pullbackSectionsLE L.obj ⊤ ⊤
                (Scheme.Opens.ι UE[π, i]).preimage_top.ge (σ i) =
              (e i).inv.app ⊤ ((Φ i).left.pullbackSectionsLE Od[d] ⊤ ⊤
                (Φ i).left.preimage_top.ge (sdcdCoordSection d l)) := by
            rw [hσ i i, if_pos rfl, one_smul]
          have hj : (Scheme.Opens.ι UE[π, i]).pullbackSectionsLE L.obj ⊤ ⊤
                (Scheme.Opens.ι UE[π, i]).preimage_top.ge (σ j) =
              (e i).inv.app ⊤ ((rc[π, i, j]) • (Φ i).left.pullbackSectionsLE Od[d] ⊤ ⊤
                (Φ i).left.preimage_top.ge (sdcdCoordSection d l)) := by
            rw [hσ j i, if_neg hij]
          have hs : (⊤ : (UE[π, i]).toScheme.Opens) ≤ (UE[π, i]).ι ⁻¹ᵁ UE[π, i] :=
            fun x _ => x.2
          exact sdcd_res_eq_smul_res UE[π, i] L.obj _ (e i) (σ i) (σ j) _ (rc[π, i, j])
            (Scheme.Hom.appLE (π.left ≫ (standardProjectiveComparison 1).inv) Dc[i] UE[π, i]
              le_rfl (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)
                (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j)))
            hs (sdcd_appLE_appLE_of_comp (UE[π, i]).ι
              (π.left ≫ (standardProjectiveComparison 1).inv) _ rfl _ _ _ _ _ _ _) hi hj
        · intro i
          refine hle _ _ fun q hq => ?_
          obtain ⟨v', rfl⟩ := hpts q
          have hvi : v'.val i ≠ 0 := (sdcd_vector_mem_chart_iff v'.val v'.property i).mp hq
          exact hcpt _ v' ((hmem i (σ i) l _ (hσ i i) v' x hvi).1 (if_pos rfl) hl)
      refine ⟨h1.le, ?_⟩
      have hb0 : b 0 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at h
        exact zero_ne_one h
      rw [seidelFibreInfinity_apply]
      exact (hmem 1 uS 0 (fc 1) (huS 1) seidelInfinityVector y (by
        rw [seidelInfinityVector_val_one]
        exact one_ne_zero)).2 (hbx 0 hb0).2
    · left
      have hml : m l = 0 := by
        rw [hm, hbl, hn, if_neg h, sub_zero, mul_zero]
      obtain ⟨σ, hσ⟩ := hA l hml
      have h1 : dd = 0 := by
        refine sdcd_eulerDegree_pullback_eq_zero c.left L σ (hle _ _ fun q _ => ?_)
        obtain ⟨v', rfl⟩ := hpts q
        obtain ⟨i, hvi⟩ : ∃ i : Fin 2, v'.val i ≠ 0 := by
          by_contra h
          push Not at h
          exact v'.property (funext h)
        exact hcpt _ v' ((hmem i σ l 1 (hσ i) v' x hvi).1 rfl hl)
      exact h1.le

end HodgeAtoms

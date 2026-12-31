module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.puncturedPlaneCoordinate.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_point_projection
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Ratio
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Morphism
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_point_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.weight_line_frame.coordinates
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.ClassifiesDescent.ExistsClassifies
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates
public noncomputable section
open AlgebraicGeometry CategoryTheory Scheme.Modules MonoidalCategory
open TauCeti.AlgebraicGeometry AlgebraicGeometry.ComplexProjectiveSpace
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
attribute [local instance] ULift.algebra'
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- A complex point of the punctured plane factors through the chart of any nonzero
coordinate, with the chart ratios evaluating to the coordinate quotients. -/
theorem puncturedPlane_chartFactor (u : ComplexPoint puncturedPlane) (i : Fin 2)
    (hi : (puncturedPlaneVector u).val i ≠ 0)
    (s : Fin 2 → Γ(Stacks.Ample.unitModule puncturedPlane.left, ⊤))
    (hs_eq : ∀ j, s j = puncturedPlaneOpen.ι.appTop (AffineSpace.coord S ⟨j⟩)) :
    ∃ w : S ⟶ (Stacks.ProjectiveFromSections.nvCover s i).toScheme,
      w ≫ (Stacks.ProjectiveFromSections.nvCover s i).ι = u.left ∧
      ∀ j, w.appTop (Stacks.ProjectiveFromSections.chartRatio s i j) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
          ((puncturedPlaneVector u).val j * ((puncturedPlaneVector u).val i)⁻¹) := by
  have hh : ∀ j, (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (u.left.appTop (s j)) =
      (puncturedPlaneVector u).val j := by
    intro j
    rw [hs_eq j]
    change _ = puncturedPlaneCoordinate u j
    rw [puncturedPlaneCoordinate_def]
    rfl
  have hisunit : IsUnit (u.left.appTop (s i)) := by
    have heq : u.left.appTop (s i) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((puncturedPlaneVector u).val i) := by
      apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).1
      exact (hh i).trans (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of ℂ)) _).symm
    rw [heq]
    exact (isUnit_iff_ne_zero.mpr hi).map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  have hisunitS : IsUnit ((u.left.appTop (s i) : Γ(S, ⊤))) := hisunit
  have htop : (⊤ : (Spec (CommRingCat.of ℂ)).Opens) ≤
      u.left ⁻¹ᵁ puncturedPlane.left.basicOpen (s i) := by
    rw [Scheme.preimage_basicOpen]
    show (⊤ : (Spec (CommRingCat.of ℂ)).Opens) ≤
      (Spec (CommRingCat.of ℂ)).basicOpen (u.left.appTop (s i))
    have heq : (Spec (CommRingCat.of ℂ)).basicOpen (u.left.appTop (s i)) = ⊤ :=
      Scheme.basicOpen_of_isUnit _ hisunitS
    rw [heq]
  have hrange : Set.range u.left ⊆
      Set.range (Stacks.ProjectiveFromSections.nvCover s i).ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    show u.left y ∈
      Stacks.Ample.nonvanishingLocus (Stacks.Ample.unitModule puncturedPlane.left) (s i)
    rw [Stacks.RelativeProj.nonvanishingLocus_unit_eq_basicOpen]
    exact htop trivial
  let w := IsOpenImmersion.lift (Stacks.ProjectiveFromSections.nvCover s i).ι u.left hrange
  have hw : w ≫ (Stacks.ProjectiveFromSections.nvCover s i).ι = u.left :=
    IsOpenImmersion.lift_fac _ _ _
  have happTop : ∀ x : Γ(puncturedPlane.left, ⊤),
      w.appTop ((Stacks.ProjectiveFromSections.nvCover s i).ι.appTop x) = u.left.appTop x := by
    intro x
    have h := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.Hom.comp_appTop w (Stacks.ProjectiveFromSections.nvCover s i).ι)) x
    rw [hw] at h
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h.symm
  have hchart : ∀ j, w.appTop (Stacks.ProjectiveFromSections.chartRatio s i j) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
        ((puncturedPlaneVector u).val j * ((puncturedPlaneVector u).val i)⁻¹) := by
    intro j
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).1
    rw [Iso.inv_hom_id_apply]
    apply (eq_mul_inv_iff_mul_eq₀ hi).mpr
    set a := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom.comp w.appTop.hom with ha
    change a (Stacks.ProjectiveFromSections.chartRatio s i j) * (puncturedPlaneVector u).val i =
      (puncturedPlaneVector u).val j
    rw [← hh i, ← hh j, ← happTop (s i), ← happTop (s j)]
    change a (Stacks.ProjectiveFromSections.chartRatio s i j) *
        a ((Stacks.ProjectiveFromSections.nvCover s i).ι.appTop (s i)) =
      a ((Stacks.ProjectiveFromSections.nvCover s i).ι.appTop (s j))
    rw [← map_mul, seidelCoordinateRatio s i j]
  exact ⟨w, hw, hchart⟩

/-- The coordinate sections of the punctured plane generate the structure sheaf. -/
theorem puncturedPlane_coord_generates :
    let s : Fin 2 → Γ(puncturedPlane.left, ⊤) := fun i =>
      puncturedPlaneOpen.ι.appTop (AffineSpace.coord S ⟨i⟩)
    Stacks.ProjectiveFromSections.GeneratesStalks
      (L := Stacks.Ample.unitModule puncturedPlane.left) s := by
  intro s
  apply seidelCoordinateGeneration
  intro x
  have h : puncturedPlaneOpen.ι x ∈ puncturedPlaneOpen := x.property
  unfold puncturedPlaneOpen at h
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  refine ⟨i.down, ?_⟩
  change x ∈ puncturedPlaneOpen.toScheme.basicOpen
    (puncturedPlaneOpen.ι.appTop (AffineSpace.coord S i))
  have hh := Scheme.preimage_basicOpen puncturedPlaneOpen.ι (AffineSpace.coord S i)
  exact (show x ∈ puncturedPlaneOpen.ι ⁻¹ᵁ
    (𝔸(ULift.{0} (Fin 2); S)).basicOpen (AffineSpace.coord S i) from hi) |>
    fun hy => Set.mem_of_mem_of_subset hy hh.le

/-- The classifying morphism from the punctured plane sends a point to the projective
point of its coordinates. -/
theorem puncturedPlane_point
    (s : Fin 2 → Γ(Stacks.Ample.unitModule puncturedPlane.left, ⊤))
    (hs : Stacks.ProjectiveFromSections.GeneratesStalks
      (L := Stacks.Ample.unitModule puncturedPlane.left) s)
    (u : ComplexPoint puncturedPlane) (i : Fin 2)
    (hi : (puncturedPlaneVector u).val i ≠ 0)
    (w : (Spec (CommRingCat.of ℂ)) ⟶ (Stacks.ProjectiveFromSections.nvCover s i).toScheme)
    (hw : w ≫ (Stacks.ProjectiveFromSections.nvCover s i).ι = u.left)
    (hchart : ∀ j, w.appTop (Stacks.ProjectiveFromSections.chartRatio s i j) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
        ((puncturedPlaneVector u).val j * ((puncturedPlaneVector u).val i)⁻¹)) :
    u ≫ Over.homMk (Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs
        puncturedPlane.hom : puncturedPlane.left ⟶ (P₁).left)
      (by exact Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst s hs _) =
      vectorToComplexPoint (n := 1) (puncturedPlaneVector u).val
        (puncturedPlaneVector u).property := by
  apply Over.OverMorphism.ext
  change u.left ≫ Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs
      puncturedPlane.hom = _
  rw [show (vectorToComplexPoint (puncturedPlaneVector u).val
      (puncturedPlaneVector u).property).left =
      vectorToProjectiveSpace (puncturedPlaneVector u).val
        (puncturedPlaneVector u).property from rfl]
  apply Limits.pullback.hom_ext
  · have hv1 : vectorToProjectiveSpace (puncturedPlaneVector u).val
        (puncturedPlaneVector u).property ≫
        Limits.pullback.fst (Limits.terminal.from S)
          (Limits.terminal.from (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse 1)) =
        𝟙 S :=
      vectorToProjectiveSpace_toBase _ _
    rw [Category.assoc, Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst, hv1]
    exact u.w
  · have hv2 : vectorToProjectiveSpace (puncturedPlaneVector u).val
        (puncturedPlaneVector u).property ≫
        Limits.pullback.snd (Limits.terminal.from S)
          (Limits.terminal.from (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse 1)) =
        chartIntegralProj (puncturedPlaneVector u).val (puncturedPlaneVector u).property :=
      vectorToProjectiveSpace_toProj _ _
    rw [← hw, hv2]
    simp only [Category.assoc, Stacks.ProjectiveFromSections.toProjectiveSpaceOver_snd,
      Stacks.ProjectiveFromSections.ι_toProjectiveSpaceAtUniverse]
    exact seidelRatioChartPoint i _ _ (Stacks.ProjectiveFromSections.chartRatio_self s i) w _ _
      hi hchart


end HodgeAtoms

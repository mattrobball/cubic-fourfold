module
public import TauCeti.AlgebraicGeometry.NormalCone.Basic

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_point_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_inclusion_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.curve_vertical_proj_inj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.projection
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.reduced_graph
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
import StacksFrontier.AlgebraicGeometry.Variety.RationalPointsHomExt
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothProjectiveVariety

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_flat_iso

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory CategoryTheory.Limits
open AlgebraicGeometry.ComplexProjectiveSpace
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- The projection is smooth and the chosen vector identifies its fibre. -/
theorem seidelFibreCartesianSmooth {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    (v : SeidelVector)
    (f : Y.over ⟶ E.variety.over)
    (hf : ∀ y : ComplexPoint Y.over, Point.map f y = E.points (seidelMk k v y))
    (π : E.variety.over ⟶ P₁)
    (hπ : ∀ z : ComplexPoint E.variety.over,
      Point.map π z = projectivizationToComplexPoint (n := 1)
        (seidelProjection k (ComplexPoint Y.over) (E.points.symm z))) :
    Smooth π.left ∧ IsPullback f.left Y.structureMap π.left (vectorToComplexPoint (n := 1) v.val v.property).left := by
  -- The Seidel variety of the point, with the trivial action.
  letI := pointVarietyAction
  haveI : Subsingleton (ComplexPoint pointVariety.over) :=
    pointVariety_complexPoint_subsingleton
  haveI : ContinuousSMul ℂˣ (ComplexPoint pointVariety.over) := ⟨continuous_snd⟩
  letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X pointVariety.over :=
    pointVarietyModObj
  obtain ⟨E₀⟩ := seidelVariety_nonempty k pointVariety
    (by intro g x; exact Subsingleton.elim _ _)
  obtain ⟨q, hqsm, -, hq⟩ := E.exists_pointProjection E₀
  obtain ⟨d₀, hd₀⟩ := seidelAlgebraicProjection E₀
  haveI : IsIntegral (P₁).left := TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
  haveI : Smooth (P₁).hom :=
    Stacks.AlgebraicGeometry.projectiveSpaceOver.smooth 1 S
  haveI : IsProper (P₁).hom :=
    Stacks.AlgebraicGeometry.isProper_projectiveSpaceOver 1 S
  haveI : IsReduced E.variety.over.left := inferInstanceAs (IsReduced E.variety.scheme)
  haveI : IsReduced E₀.variety.over.left := inferInstanceAs (IsReduced E₀.variety.scheme)
  haveI : IsProper d₀.left := by
    have hprop : IsProper (d₀.left ≫ (P₁).hom) := by
      rw [Over.w]
      infer_instance
    exact IsProper.of_comp d₀.left (P₁).hom
  have hbij : Function.Bijective (Point.map d₀) := by
    constructor
    · intro x₁ x₂ h
      obtain ⟨z₁, rfl⟩ := E₀.points.surjective x₁
      obtain ⟨z₂, rfl⟩ := E₀.points.surjective x₂
      obtain ⟨⟨v₁, y₁⟩, rfl⟩ := Quotient.exists_rep z₁
      obtain ⟨⟨v₂, y₂⟩, rfl⟩ := Quotient.exists_rep z₂
      have hy1 : y₁ = pointVarietyPoint := Subsingleton.elim _ _
      have hy2 : y₂ = pointVarietyPoint := Subsingleton.elim _ _
      subst hy1
      subst hy2
      have h' : Point.map d₀ (E₀.points (seidelMk k v₁ pointVarietyPoint)) =
          Point.map d₀ (E₀.points (seidelMk k v₂ pointVarietyPoint)) := h
      rw [hd₀, hd₀, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
        seidelProjection_mk, seidelProjection_mk] at h'
      obtain ⟨s, hs⟩ := (Projectivization.mk'_eq_mk'_iff ℂ v₁ v₂).mp
        (seidelProjectivizationToComplexPoint_injective h')
      have hmk : seidelMk k v₁ pointVarietyPoint = seidelMk k v₂ pointVarietyPoint :=
        (seidelMk_eq_seidelMk_iff k _).mpr ⟨s, hs, Subsingleton.elim _ _⟩
      exact congrArg E₀.points hmk
    · intro z
      obtain ⟨p, rfl⟩ := surjective_projectivizationToComplexPoint (n := 1) z
      refine Projectivization.ind ?_ p
      intro w hw
      exact ⟨E₀.points (seidelMk k ⟨w, hw⟩ pointVarietyPoint), by
        rw [hd₀, Homeomorph.symm_apply_apply, seidelProjection_mk,
          show Projectivization.mk' ℂ (⟨w, hw⟩ : SeidelVector) =
            Projectivization.mk ℂ w hw from rfl]⟩
  haveI : IsIso d₀.left := isIsoOfProperBijectiveComplexPoints d₀ hbij
  have hπeq : π = q ≫ d₀ := by
    apply Stacks.Varieties.overHom_ext_of_points
    intro z
    obtain ⟨w, rfl⟩ := E.points.surjective z
    obtain ⟨⟨v', y⟩, rfl⟩ := Quotient.exists_rep w
    have h1 : Point.map π (E.points (seidelMk k v' y)) =
        projectivizationToComplexPoint (Projectivization.mk' ℂ v') := by
      rw [hπ, Homeomorph.symm_apply_apply, seidelProjection_mk]
    have h2 : Point.map d₀ (E₀.points (seidelMk k v' pointVarietyPoint)) =
        projectivizationToComplexPoint (Projectivization.mk' ℂ v') := by
      rw [hd₀, Homeomorph.symm_apply_apply, seidelProjection_mk]
    have h3 := hq v' y
    have h4 : (E.points (seidelMk k v' y) ≫ q) ≫ d₀ =
        projectivizationToComplexPoint (Projectivization.mk' ℂ v') := by
      rw [← h3] at h2
      exact h2
    rw [← Category.assoc]
    exact h1.trans h4.symm
  haveI : Smooth q.left := hqsm
  have hπsm : Smooth π.left := by
    have hleft : π.left = q.left ≫ d₀.left :=
      congrArg (fun m : E.variety.over ⟶ P₁ => m.left) hπeq
    rw [hleft]
    infer_instance
  refine ⟨hπsm, ?_⟩
  -- A point of the unit composed with any morphism out of the unit is that morphism.
  have hunit_comp : ∀ (p : (𝟙_ (Over S)) ⟶ (𝟙_ (Over S))) (ε : (𝟙_ (Over S)) ⟶ P₁),
      p ≫ ε = ε := by
    intro p ε
    apply Over.OverMorphism.ext
    have hw : p.left = 𝟙 S := by
      have h := Over.w p
      change p.left ≫ 𝟙 S = 𝟙 S at h
      exact (Category.comp_id _).symm.trans h
    simp only [Over.comp_left]
    rw [hw]
    exact Category.id_comp _
  -- The square commutes on complex points.
  have hcommOver : f ≫ π =
      SemiCartesianMonoidalCategory.toUnit Y.over ≫ (vectorToComplexPoint (n := 1) v.val v.property) := by
    apply Stacks.Varieties.overHom_ext_of_points
    intro y
    have hL : Point.map π (Point.map f y) =
        projectivizationToComplexPoint (Projectivization.mk' ℂ v) := by
      rw [hf, hπ, Homeomorph.symm_apply_apply, seidelProjection_mk]
    have hR : (y ≫ SemiCartesianMonoidalCategory.toUnit Y.over) ≫
          (vectorToComplexPoint (n := 1) v.val v.property) =
        vectorToComplexPoint (n := 1) v.val
          v.property := by
      rw [hunit_comp]
    rw [show Projectivization.mk' ℂ v = Projectivization.mk ℂ v.val v.property from rfl,
      projectivizationToComplexPoint_mk] at hL
    rw [← Category.assoc, ← Category.assoc]
    exact hL.trans hR.symm
  have hcomm : f.left ≫ π.left =
      Y.structureMap ≫ (vectorToComplexPoint (n := 1) v.val v.property).left := by
    have h := congrArg (fun m : Y.over ⟶ P₁ => m.left) hcommOver
    exact h
  -- The lift of `f` to the pullback.
  have hfci : IsClosedImmersion f.left := seidelFibreInclusion_isClosedImmersion E v f hf
  let ℓ : Y.over.left ⟶ pullback π.left (vectorToComplexPoint (n := 1) v.val v.property).left :=
    pullback.lift f.left Y.structureMap hcomm
  have hℓfst : ℓ ≫ pullback.fst π.left (vectorToComplexPoint (n := 1) v.val v.property).left = f.left :=
    pullback.lift_fst _ _ _
  have hℓsnd : ℓ ≫ pullback.snd π.left (vectorToComplexPoint (n := 1) v.val v.property).left =
      Y.structureMap := pullback.lift_snd _ _ _
  have hℓci : IsClosedImmersion ℓ := by
    haveI : IsClosedImmersion
        (ℓ ≫ pullback.fst π.left (vectorToComplexPoint (n := 1) v.val v.property).left) := by
      rw [hℓfst]
      exact hfci
    exact IsClosedImmersion.of_comp_isClosedImmersion ℓ
      (pullback.fst π.left (vectorToComplexPoint (n := 1) v.val v.property).left)
  -- The pullback as an object over `S`, and the lift as a morphism over `S`.
  let R : Over S :=
    Over.mk (pullback.fst π.left (vectorToComplexPoint (n := 1) v.val v.property).left ≫ E.variety.over.hom)
  let fst' : R ⟶ E.variety.over :=
    Over.homMk (pullback.fst π.left (vectorToComplexPoint (n := 1) v.val v.property).left) rfl
  let snd' : R ⟶ 𝟙_ (Over S) :=
    Over.homMk (pullback.snd π.left (vectorToComplexPoint (n := 1) v.val v.property).left) (by
      show pullback.snd π.left (vectorToComplexPoint (n := 1) v.val v.property).left ≫ (𝟙_ (Over S)).hom =
        pullback.fst π.left (vectorToComplexPoint (n := 1) v.val v.property).left ≫ E.variety.over.hom
      have h1 := Over.w π
      have h2 := Over.w (vectorToComplexPoint (n := 1) v.val v.property)
      rw [← h1, ← Category.assoc, pullback.condition, Category.assoc, h2]; rfl)
  let ℓ' : Y.over ⟶ R := Over.homMk ℓ (by
    show ℓ ≫ (pullback.fst π.left (vectorToComplexPoint (n := 1) v.val v.property).left ≫
      E.variety.over.hom) = Y.over.hom
    rw [← Category.assoc, hℓfst]
    exact Over.w f)
  have hℓ'left : ℓ'.left = ℓ := rfl
  -- The lift is surjective on complex points.
  have hsurjPt : Function.Surjective (Point.map ℓ') := by
    intro x
    obtain ⟨z, hz⟩ := E.points.surjective (x ≫ fst')
    obtain ⟨⟨wv, y₀⟩, hz2⟩ := Quotient.exists_rep z
    rw [← hz2] at hz
    have hz' : E.points (seidelMk k wv y₀) = x ≫ fst' := hz
    have hfs : fst' ≫ π = snd' ≫ (vectorToComplexPoint (n := 1) v.val v.property) := by
      apply Over.OverMorphism.ext
      simp only [Over.comp_left]
      exact pullback.condition
    have hcond : (x ≫ fst') ≫ π =
        (x ≫ snd') ≫ (vectorToComplexPoint (n := 1) v.val v.property) := by
      rw [Category.assoc, Category.assoc, hfs]
    have hpt : projectivizationToComplexPoint (n := 1) (Projectivization.mk' ℂ wv) =
        vectorToComplexPoint (n := 1) v.val
          v.property := by
      have h1 : Point.map π (x ≫ fst') =
          projectivizationToComplexPoint (Projectivization.mk' ℂ wv) := by
        rw [← hz', hπ, Homeomorph.symm_apply_apply, seidelProjection_mk]
      have h2 : (x ≫ snd') ≫ (vectorToComplexPoint (n := 1) v.val v.property) =
          vectorToComplexPoint (n := 1) v.val
            v.property := by
        rw [hunit_comp]
      exact h1.symm.trans (hcond.trans h2)
    rw [show Projectivization.mk' ℂ wv =
        Projectivization.mk ℂ wv.val wv.property from rfl,
      ← projectivizationToComplexPoint_mk] at hpt
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ wv.val v.val
      wv.property v.property).mp
        (seidelProjectivizationToComplexPoint_injective hpt)
    have hvw : wv = a • v := by
      apply Subtype.ext
      funext j
      rw [seidelVector_smul_val]
      exact (congrFun ha j).symm
    refine ⟨(a⁻¹ ^ k : ℂˣ) • y₀, ?_⟩
    show ((a⁻¹ ^ k : ℂˣ) • y₀) ≫ ℓ' = x
    apply Over.OverMorphism.ext
    simp only [Over.comp_left]
    rw [hℓ'left]
    apply pullback.hom_ext
    · rw [Category.assoc, hℓfst]
      have hOverEq : ((a⁻¹ ^ k : ℂˣ) • y₀) ≫ f = x ≫ fst' := by
        have hmk : seidelMk k v ((a⁻¹ ^ k : ℂˣ) • y₀) = seidelMk k wv y₀ := by
          apply (seidelMk_eq_seidelMk_iff k _).mpr
          refine ⟨a⁻¹, ?_, rfl⟩
          rw [hvw]
          exact inv_smul_smul a v
        have h1 : Point.map f ((a⁻¹ ^ k : ℂˣ) • y₀) = x ≫ fst' := by
          rw [hf, hmk]
          exact hz'
        exact h1
      have hc := congrArg (fun m : ComplexPoint E.variety.over => m.left) hOverEq
      simp only [Over.comp_left] at hc
      exact hc
    · rw [Category.assoc, hℓsnd]
      have hyw := Over.w (((a⁻¹ ^ k : ℂˣ) • y₀) : ComplexPoint Y.over)
      have hxw := Over.w (x ≫ snd')
      simp only [Over.comp_left] at hxw
      change (x.left ≫ pullback.snd π.left (vectorToComplexPoint (n := 1) v.val v.property).left) ≫
        𝟙 S = 𝟙 S at hxw
      change (((a⁻¹ ^ k : ℂˣ) • y₀).left) ≫ Y.structureMap = 𝟙 S at hyw
      have hxw' : x.left ≫ pullback.snd π.left (vectorToComplexPoint (n := 1) v.val v.property).left =
          𝟙 S := (Category.comp_id _).symm.trans hxw
      exact hyw.trans hxw'.symm
  -- Hence the lift is surjective, and an isomorphism onto the reduced pullback.
  haveI : IsClosedImmersion ℓ'.left := hℓci
  haveI : IsProper ℓ'.left := inferInstance
  haveI : LocallyOfFiniteType R.hom := by
    haveI : Smooth π.left := hπsm
    have heq : R.hom = pullback.snd π.left (vectorToComplexPoint (n := 1) v.val v.property).left := by
      have h := Over.w snd'
      have h' : pullback.snd π.left (vectorToComplexPoint (n := 1) v.val v.property).left ≫ 𝟙 S =
          R.hom := h
      exact h'.symm.trans (Category.comp_id _)
    rw [heq]
    infer_instance
  haveI : Surjective ℓ'.left := seidelComplexPointSurjective ℓ' hsurjPt
  haveI : IsReduced R.left := by
    haveI : Smooth π.left := hπsm
    haveI : IsReduced (Over.mk (𝟙 S)).left := inferInstanceAs (IsReduced S)
    exact AlgebraicGeometry.Scheme.Hom.isReduced_of_smooth
      (pullback.snd π.left (vectorToComplexPoint (n := 1) v.val v.property).left)
  haveI : IsIso ℓ := AlgebraicGeometry.isIso_of_isClosedImmersion_of_surjective ℓ'.left
  exact IsPullback.of_iso_pullback ⟨hcomm⟩ (asIso ℓ) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)

/-- Any chosen vector identifies the corresponding fibre. -/
theorem seidelFibreCartesian {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    (v : SeidelVector)
    (f : Y.over ⟶ E.variety.over)
    (hf : ∀ y : ComplexPoint Y.over, Point.map f y = E.points (seidelMk k v y))
    (π : E.variety.over ⟶ P₁)
    (hπ : ∀ z : ComplexPoint E.variety.over,
      Point.map π z = projectivizationToComplexPoint (n := 1)
        (seidelProjection k (ComplexPoint Y.over) (E.points.symm z))) :
    IsPullback f.left Y.structureMap π.left (vectorToComplexPoint (n := 1) v.val v.property).left :=
  (seidelFibreCartesianSmooth E v f hf π hπ).2

/-- The square formed by a fibre inclusion of a Seidel variety, the structure morphism,
the Seidel projection to the projective line and the coordinate endpoint is cartesian:
the fibre over the endpoint `i` is the given fibre inclusion. -/
@[blueprint "HodgeAtoms.seidelEndCartesian"]
theorem seidelEndCartesian {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    (v : SeidelVector) (i : Fin 2) (hi : v.val = Pi.single i 1)
    (f : Y.over ⟶ E.variety.over)
    (hf : ∀ y : ComplexPoint Y.over, Point.map f y = E.points (seidelMk k v y))
    (π : E.variety.over ⟶ P₁)
    (hπ : ∀ z : ComplexPoint E.variety.over,
      Point.map π z = projectivizationToComplexPoint (n := 1)
        (seidelProjection k (ComplexPoint Y.over) (E.points.symm z))) :
    IsPullback f.left Y.structureMap π.left (scalingActionEndpoint (B := S) i).left := by
  have h : scalingActionEndpoint (B := S) i =
      vectorToComplexPoint (n := 1) v.val v.property := by
    rw [scalingActionEndpoint_eq_vector]
    congr 1
    exact hi.symm
  rw [h]
  exact seidelFibreCartesian E v f hf π hπ

open Scheme.Modules in
/-- A generator of the base endpoint conormal gives a trivialization
of the fibre conormal along every fixed family. -/
theorem seidelEndBaseFrame {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    (v : SeidelVector) (i : Fin 2) (hi : v.val = Pi.single i 1)
    (f : Y.over ⟶ E.variety.over) [IsClosedImmersion f.left]
    (hf : ∀ y : ComplexPoint Y.over, Point.map f y = E.points (seidelMk k v y))
    (π : E.variety.over ⟶ P₁)
    (hπ : ∀ z : ComplexPoint E.variety.over,
      Point.map π z = projectivizationToComplexPoint (n := 1)
        (seidelProjection k (ComplexPoint Y.over) (E.points.symm z)))
    (F : Scheme.{0}) (s : F ⟶ Y.scheme)
    [IsClosedImmersion (scalingActionEndpoint (B := S) i).left]
    (e : 𝟙_ (S).Modules ≅ (scalingActionEndpoint (B := S) i).left.conormal.obj) :
    Nonempty (𝟙_ F.Modules ≅ (Scheme.Modules.pullback s).obj f.left.conormal.obj) := by
  have h : Smooth π.left := (seidelFibreCartesianSmooth E v f hf π hπ).1
  have sq := seidelEndCartesian E v i hi f hf π hπ
  have := conormalSquareFlatIso sq
  let j := (pullbackObjUnitIso Y.structureMap).symm ≪≫
    (Scheme.Modules.pullback Y.structureMap).mapIso e ≪≫ asIso (Stack.conormalSquareMap sq.w)
  exact ⟨(pullbackObjUnitIso s).symm ≪≫ (Scheme.Modules.pullback s).mapIso j⟩

end HodgeAtoms

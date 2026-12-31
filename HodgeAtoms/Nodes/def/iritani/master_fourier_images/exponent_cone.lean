module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.fixed_component_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.exceptional_cone_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.cone_finite

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- Every effective numerical curve class `e` on `X`, viewed at exponent
`(e, 0)` in the master lattice, lies in the effective monoid `QW`: it is the
coordinate of its pushforward along the infinity fixed component of the
degeneration blowup. -/
theorem fourierInputMemQW_of_effective
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    ∀ e : effectiveNumericalCurveClasses X.structureMap, (e.val, (0 : Fin 3 → ℤ)) ∈ QW := by
  classical
  let XP1 : Over S := X.over ⊗ Pline
  have : IsProper (fst X.over Pline).left := by
    change IsProper (pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S))
    infer_instance
  have : IsProper XP1.hom := by
    rw [← Over.w (fst X.over Pline)]
    infer_instance
  have : IsProper C[X.over,I].blowUpπ := by
    have := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let Wover : Over S := Over.mk (C[X.over,I].blowUpπ ≫ XP1.hom)
  have hWover : IsProper Wover.hom := inferInstanceAs (IsProper (C[X.over,I].blowUpπ ≫ XP1.hom))
  let infW : X.over ⟶ Wover :=
    Over.homMk (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)) (by
      change (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)) ≫
        C[X.over,I].blowUpπ ≫ (X.over ⊗ Pline).hom = X.over.hom
      rw [Category.assoc, ← Category.assoc (eqToHom _), ← masterBlowupBlowdown_left, ← masterBlowup_hom]
      exact Over.w g.infinityComponent)
  have : IsProper infW.left := by
    have : IsProper (infW.left ≫ Wover.hom) := by
      rw [show infW.left ≫ Wover.hom = X.over.hom from Over.w infW]
      infer_instance
    exact IsProper.of_comp infW.left Wover.hom
  obtain ⟨hcX, -⟩ := kirwanFixedComponentCoordinates X.over I r hr codimension _ g
  refine fun e => ?_
  rw [← hcX e.val]
  exact ⟨_, SourceMapInjective.properPushforward_mem_effective infW.left (Over.w infW) e.property, rfl⟩

/-- The source Novikov exponent `(d, 0)` of an effective curve class on `X`
lies in the first chamber cone `CX`, since it lies in `QW`. -/
theorem fourierInputExponentX_mem
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let CX := lat.2.1.2.1
    let ex := masterFourierNovikovExponents X I r hr codimension g
    ∀ d : effectiveNumericalCurveClasses X.structureMap, ex.1 d ∈ CX := by
  refine fun d => ?_
  have hQW : (d.val, (0 : Fin 3 → ℤ)) ∈
      (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 :=
    fourierInputMemQW_of_effective X I r hr codimension g d
  have hCX : (d.val, (0 : Fin 3 → ℤ)) ∈
      (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1 := by
    rw [fourierInputCX_eq X I r hr codimension g]
    exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_left hQW)
  rw [masterFourierNovikovExponents_fst_apply X I r hr codimension g d]
  exact hCX

/-- The first component of the center Novikov exponent of an effective curve
class on the center lies in `QW`: it is `(ι_*d, 0)` for the pushforward of `d`
to `X`, which lies in `QW` by the infinity fixed component. -/
theorem fourierInputExponentZ_fst_mem
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let Z := (masterCenterNormalData X I r hr codimension).1
    let ex := masterFourierNovikovExponents X I r hr codimension g
    ∀ d : effectiveNumericalCurveClasses Z.structureMap, (ex.2.2 d).1 ∈ QW := by
  refine fun d => ?_
  exact (congrArg (· ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1)
    (masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d)).mpr
    (fourierInputMemQW_of_effective X I r hr codimension g _)

/-- The blowup Novikov exponent of an effective curve class on the blowup lies
in the second chamber cone `Ct`. -/
theorem fourierInputExponentT_mem
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let Ct := lat.2.1.2.2
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let ex := masterFourierNovikovExponents X I r hr codimension g
    ∀ d : effectiveNumericalCurveClasses Xt.structureMap, ex.2.1 d ∈ Ct := by
  classical
  refine fun d => ?_
  have : IsProper I.blowUpπ := by
    have := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  have : IsProper Bl[X.over,I].hom := inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
  let XP1 : Over S := X.over ⊗ Pline
  have : IsProper (fst X.over Pline).left := by
    change IsProper (pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S))
    infer_instance
  have : IsProper XP1.hom := by
    rw [← Over.w (fst X.over Pline)]
    infer_instance
  have : IsProper C[X.over,I].blowUpπ := by
    have := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let Wover : Over S := Over.mk (C[X.over,I].blowUpπ ≫ XP1.hom)
  have hWover : IsProper Wover.hom := inferInstanceAs (IsProper (C[X.over,I].blowUpπ ≫ XP1.hom))
  let infW : X.over ⟶ Wover :=
    Over.homMk (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)) (by
      change (g.infinityComponent.left ≫ eqToHom (masterBlowup_left X.over I)) ≫
        C[X.over,I].blowUpπ ≫ (X.over ⊗ Pline).hom = X.over.hom
      rw [Category.assoc, ← Category.assoc (eqToHom _), ← masterBlowupBlowdown_left, ← masterBlowup_hom]
      exact Over.w g.infinityComponent)
  let spW : Bl[X.over,I] ⟶ Wover :=
    Over.homMk (g.special.left ≫ eqToHom (masterBlowup_left X.over I)) (by
      change (g.special.left ≫ eqToHom (masterBlowup_left X.over I)) ≫
        C[X.over,I].blowUpπ ≫ (X.over ⊗ Pline).hom = Bl[X.over,I].hom
      rw [Category.assoc, ← Category.assoc (eqToHom _), ← masterBlowupBlowdown_left, ← masterBlowup_hom]
      exact Over.w g.special)
  have : IsProper infW.left := by
    have : IsProper (infW.left ≫ Wover.hom) := by
      rw [show infW.left ≫ Wover.hom = X.over.hom from Over.w infW]
      infer_instance
    exact IsProper.of_comp infW.left Wover.hom
  have : IsProper spW.left := by
    have : IsProper (spW.left ≫ Wover.hom) := by
      rw [show spW.left ≫ Wover.hom = Bl[X.over,I].hom from Over.w spW]
      infer_instance
    exact IsProper.of_comp spW.left Wover.hom
  let phiPush := HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.properNumericalCurvePushforward
    I.blowUpπ (rfl : I.blowUpπ ≫ X.over.hom = Bl[X.over,I].hom)
  let excDegree := degreeOnNumericalQuotient Bl[X.over,I].hom g.ordinaryCartier.toInvertibleSheaf.dual
  obtain ⟨hcX, hcXt⟩ := kirwanFixedComponentCoordinates X.over I r hr codimension _ g
  obtain ⟨jXt, hjXt, -, -, -, hjXt_mem⟩ := exceptionalConeCoordinates
    (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 phiPush excDegree
  have hex_eq : (masterFourierNovikovExponents X I r hr codimension g).2.1 d = jXt d.val :=
    (masterFourierNovikovExponents_blowup_apply X I r hr codimension g d).trans (hjXt d.val).symm
  rw [hex_eq, fourierInputCt_eq X I r hr codimension g]
  refine hjXt_mem d.val ⟨fun _ => ?_, fun _ => ?_⟩
  · rw [← hcXt d.val]
    exact ⟨_, SourceMapInjective.properPushforward_mem_effective spW.left (Over.w spW) d.property, rfl⟩
  · rw [← hcX (phiPush d.val)]
    exact ⟨_, SourceMapInjective.properPushforward_mem_effective infW.left (Over.w infW)
      (SourceMapInjective.properPushforward_mem_effective I.blowUpπ rfl d.property), rfl⟩

end HodgeAtoms

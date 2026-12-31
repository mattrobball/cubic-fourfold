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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_projlin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_target
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.act_minus_one_chart
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component.api

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import HodgeAtoms.Nodes.def.iritani.seidel_space.space.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.coordinates

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open AlgebraicGeometry.ComplexProjectiveSpace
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
attribute [local instance high] SubMulAction.mulAction

theorem masterTwoWeightSeparation (j : Fin 3) :
    letI := masterTargetMulAction g
    let Y := W[X, I]
    ∀ p q : ComplexPoint Fc[g, j].1,
    let x : ComplexPoint Y.over := p ≫ Fc[g, j].2
    let y : ComplexPoint Y.over := q ≫ Fc[g, j].2
    ∀ w : ComplexPoint Y.over, w ≠ x →
      ∃ (d : ℕ) (emb : Y.over ⟶ Over.mk (ProjectiveSpace.toBase (Fin (d+1)) S))
        (b : Fin (d+1) → ℤ) (u : ComplexPoint Y.over → CoordinateSpace d)
        (hu : ∀ z, u z ≠ 0),
        (∀ z, Point.map emb z = vectorToComplexPoint (n := d) (u z) (hu z)) ∧
        (∀ (t : ℂˣ) z, ∃ a : ℂˣ, ∀ i,
          u (t • z) i = (a : ℂ) * ((t ^ b i : ℂˣ) : ℂ) * u z i) ∧
        (∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧
        (∀ i, b i ≠ 0 → u x i = 0 ∧ u y i = 0) ∧
        u w 0 ≠ 0 ∧ u x 0 = 0 := by
  intro Yw p q x y w hw
  let := masterTargetMulAction g
  set projX : (masterEquivariantTarget X I).over ⟶ X.over :=
    masterBlowupBlowdown X.over I ≫ CartesianMonoidalCategory.fst X.over P₁ with hprojXdef
  have hprojX : ∀ (t : ℂˣ) (z : ComplexPoint (masterEquivariantTarget X I).over),
      Point.map projX (t • z) = Point.map projX z := by
    intro t z
    let : ModObj (Grp.X T) (X.over ⊗ P₁) :=
      projectiveLineScalingProductAction X.over (projectiveLineChartAction (k := ℂ) (index := Fin 1))
    let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint (X.over ⊗ P₁)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    have hbd : Point.map (masterBlowupBlowdown X.over I) (t • z) =
        (ClosedPointAction.pointsEquiv.symm t) • Point.map (masterBlowupBlowdown X.over I) z := by
      let : ModObj (Grp.X T) (masterBlowup X.over I) := g.action
      have : IsModHom (Grp.X T) (masterBlowupBlowdown X.over I) := g.blowdown_equivariant
      exact CategoryTheory.IsModHom.map_smul _ _ _
    have hfst : ∀ q : ComplexPoint (X.over ⊗ P₁),
        ((ClosedPointAction.pointsEquiv.symm t) • q) ≫ CartesianMonoidalCategory.fst X.over P₁ =
          q ≫ CartesianMonoidalCategory.fst X.over P₁ := by
      intro q
      show (CartesianMonoidalCategory.lift (ClosedPointAction.pointsEquiv.symm t) q ≫
          projectiveLineScalingProductMorphism X.over
            (projectiveLineChartAction (k := ℂ) (index := Fin 1))) ≫
          CartesianMonoidalCategory.fst X.over P₁ = _
      rw [Category.assoc, projectiveLineScalingProductMorphism_fst, ← Category.assoc,
        CartesianMonoidalCategory.lift_snd]
    calc Point.map projX (t • z) =
        Point.map (CartesianMonoidalCategory.fst X.over P₁)
          (Point.map (masterBlowupBlowdown X.over I) (t • z)) := rfl
      _ = Point.map (CartesianMonoidalCategory.fst X.over P₁)
          ((ClosedPointAction.pointsEquiv.symm t) • Point.map (masterBlowupBlowdown X.over I) z) := by
          rw [hbd]
      _ = Point.map (CartesianMonoidalCategory.fst X.over P₁)
          (Point.map (masterBlowupBlowdown X.over I) z) := hfst _
      _ = Point.map projX z := rfl
  obtain ⟨dX, embX, uX, huX, hembX, hinjX⟩ : ∃ (dX : ℕ)
      (embX : X.over ⟶ Over.mk (ProjectiveSpace.toBase (Fin (dX + 1)) S))
      (uX : ComplexPoint X.over → CoordinateSpace dX) (huX : ∀ z, uX z ≠ 0),
      (∀ z, Point.map embX z = vectorToComplexPoint (uX z) (huX z)) ∧
      (∀ z₁ z₂ : ComplexPoint X.over,
        Point.map embX z₁ = Point.map embX z₂ → z₁ = z₂) := by
    obtain ⟨Pres⟩ := X.projective.nonempty_presentation
    let : IsClosedImmersion Pres.immersion := Pres.isClosedImmersion
    set embX : X.over ⟶ Over.mk (ProjectiveSpace.toBase (Fin (Pres.ambientDimension + 1)) S) :=
      Over.homMk Pres.immersion Pres.immersion_toBase with hembX
    have hex : ∀ z, ∃ (v : CoordinateSpace Pres.ambientDimension) (hv : v ≠ 0),
        vectorToComplexPoint v hv = Point.map embX z :=
      fun z => masterTwoWeight_exists_lift _
    choose uX huX hux using hex
    have : Mono embX := Over.mono_of_mono_left embX
    exact ⟨Pres.ambientDimension, embX, uX, huX, fun z => (hux z).symm,
      fun z₁ z₂ h => (cancel_mono embX).mp h⟩
  set projP : (masterEquivariantTarget X I).over ⟶ P₁ :=
    masterBlowupBlowdown X.over I ≫ CartesianMonoidalCategory.snd X.over P₁ with hprojPdef
  have hexP : ∀ z, ∃ (v : CoordinateSpace 1) (hv : v ≠ 0),
      vectorToComplexPoint v hv = Point.map projP z :=
    fun z => masterTwoWeight_exists_lift _
  choose uP huP hup using hexP
  have hembP : ∀ z, Point.map projP z = vectorToComplexPoint (uP z) (huP z) :=
    fun z => (hup z).symm
  have hequivP : ∀ (t : ℂˣ) (z : ComplexPoint (masterEquivariantTarget X I).over),
      ∃ a : ℂˣ, ∀ i, uP (t • z) i =
        (a : ℂ) * ((t ^ ((i.val : ℤ)) : ℂˣ) : ℂ) * uP z i := by
    intro t z
    let : ModObj (Grp.X T) P₁ := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint P₁) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    let : MulAction ℂˣ (ComplexPoint P₁) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    let : ModObj (Grp.X T) (X.over ⊗ P₁) :=
      projectiveLineScalingProductAction X.over (projectiveLineChartAction (k := ℂ) (index := Fin 1))
    let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint (X.over ⊗ P₁)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    set ε0 : ComplexPoint P₁ := scalingActionEndpoint (B := S) (1 : Fin 2) with hε0
    have hfix : ∀ t : ℂˣ, t • ε0 = ε0 := by
      intro t
      set pt := ClosedPointAction.pointsEquiv.symm t with hpt
      set ε : ComplexPoint P₁ := ε0 with hε
      have hlift : CartesianMonoidalCategory.lift pt ε =
          (MonoidalCategory.leftUnitor (𝟙_ (Over S))).inv ≫
            MonoidalCategory.tensorHom pt ε := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_snd]
      have htens : MonoidalCategory.tensorHom pt ε =
          MonoidalCategory.tensorHom pt (𝟙 (𝟙_ (Over S))) ≫
            MonoidalCategory.whiskerLeft (Grp.X T) ε := by
        show MonoidalCategory.tensorHom pt ε =
          MonoidalCategory.tensorHom pt (𝟙 (𝟙_ (Over S))) ≫
            MonoidalCategory.tensorHom (𝟙 (Grp.X T)) ε
        rw [MonoidalCategory.tensorHom_comp_tensorHom]
        simp
      have h1 : ((MonoidalCategory.leftUnitor (𝟙_ (Over S))).inv ≫
            MonoidalCategory.tensorHom pt (𝟙 (𝟙_ (Over S)))) ≫
            CartesianMonoidalCategory.snd (Grp.X T) (𝟙_ (Over S)) = 𝟙 (𝟙_ (Over S)) :=
        Subsingleton.elim _ _
      show t • ε = ε
      show pt • ε = ε
      calc pt • ε = CartesianMonoidalCategory.lift pt ε ≫
            projectiveLineScalingMorphism (k := ℂ) (index := Fin 1) := by
            rw [Hom.smul_def]
            rfl
        _ = ((MonoidalCategory.leftUnitor (𝟙_ (Over S))).inv ≫
            MonoidalCategory.tensorHom pt (𝟙 (𝟙_ (Over S))) ≫
            MonoidalCategory.whiskerLeft (Grp.X T) ε) ≫
            projectiveLineScalingMorphism (k := ℂ) (index := Fin 1) := by
            rw [hlift, htens]
        _ = (MonoidalCategory.leftUnitor (𝟙_ (Over S))).inv ≫
            MonoidalCategory.tensorHom pt (𝟙 (𝟙_ (Over S))) ≫
            (CartesianMonoidalCategory.snd (Grp.X T) (𝟙_ (Over S)) ≫ ε) := by
            rw [Category.assoc, Category.assoc, scalingActionEndpoint_fixed]
        _ = ε := by rw [← Category.assoc, ← Category.assoc, h1, Category.id_comp]
    have hbd : Point.map (masterBlowupBlowdown X.over I) (t • z) =
        (ClosedPointAction.pointsEquiv.symm t) •
          Point.map (masterBlowupBlowdown X.over I) z := by
      let : ModObj (Grp.X T) (masterBlowup X.over I) := g.action
      have : IsModHom (Grp.X T) (masterBlowupBlowdown X.over I) := g.blowdown_equivariant
      exact CategoryTheory.IsModHom.map_smul _ _ _
    have hsnd : Point.map projP (t • z) =
        (ClosedPointAction.pointsEquiv.symm t) • Point.map projP z := by
      have : IsModHom (Grp.X T) (CartesianMonoidalCategory.snd X.over P₁) :=
        snd_isModHom X.over
      calc Point.map projP (t • z) =
          Point.map (CartesianMonoidalCategory.snd X.over P₁)
            (Point.map (masterBlowupBlowdown X.over I) (t • z)) := rfl
        _ = Point.map (CartesianMonoidalCategory.snd X.over P₁)
            ((ClosedPointAction.pointsEquiv.symm t) •
              Point.map (masterBlowupBlowdown X.over I) z) := by rw [hbd]
        _ = (ClosedPointAction.pointsEquiv.symm t) •
            Point.map (CartesianMonoidalCategory.snd X.over P₁)
              (Point.map (masterBlowupBlowdown X.over I) z) :=
          CategoryTheory.IsModHom.map_smul _ _ _
        _ = (ClosedPointAction.pointsEquiv.symm t) • Point.map projP z := rfl
    have hv' : (![uP z 0, (t : ℂ) * uP z 1] : Fin 2 → ℂ) ≠ 0 := by
      intro h
      apply huP z
      funext j
      fin_cases j
      · have h0 := congrFun h 0
        simpa using h0
      · have h1 := congrFun h 1
        simp only [Matrix.cons_val_one, Matrix.head_cons, Pi.zero_apply] at h1
        exact (mul_eq_zero.mp h1).resolve_left t.ne_zero
    have hvec : (ClosedPointAction.pointsEquiv.symm t) •
          vectorToComplexPoint (uP z) (huP z) =
        vectorToComplexPoint (![uP z 0, (t : ℂ) * uP z 1] : Fin 2 → ℂ) hv' :=
      projectiveLineChartAction_vector hfix t (uP z) (huP z) hv'
    have hpt_eq : vectorToComplexPoint (uP (t • z)) (huP (t • z)) =
        vectorToComplexPoint (![uP z 0, (t : ℂ) * uP z 1] : Fin 2 → ℂ) hv' := by
      rw [hup (t • z), hsnd, ← hup z]
      exact hvec
    obtain ⟨c, hc, hc'⟩ :=
      masterTwoWeight_exists_smul_eq_of_vectorToComplexPoint_eq hv' (huP (t • z)) hpt_eq.symm
    refine ⟨Units.mk0 c hc, fun i => ?_⟩
    fin_cases i
    · show uP (t • z) 0 =
        ((Units.mk0 c hc : ℂˣ) : ℂ) * ((t ^ (((0 : Fin 2).val : ℤ)) : ℂˣ) : ℂ) * uP z 0
      have h0 := congrFun hc' 0
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
      rw [h0]
      simp
    · show uP (t • z) 1 =
        ((Units.mk0 c hc : ℂˣ) : ℂ) * ((t ^ (((1 : Fin 2).val : ℤ)) : ℂˣ) : ℂ) * uP z 1
      have h1 := congrFun hc' 1
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.head_cons] at h1
      rw [h1]
      simp [Units.val_mk0]
      ring
  have hendpoint : ∀ (z : ComplexPoint (masterEquivariantTarget X I).over) (i : Fin 2),
      (Point.map projP z = scalingActionEndpoint (B := S) i) ↔
        (uP z i.rev = 0 ∧ uP z i ≠ 0) := by
    intro z i
    rw [scalingActionEndpoint_eq_vector, hembP z]
    have hrevne : i.rev ≠ i := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.rev, Fin.val_mk] at hv
      have hi2 := i.isLt
      omega
    constructor
    · intro h
      obtain ⟨c, hc, hc'⟩ :=
        masterTwoWeight_exists_smul_eq_of_vectorToComplexPoint_eq (huP z)
          (Pi.single_ne_zero_iff.mpr one_ne_zero) h
      refine ⟨?_, ?_⟩
      · have h1 := congrFun hc' i.rev
        simp only [Pi.single_apply, hrevne, ↓reduceIte, Pi.smul_apply,
          smul_eq_mul] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left hc
      · intro hi0
        have h0 := congrFun hc' i
        simp only [Pi.single_apply, if_true, Pi.smul_apply, smul_eq_mul, hi0,
          mul_zero] at h0
        exact one_ne_zero h0
    · rintro ⟨h1, hi0⟩
      have hEq : uP z = (uP z i) • Pi.single i (1 : ℂ) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [Pi.single_apply, smul_eq_mul]
        · have hjr : j = i.rev := by
            apply Fin.ext
            have hji : j.val ≠ i.val := fun hv => hj (Fin.ext hv)
            have hj2 := j.isLt
            have hi2 := i.isLt
            simp only [Fin.rev, Fin.val_mk]
            omega
          simp [hjr, hj, h1, hrevne, Pi.single_apply, smul_eq_mul]
      refine (vectorToComplexPoint.congr_simp _ _ hEq _).trans ?_
      exact vectorToComplexPoint_smul _ _ _ hi0
  have hcompP : (j = 0 →
        Point.map projP x = scalingActionEndpoint (B := S) 1 ∧
        Point.map projP y = scalingActionEndpoint (B := S) 1) ∧
      (j ≠ 0 →
        Point.map projP x = scalingActionEndpoint (B := S) 0 ∧
        Point.map projP y = scalingActionEndpoint (B := S) 0) := by
    have keyX : ∀ s : Σ Y : Over S, Y ⟶ masterBlowup X.over I,
        s = ⟨X.over, g.infinityComponent⟩ → ∀ p : ComplexPoint s.1,
        Point.map (masterBlowupBlowdown X.over I ≫ CartesianMonoidalCategory.snd X.over P₁)
          (p ≫ s.2) = scalingActionEndpoint (B := S) 1 := by
      intro s hs p
      cases hs
      show (p ≫ g.infinityComponent) ≫
          (masterBlowupBlowdown X.over I ≫ CartesianMonoidalCategory.snd X.over P₁) = _
      rw [← Category.assoc (p ≫ g.infinityComponent) (masterBlowupBlowdown X.over I)
          (CartesianMonoidalCategory.snd X.over P₁),
        Category.assoc p g.infinityComponent (masterBlowupBlowdown X.over I), g.infinity_over,
        Category.assoc p _ (CartesianMonoidalCategory.snd X.over P₁),
        CartesianMonoidalCategory.lift_snd, ← Category.assoc,
        show p ≫ CartesianMonoidalCategory.toUnit X.over = 𝟙 _ from Subsingleton.elim _ _,
        Category.id_comp]
    have keyZ : ∀ s : Σ Y : Over S, Y ⟶ masterBlowup X.over I,
        s = ⟨Over.mk (I.subschemeι ≫ X.over.hom), g.centerComponent⟩ → ∀ p : ComplexPoint s.1,
        Point.map (masterBlowupBlowdown X.over I ≫ CartesianMonoidalCategory.snd X.over P₁)
          (p ≫ s.2) = scalingActionEndpoint (B := S) 0 := by
      intro s hs p
      cases hs
      change ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)) at p
      apply Over.OverMorphism.ext
      show ((p ≫ g.centerComponent) ≫
          (masterBlowupBlowdown X.over I ≫ CartesianMonoidalCategory.snd X.over P₁)).left = _
      rw [Over.comp_left, Over.comp_left, Over.comp_left,
        Category.assoc p.left g.centerComponent.left _,
        ← Category.assoc g.centerComponent.left (masterBlowupBlowdown X.over I).left
          (CartesianMonoidalCategory.snd X.over P₁).left,
        g.center_over, ← Category.assoc p.left _ (CartesianMonoidalCategory.snd X.over P₁).left,
        ← Category.assoc p.left I.subschemeι _,
        Category.assoc _ _ (CartesianMonoidalCategory.snd X.over P₁).left,
        ← Over.comp_left, CartesianMonoidalCategory.lift_snd, Over.comp_left,
        ← Category.assoc _ (CartesianMonoidalCategory.toUnit X.over).left _]
      have hterm : p.left ≫ I.subschemeι ≫
            (CartesianMonoidalCategory.toUnit X.over).left = 𝟙 S := by
        have h : CategoryTheory.CategoryStruct.comp
              (CategoryTheory.CategoryStruct.comp p (Over.homMk I.subschemeι rfl :
              Over.mk (I.subschemeι ≫ X.over.hom) ⟶ X.over))
              (CartesianMonoidalCategory.toUnit X.over) =
            𝟙 (𝟙_ (Over S)) :=
          Subsingleton.elim _ _
        have h2 := congrArg Over.Hom.left h
        simp only [Over.comp_left] at h2
        rw [← Category.assoc]
        exact h2
      rw [Category.assoc p.left I.subschemeι (CartesianMonoidalCategory.toUnit X.over).left,
        hterm]
      exact Category.id_comp _
    have keyXt : ∀ s : Σ Y : Over S, Y ⟶ masterBlowup X.over I,
        s = ⟨Over.mk (I.blowUpπ ≫ X.over.hom), g.special⟩ → ∀ p : ComplexPoint s.1,
        Point.map (masterBlowupBlowdown X.over I ≫ CartesianMonoidalCategory.snd X.over P₁)
          (p ≫ s.2) = scalingActionEndpoint (B := S) 0 := by
      intro s hs p
      cases hs
      show (p ≫ g.special) ≫
          (masterBlowupBlowdown X.over I ≫ CartesianMonoidalCategory.snd X.over P₁) = _
      rw [← Category.assoc (p ≫ g.special) (masterBlowupBlowdown X.over I)
          (CartesianMonoidalCategory.snd X.over P₁),
        Category.assoc p g.special (masterBlowupBlowdown X.over I), g.special_over,
        ← Category.assoc p (Over.homMk I.blowUpπ rfl :
            Over.mk (I.blowUpπ ≫ X.over.hom) ⟶ X.over) _,
        Category.assoc _ _ (CartesianMonoidalCategory.snd X.over P₁),
        CartesianMonoidalCategory.lift_snd,
        ← Category.assoc _ (CartesianMonoidalCategory.toUnit X.over) _,
        show (p ≫ (Over.homMk I.blowUpπ rfl :
            Over.mk (I.blowUpπ ≫ X.over.hom) ⟶ X.over)) ≫
            CartesianMonoidalCategory.toUnit X.over = 𝟙 _ from Subsingleton.elim _ _,
        Category.id_comp]
    refine ⟨fun hj => ?_, fun hj => ?_⟩
    · subst hj
      exact ⟨keyX _ (seidelMasterComponent_eq g MasterFixedComponent.X) p,
        keyX _ (seidelMasterComponent_eq g MasterFixedComponent.X) q⟩
    · by_cases hj1 : j = 1
      · subst hj1
        exact ⟨keyZ _ (seidelMasterComponent_eq g MasterFixedComponent.Z) p,
          keyZ _ (seidelMasterComponent_eq g MasterFixedComponent.Z) q⟩
      · have hj2 : j = 2 := by
          apply Fin.ext
          have hlt := j.isLt
          have hv0 : j.val ≠ 0 := fun hv => hj (Fin.ext hv)
          have hv1 : j.val ≠ 1 := fun hv => hj1 (Fin.ext hv)
          show j.val = 2
          omega
        subst hj2
        exact ⟨keyXt _ (seidelMasterComponent_eq g MasterFixedComponent.Xt) p,
          keyXt _ (seidelMasterComponent_eq g MasterFixedComponent.Xt) q⟩
  have hmatX : ∀ (vx vw : CoordinateSpace dX), vx ≠ 0 → vw ≠ 0 →
      (¬ ∃ c : ℂ, c ≠ 0 ∧ vw = c • vx) →
      ∃ (M : Fin (dX + 1) → Fin (dX + 1) → ℂ)
        (lin : Over.mk (ProjectiveSpace.toBase (Fin (dX + 1)) S) ⟶
          Over.mk (ProjectiveSpace.toBase (Fin (dX + 1)) S))
        (hMne : ∀ v : CoordinateSpace dX, v ≠ 0 →
          (fun i => ∑ jj, M i jj * v jj) ≠ 0),
        (∀ (v : CoordinateSpace dX) (hv : v ≠ 0),
          Point.map lin (vectorToComplexPoint v hv) =
            vectorToComplexPoint (fun i => ∑ jj, M i jj * v jj) (hMne v hv)) ∧
        (∑ jj, M 0 jj * vx jj) = 0 ∧ (∑ jj, M 0 jj * vw jj) ≠ 0 := by
    intro vx vw hvx hvw hnotprop
    obtain ⟨p, q, hminor⟩ : ∃ p q : Fin (dX + 1), vx p * vw q ≠ vx q * vw p := by
      by_contra h
      apply hnotprop
      have hminor : ∀ p q : Fin (dX + 1), vx p * vw q = vx q * vw p := by
        intro p q
        by_contra hcon
        exact h ⟨p, q, hcon⟩
      obtain ⟨p0, hp0⟩ : ∃ i, vx i ≠ 0 := by
        by_contra hc
        exact hvx (funext fun i => by simpa using not_exists.mp hc i)
      have hvw0 : vw p0 ≠ 0 := by
        intro h0
        apply hvw
        funext i
        have h1 := hminor i p0
        rw [h0, mul_zero] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left hp0
      refine ⟨vw p0 / vx p0, div_ne_zero hvw0 hp0, funext fun i => ?_⟩
      have h1 := hminor i p0
      simp only [Pi.smul_apply, smul_eq_mul]
      calc vw i = (vw p0 * vx i) / vx p0 := by
            rw [eq_div_iff hp0]
            linear_combination -h1
        _ = vw p0 / vx p0 * vx i := by rw [div_mul_eq_mul_div]
    have hpq : p ≠ q := by
      intro h
      subst h
      exact hminor rfl
    set a : Fin (dX + 1) → ℂ := fun i =>
      vx q * (if i = p then (1 : ℂ) else 0) - vx p * (if i = q then (1 : ℂ) else 0) with ha
    have hφ : ∀ v : Fin (dX + 1) → ℂ, (∑ i, a i * v i) = vx q * v p - vx p * v q := by
      intro v
      have h1 : ∀ s : Fin (dX + 1), (∑ i, (if i = s then (1 : ℂ) else 0) * v i) = v s := by
        intro s
        rw [Finset.sum_eq_single s]
        · simp
        · intro i _ his
          simp [his]
        · simp
      calc (∑ i, a i * v i)
          = (∑ i, (vx q * (if i = p then (1 : ℂ) else 0) * v i)) -
              (∑ i, (vx p * (if i = q then (1 : ℂ) else 0) * v i)) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i _
            simp only [ha]
            split_ifs <;> ring
        _ = vx q * v p - vx p * v q := by
            congr 1
            · calc (∑ i, (vx q * (if i = p then (1 : ℂ) else 0)) * v i)
                  = vx q * ∑ i, (if i = p then (1 : ℂ) else 0) * v i := by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun i _ => by ring
                _ = vx q * v p := by rw [h1 p]
            · calc (∑ i, (vx p * (if i = q then (1 : ℂ) else 0)) * v i)
                  = vx p * ∑ i, (if i = q then (1 : ℂ) else 0) * v i := by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun i _ => by ring
                _ = vx p * v q := by rw [h1 q]
    obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
      by_cases hq : vx q ≠ 0
      · refine ⟨p, ?_⟩
        have happ : a p = vx q := by simp [ha, hpq]
        rw [happ]
        exact hq
      · have hq0 : vx q = 0 := not_not.mp hq
        have hp : vx p ≠ 0 := by
          intro hp0
          apply hminor
          simp [hp0, hq0]
        refine ⟨q, ?_⟩
        have haq : a q = -vx p := by simp [ha, hpq, Ne.symm hpq, hq0]
        rw [haq]
        exact neg_ne_zero.mpr hp
    set Mmat : Fin (dX + 1) → Fin (dX + 1) → ℂ := fun i => if i = 0 then a else
      fun j => if j = Equiv.swap (0 : Fin (dX + 1)) k i then (1 : ℂ) else 0 with hMmat
    have hMrow0 : ∀ j, Mmat 0 j = a j := fun j => by simp [hMmat]
    have hLapply : ∀ (v : Fin (dX + 1) → ℂ) (i : Fin (dX + 1)),
        (∑ j, Mmat i j * v j) =
          if i = 0 then ∑ j, a j * v j else v (Equiv.swap (0 : Fin (dX + 1)) k i) := by
      intro v i
      by_cases hi : i = 0
      · subst hi
        simp [hMmat]
      · rw [if_neg hi]
        simp only [hMmat, if_neg hi]
        rw [Finset.sum_eq_single (Equiv.swap (0 : Fin (dX + 1)) k i)]
        · simp
        · intro l _ hl
          simp [hl]
        · simp
    have hswap2 : ∀ x : Fin (dX + 1),
        Equiv.swap (0 : Fin (dX + 1)) k (Equiv.swap (0 : Fin (dX + 1)) k x) = x := by
      intro x
      by_cases hx0 : x = 0
      · subst hx0
        simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
      · by_cases hxk : x = k
        · subst hxk
          simp [Equiv.swap_apply_right, Equiv.swap_apply_left]
        · simp [Equiv.swap_apply_of_ne_of_ne hx0 hxk,
            Equiv.swap_apply_of_ne_of_ne hxk hx0]
    have hbij : Function.Bijective
        (fun v : Fin (dX + 1) → ℂ => fun i => ∑ j, Mmat i j * v j) := by
      have hswapne : ∀ j : Fin (dX + 1), j ≠ k →
          Equiv.swap (0 : Fin (dX + 1)) k j ≠ 0 := by
        intro j hj hcontra
        apply hj
        calc j = Equiv.swap (0 : Fin (dX + 1)) k (Equiv.swap (0 : Fin (dX + 1)) k j) :=
              (hswap2 j).symm
          _ = k := by rw [hcontra]; exact Equiv.swap_apply_left _ _
      have hswapk : ∀ i : Fin (dX + 1), i ≠ 0 →
          Equiv.swap (0 : Fin (dX + 1)) k i ≠ k := by
        intro i hi hc
        apply hi
        calc i = Equiv.swap (0 : Fin (dX + 1)) k (Equiv.swap (0 : Fin (dX + 1)) k i) :=
              (hswap2 i).symm
          _ = Equiv.swap (0 : Fin (dX + 1)) k k := by rw [hc]
          _ = 0 := Equiv.swap_apply_right _ _
      constructor
      · intro v1 v2 h12
        have hvne : ∀ j : Fin (dX + 1), j ≠ k → v1 j = v2 j := by
          intro j hj
          have h1 := congrFun h12 (Equiv.swap (0 : Fin (dX + 1)) k j)
          dsimp only at h1
          rw [hLapply v1 _, hLapply v2 _, if_neg (hswapne j hj), if_neg (hswapne j hj),
            hswap2 j] at h1
          exact h1
        funext j
        by_cases hj : j = k
        · have h0 := congrFun h12 0
          dsimp only at h0
          rw [hLapply v1 0, hLapply v2 0, if_pos rfl, if_pos rfl] at h0
          have hdiff : (∑ j, a j * v1 j) - (∑ j, a j * v2 j) = a k * (v1 k - v2 k) := by
            rw [← Finset.sum_sub_distrib]
            rw [Finset.sum_eq_single k]
            · ring
            · intro l _ hlk
              rw [hvne l hlk]
              simp
            · simp
          rw [h0, sub_self] at hdiff
          have h2 := (mul_eq_zero.mp hdiff.symm).resolve_left hk
          rw [hj]
          exact sub_eq_zero.mp h2
        · exact hvne j hj
      · intro w
        refine ⟨fun j => if j = k then
          (w 0 - ∑ l, (if l = k then (0 : ℂ) else a l * w (Equiv.swap (0 : Fin (dX + 1)) k l))) / a k
          else w (Equiv.swap (0 : Fin (dX + 1)) k j), ?_⟩
        funext i
        by_cases hi : i = 0
        · subst hi
          dsimp only
          rw [hLapply _ 0, if_pos rfl]
          have hterm : ∀ j : Fin (dX + 1), a j * (if j = k then
              (w 0 - ∑ l, (if l = k then (0 : ℂ) else a l * w (Equiv.swap (0 : Fin (dX + 1)) k l))) / a k
              else w (Equiv.swap (0 : Fin (dX + 1)) k j)) =
              if j = k then a k * ((w 0 -
                ∑ l, (if l = k then (0 : ℂ) else a l * w (Equiv.swap (0 : Fin (dX + 1)) k l))) / a k)
              else a j * w (Equiv.swap (0 : Fin (dX + 1)) k j) := by
            intro j
            by_cases hj : j = k
            · subst hj
              simp
            · simp [hj]
          rw [Finset.sum_congr rfl (fun j _ => hterm j)]
          have hsplit : (∑ j, (if j = k then a k * ((w 0 -
                ∑ l, (if l = k then (0 : ℂ) else a l * w (Equiv.swap (0 : Fin (dX + 1)) k l))) / a k)
              else a j * w (Equiv.swap (0 : Fin (dX + 1)) k j))) =
              a k * ((w 0 - ∑ l, (if l = k then (0 : ℂ) else
                a l * w (Equiv.swap (0 : Fin (dX + 1)) k l))) / a k) +
              ∑ l, (if l = k then (0 : ℂ) else a l * w (Equiv.swap (0 : Fin (dX + 1)) k l)) := by
            calc (∑ j, (if j = k then a k * ((w 0 -
                    ∑ l, (if l = k then (0 : ℂ) else a l * w (Equiv.swap (0 : Fin (dX + 1)) k l))) / a k)
                  else a j * w (Equiv.swap (0 : Fin (dX + 1)) k j)))
                = ∑ j, ((if j = k then a k * ((w 0 -
                      ∑ l, (if l = k then (0 : ℂ) else a l * w (Equiv.swap (0 : Fin (dX + 1)) k l))) / a k)
                    else (0 : ℂ)) +
                    (if j = k then (0 : ℂ) else a j * w (Equiv.swap (0 : Fin (dX + 1)) k j))) := by
                  apply Finset.sum_congr rfl
                  intro j _
                  by_cases hj : j = k
                  · subst hj
                    simp
                  · simp [hj]
              _ = (∑ j, (if j = k then a k * ((w 0 -
                      ∑ l, (if l = k then (0 : ℂ) else a l * w (Equiv.swap (0 : Fin (dX + 1)) k l))) / a k)
                    else (0 : ℂ))) +
                    ∑ l, (if l = k then (0 : ℂ) else a l * w (Equiv.swap (0 : Fin (dX + 1)) k l)) :=
                  Finset.sum_add_distrib
              _ = a k * ((w 0 - ∑ l, (if l = k then (0 : ℂ) else
                    a l * w (Equiv.swap (0 : Fin (dX + 1)) k l))) / a k) +
                    ∑ l, (if l = k then (0 : ℂ) else a l * w (Equiv.swap (0 : Fin (dX + 1)) k l)) := by
                  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ k)]
          rw [hsplit]
          field_simp [hk]
          ring
        · dsimp only
          rw [hLapply _ i, if_neg hi]
          have hne : Equiv.swap (0 : Fin (dX + 1)) k i ≠ k := hswapk i hi
          simp only [hne, if_false]
          rw [hswap2 i]
    obtain ⟨lin, hMne, hlin⟩ := masterTwoWeight_projLin_exists Mmat hbij
    refine ⟨Mmat, lin, hMne, hlin, ?_, ?_⟩
    · calc (∑ j, Mmat 0 j * vx j) = ∑ j, a j * vx j :=
            Finset.sum_congr rfl fun j _ => by rw [hMrow0 j]
        _ = vx q * vx p - vx p * vx q := hφ vx
        _ = 0 := by ring
    · calc (∑ j, Mmat 0 j * vw j) = vx q * vw p - vx p * vw q := by
            rw [Finset.sum_congr rfl (fun j _ => by rw [hMrow0 j] : ∀ j ∈ Finset.univ, Mmat 0 j * vw j = a j * vw j)]
            exact hφ vw
        _ ≠ 0 := sub_ne_zero.mpr (fun h => hminor h.symm)

  have hswap : ∃ (lin : P₁ ⟶ P₁)
      (hMne : ∀ v : CoordinateSpace 1, v ≠ 0 →
        (fun i : Fin 2 => ∑ jj : Fin 2, (if jj = i.rev then (1 : ℂ) else 0) * v jj) ≠ 0),
      ∀ (v : CoordinateSpace 1) (hv : v ≠ 0),
        Point.map lin (vectorToComplexPoint v hv) =
          vectorToComplexPoint
            (fun i : Fin 2 => ∑ jj : Fin 2, (if jj = i.rev then (1 : ℂ) else 0) * v jj)
            (hMne v hv) := by
    have hbij : Function.Bijective
        (fun v : Fin 2 → ℂ => fun i : Fin 2 => ∑ j, (if j = i.rev then (1 : ℂ) else 0) * v j) := by
      have hL : ∀ (v : Fin 2 → ℂ) (i : Fin 2),
          (∑ j, (if j = i.rev then (1 : ℂ) else 0) * v j) = v i.rev := by
        intro v i
        rw [Finset.sum_eq_single i.rev]
        · simp
        · intro l _ hl
          simp [hl]
        · simp
      constructor
      · intro a b hab
        funext j
        have h1 := congrFun hab j.rev
        dsimp only at h1
        rw [hL a j.rev, hL b j.rev, Fin.rev_rev] at h1
        exact h1
      · intro w
        refine ⟨fun i => w i.rev, funext fun i => ?_⟩
        dsimp only
        rw [hL]
        simp
    obtain ⟨lin, hMne, hlin⟩ := masterTwoWeight_projLin_exists
      (fun (i j : Fin 2) => if j = i.rev then (1 : ℂ) else 0) hbij
    exact ⟨lin, hMne, hlin⟩
  have hshift : ∀ (k : ℤ) (t : ℂˣ)
      (z : ComplexPoint (masterEquivariantTarget X I).over),
      ∃ a : ℂˣ, ∀ i, uP (t • z) i =
        (a : ℂ) * ((t ^ (k + (i.val : ℤ)) : ℂˣ) : ℂ) * uP z i := by
    intro k t z
    obtain ⟨a0, ha0⟩ := hequivP t z
    refine ⟨a0 * t ^ (-k), fun i => ?_⟩
    rw [ha0 i]
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val]
    have hzz : (t : ℂ) ^ (-k) * (t : ℂ) ^ (k + (i.val : ℤ)) =
        (t : ℂ) ^ (i.val : ℤ) := by
      have hzz' : t ^ (-k) * t ^ (k + (i.val : ℤ)) = t ^ (i.val : ℤ) := by
        rw [← zpow_add]
        congr 1
        omega
      have hcc := congrArg (fun u : ℂˣ => (u : ℂ)) hzz'
      simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val] using hcc
    calc (a0 : ℂ) * (t : ℂ) ^ (i.val : ℤ) * uP z i
        = (a0 : ℂ) * ((t : ℂ) ^ (-k) * (t : ℂ) ^ (k + (i.val : ℤ))) * uP z i := by
          rw [hzz]
      _ = ((a0 : ℂ) * (t : ℂ) ^ (-k)) * (t : ℂ) ^ (k + (i.val : ℤ)) * uP z i := by
          ring
  by_cases hXne : Point.map projX w ≠ Point.map projX x
  · have hnotprop : ¬ ∃ c : ℂ, c ≠ 0 ∧
        uX (Point.map projX w) = c • uX (Point.map projX x) := by
      rintro ⟨c, hc, hc'⟩
      apply hXne
      apply hinjX
      rw [hembX, hembX]
      simp only [hc']
      exact vectorToComplexPoint_smul _ _ c hc
    obtain ⟨M, lin, hMne, hlin, hMx, hMw⟩ :=
      hmatX _ _ (huX _) (huX _) hnotprop
    obtain ⟨hmap, hequiv⟩ := masterTwoWeight_transfer (projX ≫ embX) lin M hMne hlin
      (fun z => uX (Point.map projX z)) (fun z => huX _)
      (fun z => by
        have h1 := hembX (Point.map projX z)
        simp only [Point.map] at h1 ⊢
        exact h1)
      (fun _ => 0) (fun _ => 0) (fun i jj _ => rfl)
      (fun t z => ⟨1, fun jj => by simp [hprojX t z]⟩)
    refine ⟨dX, (projX ≫ embX) ≫ lin, fun _ => 0,
      fun z i => ∑ jj, M i jj * uX (Point.map projX z) jj,
      fun z => hMne _ (huX _), hmap, hequiv,
      fun i => ⟨by norm_num, by norm_num⟩, fun i hi => (hi rfl).elim, ⟨hMw, hMx⟩⟩
  · by_cases hPne : Point.map projP w ≠ Point.map projP x
    · by_cases hj0 : j = 0
      · obtain ⟨hxP, hyP⟩ := hcompP.1 hj0
        have hx0 : uP x 0 = 0 := by
          have h1 := ((hendpoint x 1).mp hxP).1
          rwa [show (1 : Fin 2).rev = 0 from by decide] at h1
        have hy0 : uP y 0 = 0 := by
          have h1 := ((hendpoint y 1).mp hyP).1
          rwa [show (1 : Fin 2).rev = 0 from by decide] at h1
        have hw0 : uP w 0 ≠ 0 := by
          intro hw0
          have hw1 : uP w 1 ≠ 0 := fun h1 =>
            huP w (funext fun jj => by fin_cases jj <;> simp [hw0, h1])
          apply hPne
          rw [hxP]
          exact (hendpoint w 1).mpr
            ⟨by rwa [show (1 : Fin 2).rev = 0 from by decide], hw1⟩
        have hb : ∀ i : Fin 2,
            (if i = 0 then (-1 : ℤ) else 0) = -1 + (i.val : ℤ) := by
          intro i
          fin_cases i <;> decide
        refine ⟨1, projP, fun i => if i = 0 then -1 else 0, uP, huP, hembP, ?_,
          fun i => by fin_cases i <;> decide, ?_, ⟨hw0, hx0⟩⟩
        · intro t z
          obtain ⟨a, ha⟩ := hshift (-1) t z
          refine ⟨a, fun i => ?_⟩
          rw [ha i]
          simp only [hb i]
        · intro i hi
          have hi0 : i = 0 := by
            fin_cases i
            · rfl
            · exfalso
              apply hi
              decide
          subst hi0
          exact ⟨hx0, hy0⟩
      · obtain ⟨hxP, hyP⟩ := hcompP.2 hj0
        obtain ⟨lin, hMne, hlin⟩ := hswap
        have hcompat : ∀ i jj : Fin 2,
            (if jj = i.rev then (1 : ℂ) else 0) ≠ 0 →
            ((jj.val : ℤ)) = (if i = 0 then 1 else 0) := by
          intro i jj hij
          have hj : jj = i.rev := by
            by_contra h
            exact hij (by simp [h])
          fin_cases i <;> fin_cases jj <;> revert hj <;> decide
        obtain ⟨hmap, hequiv⟩ := masterTwoWeight_transfer projP lin
          (fun i jj => if jj = i.rev then (1 : ℂ) else 0) hMne hlin uP huP hembP
          (fun i => (i.val : ℤ)) (fun i => if i = 0 then 1 else 0) hcompat hequivP
        have hsum1 : ∀ v : CoordinateSpace 1,
            (∑ jj, (if jj = (0 : Fin 2).rev then (1 : ℂ) else 0) * v jj) = v 1 := by
          intro v
          rw [Finset.sum_eq_single_of_mem (0 : Fin 2).rev (Finset.mem_univ _)
            (fun jj _ hj => by rw [if_neg hj, zero_mul]),
            show (0 : Fin 2).rev = 1 from by decide]
          simp
        have hx1 : uP x 1 = 0 := by
          have h1 := ((hendpoint x 0).mp hxP).1
          rwa [show (0 : Fin 2).rev = 1 from by decide] at h1
        have hy1 : uP y 1 = 0 := by
          have h1 := ((hendpoint y 0).mp hyP).1
          rwa [show (0 : Fin 2).rev = 1 from by decide] at h1
        have hw1 : uP w 1 ≠ 0 := by
          intro hw1
          have hw0 : uP w 0 ≠ 0 := fun h0 =>
            huP w (funext fun jj => by fin_cases jj <;> simp [h0, hw1])
          apply hPne
          rw [hxP]
          exact (hendpoint w 0).mpr
            ⟨by rwa [show (0 : Fin 2).rev = 1 from by decide], hw0⟩
        refine ⟨1, projP ≫ lin, fun i => if i = 0 then 1 else 0,
          fun z i => ∑ jj, (if jj = i.rev then (1 : ℂ) else 0) * uP z jj,
          fun z => hMne _ (huP z), hmap, hequiv,
          fun i => by fin_cases i <;> decide, ?_, ?_, ?_⟩
        · intro i hi
          have hi0 : i = 0 := by
            fin_cases i
            · rfl
            · exfalso
              apply hi
              decide
          subst hi0
          refine ⟨?_, ?_⟩
          · show (∑ jj, (if jj = (0 : Fin 2).rev then (1 : ℂ) else 0) * uP x jj) = 0
            rw [hsum1]
            exact hx1
          · show (∑ jj, (if jj = (0 : Fin 2).rev then (1 : ℂ) else 0) * uP y jj) = 0
            rw [hsum1]
            exact hy1
        · show (∑ jj, (if jj = (0 : Fin 2).rev then (1 : ℂ) else 0) * uP w jj) ≠ 0
          rw [hsum1]
          exact hw1
        · show (∑ jj, (if jj = (0 : Fin 2).rev then (1 : ℂ) else 0) * uP x jj) = 0
          rw [hsum1]
          exact hx1
    · exact masterTwoWeight_same_blowdown X I g j hprojX uP huP hembP hequivP p q w hw
        (not_not.mp hXne) (not_not.mp hPne)

end HodgeAtoms

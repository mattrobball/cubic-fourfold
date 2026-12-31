module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge
import HodgeAtoms.Nodes.«def».iritani.master_blowup_stable_map_target
import Hironaka.Scheme.BlowUp.Glue.BlowUp
import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_same_fibre

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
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

/-- Each complex number different from zero acts on the complex points of the master space through
a morphism over the complex numbers. -/
theorem masterTwoWeight_action_maps :
    letI := masterTargetMulAction g
    ∃ act : ℂˣ → (masterBlowup X.over I ⟶ masterBlowup X.over I),
      ∀ (t : ℂˣ) (z : ComplexPoint (W[X, I]).over),
        Point.map (act t) z = (t • z : ComplexPoint (W[X, I]).over) := by
  let := masterTargetMulAction g
  let : ModObj (Grp.X T) (masterBlowup X.over I) := g.action
  let (Y : Over S) : MulAction (Y ⟶ Grp.X T) (Y ⟶ masterBlowup X.over I) :=
    CategoryTheory.Hom.mulAction Y
  refine ⟨fun t => (toUnit (masterBlowup X.over I) ≫ ClosedPointAction.pointsEquiv.symm t) •
    𝟙 (masterBlowup X.over I), fun t z => ?_⟩
  change 𝟙_ (Over S) ⟶ masterBlowup X.over I at z
  have h1 : z ≫ toUnit (masterBlowup X.over I) = 𝟙 _ := Subsingleton.elim _ _
  change z ≫ ((toUnit (masterBlowup X.over I) ≫ ClosedPointAction.pointsEquiv.symm t) •
    𝟙 (masterBlowup X.over I)) = (ClosedPointAction.pointsEquiv.symm t) • z
  rw [Hom.smul_def, Hom.smul_def, comp_lift_assoc, ← Category.assoc z, h1, Category.id_comp,
    Category.comp_id]

omit [Smooth (I.subschemeι ≫ X.over.hom)] in
/-- Each fixed component of the master space is locally of finite type over the complex numbers
and preconnected. -/
theorem masterTwoWeight_component_source (j : Fin 3) :
    LocallyOfFiniteType Fc[g, j].1.hom ∧ PreconnectedSpace Fc[g, j].1.left := by
  have : Smooth X.over.hom := X.smooth
  have : IsIntegral X.over.left := X.isIntegral
  have : IsIntegral X.scheme := X.isIntegral
  have hX : LocallyOfFiniteType X.over.hom := inferInstance
  generalize hFc : seidelMasterComponent g
      ((![MasterFixedComponent.X, .Z, .Xt] : Fin 3 → MasterFixedComponent) j) = Fc0
  fin_cases j
  · have hFc0 : Fc0 = ⟨X.over, g.infinityComponent⟩ := by
      rw [← hFc]
      simp [seidelMasterComponent_eq]
    subst hFc0
    exact ⟨hX, inferInstance⟩
  · have hFc0 : Fc0 = ⟨Zc[X.over, I], g.centerComponent⟩ := by
      rw [← hFc]
      simp [seidelMasterComponent_eq]
    subst hFc0
    refine ⟨?_, ?_⟩
    · change LocallyOfFiniteType (I.subschemeι ≫ X.over.hom)
      infer_instance
    · change PreconnectedSpace I.subscheme
      infer_instance
  · have hFc0 : Fc0 = ⟨Blc[X.over, I], g.special⟩ := by
      rw [← hFc]
      simp [seidelMasterComponent_eq]
    subst hFc0
    refine ⟨?_, ?_⟩
    · have : IsLocallyNoetherian X.scheme := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
      have : IsProper I.blowUpπ := Scheme.IdealSheafData.blowUp.isProper_π I
      change LocallyOfFiniteType (I.blowUpπ ≫ X.over.hom)
      infer_instance
    · change PreconnectedSpace I.blowUp
      rcases hironakaIntegralSchemeBlowUpEmptyOrIntegral X.scheme I with h | h
      · exact ⟨fun U V _ _ _ ⟨x, _⟩ => (h.false x).elim⟩
      · infer_instance

/-- The action of the complex numbers different from zero on the master space fixes every point
of each fixed component. -/
theorem masterTwoWeight_component_fixed (j : Fin 3) :
    letI := masterTargetMulAction g
    ∀ (t : ℂˣ) (z : ComplexPoint Fc[g, j].1),
      t • (z ≫ Fc[g, j].2 : ComplexPoint (W[X, I]).over) = z ≫ Fc[g, j].2 := by
  intro t z
  have hF : (![MasterFixedComponent.X, .Z, .Xt] : Fin 3 → MasterFixedComponent) j ≠ .whole := by
    fin_cases j <;> simp
  exact (seidelMasterComponent_properties g _ hF).2 (𝟙_ (Over S)) z
    (ClosedPointAction.pointsEquiv.symm t)

/-- A map from the master space to projective space, equivariant with weights in `{-1, 0, 1}`,
whose first coordinate separates a point from a point of a fixed component with the same image
in `X × ℙ¹`, and whose coordinates of nonzero weight vanish at two given points of the
component. -/
theorem masterTwoWeight_same_blowdown (j : Fin 3) :
    letI := masterTargetMulAction g
    ∀ (_ : ∀ (t : ℂˣ) (z : ComplexPoint (W[X, I]).over),
        Point.map (masterBlowupBlowdown X.over I ≫ fst X.over P₁) (t • z) =
          Point.map (masterBlowupBlowdown X.over I ≫ fst X.over P₁) z)
      (uP : ComplexPoint (W[X, I]).over → CoordinateSpace 1) (huP : ∀ z, uP z ≠ 0)
      (_ : ∀ z, Point.map (masterBlowupBlowdown X.over I ≫ snd X.over P₁) z =
        vectorToComplexPoint (uP z) (huP z))
      (_ : ∀ (t : ℂˣ) (z : ComplexPoint (W[X, I]).over), ∃ a : ℂˣ, ∀ i, uP (t • z) i =
        (a : ℂ) * ((t ^ ((i.val : ℤ)) : ℂˣ) : ℂ) * uP z i)
      (p q : ComplexPoint Fc[g, j].1) (w : ComplexPoint (W[X, I]).over),
      w ≠ p ≫ Fc[g, j].2 →
      Point.map (masterBlowupBlowdown X.over I ≫ fst X.over P₁) w =
        Point.map (masterBlowupBlowdown X.over I ≫ fst X.over P₁) (p ≫ Fc[g, j].2) →
      Point.map (masterBlowupBlowdown X.over I ≫ snd X.over P₁) w =
        Point.map (masterBlowupBlowdown X.over I ≫ snd X.over P₁) (p ≫ Fc[g, j].2) →
      ∃ (d : ℕ) (emb : (W[X, I]).over ⟶ Over.mk (ProjectiveSpace.toBase (Fin (d+1)) S))
        (b : Fin (d+1) → ℤ) (u : ComplexPoint (W[X, I]).over → CoordinateSpace d)
        (hu : ∀ z, u z ≠ 0),
        (∀ z, Point.map emb z = vectorToComplexPoint (n := d) (u z) (hu z)) ∧
        (∀ (t : ℂˣ) z, ∃ a : ℂˣ, ∀ i,
          u (t • z) i = (a : ℂ) * ((t ^ b i : ℂˣ) : ℂ) * u z i) ∧
        (∀ i, -1 ≤ b i ∧ b i ≤ 1) ∧
        (∀ i, b i ≠ 0 → u (p ≫ Fc[g, j].2) i = 0 ∧ u (q ≫ Fc[g, j].2) i = 0) ∧
        u w 0 ≠ 0 ∧ u (p ≫ Fc[g, j].2) 0 = 0 := by
  let act0 := masterTargetMulAction g
  intro hfst uP huP hembP hequivP p q w hw hwX hwP
  obtain ⟨act, hact⟩ := masterTwoWeight_action_maps X I g
  obtain ⟨hC1, hC2⟩ := masterTwoWeight_component_source X I g j
  obtain ⟨Pres⟩ := X.projective.nonempty_presentation
  let i : X.over ⟶ Over.mk (ProjectiveSpace.toBase (Fin (Pres.ambientDimension + 1)) S) :=
    Over.homMk Pres.immersion Pres.immersion_toBase
  have : IsClosedImmersion i.left := Pres.isClosedImmersion
  have : Smooth X.over.hom := X.smooth
  have : IsIntegral X.over.left := X.isIntegral
  have : IsIntegral (masterBlowup X.over I).left := (masterBlowupStableMapTarget X I).1
  have : Smooth (masterBlowup X.over I).hom := (masterBlowupStableMapTarget X I).2.1
  let : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) := act0
  have hsnd : ∀ (t : ℂˣ) (z : ComplexPoint (masterBlowup X.over I)),
      ∃ (v v' : CoordinateSpace 1) (hv : v ≠ 0) (hv' : v' ≠ 0),
        Point.map (snd X.over P₁) (Point.map (masterBlowupBlowdown X.over I) z) =
          vectorToComplexPoint v hv ∧
        Point.map (snd X.over P₁) (Point.map (masterBlowupBlowdown X.over I) (t • z)) =
          vectorToComplexPoint v' hv' ∧
        ∀ k, v' k = ((t ^ (k.val : ℤ) : ℂˣ) : ℂ) * v k := by
    intro t z
    obtain ⟨a, ha⟩ := hequivP t z
    have h1 : uP (t • z) = (a : ℂ) • fun k => ((t ^ (k.val : ℤ) : ℂˣ) : ℂ) * uP z k :=
      funext fun k => (ha k).trans (mul_assoc _ _ _)
    have h2 : (fun k : Fin 2 => ((t ^ (k.val : ℤ) : ℂˣ) : ℂ) * uP z k) ≠ 0 := fun h =>
      huP (t • z) (h1.trans (by rw [h, smul_zero]))
    refine ⟨uP z, _, huP z, h2, (Category.assoc _ _ _).trans (hembP z),
      (Category.assoc _ _ _).trans ((hembP (t • z)).trans ?_), fun _ => rfl⟩
    refine (vectorToComplexPoint.congr_simp _ _ h1 _).trans ?_
    exact vectorToComplexPoint_smul _ _ _ a.ne_zero
  have hbd : Point.map (masterBlowupBlowdown X.over I) w =
      Point.map (masterBlowupBlowdown X.over I)
        (Point.map Fc[g, j].2 p) :=
    CartesianMonoidalCategory.hom_ext _ _
      ((Category.assoc _ _ _).trans (hwX.trans (Category.assoc _ _ _).symm))
      ((Category.assoc _ _ _).trans (hwP.trans (Category.assoc _ _ _).symm))
  exact masterTwoWeight_same_fibre X.over i I act hact
    (fun t z => (Category.assoc _ _ _).trans ((hfst t z).trans (Category.assoc _ _ _).symm))
    hsnd Fc[g, j].2 (masterTwoWeight_component_fixed X I g j) p q w hw hbd

end HodgeAtoms

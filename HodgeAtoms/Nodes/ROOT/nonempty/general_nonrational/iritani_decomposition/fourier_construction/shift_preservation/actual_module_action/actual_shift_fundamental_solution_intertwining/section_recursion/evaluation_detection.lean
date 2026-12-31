module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.detection_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.detection_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_tangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.marked_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_stable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_family

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_bundles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_model

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj Bicategory Pseudofunctor.StrongTrans TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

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
attribute [local instance high] SubMulAction.mulAction

open AlgebraicGeometry.ComplexProjectiveSpace
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
include hr hcodim in
theorem seidelEvaluationDetection (k : ℤ) (hk : k = -1 ∨ k = 1) (j : Fin 3)
    (F : SmoothProjectiveComplexVariety) (e : F.over ≅ Fc[g, j].1) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
    let sec : EquivariantNumericalCurveGroup (W[X, I]).over :=
      (masterCurveCoordinates X.over I r hr hcodim g).symm
        (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k)
    ∀ (i : Fin 2 → (F.over ⟶ E.variety.over)),
      (∀ x : ComplexPoint F.over, Point.map (i 0) x =
        E.points (seidelFibreZero k F[X, I] (x ≫ e.hom ≫ Fc[g, j].2))) →
      (∀ x : ComplexPoint F.over, Point.map (i 1) x =
        E.points (seidelFibreInfinity k F[X, I] (x ≫ e.hom ≫ Fc[g, j].2))) →
    letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
    ∀ eps : effectiveNumericalCurveClasses E.variety.structureMap, E.IsSectionClass eps sec →
    ∀ s ∈ representedStableMapHomologyClasses E.variety.over eps,
    ∀ (hT : IsSplitTorusOver T₁) (act : ModObj (T₁).X E.variety.over), letI := act
    let Ms := stableMapEquivariantChowStack E.variety T₁ hT 2 s (𝟙 T₁)
    let M := Ms.toStackOver
    let hM := Ms.isDM.1
    let hS := schemeStack_isDeligneMumford S
    let hY := schemeStack_isDeligneMumford E.variety.scheme
    let hD := schemeStack_isDeligneMumford F.scheme
    let y := schemeStackMap E.variety.structureMap
    let f := fun m => (stableMapMarkedEvaluationOver E.variety T₁ hT 2 s (𝟙 T₁) m).left
    let A := dmBaseDifferentials hY y
    let B := dmBaseDifferentials hM M.toBase
    letI : E.variety.scheme.Over S := ⟨E.variety.structureMap⟩
    let Ω := E.variety.scheme.relativeDifferentials ℂ
    ∀ (Ob : RelativePerfectObstructionTheory M.toBase hM hS.isAlgebraicStack),
      IsStableMapAbsoluteObstructionArrow E.variety 2 s (M := M) hM hS.isAlgebraicStack Ob →
      (∃ a b, Ob.HasRanks a b) →
    ∀ (G : StackOver S) (hG : IsDeligneMumford G.X)
      (w : StackOver.Hom ⟨schemeStack F.scheme, schemeStackMap F.structureMap⟩ G)
      (inc : StackOver.Hom G M)
      (hi : ∀ m, w.left.vcomp (inc.left.vcomp (f m)) = schemeStackMap (i m).left)
      (K : FiniteLocallyFreeSheaf F.scheme)
      (_ : (K.rank (genericPoint F.scheme) : ℤ) = gwVirtualDimension E.variety 2 s)
      (l : ∀ m, K.obj ⟶ (Scheme.Modules.pullback (i m).left).obj Ω),
      (∀ (x : ComplexPoint F.over) (c : P₁ ⟶ E.variety.over),
        (∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
          E.points (seidelMk k v (x ≫ e.hom ≫ Fc[g,j].2))) →
        seidelEvaluationTests Ω (fun m => (i m).left) K.obj l x.left c.left
          seidelConstantFamilyLine.marking) →
    ∃ df : ∀ m, (dmModulePullback (f m) hY hM).obj A ⟶ B,
      (∀ m, DmRelativeDifferentialOnSections hS hY hS hM y M.toBase (f m) (df m)) ∧
    HasMarkedCotangentIso hG hM f w.left inc.left (fun m => (i m).left) hi Ω K.obj l A B df := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro E sec i hi₀ hi₁ eps heps s hs hT act Ms M hM hS hY hD y f A B Ω Ob hOb ranks G hG w inc hi K hK l test
  letI : ModObj (T₁).X E.variety.over := act
  have ends (x : ComplexPoint F.over) :
      (Point.map (i 0) x).left = (E.points (seidelFibreZero k F[X,I]
        ((x ≫ e.hom) ≫ Fc[g,j].2))).left ∧
      (Point.map (i 1) x).left = (E.points (seidelFibreInfinity k F[X,I]
        ((x ≫ e.hom) ≫ Fc[g,j].2))).left := by
    rw [Category.assoc, hi₀, hi₁]
    exact ⟨rfl,rfl⟩
  refine seidelDetectionAssembly E.variety F s hT i ?_ Ob hOb ranks G hG w inc hi K hK l
    (P₁).left (P₁).hom seidelConstantFamilyLine.marking
    (fun m => seidelConstantFamilyLine.marking_comp_toBase m) ?_
  · intro x u hev
    exact seidelConstantSection_tangent_vanish X I r hr hcodim g k hk j eps heps s hs u
      ⟨x ≫ e.hom,x ≫ e.hom,(hev 0).trans (ends x).1,(hev 1).trans (ends x).2⟩
  · intro x u hev
    obtain ⟨c,a,hc,ha,hmark,hm,hmono⟩ := seidelDetectionGeometry X I r hr hcodim g k hk j
      eps heps s hs u (x ≫ e.hom) ((hev 0).trans (ends x).1) ((hev 1).trans (ends x).2)
    refine ⟨c.left,a,test x c ?_,ha,hmark,hm,hmono⟩
    intro v
    rw [← Category.assoc]
    exact hc v
end HodgeAtoms

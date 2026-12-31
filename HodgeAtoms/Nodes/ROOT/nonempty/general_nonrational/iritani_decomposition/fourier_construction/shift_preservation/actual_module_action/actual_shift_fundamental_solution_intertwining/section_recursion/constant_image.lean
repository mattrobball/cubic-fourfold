module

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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_point_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_dual_ends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_dual_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_end_motion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_family_component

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
attribute [local instance high] SubMulAction.mulAction

/-- In the class of the constant sections over one fixed component, one component of the fixed stack
is carried isomorphically by the first evaluation to that fixed component in the fibre over zero,
the second evaluation being the same point in the fibre over infinity; no other component has both
marked values in the two copies of the fixed component. -/
@[blueprint "HodgeAtoms.seidelConstantSection_image"]
theorem seidelConstantSection_image (k : ℤ) (hk : k = -1 ∨ k = 1) (j : Fin 3)
    (F : SmoothProjectiveComplexVariety) (e : F.over ≅ Fc[g, j].1) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
    letI := E.pointsAction
    letI := E.pointsAction_continuousSMul
    let sec : EquivariantNumericalCurveGroup (W[X, I]).over :=
      (masterCurveCoordinates X.over I r hr hcodim g).symm
        (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k)
    ∃ exc : P, exc ≠ 0 ∧ ∀ c₁ c₂ : ℤ,
    MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) exc ≠ 0 →
    letI : ModObj (T₁).X E.variety.over :=
      letI := E.action
      Mod.scalarRestriction (loopTorusCocharacter c₁ c₂).hom.hom E.variety.over
    ∀ (i₀ i₁ : F.over ⟶ E.variety.over),
      (∀ x : ComplexPoint F.over, Point.map i₀ x =
        E.points (seidelFibreZero k F[X, I] (x ≫ e.hom ≫ Fc[g, j].2))) →
      (∀ x : ComplexPoint F.over, Point.map i₁ x =
        E.points (seidelFibreInfinity k F[X, I] (x ≫ e.hom ≫ Fc[g, j].2))) →
    letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
    ∀ ε : effectiveNumericalCurveClasses E.variety.structureMap, E.IsSectionClass ε sec →
    ∀ s ∈ representedStableMapHomologyClasses E.variety.over ε,
    ∀ f : Stack.GenusZeroStableMap E.variety.over 2 s pt₀,
      (∃ x y : ComplexPoint Fc[g, j].1,
        evAt[E.variety, f, 0] =
          (E.points (seidelFibreZero k F[X, I] (x ≫ Fc[g, j].2))).left ∧
        evAt[E.variety, f, 1] =
          (E.points (seidelFibreInfinity k F[X, I] (y ≫ Fc[g, j].2))).left) →
    let hT : IsSplitTorusOver T₁ :=
      ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    ∀ b : {b : T₁ ⟶ T₁ // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T₁).X E.variety.over :=
      CategoryTheory.Mod.scalarRestriction b.val.hom.hom E.variety.over
    let Ms := stableMapEquivariantChowStack E.variety T₁ hT 2 s (𝟙 T₁)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData Ms.stack Ms.action,
    let τ := TorusReparametrizations.ofIsogeny (𝟙 T₁) hT (TauCeti.GroupScheme.isIsogeny_id T₁)
    (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
      (R.colimit.cocone.leg τ)).app ⟨U⟩).toFunctor.IsEquivalence) →
    ∀ Inc : ∀ c : ConnectedComponents (StackPoints R.stackOver.X),
      FixedComponentLocalizationInclusion Ms R.toOriginalOver c,
    let ev := fun (m : Fin 2) (c : ConnectedComponents (StackPoints R.stackOver.X)) =>
      (Inc c).component.left.vcomp (R.toOriginalOver.left.vcomp
        (stableMapMarkedEvaluationOver E.variety T₁ hT 2 s (𝟙 T₁) m).left)
    ∃ d, Stack.IsClosedImmersion (ev 0 d) ∧
      (∀ (Z : Scheme.{0}) (h : Z ⟶ E.variety.scheme),
        (∃ v, (((ev 0 d).app ⟨op Z⟩).toFunctor.obj v).down.as = h) ↔
          ∃ l : Z ⟶ F.scheme, l ≫ i₀.left = h) ∧
      (∀ (Z : Scheme.{0}) (v), ∃ l : Z ⟶ F.scheme,
        (((ev 0 d).app ⟨op Z⟩).toFunctor.obj v).down.as = l ≫ i₀.left ∧
        (((ev 1 d).app ⟨op Z⟩).toFunctor.obj v).down.as = l ≫ i₁.left) ∧
      ∀ c ≠ d, ∀ v, ¬ ∃ l l' : Pt ⟶ F.scheme,
        (((ev 0 c).app ⟨op Pt⟩).toFunctor.obj v).down.as = l ≫ i₀.left ∧
        (((ev 1 c).app ⟨op Pt⟩).toFunctor.obj v).down.as = l' ≫ i₁.left := by
  intro E sec
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  obtain ⟨exc, h0, H⟩ := seidelConstantSection_end_motion X I r hr hcodim g k hk j F e
  refine ⟨exc, h0, fun c₁ c₂ hc => ?_⟩
  intro i₀ i₁ hi₀ hi₁ ε hε s hs f hf hT b
  let act : ModObj (T₁).X E.variety.over :=
    letI : ModObj (T₁).X E.variety.over :=
      letI := E.action
      Mod.scalarRestriction (loopTorusCocharacter c₁ c₂).hom.hom E.variety.over
    CategoryTheory.Mod.scalarRestriction b.val.hom.hom E.variety.over
  let _ := act
  intro Ms R τ hτ Inc ev
  obtain ⟨cl₀, cl₁, fx₀, fx₁, m₀, m₁⟩ := H c₁ c₂ hc b i₀ i₁ hi₀ hi₁
  obtain ⟨z, hb, hz₀, hz₁⟩ := seidelConstantSection_family X I r hr hcodim g k hk j F e
    i₀ i₁ hi₀ hi₁ ε hε s hs f hf hT act
  let Dn := Spec (CommRingCat.of (DualNumber ℂ))
  let red : S ⟶ Dn := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)
  exact stableMapFixed_component_of_family E.variety F hT s i₀ i₁ fx₀ fx₁ m₀ m₁ z hb hz₀ hz₁
    (seidelConstantSection_point_iso X I r hr hcodim g k hk j F e i₀ i₁ hi₀ hi₁ ε hε s hs hT act)
    (by
      intro v v' hv h₀ h₁ h₁' h
      have hv' : ((Ms.toStackOver.toBase.app ⟨op Dn⟩).toFunctor.obj v').down.as =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))) :=
        ((stackOverHom_value_base (stableMapMarkedEvaluationOver E.variety T₁ hT 2 s (𝟙 T₁) 0)
          Dn v' _ rfl).symm.trans ((congrArg (· ≫ E.variety.over.hom) h.symm).trans
          (stackOverHom_value_base (stableMapMarkedEvaluationOver E.variety T₁ hT 2 s (𝟙 T₁) 0)
            Dn v _ rfl))).trans hv
      obtain ⟨a, ha⟩ := h₀
      obtain ⟨b, hb⟩ := h₁
      obtain ⟨b', hb'⟩ := h₁'
      have e₁ := seidelConstantSection_dual_value X I r hr hcodim g k hk j F e i₀ i₁ hi₀ hi₁
        ε hε s hs hT act v hv a b ha hb
      have e₂ := seidelConstantSection_dual_value X I r hr hcodim g k hk j F e i₀ i₁ hi₀ hi₁
        ε hε s hs hT act v' hv' a b' (ha.trans h) hb'
      refine seidelConstantSection_dual_ends X I r hr hcodim g k hk j F e i₀ i₁ hi₀ hi₁
        ε hε s hs hT act v v' hv ⟨red ≫ a, ?_⟩ ⟨red ≫ b, ?_⟩ ?_
      · rw [Category.assoc, ha]
      · rw [Category.assoc, hb]
      · intro m
        fin_cases m
        · exact h
        · exact hb.symm.trans ((congrArg (· ≫ i₁.left) (e₁.symm.trans e₂)).trans hb'))
    R Inc

end HodgeAtoms

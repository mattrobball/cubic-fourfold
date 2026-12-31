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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_of_weights_on.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_tangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tangent_vanish
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_of_iso
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.arrow.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_weights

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

/-- On the component of constant sections over a fixed component, the moving part of the dual
obstruction complex is the sum of the two tangent lines of the projective line at the marked points
and of the normal summand of weight `k` at the two ends. -/
@[blueprint "HodgeAtoms.seidelConstantSection_moving"]
theorem seidelConstantSection_moving (k : ℤ) (hk : k = -1 ∨ k = 1) (j : Fin 3)
    (F : SmoothProjectiveComplexVariety) (e : F.over ≅ Fc[g, j].1)
    {Wt : Finset ℤ} (hWt : Wt ⊆ {-1, 1}) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : letI : ModObj (T).X (W[X, I]).over := g.action
      IsNormalWeightDecomposition W[X, I] F (e.hom ≫ Fc[g, j].2) Wt V) :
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
    let M := Ms.toStackOver
    let act := (torusStableMapPostcompositionAction E.variety T₁ hT 2 s).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T₁ M Ms.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T₁ base
      (schemeStack_isDeligneMumford S)).isAlgebraicStack
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData Ms.stack Ms.action,
    let τ := TorusReparametrizations.ofIsogeny (𝟙 T₁) hT (TauCeti.GroupScheme.isIsogeny_id T₁)
    (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
      (R.colimit.cocone.leg τ)).app ⟨U⟩).toFunctor.IsEquivalence) →
    ∀ (actS : DmStackGroupAction (G := (T₁).X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T₁).X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (Ob : EquivariantPerfectObstructionTheory (X := M) (Y := base) m Ms.isDM.1 hS hGX hGS
        (inferInstance : Flat (T₁).X.hom)),
      IsNaturalStableMapObstructionTheory E.variety T₁ hT (𝟙 T₁) 2 s Ob →
    ∀ (c : ConnectedComponents (StackPoints R.stackOver.X))
      (Inc : FixedComponentLocalizationInclusion Ms R.toOriginalOver c)
      (χ : ULift.{0} (Fin 1) →₀ ℤ),
      (b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
        (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
        TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ →
    let ev := fun m : Fin 2 =>
      Inc.component.left.vcomp (R.toOriginalOver.left.vcomp
        (stableMapMarkedEvaluationOver E.variety T₁ hT 2 s (𝟙 T₁) m).left)
    Stack.IsClosedImmersion (ev 0) →
    (∀ (Z : Scheme.{0}) (h : Z ⟶ E.variety.scheme),
      (∃ v, (((ev 0).app ⟨op Z⟩).toFunctor.obj v).down.as = h) ↔
        ∃ l : Z ⟶ F.scheme, l ≫ i₀.left = h) →
    (∀ (Z : Scheme.{0}) (v), ∃ l : Z ⟶ F.scheme,
      (((ev 0).app ⟨op Z⟩).toFunctor.obj v).down.as = l ≫ i₀.left ∧
      (((ev 1).app ⟨op Z⟩).toFunctor.obj v).down.as = l ≫ i₁.left) →
    bigJFixedMovingData 1 Inc.stack Inc.isDM Ms.stack Ms.isDM.1 Ms.action
      (degreeStableMapStrictSliceAction E.variety T₁ hT 2 s) act hGX Inc.equivariant
      (K := DerivedCategory.Q.obj Ob.underlying.resolution) Ob.sourceDescent.descentIso
      (bigJFixedMovingPresentation Inc.stack Inc.isDM F i₀ (seidelSectionBundle V k c₁ c₂) χ (ev 0)) := by
  obtain ⟨exc, hexc, hW⟩ := seidelConstantSection_weightGeometry X I r hr hcodim g k hk j F e hWt V hV
  let : ModObj (T₁).X (W[X, I]).over := masterTargetModObj g
  let : MulAction ℂˣ F[X, I] := masterTargetMulAction g
  let : ContinuousSMul ℂˣ F[X, I] := masterTarget_continuousSMul g
  let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
  let hT : IsSplitTorusOver T₁ :=
    ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  refine ⟨exc, hexc, fun c₁ c₂ hc i₀ i₁ hi₀ hi₁ ε hε s hs f hf b => ?_⟩
  let : ModObj (T₁).X E.variety.over :=
    letI := E.action
    Mod.scalarRestriction (loopTorusCocharacter c₁ c₂).hom.hom E.variety.over
  let : ModObj (T₁).X E.variety.over :=
    CategoryTheory.Mod.scalarRestriction b.val.hom.hom E.variety.over
  let Ms := stableMapEquivariantChowStack E.variety T₁ hT 2 s (𝟙 T₁)
  let mev (m : Fin 2) := (stableMapMarkedEvaluationOver E.variety T₁ hT 2 s (𝟙 T₁) m).left
  refine fun R hR actS ha m Ob hOb c Inc χ hχ hcl him hpt => ?_
  refine bigJFixed_moving_of_weights_on Inc.stack Inc.isDM _ _ _ _ _ _ Inc.equivariant _ F i₀
    (seidelSectionBundle V k c₁ c₂) χ _
    (fun u => ∀ (Z : Scheme.{0}) (v), ∃ l : Z ⟶ F.scheme,
      (((u.left.vcomp (mev 0)).app ⟨op Z⟩).toFunctor.obj v).down.as = l ≫ i₀.left ∧
      (((u.left.vcomp (mev 1)).app ⟨op Z⟩).toFunctor.obj v).down.as = l ≫ i₁.left) ?_ ?_ ?_
  · intro Z v
    obtain ⟨l, h₀, h₁⟩ := hpt Z v
    exact ⟨l, (Inc.underlying_evaluation (mev 0) Z v).trans h₀,
      (Inc.underlying_evaluation (mev 1) Z v).trans h₁⟩
  · intro u hu
    refine stableMap_pullback_negOne_isZero E.variety 2 s Inc.isDM _ _ Ob.underlying hOb.absolute_arrow u ?_
    rintro v x ⟨iso⟩ Tan hTan
    refine seidelConstantSection_tangent_vanish X I r hr hcodim g k hk j ε hε s hs x ?_ Tan hTan
    obtain ⟨l, h₀, h₁⟩ := hu S v
    have ev₀ := (stableMapMarkedEvaluationOver_of_iso E.variety T₁ hT 2 s (𝟙 T₁) 0 (Over.mk (𝟙 S)) _ x
      iso).symm.trans h₀
    have ev₁ := (stableMapMarkedEvaluationOver_of_iso E.variety T₁ hT 2 s (𝟙 T₁) 1 (Over.mk (𝟙 S)) _ x
      iso).symm.trans h₁
    have hl : l ≫ F.over.hom = 𝟙 S := by
      have w := Over.w (degreeEvaluationOver E.variety 2 s (Over.mk (𝟙 S)) 0 x)
      rw [ev₀, Category.assoc, Over.w i₀] at w
      exact w
    let p : ComplexPoint F.over := Over.homMk l hl
    refine ⟨p ≫ e.hom, p ≫ e.hom, ev₀.trans ?_, ev₁.trans ?_⟩
    · rw [Category.assoc]
      exact congrArg CommaMorphism.left (hi₀ p)
    · rw [Category.assoc]
      exact congrArg CommaMorphism.left (hi₁ p)
  · exact hW c₁ c₂ hc i₀ i₁ hi₀ hi₁ ε hε s hs f hf b R hR actS ha m Ob hOb c Inc χ hχ hcl him hpt

end HodgeAtoms

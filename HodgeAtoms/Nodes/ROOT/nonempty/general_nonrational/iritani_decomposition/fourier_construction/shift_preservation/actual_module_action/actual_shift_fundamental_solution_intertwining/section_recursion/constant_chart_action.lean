module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_detection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_marked_arrows
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.arrow.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.natural_ranks.api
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

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.marked_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_characters
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidelDisjointFibreMaps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_ends_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.exceptional_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_parametrization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_of_chart
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api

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
open Limits
local notation "P" => MvPolynomial Bool ℂ
/-- The two marked evaluations identify the fixed and moving cotangent
blocks on the constant-section chart, compatibly with the torus action. -/
@[blueprint "HodgeAtoms.seidelConstantSection_chartAction"]
theorem seidelConstantSection_chartAction (k : ℤ) (hk : k = -1 ∨ k = 1) (j : Fin 3)
    (F : SmoothProjectiveComplexVariety) (e : F.over ≅ Fc[g, j].1)
    {Wt : Finset ℤ} (hWt : Wt ⊆ {-1, 1}) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : letI : ModObj (T).X (W[X, I]).over := g.action
      IsNormalWeightDecomposition W[X, I] F (e.hom ≫ Fc[g, j].2) Wt V)
    (c₁ c₂ : ℤ) (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) (h₃ : c₁ - k * c₂ ≠ 0) (h₄ : c₁ - 2 * k * c₂ ≠ 0)
    (h₅ : c₁ + k * c₂ ≠ 0) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
    let sec : EquivariantNumericalCurveGroup (W[X, I]).over :=
      (masterCurveCoordinates X.over I r hr hcodim g).symm
        (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k)
    letI : ModObj (T₁).X E.variety.over :=
      letI := E.action
      Mod.scalarRestriction (loopTorusCocharacter c₁ c₂).hom.hom E.variety.over
    ∀ (i₀ i₁ : F.over ⟶ E.variety.over),
      (∀ x : ComplexPoint F.over, Point.map i₀ x =
        E.points (seidelFibreZero k F[X, I] (x ≫ e.hom ≫ Fc[g, j].2))) →
      (∀ x : ComplexPoint F.over, Point.map i₁ x =
        E.points (seidelFibreInfinity k F[X, I] (x ≫ e.hom ≫ Fc[g, j].2))) →
    ∀ «ε» : effectiveNumericalCurveClasses E.variety.structureMap, E.IsSectionClass «ε» sec →
    ∀ s ∈ representedStableMapHomologyClasses E.variety.over «ε»,
    let hT : IsSplitTorusOver T₁ :=
      ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    ∀ b : {b : T₁ ⟶ T₁ // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T₁).X E.variety.over :=
      CategoryTheory.Mod.scalarRestriction b.val.hom.hom E.variety.over
    let Ms := stableMapEquivariantChowStack E.variety T₁ hT 2 s (𝟙 T₁)
    let M := Ms.toStackOver
    let act := (torusStableMapPostcompositionAction E.variety T₁ hT 2 s).descendedAction
    let hGX := groupSchemeActionProduct_isDeligneMumford T₁ M Ms.isDM.1
    ∀ (Ob : RelativePerfectObstructionTheory M.toBase Ms.isDM.1
        (schemeStack_isDeligneMumford S).isAlgebraicStack),
      IsStableMapAbsoluteObstructionArrow E.variety 2 s (M := M) Ms.isDM.1
        (schemeStack_isDeligneMumford S).isAlgebraicStack Ob →
      (∃ a b, Ob.HasRanks a b) →
      gwVirtualDimension E.variety 2 s = (TopologicalSpace.dim F.over.left : ℤ) +
        ∑ v, ((seidelSectionBundle V k c₁ c₂ v).rank (genericPoint F.scheme) : ℤ) →
    ∀ χ : ULift.{0} (Fin 1) →₀ ℤ,
      (b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
        (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
        TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ →
    ∀ (A₀ : FppfSliceStack S) (hA : IsSeparatedDMFiniteType
        (StackOver.ofSlice A₀.val A₀.property.1 A₀.property.2))
      (inc : StackOver.Hom (StackOver.ofSlice A₀.val A₀.property.1 A₀.property.2) M)
      (w : StackOver.Hom ⟨schemeStack F.scheme, schemeStackMap F.structureMap⟩
        (StackOver.ofSlice A₀.val A₀.property.1 A₀.property.2)),
    w.left.IsFiberwiseEquiv →
    w.left.vcomp (inc.left.vcomp
      (stableMapMarkedEvaluationOver E.variety T₁ hT 2 s (𝟙 T₁) 0).left) = schemeStackMap i₀.left →
    w.left.vcomp (inc.left.vcomp
      (stableMapMarkedEvaluationOver E.variety T₁ hT 2 s (𝟙 T₁) 1).left) = schemeStackMap i₁.left →
    ∀ a : seidelSectionWeightSet k c₁ c₂ → Fin 1 →₀ ℤ,
      (∀ v, Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1))
        (-(a v)) = (v : ℤ) • χ) →
    bigJFixedChartAction A₀ hA M Ms.isDM.1 act hGX inc F w
      (Limits.biproduct (fun v => seidelSectionBundle V k c₁ c₂ v)).dual.obj
      ((MonoidalClosed.pre (Limits.biproduct.map (fun v => (ObjectProperty.homMk
        (Scheme.Modules.globalSectionsSmul (seidelSectionBundle V k c₁ c₂ v).obj
          (F.structureMap.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ (a v 0))))) :
        seidelSectionBundle V k c₁ c₂ v ⟶ seidelSectionBundle V k c₁ c₂ v))).hom).app
        (𝟙_ F.scheme.Modules)) := by
  let : ModObj (T₁).X (W[X, I]).over := masterTargetModObj g
  let : MulAction ℂˣ F[X, I] := masterTargetMulAction g
  let : ContinuousSMul ℂˣ F[X, I] := masterTarget_continuousSMul g
  intro E sec
  let : ModObj (T₁).X E.variety.over :=
    letI := E.action
    Mod.scalarRestriction (loopTorusCocharacter c₁ c₂).hom.hom E.variety.over
  intro i₀ i₁ hi₀ hi₁ «ε» hε s hs hT b
  let : ModObj (T₁).X E.variety.over :=
    CategoryTheory.Mod.scalarRestriction b.val.hom.hom E.variety.over
  intro Ms M act hGX Ob hOb hrk hdim χ hχ
    A₀ hA inc w hw hp₀ hp₁ a ha
  let i : Fin 2 → (F.over ⟶ E.variety.over) := ![i₀,i₁]
  let f := fun m => (stableMapMarkedEvaluationOver E.variety T₁ hT 2 s (𝟙 T₁) m).left
  have hi : ∀ m, w.left.vcomp (inc.left.vcomp (f m)) = schemeStackMap (i m).left := by
    intro m
    fin_cases m
    · exact hp₀
    · exact hp₁
  let : F.scheme.Over S := ⟨F.structureMap⟩
  let : E.variety.scheme.Over S := ⟨E.variety.structureMap⟩
  let K := (Limits.biproduct (seidelSectionBundle V k c₁ c₂)).dual
  let R := F.scheme.relativeDifferentials ℂ
  let τ := ((MonoidalClosed.pre (Limits.biproduct.map (fun v => (ObjectProperty.homMk
        (Scheme.Modules.globalSectionsSmul (seidelSectionBundle V k c₁ c₂ v).obj
          (F.structureMap.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ (a v 0))))) :
        seidelSectionBundle V k c₁ c₂ v ⟶ seidelSectionBundle V k c₁ c₂ v))).hom).app
        (𝟙_ F.scheme.Modules))
  have : Smooth (F.scheme ↘ S) := F.smooth
  have hR : Scheme.Modules.isFiniteLocallyFree F.scheme R := by
    unfold R
    rw [← FiniteLocallyFreeSheaf.relativeDifferentials_obj]
    exact (FiniteLocallyFreeSheaf.relativeDifferentials ℂ F.scheme).property
  refine (seidelEvaluationRank F (seidelSectionBundle V k c₁ c₂) (genericPoint F.scheme)).elim ?_
  intro h hK
  refine (seidelSectionMarkedArrows X I g k hk j F e hWt V hV c₁ c₂ h₁ h₂ h₃ h₄ h₅
    i hi₀ hi₁ b χ hχ a ha).elim ?_
  intro t ht
  refine ht.2.elim ?_
  intro ca hl
  refine hl.elim ?_
  intro l hl
  refine (seidelEvaluationDetection X I r hr hcodim g k hk j F e i hi₀ hi₁ «ε» hε s hs hT
    inferInstance Ob hOb hrk _ hA.1 w inc hi ⟨K.obj ⊞ R, h⟩ (hK.trans hdim.symm) l hl.2).elim ?_
  intro df hdf
  refine fixedSplitEvaluationChart A₀ hA M Ms.isDM.1 act hGX inc F w K.obj R τ K.property hR t ht.1 ?_
  exact fixedMarkedSplitChart E.variety M Ms.isDM.1 act hGX f A₀ hA F w (K.obj ⊞ R)
    (biprod.map τ (𝟙 R)) t i (evaluation_product_action E.variety hT 2 s)
    inc hi ca df hdf.1 l hl.1 hdf.2

end HodgeAtoms

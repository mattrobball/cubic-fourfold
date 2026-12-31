module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product
public import HodgeAtoms.Nodes.change.stable_map_slice_marked_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.slice_stack_map_to_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_factors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.fixed_end_noetherian
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.mono_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represent_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_target
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
public noncomputable section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
set_option quotPrecheck false in
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
open scoped Bicategory
open MonoidalCategory CartesianMonoidalCategory
/-- Each evaluation on a fixed stack component factors through a smooth projective
component of the fixed scheme, also on nonreduced families. -/
theorem bigJFixed_mark_target (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] (hT : IsSplitTorusOver T)
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (m : Fin n) {L : StackOver S}
    (p : StackOver.Hom L (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).toStackOver)
    {c : ConnectedComponents (StackPoints L.X)}
    (D : FixedComponentLocalizationInclusion
      (stableMapEquivariantChowStack Y T hT n β (𝟙 T)) p c) :
    let φ := cmp D.component (cmp p (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) m))
    ∃ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over)
      (b : StackOver.Hom (OnBase D.stack) (schemeOverStack F.over)),
      i ∈ (fixedPointFunctor (T).X Y.over).obj (op F.over) ∧
      ∀ V z, (pt(b,V).obj z).down.as ≫ i.left = (pt(φ,V).obj z).down.as := by
  intro φ
  have : IsNoetherian Y.over.left := isNoetherian_of_finiteType Y.over.hom
  obtain ⟨Q,j,hj,sm,fix,lift⟩ := bigJFixed_represent_fixed Y.over
  obtain ⟨x,hx⟩ := ConnectedComponents.surjective_coe c
  have mem : x ∈ Set.range (stackPointsMap D.component.left) := by
    rw [isStackConnectedComponentInclusion_range_eq D.isComponent]
    exact hx
  obtain ⟨q,_⟩ := mem
  have intoQ (W : Scheme.{0}) (v : (OnBase D.stack).X.toSchPseudofunctor.obj ⟨op W⟩) :
      ∃ l : W ⟶ Q.left, l ≫ j.left = (pt(φ,⟨op W⟩).obj v).down.as := by
    let a : W ⟶ Y.over.left := (pt(φ,⟨op W⟩).obj v).down.as
    let U := Over.mk (a ≫ Y.over.hom)
    let f : U ⟶ Y.over := Over.homMk a rfl
    apply lift U f
    apply bigJFixed_torsion_family
    intro g _
    have eq := stableMapFixed_evaluation_fixed Y hT n β m p D W v g
    apply Over.OverMorphism.ext
    have ha : f ≫ ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ g) • (𝟙 Y.over)) =
        (SemiCartesianMonoidalCategory.toUnit U ≫ g) • f := by
      rw [ModObj.comp_smul,← Category.assoc,SemiCartesianMonoidalCategory.comp_toUnit,Category.comp_id]
    rw [← ha,Over.comp_left]
    exact eq
  obtain ⟨F,k,hk,fac⟩ := bigJFixed_component_target (Y := Y)
    (fixedComponent_preconnected D.isComponent) q φ.left j intoQ
  let i := k ≫ j
  have hi : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion (k.left ≫ j.left))
  let w := StackOver.ofAlgSpaceMap ((Over.post AlgSpace.ofScheme).map i)
  obtain ⟨b,⟨e⟩⟩ := exists_factor_closedImmersion w
    (isClosedImmersion_ofAlgSpaceMap_ofScheme i) φ (by
      intro Z z
      obtain ⟨l,hl⟩ := fac Z z
      let y : (Rep(F.over)).X.toSchPseudofunctor.obj ⟨op Z⟩ :=
        (ULift.up (Discrete.mk l) : ULift.{1} (Discrete (Z ⟶ F.scheme)))
      refine ⟨y,⟨eqToIso ?_⟩⟩
      unfold w
      rw [StackOver.ofAlgSpaceMap_left]
      exact congrArg (fun h => (ULift.up (Discrete.mk h) : ULift.{1} (Discrete (Z ⟶ Y.scheme)))) hl)
  refine ⟨F,i,b,(fixedPointFunctor (T).X Y.over).map k.op fix,fun V z => ?_⟩
  have disc : IsDiscrete ((Rep(Y.over)).toOver.left.toSchPseudofunctor.obj V) := by
    rw [StackOver.ofAlgSpace_toOver_left]
    exact Pseudofunctor.isDiscrete_ofPresheaf_obj.{1} (yoneda.obj Y.scheme) V
  have he := disc.eq_of_hom ((e.hom.as.app V).toNatTrans.app z)
  change pt(w,V).obj (pt(b,V).obj z) = pt(φ,V).obj z at he
  unfold w at he
  rw [StackOver.ofAlgSpaceMap_left] at he
  exact congrArg (fun u => u.down.as) he
end HodgeAtoms

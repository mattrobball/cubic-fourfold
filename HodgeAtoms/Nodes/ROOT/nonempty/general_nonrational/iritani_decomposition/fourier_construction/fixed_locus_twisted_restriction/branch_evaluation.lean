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
set_option backward.isDefEq.respectTransparency false
open scoped Bicategory
open MonoidalCategory CartesianMonoidalCategory
/-- A branch component meeting the fixed target admits a stack evaluation
to that target, compatible with the ambient marked evaluation on every family. -/
theorem bigJFixed_branch_evaluation (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] (hT : IsSplitTorusOver T)
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (m : Fin n) {L : StackOver S}
    (p : StackOver.Hom L (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).toStackOver)
    {c : ConnectedComponents (StackPoints L.X)}
    (D : FixedComponentLocalizationInclusion
      (stableMapEquivariantChowStack Y T hT n β (𝟙 T)) p c)
    (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    (motion : (∃ t : 𝟙_ (Over S) ⟶ (T).X,
      let a := ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)).left
      ∃ (ca : i.left ≫ a = 𝟙 _ ≫ i.left) (cb : i.left ≫ 𝟙 Y.scheme = 𝟙 _ ≫ i.left),
        let M : F.scheme.Modules := i.left.conormal.obj
        let A : (Scheme.Modules.pullback (𝟙 F.scheme)).obj M ⟶ M := conormalSquareMap ca
        let B : (Scheme.Modules.pullback (𝟙 F.scheme)).obj M ⟶ M := conormalSquareMap cb
        Epi (A - B))) :
    let ev := D.component.left.vcomp (p.left.vcomp
      (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) m).left)
    ∀ u : (StackOver.ofSlice D.stack.val D.stack.property.1 D.stack.property.2).X.toSchPseudofunctor.obj ⟨op S⟩,
      (∃ l : S ⟶ F.scheme, l ≫ i.left = ((ev.app ⟨op S⟩).toFunctor.obj u).down.as) →
    let w := StackOver.ofAlgSpaceMap ((Over.post AlgSpace.ofScheme).map i)
    ∃ b : StackOver.Hom (OnBase D.stack) (Rep(F.over)),
      ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : (OnBase D.stack).X.toSchPseudofunctor.obj V),
        pt(w,V).obj (pt(b,V).obj z) = (ev.app V).toFunctor.obj z := by
  intro ev u hu w
  let φ := cmp D.component (cmp p (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) m))
  have fac := stableMapFixed_evaluation_factors Y hT n β m p D F i motion u hu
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
  refine ⟨b,fun V z => ?_⟩
  have disc : IsDiscrete ((Rep(Y.over)).toOver.left.toSchPseudofunctor.obj V) := by
    rw [StackOver.ofAlgSpace_toOver_left]
    exact Pseudofunctor.isDiscrete_ofPresheaf_obj.{1} (yoneda.obj Y.scheme) V
  exact disc.eq_of_hom ((e.hom.as.app V).toNatTrans.app z)
end HodgeAtoms

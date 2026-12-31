module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.absolute_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.chart_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.marked_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.absolute_theory.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.relative_evaluation.target
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.relative_evaluation.paste
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "D[" X "]" => schemeStack_isDeligneMumford X
local notation "Z[" X "]" => normalChartEtaleModule X
local notation "P[" f "]" => Scheme.Modules.pullback f
local notation "C[" f "]" => bigJFixed_pullback_comparison f
local notation "U[" f "," X "," Y "]" => dmModulePullback (schemeStackMap f) D[Y] D[X]

open MonoidalCategory
attribute [local instance] smallEtaleHasDerivedCategory
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
open Opposite
theorem seidelUnitQC : (Z[S].obj (𝟙_ (S).Modules)).IsQuasicoherent := by
    let L : FiniteLocallyFreeSheaf S := ⟨𝟙_ (S).Modules, by constructor <;> infer_instance⟩
    obtain ⟨q,hq,hfin⟩ := normalChartEtaleModule_frames_of_rank S L (L.rank default)
      (fun p => congrArg L.rank (Subsingleton.elim p _))
    have : q.IsFiniteType := ⟨fun i => ⟨Finite.of_equiv _ (Classical.choice (hfin i)).symm⟩⟩
    have := hq
    have := q.isFinitePresentation
    exact inferInstanceAs ((Z[S].obj L.obj).IsQuasicoherent)

theorem seidelPointFunctionalTests {M : StackOver S} {Y : Scheme.{0}}
    (hM : IsDeligneMumford M.X)
    (y : StackInGroupoids.Hom (schemeStack Y) (schemeStack S))
    (K : RelativeDmCotangentPresentation y)
    (Ob : RelativePerfectObstructionTheory M.toBase hM D[S].isAlgebraicStack)
    {E : DerivedCategory (DifferentialStackModules M.X)}
    (a : DerivedCategory.Q.obj Ob.resolution ⟶ E)
    {n : ℕ} (f : Fin n → StackInGroupoids.Hom M.X (schemeStack Y))
    (cell : ∀ m, @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.X.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      ((f m).vcomp y) (M.toBase.vcomp (Pseudofunctor.StrongTrans.id _))) :
    let hS := D[S]
    let hY := D[Y]
    let A := dmBaseDifferentials hY y
    let B := dmBaseDifferentials hM M.toBase
    let L := K.cotangentObject hY hS.isAlgebraicStack
    let q := dmCotangentToDifferentials (X := ⟨schemeStack Y,y⟩) hY K
    ∀ b : ∀ m, (dmStackDerivedPullback (f m) hY hM).obj L ⟶ E,
    (∀ m, ∃ v : (dmStackDerivedPullback (f m) hY hM).obj L ⟶ DerivedCategory.Q.obj Ob.resolution,
      v ≫ Ob.morphism = (RelativeDmCotangentDescent hY hM hS.isAlgebraicStack hS.isAlgebraicStack
        y M.toBase (f m) (𝟙 _) (cell m) K Ob.presentation).val ∧
      v ≫ a = b m) →
    ∃ df : ∀ m, (dmModulePullback (f m) hY hM).obj A ⟶ B,
      (∀ m, DmRelativeDifferentialOnSections hS hY hS hM y M.toBase (f m) (df m)) ∧
      ∀ (p : StackInGroupoids.Hom (schemeStack S) M.X) (V : Scheme.{0})
        (z : Fin n → (S ⟶ V)) (c : V ⟶ Y)
        (u : U[c,V,Y].obj A ⟶ Z[V].obj (𝟙_ V.Modules))
        (x : (dmStackDerivedPullback p hM hS).obj E ⟶ dmDegreeZero (Z[S].obj (𝟙_ (S).Modules))),
        (∀ m (h : p.vcomp (f m) = (schemeStackMap (z m)).vcomp (schemeStackMap c)),
          let φ := (dmModulePullbackCongr hY hS h).hom.app A ≫
            (dmModulePullbackComp (schemeStackMap (z m)) (schemeStackMap c) hS D[V] hY).inv.app A ≫
            U[z m,S,V].map u ≫ C[z m].inv.app (𝟙_ V.Modules) ≫
            Z[S].map (Scheme.Modules.pullbackObjUnitIso (z m)).hom
          (dmDerivedPullbackCompIso (f m) p hY hM hS).hom.app L ≫
            (dmStackDerivedPullback p hM hS).map (b m) ≫ x =
            (dmStackDerivedPullback (p.vcomp (f m)) hY hS).map q ≫
              dmDegreeZeroPullback (p.vcomp (f m)) hY hS A ≫
              (DerivedCategory.singleFunctor _ 0).map φ) →
        ∃ ψ : (dmModulePullback p hM D[S]).obj B ⟶ Z[S].obj (𝟙_ (S).Modules),
        ∀ m (j : StackInGroupoids.Hom (schemeStack S) (schemeStack Y))
          (e : j = p.vcomp (f m)) (h : j = (schemeStackMap (z m)).vcomp (schemeStackMap c)),
          (dmModulePullbackCongr D[Y] D[S] e).hom.app A ≫
            (dmModulePullbackComp p (f m) D[S] hM D[Y]).inv.app A ≫
            (dmModulePullback p hM D[S]).map (df m) ≫ ψ =
          (dmModulePullbackCongr D[Y] D[S] h).hom.app A ≫
            (dmModulePullbackComp (schemeStackMap (z m)) (schemeStackMap c) D[S] D[V] D[Y]).inv.app A ≫
            U[z m,S,V].map u ≫ C[z m].inv.app (𝟙_ V.Modules) ≫
            Z[S].map (Scheme.Modules.pullbackObjUnitIso (z m)).hom := by
  intro hS hY A B L q b lift
  obtain ⟨df,hdf,tests⟩ := seidelAbsoluteTests ⟨schemeStack Y,y⟩ M hY hM K Ob a f cell b lift
  refine ⟨df,hdf,?_⟩
  intro p V z c u x hx
  obtain ⟨ψ,hψ⟩ := tests (schemeStack S) hS p _ x
  refine ⟨ψ,?_⟩
  intro m j e h
  subst j
  rw [dmModulePullbackCongr_def, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  exact hψ m _ (hx m h)
end HodgeAtoms

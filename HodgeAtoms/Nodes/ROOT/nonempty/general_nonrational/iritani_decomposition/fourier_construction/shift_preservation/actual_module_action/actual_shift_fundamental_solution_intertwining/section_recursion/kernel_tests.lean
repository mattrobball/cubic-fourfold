module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_functional_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.absolute_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.chart_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.marked_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.absolute_theory.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.relative_evaluation.target
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.relative_evaluation.paste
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
set_option backward.isDefEq.respectTransparency true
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
set_option cleanup.letToHave false in
theorem seidelKernelTests (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hT : IsSplitTorusOver T₁) [ModObj (T₁).X Y.over] :
    let M := stableMapDMRealization Y n β
    let hS := D[S]
    let hY := D[Y.scheme]
    let y : StackInGroupoids.Hom (schemeStack Y.scheme) (schemeStack S) := schemeStackMap Y.structureMap
    let A := dmBaseDifferentials hY y
    let f : Fin n → StackInGroupoids.Hom M.X (schemeStack Y.scheme) := fun m => (stableMapMarkedEvaluationOver Y T₁ hT n β (𝟙 T₁) m).left
    ∀ (hM : IsDeligneMumford M.X) (Ob : RelativePerfectObstructionTheory M.toBase hM hS.isAlgebraicStack),
      IsStableMapAbsoluteObstructionArrow Y n β hM hS.isAlgebraicStack Ob →
    let B := dmBaseDifferentials hM M.toBase
    ∃ df : ∀ m, (dmModulePullback (f m) hY hM).obj A ⟶ B,
      (∀ m, DmRelativeDifferentialOnSections hS hY hS hM y M.toBase (f m) (df m)) ∧
      ∀ (g : StackOver.Hom (schemeOverStack (Over.mk (𝟙 S))) M)
        (V : Scheme.{0}) (t : V ⟶ S) (z : Fin n → (S ⟶ V)) (hz : ∀ i, z i ≫ t = 𝟙 S)
        (R : (V ⟶ Y.scheme) → Prop),
      let p := g.left
    (∀ u : letI := degreeStableMapProperty_isClosed Y n β
        (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk (𝟙 S))⟩,
      (∀ i, (degreeEvaluationOver Y n β (Over.mk (𝟙 S)) i u).left =
        (fib[(stableMapMarkedEvaluationOver Y T₁ hT n β (𝟙 T₁) i).left,⟨op S⟩].obj
          (fib[p,⟨op S⟩].obj ⟨⟨𝟙 S⟩⟩)).down.as) →
      ∃ (c : V ⟶ Y.scheme) (e : V ≅ u.obj.of.obj.curve.total), R c ∧
        e.hom ≫ u.obj.of.obj.curve.toBase = t ∧
        (∀ i, z i ≫ e.hom = u.obj.of.obj.curve.marking i) ∧
        c = e.hom ≫ u.obj.of.obj.map ≫ Limits.pullback.fst Y.structureMap (𝟙 S) ∧
        Mono u.obj.of.obj.map) →
      ∃ c : V ⟶ Y.scheme, R c ∧
        ∀ u : U[c,V,Y.scheme].obj A ⟶ Z[V].obj (𝟙_ V.Modules),
        ∃ ψ : (dmModulePullback p hM D[S]).obj B ⟶ Z[S].obj (𝟙_ (S).Modules),
        ∀ m (j : StackInGroupoids.Hom (schemeStack S) (schemeStack Y.scheme))
          (e : j = p.vcomp (f m)) (h : j = (schemeStackMap (z m)).vcomp (schemeStackMap c)),
          (dmModulePullbackCongr D[Y.scheme] D[S] e).hom.app A ≫
            (dmModulePullbackComp p (f m) D[S] hM D[Y.scheme]).inv.app A ≫
            (dmModulePullback p hM D[S]).map (df m) ≫ ψ =
          (dmModulePullbackCongr D[Y.scheme] D[S] h).hom.app A ≫
            (dmModulePullbackComp (schemeStackMap (z m)) (schemeStackMap c) D[S] D[V] D[Y.scheme]).inv.app A ≫
            U[z m,S,V].map u ≫ C[z m].inv.app (𝟙_ V.Modules) ≫
            Z[S].map (Scheme.Modules.pullbackObjUnitIso (z m)).hom := by
  intro M hS hY y A f hM Ob hOb B
  obtain ⟨D,hf,tr,abs,j,hm⟩ := seidelAbsoluteTheory Y n β hM hS.isAlgebraicStack Ob hOb
  obtain ⟨μ⟩ := D.exists_curveModel
  let T := D.theory
  let K := RelativeDmCotangentPresentation.ofSmoothAtlas (f := y) hY hS.isAlgebraicStack T.aS
  let cell (i : Fin n) : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.X.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      ((f i).vcomp y) (M.toBase.vcomp (Pseudofunctor.StrongTrans.id _)) :=
    eqToIso (show (f i).vcomp y = M.toBase from
      Over.w (stableMapMarkedEvaluationOver Y T₁ hT n β (𝟙 T₁) i)) ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) M.toBase).symm
  obtain ⟨a,hc,k,hk,hbij⟩ := seidelTargetKernel D.p D.q T
  choose σ r θ hs using fun i => seidelMarkedLift μ T₁ hT (𝟙 T₁) i Ob hf tr abs j
    ⟨_,hm⟩ (cell i) a hc k hk
  let Y' : StackOver S := ⟨schemeStack Y.scheme,y⟩
  have H := seidelPointFunctionalTests (M := M) (Y := Y.scheme) hM y K Ob
    (E := DerivedCategory.Q.obj T.pot.resolution) (j.hom ≫ abs.homotopyFiber.inclusion) f cell
  choose w hw using fun m => (hs m).2
  let b := fun m => w m ≫ j.hom ≫ abs.homotopyFiber.inclusion
  have H' := H b
  have H'' := H' (fun m => ⟨w m,(hw m).1,rfl⟩)
  refine H''.elim fun df ht => ⟨df, ht.1, ?_⟩
  intro g V t z hz R p geo
  have hg : (fib[M.toBase,⟨op S⟩].obj (fib[p,⟨op S⟩].obj ⟨⟨𝟙 S⟩⟩)).down.as = 𝟙 S := by
    exact (g.str_app S ⟨⟨𝟙 S⟩⟩).trans (Category.id_comp (𝟙 S))
  have point := seidelPointChart μ hT p hg t z hz R geo
  have rigid := point.1
  refine point.2.elim fun c hh => hh.elim fun v Hc => ⟨c,Hc.1,?_⟩
  have sq := Hc.2.1
  let η := Classical.choice Hc.2.2.1
  have hmark := Hc.2.2.2
  intro u
  refine (seidelChartCanonical hM T.hU hS D[V] sq).elim fun δ hδ => ?_
  let N := Z[S].obj (𝟙_ (S).Modules)
  have hN : N.IsQuasicoherent := seidelUnitQC
  have htest := hδ k (dmDegreeZero N) (hbij (Over.mk (𝟙 S)) g N hN 0)
  refine (seidelChartRestriction hM T.hU t c η δ rigid Stack.schemeStackMap_id_eq.symm
    (dmCotangentToDifferentials (X := Y') hY K) k u htest).elim fun x hx => ht.2 p V z c u x ?_
  intro m h
  let α := Classical.choice (hmark m (σ m) (r m) (hs m).1)
  have he := (congrArg schemeStackMap (hz m).symm).trans (schemeStackMap_comp_eq (z m) t)
  have hv := hx (z m) (hz m).symm he _ h (σ m) (f m) (r m) (θ m) α (Iso.refl _)
  dsimp only [Iso.trans_hom, NatTrans.comp_app] at hv
  rw [dmEtaleDerivedTwoMorphism_refl_app, Category.id_comp] at hv
  dsimp only [b]
  erw [(hw m).2]
  exact hv
end HodgeAtoms

module
public import StacksCore.CategoryTheory.Abelian.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_section_transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.pullback_model.chartPullback_mate
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_open_evaluation
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj.api
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "ModE[" T "]" => SheafOfModules.{1} (ringCatSheaf
  (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
local notation "E[" U "]" => etaleZariskiRingedToposMorphism U
local notation "L[" U "]" => nativeZariskiModuleLift U
set_option quotPrecheck false in
local notation "η[" T ", " M ", " W ", " s "]" =>
  ((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app
    ((nativeZariskiPresheafLift T).obj M)).app (op (AsSmall.equiv.functor.obj W)) (ULift.up s)

set_option quotPrecheck false in
local notation "Z[" T "]" => SheafOfModules.{1} (ringCatSheaf
  (zariskiLiftedCommRingSheaf.{0,1} T).1)
set_option quotPrecheck false in
local notation "G[" g ", " U ", " V "]" =>
  inducedEtaleRingedToposMorphism (schemeStackMap g)
    (schemeStack_isDeligneMumford U)
    (schemeStack_isDeligneMumford V)

open scoped Bicategory Pseudofunctor.StrongTrans
local notation "D[" A "]" => schemeStack_isDeligneMumford A
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] Sheaf.modulePullback inducedEtaleRingedToposMorphism
-- Match the finite-limit instance on additive groups in the two direct image formulas.
attribute [local instance 2000] CategoryTheory.Regular.toHasFiniteLimits
set_option cleanup.letToHave false in
theorem schemeOpenRealization_compare_mate {U V : Scheme.{0}} (g : V ⟶ U)
    {M : U.Modules} {N : V.Modules} {A : ModE[U]} {B : ModE[V]}
    (R : schemeOpenRealization M A) (S : schemeOpenRealization N B)
    (d : (Scheme.Modules.pullback g).obj M ⟶ N) :
    ∀ (k : (Sheaf.moduleDirectImage (E[U])).obj A ⟶ (Sheaf.moduleDirectImage (E[V]) ⋙ Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{0,1} g)).obj B)
      (α : (L[V]).obj ((Scheme.Modules.pullback g).obj M) ⟶ ((Sheaf.moduleDirectImage (E[V])).obj B)),
    α = (L[V]).map d ≫ S.lift.hom →
    let lhs := (Sheaf.modulePullbackDirectImageAdjunction _ _ (zariskiLiftedRingedToposMorphism.{0,1} g)).homEquiv ((L[U]).obj M) ((Sheaf.moduleDirectImage (E[V])).obj B) ((nativeZariskiLift_pullback g).app M ≫ α)
    let rhs := (Sheaf.modulePullbackDirectImageAdjunction _ _ (E[U])).homEquiv
        ((L[U]).obj M) A R.iso.hom ≫ k
    lhs = rhs →
    ∀ (W : U.Opens) (s : Γ(M, W)) (y : B.val.obj (op ((opensEtaleObjects V).obj (g ⁻¹ᵁ W)))),
      k.val.app (op (AsSmall.equiv.functor.obj W)) (R.sections W s) = y →
      S.sections (g ⁻¹ᵁ W) (d.app (g ⁻¹ᵁ W) (g.pullbackSections M W s)) = y := by
  intro k α ha lhs rhs hk W s y hy
  exact (schemeOpenRealization_compare g R S d k α ha hk W s).trans hy


unseal dmModulePullback in
set_option cleanup.letToHave false in
/-- Transport along an étale pullback arrow between realized modules is given on all
opens by the corresponding ordinary module map evaluated on pulled back sections. -/
theorem schemeOpenRealization_pullback {U V : Scheme.{0}} (g : V ⟶ U)
    {M : U.Modules} {N : V.Modules} {A : ModE[U]} {B : ModE[V]}
    (R : schemeOpenRealization M A) (S : schemeOpenRealization N B)
    (m : (dmModulePullback (schemeStackMap g) (D[U]) (D[V])).obj A ⟶ B) :
    ∃ d : (Scheme.Modules.pullback g).obj M ⟶ N,
      ((normalChartEtaleModulePullbackComparison g).hom.app M ≫
        (dmModulePullback (schemeStackMap g) (D[U]) (D[V])).map R.iso.hom ≫ m =
        (normalChartEtaleModule V).map d ≫ S.iso.hom) ∧
      ∀ (W : U.Opens) (s : Γ(M, W)),
        S.sections (g ⁻¹ᵁ W) (d.app (g ⁻¹ᵁ W) (g.pullbackSections M W s)) =
          schemeOpenEvaluation g m W (R.sections W s) := by
  refine (realizedArrow_of_adjoint_iso N B S.lift S.iso S.adj
    ((Scheme.Modules.pullback g).obj M)
    ((normalChartEtaleModulePullbackComparison g).hom.app M ≫
      (dmModulePullback (schemeStackMap g) (D[U]) (D[V])).map R.iso.hom ≫ m)).elim ?_
  intro d hd
  refine ⟨d, hd.1, fun W s => ?_⟩
  refine schemeOpenRealization_compare_mate g R S d _ _
    ?_ (schemeOpenMateMap_eq g M A B (D[U]) (D[V]) R.iso m) W s _ ?_
  · as_aux_lemma => exact hd.2
  refine schemeOpenMateMap_apply g m
    (Sheaf.modulePullbackDirectImageAdjunction _ _ (G[g, U, V]))
    ?_ W (R.sections W s)
  as_aux_lemma => exact eq_of_heq (dmModulePullbackAdj_heq (schemeStackMap g) (D[U]) (D[V])).symm

end HodgeAtoms.Stack

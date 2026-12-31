module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_same_arrow
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_excess_top_chern.excess_cone_direct_sum
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.algebra
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.cone
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.excess_unique

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

/-- **Adding a bundle to the obstruction space.** Let `E` be an obstruction theory of `W` over `B`
and `N` a bundle of rank `c`. The sum of the complex of `E` with `N^∨` in degree `-1` is an
obstruction theory, with the arrow of `E` on the first summand and zero on the second. Its virtual
class is the cap of the class of `E` with the top Chern class of `N`. -/
theorem exists_obstructionTheory_add_bundle
    {k : Type} [Field k] {W B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hW : IsSeparatedDMFiniteType W) (hB : SmoothAlgebraicStackOfDimension B b)
    (q : StackOver.Hom W B) {t₁ t₀ : ℕ}
    (E : RelativePerfectObstructionTheory q.left hW.1 hB.1)
    (hE : BehrendFantechiConeWitness hW hB q E t₁ t₀)
    (N : StackFiniteLocallyFreeModule W.X) (c : ℕ)
    (hN : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = c)
    (P : DifferentialStackModules W.X)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ≅ P) :
    ∃ (E' : RelativePerfectObstructionTheory q.left hW.1 hB.1)
      (hp : E'.presentation = E.presentation)
      (hE' : BehrendFantechiConeWitness hW hB q E' (t₁ + c) t₀)
      (α : DerivedCategory.Q.obj E'.resolution ≅
        DerivedCategory.Q.obj E.resolution ⊞ (dmDegreeZero P)⟦(1 : ℤ)⟧),
      E'.morphism = α.hom ≫ biprod.desc E.morphism 0 ≫
        eqToHom (congrArg (fun R => R.cotangentObject hW.1 hB.1) hp.symm) ∧
      behrendFantechiVirtualClass hW hB q E' hE' =
        rationalChowReindex (X := W.X)
          (show b + (t₀ : ℤ) - t₁ - c = b + t₀ - ((t₁ + c : ℕ) : ℤ) by push_cast; ring)
          (chernOperationsDMStacks W hW N c hN c _ (behrendFantechiVirtualClass hW hB q E hE)) := by
  obtain ⟨E', hp, β, α, hα, hm⟩ := exists_obstructionTheory_biprod hW hB q E P N ε
  obtain ⟨H, J, hJ⟩ := exists_coneWitness_biprod hW hB q E hE N c hN P ε E' hp β α hα hm
  refine ⟨E', hp, J, α, hm, ?_⟩
  have h := ordinaryExcessConeGysin_unique H N c hN hJ
    (ordinaryExcessConeGysin_of_behrendFantechi H N c hN)
  rw [behrendFantechiVirtualClass_sameArrow hW hB q E hE H, ← h, rationalChowReindex_trans,
    rationalChowReindex_rfl]

end HodgeAtoms

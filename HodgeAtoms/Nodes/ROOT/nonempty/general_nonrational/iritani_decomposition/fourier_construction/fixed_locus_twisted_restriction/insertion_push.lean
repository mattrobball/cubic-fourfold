module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_push
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trivial_push
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lift_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.descent
public section
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped TensorProduct Classical
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2

local notation "Lloc" => Localization (equivariantChowDenominators.{0} 1)
local notation "Laur" => LaurentPolynomial ℂ

/-- Pairing a pushed localized class with a polynomial insertion equals
pairing the original class with the pullback on coarse spaces. -/
theorem bigJFixed_insertion_push
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (Base(F)))
    (G : FppfSliceStack SpecC) (hg : IsSeparatedDMFiniteType (Base(G)))
    {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T) G G
      (trivialCoherentAction (yonedaGrp.obj T) G.val) (𝟙 _) d)
    {dF : _} (hdF : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) dF) :
    let X := trivialEquivariantDMStack G hg 1
    let Z := trivialEquivariantDMStack F hF 1
    let q := (trivialActionQuotientProjection T G d hd).left
    let π := (trivialActionQuotientProjection T F dF hdF).left
    ∀ (f : X.action.action ⟶ Z.action.action) (g : StackOver.Hom (Base(G)) (Base(F))),
    @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp g.left)
      ((equivariantQuotientMap X Z f).vcomp π) →
    ∀ (hf : IsProperMorphismDMStacks X.isDM Z.isDM
        (coherentActionUnderlyingMap T X.stack X.action Z.stack Z.action f))
      (proper : IsProperMorphismDMStacks hg hF g)
    (pG : dmFiniteTypeProperStacks.IsProperStack (Base(G))) (pF : dmFiniteTypeProperStacks.IsProperStack (Base(F)))
    {A B : Over (AlgSpace.ofScheme.obj SpecC)} (πG : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace A))
    (hcG : coarseModuliSpaceDMStack (Base(G)) hg.1 hg.2.1 hg.2.2 A.left πG.left)
    (πF : StackOver.Hom (Base(F)) (StackOver.ofAlgSpace B))
    (hcF : coarseModuliSpaceDMStack (Base(F)) hF.1 hF.2.1 hF.2.2 B.left πF.left)
    (coarseMap : A ⟶ B) (hcoarseMap : Nonempty (Pseudofunctor.StrongTrans.Modification
      (πG.left.vcomp (HodgeAtoms.Stack.ofPresheafHom coarseMap.left.hom)) (g.left.vcomp πF.left)))
    (coeff : Lloc →+* Laur)
    (p : Polynomial (OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj B) ℂ))
    (x : LocalizedEquivariantChow X),
    bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj B)
      (localizedTrivialActionBettiCycleClass 1 F hF pF πF hcF coeff
        (localizedEquivariantChowPushforward X Z f hf x)) p =
    bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj A)
      (localizedTrivialActionBettiCycleClass 1 G hg pG πG hcG coeff x)
      (p.map (ordinaryCohomologyPullback ℂ (complexAlgebraicSpaceRealization.map coarseMap).hom).toRingHom) := by
  intro X Z q π f g cell hf proper pG pF A B πG hcG πF hcF coarseMap hcoarseMap coeff p x
  let a := (ordinaryCohomologyPullback ℂ (complexAlgebraicSpaceRealization.map coarseMap).hom).toRingHom
  obtain ⟨P,hP⟩ := bigJFixed_component_linear _ p
  obtain ⟨Q,hQ⟩ := bigJFixed_component_linear _ (p.map a)
  rw [← hP, ← hQ]
  have hh := (SetLike.ext_iff.mp (localizedTrivialActionBettiGeneration 1 G hg pG) x).mpr
    Submodule.mem_top
  induction hh using Submodule.span_induction with
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ ih =>
    rw [map_smul, localizedTrivialActionBettiCycleClass_smul,
      localizedTrivialActionBettiCycleClass_smul, map_smul, map_smul, ih]
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    dsimp only
    rw [trivialEquivariantChowLift_independent 1 G hg i.1.2 hd,
      bigJFixed_trivial_push F hF G hg hd hdF f g cell hf proper,
      localizedTrivialActionBettiCycleClass_lift, localizedTrivialActionBettiCycleClass_lift,
      hP, hQ, bigJFixed_ordinary_scalar, bigJFixed_ordinary_scalar]
    symm
    refine Eq.trans (Finset.sum_subset (Polynomial.support_map_subset a p) ?_) ?_
    · intro l _ hl
      rw [Polynomial.notMem_support_iff.mp hl]
      simp
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [Polynomial.coeff_map]
      exact congrArg (fun c : ℂ => LaurentPolynomial.T (l : ℤ) * algebraMap ℂ Laur c)
        (bigJFixed_coarse_push hg hF g proper pG pF πG hcG πF hcF coarseMap hcoarseMap
          (p.coeff l) i.2.1 i.2.2).symm

end HodgeAtoms

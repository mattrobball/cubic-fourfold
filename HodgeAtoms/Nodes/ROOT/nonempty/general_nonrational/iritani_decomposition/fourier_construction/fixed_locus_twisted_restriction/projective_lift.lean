module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cycle_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projective_coarse
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.generator_push
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_functional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_scalar.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_negative
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped TensorProduct Pseudofunctor.StrongTrans

namespace HodgeAtoms
open Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Laur" => LaurentPolynomial ℂ
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
open scoped Bicategory MonObj

/-- Project a homogeneous lift to a projective evaluation target in every
integer dimension, retaining the whole polynomial insertion. -/
theorem bigJFixed_projective_lift (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (Base(G)) hG.1 hG.2.1 hG.2.2 M.left π.left)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T') G G
      (trivialCoherentAction (yonedaGrp.obj T') G.val) (𝟙 _) d)
    {Q : StackOver S} (hQ : IsSeparatedDMFiniteType Q) (hp : dmFiniteTypeProperStacks.IsProperStack Q)
    (ρ : StackOver.Hom Q (Base(G))) (hρ : IsProperMorphismDMStacks hQ hG ρ)
    (P : Over S) [AlgebraicGeometry.IsIntegral P.left] [IsLocallyNoetherian P.left]
    [IsProjective P.hom] [LocallyOfFiniteType (P.left ↘ S)]
    (hP : IsSeparatedDMFiniteType Rep(P))
    (ev : StackOver.Hom Q Rep(P)) (hev : IsProperMorphismDMStacks hQ hP ev)
    (w : Polynomial (OrdinaryCohomologyRing (ComplexPoint P) ℂ))
    (v : Polynomial (OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj M) ℂ))
    (test : ∀ (l : ℤ) (Z : Over S) (u : StackOver.Hom Rep(Z) Q)
      (c : Z ⟶ P) (g : (Over.post AlgSpace.ofScheme).obj Z ⟶ M),
      schemeStackMap c.left = u.left.vcomp ev.left →
      HodgeAtoms.Stack.ofPresheafHom g.left.hom = (u.left.vcomp ρ.left).vcomp π.left →
      ordinaryCohomologyPullback ℂ (complexAnalytification.map c).hom (w.toLaurent.coeff l) =
        ordinaryCohomologyPullback ℂ (complexAlgebraicSpaceSchemeMap Z g).hom (v.toLaurent.coeff l))
    (i : ℤ) (y : rationalChowGroup Q.X i) :
    let X := trivialEquivariantDMStack G hG 1
    bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj M)
      (localizedTrivialActionBettiCycleClass 1 G hG hproper π hc coeff
        (localizedHomogeneousChowClass X i (trivialEquivariantChowLift 1 G hG hd i
          (chowProperPushforward ℂ i hQ hG ρ hρ y)))) v =
    bigJFixed_componentScalar (TopCat.of (ComplexPoint P))
      (DirectSum.lmap (fun m : ℕ => TensorProduct.mk ℚ Laur
        (Homology ℚ (TopCat.of (ComplexPoint P)) m : Type) 1)
        (projectiveCycleClassTotal P i ((chowGroupSchemeStackHom ℂ P.left i).toIntLinearMap.baseChange ℚ
          (chowProperPushforward ℂ i hQ hP ev hev y)))) w := by
  intro X
  cases i with
  | negSucc n =>
    let _ := rationalChowGroup_subsingleton_of_neg Q.X (Int.negSucc n) (by omega)
    rw [Subsingleton.elim y 0, (projectiveCycleClassTotal_apply P).2]
    obtain ⟨a, ha⟩ := bigJFixed_component_linear (complexAlgebraicSpaceRealization.obj M) v
    obtain ⟨b, hb⟩ := bigJFixed_component_linear (TopCat.of (ComplexPoint P)) w
    rw [← ha, ← hb, localizedHomogeneousChowClass_eq,
      map_zero (chowProperPushforward ℂ _ hQ hG ρ hρ), map_zero (trivialEquivariantChowLift 1 G hG hd _),
      map_zero, LocalizedEquivariantChow.tmul_zero]
    simp only [map_zero]
  | ofNat t =>
    rw [(projectiveCycleClassTotal_apply P).1, DirectSum.lmap_lof]
    have h := localizedTrivialActionBettiCycleClass_lift 1 G hG hproper π hc coeff hd t
      (chowProperPushforward ℂ t hQ hG ρ hρ y)
    unfold X
    refine (congrArg (fun z => bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj M) z v) h).trans ?_
    ext l
    refine (bigJFixed_single_scalar (complexAlgebraicSpaceRealization.obj M) (2*t) _ v l).trans ?_
    refine Eq.trans ?_ (bigJFixed_single_scalar (TopCat.of (ComplexPoint P)) (2*t) _ w l).symm
    exact (bigJFixed_projective_coarse hG hproper π hc hQ hp ρ hρ P hP ev hev
      (w.toLaurent.coeff l) (v.toLaurent.coeff l) (test l) t y).symm

end HodgeAtoms

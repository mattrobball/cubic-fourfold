module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cycle_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.generator_push
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped TensorProduct Pseudofunctor.StrongTrans

namespace HodgeAtoms
open Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)
set_option backward.isDefEq.respectTransparency false

/-- Pairing a cycle through a proper coarse presentation or through a projective
evaluation gives the same scalar if both tests agree on projective generators. -/
theorem bigJFixed_projective_coarse
    {G : StackOver S} (hG : IsSeparatedDMFiniteType G)
    (hproper : dmFiniteTypeProperStacks.IsProperStack G)
    {A : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom G (StackOver.ofAlgSpace A))
    (hc : coarseModuliSpaceDMStack G hG.1 hG.2.1 hG.2.2 A.left π.left)
    {M : StackOver S} (hM : IsSeparatedDMFiniteType M) (hp : dmFiniteTypeProperStacks.IsProperStack M)
    (ρ : StackOver.Hom M G) (hρ : IsProperMorphismDMStacks hM hG ρ)
    (P : Over S) [AlgebraicGeometry.IsIntegral P.left] [IsLocallyNoetherian P.left]
    [IsProjective P.hom] [LocallyOfFiniteType (P.left ↘ S)]
    (hP : IsSeparatedDMFiniteType Rep(P))
    (ev : StackOver.Hom M Rep(P)) (hev : IsProperMorphismDMStacks hM hP ev)
    (w : OrdinaryCohomologyRing (ComplexPoint P) ℂ)
    (v : OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj A) ℂ)
    (test : ∀ (Z : Over S) (u : StackOver.Hom Rep(Z) M)
      (c : Z ⟶ P) (g : (Over.post AlgSpace.ofScheme).obj Z ⟶ A),
      schemeStackMap c.left = u.left.vcomp ev.left →
      HodgeAtoms.Stack.ofPresheafHom g.left.hom = (u.left.vcomp ρ.left).vcomp π.left →
      ordinaryCohomologyPullback ℂ (complexAnalytification.map c).hom w =
        ordinaryCohomologyPullback ℂ (complexAlgebraicSpaceSchemeMap Z g).hom v)
    (t : ℕ) (y : rationalChowGroup M.X (t : ℤ)) :
    mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint P)) (2*t) (w (2*t))
      (projectiveCycleClass P (t : ℤ) ((chowGroupSchemeStackHom ℂ P.left (t : ℤ)).toIntLinearMap.baseChange ℚ
        (chowProperPushforward ℂ t hM hP ev hev y))) =
    mixedKroneckerPairing ℂ (complexAlgebraicSpaceRealization.obj A) (2*t) (v (2*t))
      (properDMStackBettiCycleClass hG hproper π hc t (chowProperPushforward ℂ t hM hG ρ hρ y)) := by
  rw [chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom]
  let cP := (exists_addEquiv_chowGroup_schemeStack ℂ P.left (t : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ
  let l := (mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint P)) (2*t) (w (2*t))).comp
    ((projectiveCycleClass P (t : ℤ)).comp (cP.comp (chowProperPushforward ℂ t hM hP ev hev)))
  let r := (mixedKroneckerPairing ℂ (complexAlgebraicSpaceRealization.obj A) (2*t) (v (2*t))).comp
    ((properDMStackBettiCycleClass hG hproper π hc t).comp (chowProperPushforward ℂ t hM hG ρ hρ))
  refine LinearMap.congr_fun (bigJFixed_cycle_ext hM hp t l r ?_) y
  intro Z hI hNo hPr hSm u hu x
  let : Smooth Z.hom := SmoothOfRelativeDimension.smooth (n := t) (f := Z.hom)
  let : Z.left.Over S := ⟨Z.hom⟩
  let : LocallyOfFiniteType (Z.left ↘ S) := inferInstanceAs (LocallyOfFiniteType Z.hom)
  let f := @CategoryStruct.comp (Over (schemeStack S)) _ Rep(Z).toOver M.toOver G.toOver u ρ
  obtain ⟨c,g,hc',hg⟩ := bigJFixed_test_maps Z P
    (@CategoryStruct.comp (Over (schemeStack S)) _ Rep(Z).toOver M.toOver Rep(P).toOver u ev)
    (@CategoryStruct.comp (Over (schemeStack S)) _ Rep(Z).toOver G.toOver _ f π)
  have hw := test Z u c g hc' hg
  refine (bigJFixed_generator_push Z P M hM (schemeStackOver_dm_ft Z) hP u hu ev hev c
    (fun U a => by rw [hc']; rfl) t x w).trans ?_
  rw [hw]
  let cZ := (exists_addEquiv_chowGroup_schemeStack ℂ Z.left (t : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ
  have hn := mixedKroneckerPairing_naturality ℂ (complexAlgebraicSpaceSchemeMap Z g)
    (2*t) (v (2*t)) (projectiveCycleClass Z (t : ℤ) (cZ x))
  rw [← ordinaryCohomologyPullback_apply ℂ (complexAlgebraicSpaceSchemeMap Z g) v (2*t)] at hn
  refine hn.trans (congrArg (mixedKroneckerPairing ℂ _ (2*t) (v (2*t))) ?_)
  have hval := properDMStackBettiCycleClass_pushforward hG hproper π hc t Z f g
    (by rw [hg]; exact ⟨Pseudofunctor.StrongTrans.Modification.id (f.left.vcomp π.left)⟩) x
  rw [chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom] at hval
  exact hval.symm.trans (congrArg (properDMStackBettiCycleClass hG hproper π hc t)
    (LinearMap.congr_fun (chowProperPushforward_comp ℂ (t : ℤ) (schemeStackOver_dm_ft Z)
      hM hG u ρ hu hρ).2 x))

end HodgeAtoms

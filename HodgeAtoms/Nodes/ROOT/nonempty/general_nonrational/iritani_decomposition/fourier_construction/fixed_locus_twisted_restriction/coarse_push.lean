module
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».stack_layer.complex_algebraic_space_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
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
/-- The pairing of an ordinary Betti class with an insertion is compatible
with proper pushforward and pullback on the coarse moduli spaces. -/
theorem bigJFixed_coarse_push
    {G F : StackOver S} (hG : IsSeparatedDMFiniteType G) (hF : IsSeparatedDMFiniteType F)
    (g : StackOver.Hom G F) (proper : IsProperMorphismDMStacks hG hF g)
    (pG : dmFiniteTypeProperStacks.IsProperStack G) (pF : dmFiniteTypeProperStacks.IsProperStack F)
    {A B : Over (AlgSpace.ofScheme.obj S)} (πG : StackOver.Hom G (StackOver.ofAlgSpace A))
    (hcG : coarseModuliSpaceDMStack G hG.1 hG.2.1 hG.2.2 A.left πG.left)
    (πF : StackOver.Hom F (StackOver.ofAlgSpace B))
    (hcF : coarseModuliSpaceDMStack F hF.1 hF.2.1 hF.2.2 B.left πF.left)
    (μ : A ⟶ B) (hμ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (πG.left.vcomp (HodgeAtoms.Stack.ofPresheafHom μ.left.hom)) (g.left.vcomp πF.left)))
    (v : OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj B) ℂ)
    (t : ℕ) (y : rationalChowGroup G.X (t : ℤ)) :
    mixedKroneckerPairing ℂ (complexAlgebraicSpaceRealization.obj B) (2*t) (v (2*t))
      (properDMStackBettiCycleClass hF pF πF hcF t (chowProperPushforward ℂ t hG hF g proper y)) =
    mixedKroneckerPairing ℂ (complexAlgebraicSpaceRealization.obj A) (2*t)
      ((ordinaryCohomologyPullback ℂ (complexAlgebraicSpaceRealization.map μ).hom v) (2*t))
      (properDMStackBettiCycleClass hG pG πG hcG t y) := by
  let l := (mixedKroneckerPairing ℂ (complexAlgebraicSpaceRealization.obj B) (2*t) (v (2*t))).comp
    ((properDMStackBettiCycleClass hF pF πF hcF t).comp (chowProperPushforward ℂ t hG hF g proper))
  let r := (mixedKroneckerPairing ℂ (complexAlgebraicSpaceRealization.obj A) (2*t)
    ((ordinaryCohomologyPullback ℂ (complexAlgebraicSpaceRealization.map μ).hom v) (2*t))).comp
      (properDMStackBettiCycleClass hG pG πG hcG t)
  refine LinearMap.congr_fun (bigJFixed_cycle_ext hG pG t l r ?_) y
  intro Z hI hNo hPr hSm u hu x
  let : Smooth Z.hom := SmoothOfRelativeDimension.smooth (n := t) (f := Z.hom)
  let : Z.left.Over S := ⟨Z.hom⟩
  let : LocallyOfFiniteType (Z.left ↘ S) := inferInstanceAs (LocallyOfFiniteType Z.hom)
  let f := @CategoryStruct.comp (Over (schemeStack S)) _ Rep(Z).toOver G.toOver F.toOver u g
  obtain ⟨_,a,_,ha⟩ := bigJFixed_test_maps Z Z (𝟙 Rep(Z).toOver)
    (@CategoryStruct.comp (Over (schemeStack S)) _ Rep(Z).toOver G.toOver _ u πG)
  change HodgeAtoms.Stack.ofPresheafHom a.left.hom = u.left.vcomp πG.left at ha
  have hb : HodgeAtoms.Stack.ofPresheafHom (a ≫ μ).left.hom = f.left.vcomp πF.left := by
    have hm := strongTrans_eq_of_modification_ofAlgSpace (M := B.left) hμ
    refine (ofPresheafHom_comp_algSpace (A := AlgSpace.ofScheme.obj Z.left)
      (B := A.left) (C := B.left) a.left.hom μ.left.hom).trans ?_
    change _ = (u.left.vcomp g.left).vcomp πF.left
    rw [ha, strongTrans_vcomp_assoc, strongTrans_vcomp_assoc]
    exact congrArg (fun k => u.left.vcomp k) hm
  have h₁ := properDMStackBettiCycleClass_pushforward hG pG πG hcG t Z u a
    (by rw [ha]; exact ⟨Pseudofunctor.StrongTrans.Modification.id _⟩) x
  have h₂ := properDMStackBettiCycleClass_pushforward hF pF πF hcF t Z f (a ≫ μ)
    (by rw [hb]; exact ⟨Pseudofunctor.StrongTrans.Modification.id _⟩) x
  have hcomp := LinearMap.congr_fun
    (chowProperPushforward_comp ℂ (t : ℤ) (schemeStackOver_dm_ft Z) hG hF u g hu proper).2 x
  have hmap : complexAlgebraicSpaceSchemeMap Z (a ≫ μ) =
      complexAlgebraicSpaceSchemeMap Z a ≫ complexAlgebraicSpaceRealization.map μ := by
    rw [← schemeMap_comp_map Z (a ≫ μ), ← schemeMap_comp_map Z a,
      complexAlgebraicSpaceRealization.map_comp, Category.assoc]
  rw [hmap, homologyMap_comp, LinearMap.comp_apply, ← h₁] at h₂
  have hn := mixedKroneckerPairing_naturality ℂ (complexAlgebraicSpaceRealization.map μ)
    (2*t) (v (2*t)) (properDMStackBettiCycleClass hG pG πG hcG t
      (chowProperPushforward ℂ t (schemeStackOver_dm_ft Z) hG u hu x))
  rw [← ordinaryCohomologyPullback_apply ℂ (complexAlgebraicSpaceRealization.map μ) v (2*t)] at hn
  exact (congrArg (mixedKroneckerPairing ℂ _ (2*t) (v (2*t)))
    ((congrArg (properDMStackBettiCycleClass hF pF πF hcF t) hcomp.symm).trans h₂)).trans hn.symm
end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.deformation_specialization.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization.first_chern
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_proper
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.flat_proper_base_change_square
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv

/-!
# Specialization to the normal cone commutes with proper push-forward
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- **Specialization commutes with proper push-forward.** Let `D` and `D₁` be deformation spaces of
closed immersions into `Z` and `Z₁`, let `p : Z₁ ⟶ Z` be proper, and let `m : D₁ ⟶ D` be a proper map
that preserves the parameters. Suppose that the restriction of `m` to the complements of the zero
fibres is Cartesian over `p`. Then specialization of the push-forward of a class is the push-forward,
along the map `c` of the zero fibres, of its specialization. -/
theorem stackDeformationSpecialization_properPushforward {K : Type u} [Field K]
    {W Z W₁ Z₁ : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} {w₁ : StackOver.Hom W₁ Z₁}
    (D : StackDeformationSpace w) (D₁ : StackDeformationSpace w₁)
    (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁)
    (hD : IsSeparatedDMFiniteType D.total) (hD₁ : IsSeparatedDMFiniteType D₁.total)
    (ht : IsFlatMorphismDMStacks D.parameter) (ht₁ : IsFlatMorphismDMStacks D₁.parameter)
    (hop : IsFlatMorphismDMStacks D.openProjection.left)
    (hopdim : IsPureRelativeDimensionDMStacks D.openProjection.left 1)
    (hop₁ : IsFlatMorphismDMStacks D₁.openProjection.left)
    (hopdim₁ : IsPureRelativeDimensionDMStacks D₁.openProjection.left 1)
    (hC : IsSeparatedDMFiniteType (D.zero.toStackOver D.total))
    (hC₁ : IsSeparatedDMFiniteType (D₁.zero.toStackOver D₁.total))
    (p : StackOver.Hom Z₁ Z) (hp : IsProperMorphismDMStacks hZ₁ hZ p)
    (m : StackOver.Hom D₁.total D.total) (hm : IsProperMorphismDMStacks hD₁ hD m)
    (hpar : m.left.vcomp D.parameter = D₁.parameter)
    (c : StackOver.Hom (D₁.zero.toStackOver D₁.total) (D.zero.toStackOver D.total))
    (hc : IsProperMorphismDMStacks hC₁ hC c)
    (hcsq : IsTwoCartesian c.left (D₁.zero.inclusionOver D₁.total).left
      (D.zero.inclusionOver D.total).left m.left)
    (o : StackOver.Hom (D₁.zero.openComplement D₁.total).1 (D.zero.openComplement D.total).1)
    (ho : IsTwoCartesian o.left (D₁.zero.openComplement D₁.total).2.left
      (D.zero.openComplement D.total).2.left m.left)
    (hoP : IsTwoCartesian o.left D₁.openProjection.left D.openProjection.left p.left)
    (k : ℤ) (x : rationalChowGroup Z₁.X k) :
    stackDeformationSpecialization D hZ hD ht hop hopdim k
        (chowProperPushforward K k hZ₁ hZ p hp x) =
      chowProperPushforward K k hC₁ hC c hc
        (stackDeformationSpecialization D₁ hZ₁ hD₁ ht₁ hop₁ hopdim₁ k x) := by
  obtain ⟨hC', hU, hi, hj, hjdim, hspec⟩ := stackDeformationSpecialization_spec D hZ hD ht hop hopdim k
  obtain ⟨hC₁', hU₁, hi₁, hj₁, hj₁dim, hspec₁⟩ :=
    stackDeformationSpecialization_spec D₁ hZ₁ hD₁ ht₁ hop₁ hopdim₁ k
  obtain ⟨y, hy⟩ := rationalChow_openComplement_restriction_surjective D₁.total D₁.zero hD₁ hU₁ hj₁
    hj₁dim (k + 1) (rationalChowFlatPullback hU₁ hZ₁ D₁.openProjection hop₁ 1 hopdim₁ k x)
  have hoprop : IsProperMorphismDMStacks hU₁ hU o :=
    isProperMorphismDMStacks_of_isTwoCartesian hZ₁ hZ hU₁ hU hp (isTwoCartesian_swap hoP)
  have h₁ := LinearMap.congr_fun (chowProperPushforward_flatPullback_of_isTwoCartesian hZ₁ hZ hU hU₁ p hp
    D.openProjection hop 1 hopdim D₁.openProjection hop₁ hopdim₁ o hoprop
    (isTwoCartesian_swap hoP) k) x
  have h₂ := LinearMap.congr_fun (chowProperPushforward_flatPullback_of_isTwoCartesian hD₁ hD hU hU₁ m hm
    (D.zero.openComplement D.total).2 hj 0 hjdim (D₁.zero.openComplement D₁.total).2 hj₁ hj₁dim o
    hoprop (isTwoCartesian_swap ho) (k + 1)) y
  have hy' : rationalChowReindex (Int.add_zero (k + 1))
      (rationalChowFlatPullback hU hD (D.zero.openComplement D.total).2 hj 0 hjdim (k + 1)
        (chowProperPushforward K (k + 1) hD₁ hD m hm y)) =
      rationalChowFlatPullback hU hZ D.openProjection hop 1 hopdim k
        (chowProperPushforward K k hZ₁ hZ p hp x) := by
    refine (congrArg _ h₂).trans (Eq.trans ?_ h₁.symm)
    refine (chowProperPushforward_reindex hU₁ hU o hoprop (Int.add_zero (k + 1)) _).symm.trans ?_
    exact congrArg (chowProperPushforward K (k + 1) hU₁ hU o hoprop) hy
  rw [hspec _ _ hy', hspec₁ x y hy]
  exact LinearMap.congr_fun (principalCartierChowIntersection_properPushforward hD hD₁ D.zero hC hi
    D₁.zero hC₁ hi₁ D.parameter ht ⟨(D.zero.toStackOver D.total).toBase, D.zero_isFibre⟩
    D₁.parameter ht₁ ⟨(D₁.zero.toStackOver D₁.total).toBase, D₁.zero_isFibre⟩ m hm hpar.symm c hc
    hcsq k _
    (principalCartierChowIntersection_existsUnique hD D.zero hC hi D.parameter ht
      ⟨(D.zero.toStackOver D.total).toBase, D.zero_isFibre⟩ k).exists.choose_spec _
    (principalCartierChowIntersection_existsUnique hD₁ D₁.zero hC₁ hi₁ D₁.parameter ht₁
      ⟨(D₁.zero.toStackOver D₁.total).toBase, D₁.zero_isFibre⟩ k).exists.choose_spec) y

end HodgeAtoms.Stack

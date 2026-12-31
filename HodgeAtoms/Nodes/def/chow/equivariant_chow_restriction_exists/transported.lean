module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.ambient
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.comparison
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.flat_proper_base_change_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- Transport of refined Gysin to equivalent models of both centres commutes
with flat base change of the test and of the immersion. -/
theorem refinedGysin_flat_transport {K : Type u} [Field K]
    {Y' Y Z Y₁' Y₁ Z₁ U U₁ : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hY₁' : IsSeparatedDMFiniteType Y₁') (hY₁ : IsSeparatedDMFiniteType Y₁)
    (hZ : IsSeparatedDMFiniteType Z) (hZ₁ : IsSeparatedDMFiniteType Z₁)
    (hU : IsSeparatedDMFiniteType U) (hU₁ : IsSeparatedDMFiniteType U₁)
    (i : StackOver.Hom Y' Y) (i₁ : StackOver.Hom Y₁' Y₁)
    (g : StackOver.Hom Z Y) (g₁ : StackOver.Hom Z₁ Y₁) (d : ℕ)
    (p : StackOver.Hom Z₁ Z)
    (v : StackOver.Hom Y₁ Y) (v' : StackOver.Hom Y₁' Y')
    (hv : IsFlatMorphismDMStacks v.left) (l : ℕ)
    (hl : IsPureRelativeDimensionDMStacks v.left l)
    (hbase : IsTwoCartesian v'.left i₁.left i.left v.left)
    (hg : Nonempty (@Iso (Z₁.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (g₁.left.vcomp v.left) (p.left.vcomp g.left)))
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hi₁ : IsStackRegularClosedImmersionOfCodimension d i₁.left)
    (hp : IsFlatMorphismDMStacks p.left) (n : ℕ) (hn : IsPureRelativeDimensionDMStacks p.left n)
    (r : StackOver.Hom U₁ U) (hr : IsFlatMorphismDMStacks r.left)
    (hrn : IsPureRelativeDimensionDMStacks r.left n)
    (b : StackOver.Hom U₁ Z₁) (s : StackOver.Hom U Z)
    (hcart : IsTwoCartesian r.left b.left s.left p.left)
    (e : StackOver.Hom (StackOver.twoFibreProduct g₁ i₁) U₁)
    (f : StackOver.Hom (StackOver.twoFibreProduct g i) U)
    (he : e.left.IsFiberwiseEquiv) (hf : f.left.IsFiberwiseEquiv)
    (he' : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hY₁' hY₁ hZ₁ i₁ g₁) hU₁ e)
    (hf' : IsProperMorphismDMStacks (twoFibreProduct_dmFiniteType hY' hY hZ i g) hU f)
    (h₁ : Nonempty (@Iso ((StackOver.twoFibreProduct g₁ i₁).X.toSchPseudofunctor ⟶ Z₁.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (e.left.vcomp b.left) (StackOver.twoFibreProductFst g₁ i₁).left))
    (h₂ : Nonempty (@Iso ((StackOver.twoFibreProduct g i).X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (f.left.vcomp s.left) (StackOver.twoFibreProductFst g i).left))
    (a : ℤ) (x : rationalChowGroup Z.X a) :
    chowProperPushforward K (a + n - d) (twoFibreProduct_dmFiniteType hY₁' hY₁ hZ₁ i₁ g₁) hU₁ e he'
      (refinedGysin hY₁' hY₁ hZ₁ i₁ g₁ d hi₁ (a + n) (rationalChowFlatPullback hZ₁ hZ p hp n hn a x)) =
    rationalChowReindex (show a - (d : ℤ) + n = a + n - d by omega)
      (rationalChowFlatPullback hU₁ hU r hr n hrn (a - d)
        (chowProperPushforward K (a - d) (twoFibreProduct_dmFiniteType hY' hY hZ i g) hU f hf'
          (refinedGysin hY' hY hZ i g d hi a x))) := by
  obtain ⟨q, hq, hqn, hsq, H⟩ := refinedGysin_flat_change_of_ambient hY' hY hY₁' hY₁ hZ hZ₁
    i i₁ g g₁ d p v v' hv l hl hbase hg hi hi₁ hp n hn a
  have hcmp := isTwoCartesian_transport_closed_centres (StackOver.twoFibreProductFst g₁ i₁) b
    (StackOver.twoFibreProductFst g i) s e f q r p
    (isClosedImmersion_twoFibreProductFst i₁ g₁
      (((isStackRegularClosedImmersionOfCodimension_iff d _).mp hi₁).1))
    (isClosedImmersion_twoFibreProductFst i g
      (((isStackRegularClosedImmersionOfCodimension_iff d _).mp hi).1))
    he hf h₁ h₂ hsq hcart
  have hpush := chowProperPushforward_flatPullback_of_isTwoCartesian
    (twoFibreProduct_dmFiniteType hY' hY hZ i g) hU hU₁
    (twoFibreProduct_dmFiniteType hY₁' hY₁ hZ₁ i₁ g₁) f hf' r hr n hrn q hq hqn e he' hcmp (a - d)
  have h := LinearMap.congr_fun H x
  have h' := LinearMap.congr_fun hpush (refinedGysin hY' hY hZ i g d hi a x)
  simp only [LinearMap.comp_apply] at h h'
  rw [h, chowProperPushforward_reindex, h']

end HodgeAtoms.Stack

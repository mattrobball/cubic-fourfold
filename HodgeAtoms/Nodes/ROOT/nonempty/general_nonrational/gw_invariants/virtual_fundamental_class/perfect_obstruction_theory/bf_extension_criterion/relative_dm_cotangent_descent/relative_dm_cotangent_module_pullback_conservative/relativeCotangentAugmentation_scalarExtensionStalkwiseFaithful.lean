module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.lisse_etale_relative_cotangent_public.representedSmoothCech
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkPullbackAtAPointPair
import StacksFrontier.AlgebraicGeometry.Spaces.Limits.RepresentedModuleLimit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeCotangentAugmentation_stalkFaithfullyFlat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.extendScalars_faithful_of_faithfullyFlat

public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

universe u v w

private theorem sheafPullback_map_eq_on_fiber
    {C : Type u} [Category.{v} C] [LocallySmall.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
    [(SheafOfModules.pushforward.{w} (F := 𝟭 _) (J := J) (K := J)
      ((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map φ ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app _)).IsRightAdjoint]
    (p : J.Point.{w}) (hflat : ((p.sheafFiber.map φ).hom).FaithfullyFlat)
    {M N : SheafOfModules.{w} ((sheafCompose J (forget₂ CommRingCat RingCat.{w})).obj A)}
    (f g : M ⟶ N) :
    let L := SheafOfModules.pullback.{w} (F := 𝟭 _) (J := J) (K := J)
      ((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map φ ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app _)
    p.sheafFiber.map ((SheafOfModules.toSheaf _).map (L.map f)) =
      p.sheafFiber.map ((SheafOfModules.toSheaf _).map (L.map g)) →
    p.sheafFiber.map ((SheafOfModules.toSheaf _).map f) =
      p.sheafFiber.map ((SheafOfModules.toSheaf _).map g) := by
  intro L h
  let U := sheafCompose J (forget₂ CommRingCat RingCat.{w})
  let h₁ := (U.obj A).property
  let h₂ := (U.obj B).property
  -- Both extensions are left adjoint to restriction along φ.
  let adj := SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 _) (J := J) (K := J)
    (U.map φ ≫ (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app _)
  have hψ : U.map φ ≫ (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app (U.obj B) =
      U.map φ := Category.comp_id _
  let eR : SheafOfModules.pushforward.{w} (F := 𝟭 _) (J := J) (K := J)
      (U.map φ ≫ (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app _) ≅
      SheafOfModules.restrictScalars.{w} (U.map φ) :=
    eqToIso (congrArg (SheafOfModules.pushforward.{w} (F := 𝟭 _) (J := J) (K := J)
      (R := U.obj B)) hψ)
  let cmp := Adjunction.leftAdjointUniq (adj.ofNatIsoRight eR)
    (Stacks.Sheaves.RingedToposModules.extendRestrictScalarsAdjunction J φ.hom h₁ h₂)
  let e := Functor.isoWhiskerRight cmp (Stacks.Sheaves.StalkPullback.sheafStalk p B.obj h₂) ≪≫
    Stacks.Sheaves.StalkPullback.extendScalarsSheafStalkNatIso p φ.hom h₁ h₂
  let ρ := Stacks.SitePointBaseChange.stalkRingHom φ.hom p
  let := ρ.toAlgebra
  have : (ModuleCat.extendScalars ρ).Faithful :=
    HodgeAtoms.extendScalars_faithful_of_faithfullyFlat
      (R := Stacks.ringFiber p A.obj) (S := Stacks.ringFiber p B.obj) hflat
  -- Compare abelian stalks with module stalks before restricting scalars along
  -- the canonical identification of the two underlying stalk rings.
  have hB := Stacks.CategoryTheory.Functor.map_eq_of_comp_iso (Stacks.sheafModuleFiberCompForget₂ p (U.obj B)).symm
    (f := L.map f) (g := L.map g) h
  let V := ModuleCat.restrictScalars.{w} (Stacks.toRingFiber p B.obj)
  have hG := congrArg V.map hB
  have key := Stacks.CategoryTheory.Functor.map_eq_of_comp_iso e (f := f) (g := g) hG
  apply Stacks.CategoryTheory.Functor.map_map_eq_of_comp_iso (Stacks.sheafModuleFiberCompForget₂ p (U.obj A)).symm
  apply (ModuleCat.restrictScalars.{w} (Stacks.toRingFiber p A.obj)).map_injective
  exact key

/-- At every point of the total small étale site, extension of scalars along the
structure-sheaf map of the ringed augmentation is faithful on stalks: if two
maps of sheaves of modules become equal after pullback on the stalk, they
already agree on the stalk. -/
@[blueprint "scalar_extension_stalkwise_faithful"]
theorem relativeCotangentAugmentation_scalarExtensionStalkwiseFaithful
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (a : SmoothAtlas X.toSchPseudofunctor) :
    let D := representedSmoothCech X hX.isAlgebraicStack a
    let J := SimplicialSpaceEtaleSite.topology D
    letI : (PresheafOfModules.pushforward
        ((sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map
          (relativeCotangentAugmentation hX.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX).structureMap ≫
          (Functor.sheafPushforwardContinuousId RingCat.{u + 1} J).inv.app _).hom).IsRightAdjoint :=
        PresheafOfModules.instIsRightAdjointPushforward _
    ∀ (p : J.Point.{u + 1})
      (M N : SheafOfModules.{u + 1}
        ((sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).obj
          ((Sheaf.ringedInverseImage
            (relativeCotangentAugmentation hX.isAlgebraicStack
              (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX).geometric).obj
            (structureSheafCommRing X.toSchPseudofunctor))))
      (f g : M ⟶ N),
      (p.sheafFiber (A := AddCommGrpCat.{u + 1})).map
          ((SheafOfModules.toSheaf _).map
            ((SheafOfModules.pullback.{u + 1} (F := 𝟭 _) (J := J) (K := J)
              ((sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map
                (relativeCotangentAugmentation hX.isAlgebraicStack
                  (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX).structureMap ≫
                (Functor.sheafPushforwardContinuousId RingCat.{u + 1} J).inv.app _)).map f)) =
        (p.sheafFiber (A := AddCommGrpCat.{u + 1})).map
          ((SheafOfModules.toSheaf _).map
            ((SheafOfModules.pullback.{u + 1} (F := 𝟭 _) (J := J) (K := J)
              ((sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map
                (relativeCotangentAugmentation hX.isAlgebraicStack
                  (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX).structureMap ≫
                (Functor.sheafPushforwardContinuousId RingCat.{u + 1} J).inv.app _)).map g)) →
      (p.sheafFiber (A := AddCommGrpCat.{u + 1})).map
          ((SheafOfModules.toSheaf _).map f) =
        (p.sheafFiber (A := AddCommGrpCat.{u + 1})).map
          ((SheafOfModules.toSheaf _).map g) := by
  intro D J p M N f g h
  exact sheafPullback_map_eq_on_fiber (J := J)
    (relativeCotangentAugmentation hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX).structureMap p
    (relativeCotangentAugmentation_stalkFaithfullyFlat hX a p) f g h

end HodgeAtoms.Stack

module

public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.constant_rank_ordinary.closed_pushforward_class

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The integral representative of a closed pushforward, described on all test schemes. -/
theorem closedPushforward_integral_image {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (f : StackOver.Hom X Y) (hf : IsClosedImmersion f.left)
    (hfp : IsProperMorphismDMStacks hX hY f)
    (I : IntegralClosedSubstack X) (k : ℤ)
    (hI : I.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k) :
    ∃ V : IntegralClosedSubstack Y,
      V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧
      (∀ (S : Scheme.{u}) (y : Y.X.toSchPseudofunctor.obj ⟨op S⟩),
        V.W.objects.prop ⟨op S⟩ y ↔
          ∃ x : X.X.toSchPseudofunctor.obj ⟨op S⟩, I.W.objects.prop ⟨op S⟩ x ∧
            Nonempty ((f.left.app ⟨op S⟩).toFunctor.obj x ≅ y)) ∧
      chowProperPushforward K k hX hY f hfp (closedSubstackFundamentalChowClass X hX I.W k) =
        closedSubstackFundamentalChowClass Y hY V.W k := by
  obtain ⟨V, hd, e, he, ⟨c⟩, hp⟩ :=
    chowProperPushforward_closedImmersion_integralClass hX hY f hf hfp I k hI
  refine ⟨V, hd, ?_, hp⟩
  intro S y
  let T : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op S⟩
  let F := (e.left.app T).toFunctor
  let j := ((V.W.inclusionOver Y).left.app T).toFunctor
  let hc (x : I.W.toStack.toSchPseudofunctor.obj T) :
      j.obj (F.obj x) ≅ (f.left.app T).toFunctor.obj x.obj :=
    ⟨(c.hom.as.app T).toNatTrans.app x, (c.inv.as.app T).toNatTrans.app x,
      congrArg (fun m => (m.as.app T).toNatTrans.app x) c.hom_inv_id,
      congrArg (fun m => (m.as.app T).toNatTrans.app x) c.inv_hom_id⟩
  constructor
  · intro hy
    have : F.IsEquivalence := (StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).mp he S
    let v : V.W.toStack.toSchPseudofunctor.obj T := ⟨y, hy⟩
    let x := F.objPreimage v
    exact ⟨x.obj, x.property, ⟨(hc x).symm ≪≫ j.mapIso (F.objObjPreimageIso v)⟩⟩
  · rintro ⟨x, hx, ⟨u⟩⟩
    have : (V.W.objects.prop T).IsClosedUnderIsomorphisms :=
      V.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
    exact (V.W.objects.prop T).prop_of_iso (hc ⟨x, hx⟩ ≪≫ u) (F.obj ⟨x, hx⟩).property

end HodgeAtoms.Stack

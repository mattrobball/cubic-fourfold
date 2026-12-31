module

public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.integral_image
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_immersion_composition_on_stacks
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_fiberwise_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.integral_substack_dimension_eq_natCast
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A closed substack whose image under a closed immersion is integral pushes to that
integral class. Integrality and the dimension of the source follow from the image. -/
theorem closedPushforward_eq_of_integral_image {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (f : StackOver.Hom X Y) (hf : IsClosedImmersion f.left)
    (hfp : IsProperMorphismDMStacks hX hY f)
    (F : ClosedSubstack X.X) (V : IntegralClosedSubstack Y) (k : ℤ)
    (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k)
    (him : ∀ (S : Scheme.{u}) (y : Y.X.toSchPseudofunctor.obj ⟨op S⟩),
        V.W.objects.prop ⟨op S⟩ y ↔
          ∃ x : X.X.toSchPseudofunctor.obj ⟨op S⟩, F.objects.prop ⟨op S⟩ x ∧
            Nonempty ((f.left.app ⟨op S⟩).toFunctor.obj x ≅ y)) :
    chowProperPushforward K k hX hY f hfp (closedSubstackFundamentalChowClass X hX F k) =
        closedSubstackFundamentalChowClass Y hY V.W k := by
  let g : StackOver.Hom (F.toStackOver X) Y :=
    @CategoryStruct.comp (Over (schemeStack (Spec (CommRingCat.of K)))) _
      (F.toStackOver X).toOver X.toOver Y.toOver (F.inclusionOver X) f
  have hg : IsClosedImmersion g.left :=
    closedImmersionCompositionOnStacks (F.inclusionOver X).left f.left F.isClosedImmersion hf
  obtain ⟨A, e, he, -, ha⟩ := closedSubstack_of_stackClosedImmersion g hg
  have hA : A = V.W := by
    refine le_antisymm (ClosedSubstack.le_iff.mpr ?_) (ClosedSubstack.le_iff.mpr ?_)
    · intro T y hy
      obtain ⟨x, hx⟩ := (ha T.as.unop y).mp hy
      exact (him T.as.unop y).mpr ⟨x.obj, x.property, hx⟩
    · intro T y hy
      obtain ⟨x, hx, hi⟩ := (him T.as.unop y).mp hy
      exact (ha T.as.unop y).mpr ⟨⟨x, hx⟩, hi⟩
  subst A
  obtain ⟨I, rfl⟩ := integralClosedSubstack_of_fiberwiseEquiv_span
    V hX.2.1 hX.2.2 hX.1 F e.left he _ (StackInGroupoids.Hom.isFiberwiseEquiv_id F.toStack)
  have unique (J : IntegralClosedSubstack Y)
      (hj : ∀ (S : Scheme.{u}) (y : Y.X.toSchPseudofunctor.obj ⟨op S⟩),
        J.W.objects.prop ⟨op S⟩ y ↔
          ∃ x : X.X.toSchPseudofunctor.obj ⟨op S⟩, I.W.objects.prop ⟨op S⟩ x ∧
            Nonempty ((f.left.app ⟨op S⟩).toFunctor.obj x ≅ y)) : J = V := by
    apply integralClosedSubstack_eq_of_W_eq
    exact le_antisymm
      (ClosedSubstack.le_iff.mpr fun T y => fun h => (him T.as.unop y).mpr ((hj T.as.unop y).mp h))
      (ClosedSubstack.le_iff.mpr fun T y => fun h => (hj T.as.unop y).mpr ((him T.as.unop y).mp h))
  obtain ⟨d, hd⟩ := integralClosedSubstack_dimension_eq_natCast I
  have hd' : I.dimension = WithBot.some (Int.toNat (d : ℤ) : ℕ∞) := by
    rw [Int.toNat_natCast, hd, WithBot.coe_natCast]
  obtain ⟨J, hj, hjm, -⟩ :=
    closedPushforward_integral_image hX hY f hf hfp I d ⟨hd', Int.natCast_nonneg d⟩
  have hi : I.dimension = V.dimension := hd'.trans (hj.symm.trans (congrArg (fun P : IntegralClosedSubstack Y => P.dimension) (unique J hjm)))
  obtain ⟨L, -, hl, hp⟩ :=
    closedPushforward_integral_image hX hY f hf hfp I k ⟨hi.trans hV.1, hV.2⟩
  rw [unique L hl] at hp
  exact hp

end HodgeAtoms.Stack

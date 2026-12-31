module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The top edge of a 2-Cartesian square is a representable open immersion
when the bottom edge is one. -/
@[blueprint "representable_open_immersion_two_cartesian"]
theorem representableOpenImmersion_of_twoCartesian
    {X X' Y Y' : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X' X} {p' : StackInGroupoids.Hom X' Y'}
    {p : StackInGroupoids.Hom X Y} {g : StackInGroupoids.Hom Y' Y}
    (hsq : IsTwoCartesian f p' p g)
    (hg : representableOpenImmersion Y.toSchPseudofunctor Y'.toSchPseudofunctor g) :
    representableOpenImmersion X.toSchPseudofunctor X'.toSchPseudofunctor f := by
  obtain ⟨Q, hapex, hfstQ, hsndQ⟩ := hsq
  have h : Q.apex = X'.toSchPseudofunctor := hapex
  have hk : HEq Q.fst f := hfstQ
  have hp : HEq Q.snd p' := hsndQ
  have hgrp : ∀ T : Scheme.{u}, IsGroupoid (Q.apex.obj (.mk (op T))) := fun T => by
    rw [h]; exact X'.isGroupoid T
  have hstk : Q.apex.IsStack Scheme.fppfTopology := by
    rw [h]; exact X'.isStack
  let Â : StackInGroupoids.{u} := ⟨Q.apex, hgrp, hstk⟩
  let Z : StackInGroupoids.{u} := twoFibreProductStack p g
  let ℓ : StackInGroupoids.Hom Â Z :=
    twoFibreProductLift.{u, u + 1, u, u + 1} p g Q.fst Q.snd Q.comm
  have he : ℓ.IsFiberwiseEquiv := by
    refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff ℓ).mpr fun T => ?_
    have h := twoCartesianSquareAt_lift_app_isEquivalence Q Q.fst Q.snd rfl HEq.rfl HEq.rfl
      (⟨op T⟩ : LocallyDiscrete Schemeᵒᵖ)
    rw [TwoCartesianSquareAt.comm_mk_self] at h
    exact h
  have hbot' : IsRepresentableWith
      (fun Z _ q => ∃ (U : Scheme.{u}) (e : Z ≅ yoneda.obj U),
        IsOpenImmersion (yoneda.preimage (e.inv ≫ q))) g := hg
  have hfst := twoFibreProductFst_isRepresentableWith p g hbot'
  have hreprQ : IsRepresentableWith
      (fun Z _ q => ∃ (U : Scheme.{u}) (e : Z ≅ yoneda.obj U),
        IsOpenImmersion (yoneda.preimage (e.inv ≫ q))) Q.fst :=
    isRepresentableWith_of_iso
      (twoFibreProductLift_fstIso p g Q.fst Q.snd Q.comm)
      (IsRepresentableWith.precomp_fiberwiseEquiv ℓ he _ hfst)
  have hcast : @IsRepresentableWith
        (fun Z _ q => ∃ (U : Scheme.{u}) (e : Z ≅ yoneda.obj U),
          IsOpenImmersion (yoneda.preimage (e.inv ≫ q)))
        Q.apex X.toSchPseudofunctor Q.fst =
      @IsRepresentableWith
        (fun Z _ q => ∃ (U : Scheme.{u}) (e : Z ≅ yoneda.obj U),
          IsOpenImmersion (yoneda.preimage (e.inv ≫ q)))
        X'.toSchPseudofunctor X.toSchPseudofunctor f := by
    congr 1
  exact cast hcast hreprQ

end HodgeAtoms.Stack

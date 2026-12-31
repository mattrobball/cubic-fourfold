module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.dm_stack_base_change_field_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_joint_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Through a given point of a Deligne-Mumford stack there is a representable
étale surjective scheme atlas of a 2-fibre product base change: for
Deligne-Mumford stacks `X` and `Y`, a morphism `f : X ⟶ Y`, a chart `t : h_T ⟶ Y`, a
point `ξ` of `T` and a point `x` of `X` with `f(x)` equal to the point of `Y`
given by `t` at `ξ`, there are a scheme `U`, a morphism
`p : h_U ⟶ X ×_Y h_T` representable by algebraic spaces with étale and with
surjective projections (each read on some étale presentation), and a point
`u` of `U` lying over `ξ` for the scheme morphism `U ⟶ T` underlying
`p` followed by the second projection, whose image in `X` under `p` followed
by the first projection is `x`. Step of
`flat_morphism_dm_stacks_generalizingMap`. -/
@[blueprint "dm_stack_base_change_atlas_point"]
theorem dmStack_baseChange_atlas_point {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (f : StackInGroupoids.Hom X Y) {T : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) Y) (ξ : T)
    (x : dmFiniteTypeProperStacks.points X)
    (hx : stackPointsMap f x =
      dmFiniteTypeProperStacks.pointOfScheme Y T t ξ) :
    ∃ (U : Scheme.{u})
      (p : StackInGroupoids.Hom (schemeStack U)
        (StackInGroupoids.twoFiberProduct f t)) (u : U),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p ∧
      (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)))) u = ξ ∧
      dmFiniteTypeProperStacks.pointOfScheme X U
        (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t)) u = x := by
  obtain ⟨U, p, hpE, hpS⟩ :=
    (dmStackFibreProduct_isDeligneMumford f t hX hY
      (schemeStack_isDeligneMumford T)).exists_etale_atlas
  obtain ⟨L, hL, yL, θ, s₀, τ, hfst, hτθ, hθ, hτpt⟩ :=
    dm_stack_base_change_field_point f t ξ x hx
  obtain ⟨u, hu1, hu2⟩ := atlas_joint_point_lift p hpS
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) τ s₀ ξ hτθ hθ
  refine ⟨U, p, u, hpE, hpS, hu2, ?_⟩
  have hcomp := (stackPointsMap_ofScheme_comp p
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t) u).symm
  rw [dmFiniteTypeProperStacks_pointOfScheme]
  refine hcomp.trans ?_
  have hpu : StackPoints.ofScheme p u = StackPoints.mk ⟨L, hL, yL⟩ := by
    rw [← dmFiniteTypeProperStacks_pointOfScheme, hu1]
    exact hτpt
  rw [hpu]
  exact hfst

end HodgeAtoms.Stack

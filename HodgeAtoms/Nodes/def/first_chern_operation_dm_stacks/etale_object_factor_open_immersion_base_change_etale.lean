module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_space_rep

public noncomputable section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Base change of an étale chart along an arbitrary morphism of stacks in groupoids is
étale: the second projection of the 2-fibre product of `U.v` and `j` is representable by
algebraic spaces with étale projections. No property of `j` is used. -/
@[blueprint "etale_object_factor_open_immersion_base_change_etale"]
theorem etaleBaseChange_snd_representableEtale
    {Y V : StackInGroupoids.{u}}
    (j : StackInGroupoids.Hom V Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
    IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} U.v j) := by
  refine ⟨fun T => ⟨fun {x y} k =>
      (CategoryTheory.Limits.CategoricalPullback.isIso_iff _ _ k).mpr
        ⟨(U.isEtale.1 T).all_isIso _, (V.isGroupoid T).all_isIso _⟩⟩,
    fun T => V.isGroupoid T, ?_⟩
  intro T t
  obtain ⟨R, hR⟩ := U.isEtale.2.2 T (Pseudofunctor.StrongTrans.vcomp t j)
  obtain ⟨R', hR'⟩ := dmPullbackProjectionSpaceRep U.v j t R
  refine ⟨R', ?_⟩
  show (fun s : Σ F : SchemePresheaf.{u}, F ⟶ yoneda.obj T =>
    HoldsViaSome @Etale s.2) ⟨R'.space, R'.toBase⟩
  rw [hR']
  exact hR

end HodgeAtoms.Stack

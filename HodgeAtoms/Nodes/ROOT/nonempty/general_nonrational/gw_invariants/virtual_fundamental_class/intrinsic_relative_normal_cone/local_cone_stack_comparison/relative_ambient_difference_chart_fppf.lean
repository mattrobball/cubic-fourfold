module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_map_smooth_of_is_representable_smooth
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.product_map
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack

public section

open CategoryTheory Bicategory Pseudofunctor AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "SS" X:arg => StackInGroupoids.toSchPseudofunctor (schemeStack X)

/-- The base change of a smooth-over-etale chart projection is fppf. -/
@[blueprint "relative_ambient_difference_chart_fppf"]
theorem relativeAmbientDifferenceChartFppf
    {S : StackInGroupoids.{u}} {P' U' W' V : Scheme.{u}}
    {p' : SS P' ⟶ S.toSchPseudofunctor} {i' : U' ⟶ P'} [IsClosedImmersion i']
    (v : StackInGroupoids.Hom (schemeStack V) S)
    (hv : IsRepresentableWith (HoldsViaSome @Smooth) v)
    (x' : StackInGroupoids.Hom (schemeStack W') (twoFibreProductStack p' v))
    (hx' : IsRepresentableWith (HoldsViaSome @Etale) x')
    (r' : W' ⟶ P')
    (er' : x' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p' v ≅ schemeStackMap r') :
    Flat r' ∧ Flat (pullback.snd r' i') ∧
      LocallyOfFinitePresentation (pullback.snd r' i') := by
  -- The first projection of `p' ×_v schemeStack P'` is representable with smooth projections.
  have hgpdP' : IsGroupoidValued (SS P') := fun T => isGroupoid (yoneda.obj P') T
  have hfst : IsRepresentableWith (HoldsViaSome @Smooth)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p' v) :=
    twoFibreProductFst_isRepresentableWith_of_groupoidValued hgpdP' hv
  -- The composite `x' ≫ fst` is representable with smooth projections (étale over smooth).
  have hcomp : IsRepresentableWith (HoldsViaSome @Smooth)
      (x'.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p' v)) :=
    compositionRepresentableEtaleSmooth x' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p' v)
      hx' hfst
  -- Transport along `er'` to get representability of `schemeStackMap r'`.
  have hr'rep : IsRepresentableWith (HoldsViaSome @Smooth) (schemeStackMap r') :=
    isRepresentableWith_of_iso er' hcomp
  set_option linter.style.haveILetI false in
  haveI hr' : Smooth r' :=
    schemeMap_smooth_of_isRepresentableSmooth r' hr'rep
  refine ⟨inferInstance, ?_, ?_⟩
  · exact inferInstance
  · exact inferInstance

end HodgeAtoms.Stack

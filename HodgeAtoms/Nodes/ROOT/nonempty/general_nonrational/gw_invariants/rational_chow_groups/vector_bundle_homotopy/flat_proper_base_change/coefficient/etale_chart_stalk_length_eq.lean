module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import Mathlib.AlgebraicGeometry.Fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.etale_stalk_length
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_witnesses_same_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.atlas_common_refinement_same_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_isStack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- The stalk length at a generic point of a scheme with a representable etale
map to the inverse image equals the stalk length at a generic point of an
etale surjective atlas of the inverse image lying over the same component.
Step of `stack_has_flat_pullback_length_of_etale_chart`. -/
@[blueprint "stack_etale_chart_stalk_length_eq"]
theorem etaleChartStalkLengthEq
    {B : Scheme.{u}} {X Y : StackOver B}
    (f : StackOver.Hom X Y) (V : IntegralClosedSubstack Y)
    (Z : IntegralClosedSubstack X)
    (A : Scheme.{u}) (hA : IsLocallyNoetherian A)
    (pA : (schemeStack A).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (V.W.inclusionOver Y).left))
    (hpA : IsRepresentableWith (HoldsViaSome @Etale) pA)
    (b : A) (hbgen : b ∈ genericPoints A)
    (hTb : IsSubstackGenericPointImage X.X Z.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X A
        (pA.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
          (V.W.inclusionOver Y).left)) b))
    (S : Scheme.{u}) (hS : IsLocallyNoetherian S)
    (p : (schemeStack S).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (V.W.inclusionOver Y).left))
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (r : StackInGroupoids.Hom (schemeStack S) X.X)
    (hr : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack S).toSchPseudofunctor)
        (G := X.X.toSchPseudofunctor))
      r
      (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
        (V.W.inclusionOver Y).left))))
    (a : S) (ha : a ∈ genericPoints S)
    (hgen : IsSubstackGenericPointImage X.X Z.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X S r a)) :
    Module.length (A.presheaf.stalk b) (A.presheaf.stalk b) =
      Module.length (S.presheaf.stalk a) (S.presheaf.stalk a) := by
  obtain ⟨e⟩ := hr
  have hpt : dmFiniteTypeProperStacks.pointOfScheme X.X S r a =
      dmFiniteTypeProperStacks.pointOfScheme X.X S
        (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
          (V.W.inclusionOver Y).left)) a := by
    rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme]
    exact StackPoints.ofScheme_eq_of_modification
      (f := r)
      (g := p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
        (V.W.inclusionOver Y).left)) e.hom.as a
  have hgen' : IsSubstackGenericPointImage X.X Z.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X S
        (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
          (V.W.inclusionOver Y).left)) a) := by
    rwa [← hpt]
  let _ : X.X.toSchPseudofunctor.IsStack Scheme.fppfTopology := X.X.isStack
  let _ : Y.X.toSchPseudofunctor.IsStack Scheme.fppfTopology := Y.X.isStack
  let _ : V.W.toStack.toSchPseudofunctor.IsStack Scheme.fppfTopology := V.W.toStack.isStack
  let P : StackInGroupoids.{u} :=
    { toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (V.W.inclusionOver Y).left
      isGroupoid := fun T => hpA.2.1 T
      isStack := twoFibreProduct_isStack.{u, u + 1} Scheme.fppfTopology f.left (V.W.inclusionOver Y).left }
  have hP : dmFiniteTypeProperStacks.pointOfScheme P A pA b =
      dmFiniteTypeProperStacks.pointOfScheme P S p a := by
    exact inverseImageWitnessesSamePoint f V Z A pA b hTb S p a hgen'
  obtain ⟨C, _hC, ue, ve, c, hue, hve, huc, hvc⟩ :=
    inverseImageAtlasCommonRefinementOfSamePoint (P := P) A hA pA hpA b S hS p hp a hP
  exact (etaleStalkLengthInvariant ue hue c b huc).symm.trans
    (etaleStalkLengthInvariant ve hve c a hvc)

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_pullback_reflects_zero.geometric_stalks_detect_zero_module
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.geometric_point_etale_point_exists
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.schemeStack_etale_section_pair_fiber
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.induced_etale_point_pushforward
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.ElementsColimit

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Topos-point matching for a lifted scheme point: if `s' ≫ f = s` for scheme morphisms from
`Spec K`, and `p` is a point of the small étale site of the scheme stack of `T` whose fiber is
the functor of lifts of the scheme-stack point of `s`, then the scheme-stack point of `s'`
defines a point `p'` of the small étale site of the scheme stack of `T'`, represented by a
geometric point, whose fiber functor on sheaves of types matches `p` along the induced étale
geometric morphism of `f`. -/
@[blueprint "schemeStack_etale_point_lift_matching"]
theorem exists_matching_point_schemeStackMap {T T' : Scheme.{u}} (f : T' ⟶ T)
    (p : GrothendieckTopology.Point.{u + 1}
      (etaleTopology (schemeStack T).toSchPseudofunctor))
    {K : Type u} [Field K] [IsAlgClosed K]
    (s : Spec (CommRingCat.of K) ⟶ T) (s' : Spec (CommRingCat.of K) ⟶ T')
    (hss' : s' ≫ f = s)
    (e : p.fiber ≅ geometricPointEtaleFiber (schemeStackMap s)) :
    ∃ (p' : GrothendieckTopology.Point.{u + 1}
        (etaleTopology (schemeStack T').toSchPseudofunctor)),
      Nonempty (p'.fiber ≅ geometricPointEtaleFiber (schemeStackMap s')) ∧
      Nonempty (p.sheafFiber (A := Type (u + 1)) ≅
        (inducedEtaleRingedToposMorphism (schemeStackMap f)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T')).geometric.L ⋙
          p'.sheafFiber (A := Type (u + 1))) := by
  obtain ⟨p', ⟨e'⟩⟩ := exists_point_geometricPointEtaleFiber
    (schemeStack_isDeligneMumford T') (schemeStackMap s')
  obtain ⟨q, ⟨hqSheaf⟩, ⟨hqFiber⟩⟩ := exists_point_sheafFiber_inducedEtale (schemeStackMap f)
    (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford T') p'
  obtain ⟨hsec⟩ := sectionPairFunctor_sheafFiber_schemeStackMap f s s' hss' p' e'
  refine ⟨p', ⟨e'⟩, ⟨?_⟩⟩
  exact Stacks.CategoryTheory.GrothendieckTopology.Point.sheafFiberIsoOfFiberIso p q
    (e ≪≫ (hqFiber ≪≫ hsec).symm) ≪≫ hqSheaf

end HodgeAtoms.Stack

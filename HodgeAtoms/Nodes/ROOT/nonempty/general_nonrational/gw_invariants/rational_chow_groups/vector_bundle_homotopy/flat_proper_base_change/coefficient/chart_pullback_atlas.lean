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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_pullback_atlas_a0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_pullback_atlas_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_pullback_atlas_a0_v_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_pullback_atlas_generic_lift

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Pullback of an étale atlas of `Y' ×_Y V` along the étale chart `aV` of `V`:
a flat chart scheme `A` over `U_V` with a generic point over the generic point
of the inverse-image component `T`, an étale projection to the atlas, and the
chart map to `Y'` compatible over `Y`. Step of
`flatProperChartPullbackBaseChange`. -/
@[blueprint "stack_flat_proper_chart_pullback_atlas"]
theorem flatProperChartPullbackAtlas {K : Type u} [Field K]
    {Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (V : IntegralClosedSubstack Y) (T : IntegralClosedSubstack Y')
    (hT : IsInverseImageComponent g V T)
    (U_V : Scheme.{u}) (hint : IsIntegral U_V)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hgenV : ∀ η : U_V, η ∈ genericPoints U_V →
      IsSubstackGenericPointImage Y.X V.W
        (dmFiniteTypeProperStacks.pointOfScheme Y.X U_V
          (aV.vcomp (V.W.inclusionOver Y).left) η)) :
    ∃ (A0 : Scheme.{u}) (hA0 : IsLocallyNoetherian A0)
      (p0 : (schemeStack A0).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left (V.W.inclusionOver Y).left))
      (_ : IsRepresentableWith (HoldsViaSome @Etale) p0)
      (_ : IsRepresentableWith (HoldsViaSome @Surjective) p0)
      (a0 : A0) (_ : a0 ∈ genericPoints A0)
      (A : Scheme.{u}) (hA : IsLocallyNoetherian A)
      (s : A ⟶ U_V) (u : A ⟶ A0) (_ : Etale u)
      (a : A) (_ : a ∈ genericPoints A) (_ : u a = a0) (_ : s a ∈ genericPoints U_V)
      (_ : Flat s)
      (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
      (_ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack A).toSchPseudofunctor)
          (G := Y'.X.toSchPseudofunctor))
        rA
        (((HodgeAtoms.schemeStackMap u).vcomp p0).vcomp
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
            (V.W.inclusionOver Y).left))))
      (_ : IsRepresentableWith (HoldsViaSome @Etale)
        ((HodgeAtoms.schemeStackMap u).vcomp p0))
      (_ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack A).toSchPseudofunctor)
          (G := Y.X.toSchPseudofunctor))
        (rA.vcomp g.left)
        (((HodgeAtoms.schemeStackMap s).vcomp aV).vcomp
          (V.W.inclusionOver Y).left))),
      IsSubstackGenericPointImage Y'.X T.W
        (dmFiniteTypeProperStacks.pointOfScheme Y'.X A0
          (p0.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
            (V.W.inclusionOver Y).left)) a0) ∧
      IsSubstackGenericPointImage Y'.X T.W
        (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a) := by
  obtain ⟨A0, hA0, p0, hp0E, hp0S, a0, ha0gen, ha0T⟩ :=
    flatProperChartPullbackAtlasA0 hY hY' g V T hT
  have ha0Vgen := flatProperChartPullbackAtlasA0VGeneric hY hY' g hg V T hT A0 p0 a0 ha0T
  obtain ⟨A, hA, s, u, huet, hsflat, hqAet, hcompatY, hit⟩ :=
    flatProperChartPullbackAtlasScheme hY hY' g hg V U_V aV haV A0 p0 hp0E
  obtain ⟨a, hagen, hua, hsagen, hpt⟩ :=
    flatProperChartPullbackAtlasGenericLift g V U_V hint aV hgenV A0 hA0 p0 a0
      ha0gen ha0Vgen A s u huet hit
  refine ⟨A0, hA0, p0, hp0E, hp0S, a0, ha0gen, A, hA, s, u, huet, a, hagen, hua,
    hsagen, hsflat,
    (((HodgeAtoms.schemeStackMap u).vcomp p0).vcomp
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
        (V.W.inclusionOver Y).left)),
    ⟨Iso.refl _⟩, hqAet, hcompatY, ha0T, ?_⟩
  rw [hpt]
  exact ha0T

end HodgeAtoms.Stack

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
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_generic_coarse_degree_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_generic_atlas_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_atlas_generic_fibre_zero_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.finite_point_fiber_degree_ne_zero_of_nonempty_rep
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Zero

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- The reduced-image factorisation of a proper morphism at an integral
substack has a coarse degree, and a representable étale atlas of the
source substack has finite scheme fibre with nonzero finite fibre degree
over a generic field-valued point of the target. No representability of
the factorisation morphism itself is asserted (e.g. for `BG → Spec K`). -/
@[blueprint "stack_flat_proper_generic_fibre_finite"]
theorem flatProperGenericFibreFinite {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (k : ℤ)
    (W : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (hV : (Classical.choose (reducedImageFactorization hX hY p hp W.1)).dimension =
      WithBot.some (Int.toNat k : ℕ∞)) :
    let V := Classical.choose (reducedImageFactorization hX hY p hp W.1)
    let q := Classical.choose (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec
        (reducedImageFactorization hX hY p hp W.1))))
    ∃ (d : ℕ) (F : Type u) (_ : Field F)
      (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
      (U : Scheme.{u}) (_ : AlgebraicGeometry.IsIntegral U)
      (aU : StackInGroupoids.Hom (schemeStack U) W.1.W.toStack),
      HasCoarseDegree W.1 V q d ∧
      closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ ∧
      IsRepresentableWith (HoldsViaSome @Etale) aU ∧
      (∃ η : U, η ∈ genericPoints U ∧
        IsSubstackGenericPointImage X.X W.1.W
          (dmFiniteTypeProperStacks.pointOfScheme X.X U
            (aU.vcomp (W.1.W.inclusionOver X).left) η)) ∧
      (∃ (R : SpaceRep (aU.vcomp q.left) rV) (T : Scheme.{u})
        (e : yoneda.obj T ≅ R.space),
        IsFinite (yoneda.preimage (e.hom ≫ R.toBase))) ∧
      finitePointFiberDegree (aU.vcomp q.left) rV ≠ 0 := by
  classical
  set R := reducedImageFactorization hX hY p hp W.1 with hR
  intro V q
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec R)))
  obtain ⟨hqprop, _hiso, hdense⟩ := hspec
  have hW : IsDeligneMumford (W.1.W.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.1.W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.1.W.toStackOver X) :=
    Classical.choose (Classical.choose_spec R)
  have hV' : IsDeligneMumford (V.W.toStackOver Y).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (V.W.toStackOver Y) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (V.W.toStackOver Y) :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec R))
  have hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties X W.1)
      (closedSubstack_inherits_stack_properties Y V) q := hqprop
  have hdim : W.1.dimension = V.dimension := W.2.1.trans hV.symm
  obtain ⟨d, hd⟩ := flatProperGenericCoarseDegreeExists W.1 V q hq hdense
  obtain ⟨F, hFfield, rV, U, hUint, aU, η, hgen, haU, hηgen, hηimage, halign, hrepft⟩ :=
    flatProperGenericAtlasPoints W.1 V q hW hdense
  letI := hFfield
  obtain ⟨Rrep, T, e, hdim0, hTne⟩ :=
    flatProperAtlasGenericFibreZeroDim W.1 V q hW hV' hq hdense hdim F rV hgen U aU haU η
      hηgen halign
  obtain ⟨hft, hqc⟩ := hrepft Rrep T e
  haveI : LocallyOfFiniteType (yoneda.preimage (e.hom ≫ Rrep.toBase)) := hft
  haveI : QuasiCompact (yoneda.preimage (e.hom ≫ Rrep.toBase)) := hqc
  have hfin : IsFinite (yoneda.preimage (e.hom ≫ Rrep.toBase)) :=
    Stacks.AlgebraicGeometry.isFinite_of_finiteType_of_dimension_zero F _ hdim0
  have hne0 := finitePointFiberDegree_ne_zero_of_nonempty_rep (aU.vcomp q.left) rV Rrep T e
    hfin hTne
  exact ⟨d, F, hFfield, rV, U, hUint, aU, hd, hgen, haU, ⟨η, hηgen, hηimage⟩,
    ⟨Rrep, T, e, hfin⟩, hne0⟩

end HodgeAtoms.Stack

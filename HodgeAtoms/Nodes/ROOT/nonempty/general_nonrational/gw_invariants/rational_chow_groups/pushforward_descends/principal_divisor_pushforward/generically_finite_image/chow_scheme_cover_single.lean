module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.scheme_whole_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.birational_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.birational_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import Mathlib.CategoryTheory.Abelian.Opposite
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.Data.Int.Interval


@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- An integral separated finite-type algebraic space over a field has a proper birational cover
by a normal integral separated finite-type scheme of the same dimension. The construction uses
Chow's lemma (Stacks Tag 088U) and finite birational normalization (Tag 0BXR). The proper
dominant dimension formula (Tag 0EDC) and the atlas dimension comparison (Tag 0A4H) give
the dimensions of the scheme and the whole substacks. -/
@[blueprint "generically_finite_image.chow_scheme_cover_single"]
theorem chowSchemeCover_single {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (W : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (hW_top : W.W.objects.prop = ⊤)
    (hW_dim : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥) :
    let d : WithBot ℕ∞ := if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥
    ∃ (S : Scheme.{u})
      (hS_over : S.Over (Spec (.of K))),
      letI := hS_over
      IsIntegral S ∧
      IsNormalScheme S ∧
      IsSeparated (S ↘ Spec (.of K)) ∧
      LocallyOfFiniteType (S ↘ Spec (.of K)) ∧
      QuasiCompact (S ↘ Spec (.of K)) ∧
      topologicalKrullDim S = d ∧
      let SAlg : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))) :=
        Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K)))
      let SStack := StackOver.ofAlgSpace SAlg
      (IsDeligneMumford SStack.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack SStack ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack SStack) ∧
      ∃ (SW : IntegralClosedSubstack SStack)
        (h_alg : SAlg ⟶ M)
        (hStack : StackOver.Hom SStack (StackOver.ofAlgSpace M)),
        SW.W.objects.prop = ⊤ ∧
        SW.dimension = d ∧
        hStack.left = HodgeAtoms.Stack.ofPresheafHom h_alg.left.hom ∧
        (∀ (hS_good : IsDeligneMumford SStack.X ∧
            dmFiniteTypeProperStacks.IsSeparatedStack SStack ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack SStack),
          IsProperMorphismDMStacks hS_good hM hStack) ∧
        (∃ (U : Scheme.{u}) (i : U ⟶ S) (j : yoneda.obj U ⟶ M.left.obj),
          Nonempty U ∧ IsOpenImmersion i ∧ DenseRange i ∧
          (@IsOpenImmersion).presheaf j ∧ DenseRange (Points.map j) ∧
          yoneda.map i ≫ h_alg.left.hom = j) := by
  intro d
  obtain ⟨S, hS_over, hInt, hNorm, hsep, hlft, hqc, h_alg, hStack, hLeft, hProper,
    U, i, j, hU, hi, hi_dense, hj, hj_dense, hcomp⟩ :=
    chowSchemeCover_single_birationalCover M hM W hW_top
  letI := hS_over
  let S_over : Over (Spec (.of K)) := Over.mk (S ↘ Spec (.of K))
  have hgood := @schemeStackOver_dm_ft (Spec (.of K)) S_over
    (by change IsSeparated (S ↘ Spec (.of K)); exact hsep)
    (by change LocallyOfFiniteType (S ↘ Spec (.of K)); exact hlft)
    (by change QuasiCompact (S ↘ Spec (.of K)); exact hqc)
  obtain ⟨SW, hSW_top, hSW_dim⟩ :=
    chowSchemeCover_single_schemeWholeSubstack (B := Spec (.of K)) S hsep hlft hqc
  have hdim : topologicalKrullDim S = W.dimension :=
    chowSchemeCover_single_birationalDimension M W hW_top S hlft U i j hU hi hj hj_dense
  refine ⟨S, hS_over, hInt, hNorm, hsep, hlft, hqc, hdim.trans hW_dim, hgood, SW, h_alg,
    hStack, hSW_top, hSW_dim.trans (hdim.trans hW_dim), hLeft, hProper,
    U, i, j, hU, hi, hi_dense, hj, hj_dense, hcomp⟩

end HodgeAtoms.Stack

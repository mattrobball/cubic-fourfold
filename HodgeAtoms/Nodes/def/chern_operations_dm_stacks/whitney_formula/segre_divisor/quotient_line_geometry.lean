module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.zero_substack_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_zero_locus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- For an exact sequence `0 → E' → E → L → 0` with `L` a line bundle, `P(E')` maps properly to
`P(E)` over `Y`, is equivalent to a closed substack `T` of `P(E)`, pulls the tautological line back
to the tautological line, and `T` contains every field-valued point at which the composite
`𝒪(-1) → p^*E → p^*L` vanishes. -/
theorem projectiveBundle_quotientLine_geometry {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    {ρ ρ' : ℕ} (hρ : 1 ≤ ρ) (hρ' : ρ' = ρ - 1) (E E' L : StackFiniteLocallyFreeModule Y.X)
    (hE : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = ρ)
    (hE' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E'.pullback x).rank t = ρ')
    (hL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (L.pullback x).rank t = 1)
    (iE : E'.carrier ⟶ E.carrier) (qL : E.carrier ⟶ L.carrier)
    (hcomp : stackFiniteLocallyFree_toEtaleMap iE ≫ stackFiniteLocallyFree_toEtaleMap qL = 0)
    (hseq : (ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap iE)
      (stackFiniteLocallyFree_toEtaleMap qL) hcomp).ShortExact) :
    let P := stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 E ρ hE)
    let p := stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 E ρ hE)
    let P' := stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E')
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 E' ρ' hE')
    let p' := stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E')
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 E' ρ' hE')
    let taut := stackTautologicalLineSubbundle Y hY.1 E hE
    let taut' := stackTautologicalLineSubbundle Y hY.1 E' hE'
    ∀ (hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P)
      (hP' : IsDeligneMumford P'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P' ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P'),
      ∃ (ι : StackOver.Hom P' P) (_ : IsProperMorphismDMStacks hP' hP ι) (T : ClosedSubstack P.X)
        (e : StackOver.Hom P' (T.toStackOver P)),
        ι.left ≫ p.left = p'.left ∧ e.left.IsFiberwiseEquiv ∧
        e.left ≫ (T.inclusionOver P).left = ι.left ∧
        Nonempty ((stackFiniteLocallyFree_pullback ι.left taut.line).carrier ≅
          taut'.line.carrier) ∧
        ∀ (F : Type u) [Field F]
          (x : P.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩),
          stackFiniteLocallyFree_pullbackHom
              (taut.inclusion ≫ stackFiniteLocallyFree_pullbackMap p.left qL)
              ⟨Spec (CommRingCat.of F), x⟩ = 0 →
            T.objects.prop ⟨op (Spec (CommRingCat.of F))⟩ x := by
  subst hρ'
  intro P p P' p' taut taut' hP hP'
  obtain ⟨hHom, ι, hιp, ⟨e, he, heι⟩, hLine⟩ :=
    projectiveBundle_quotientLine_zeroSubstack Y hY.1 hρ E' E L hE' hE hL iE qL hcomp hseq hP.1
  have hpL : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback p.left L).pullback x).rank t = 1 := fun x t =>
    hL ((Pseudofunctor.CoGrothendieck.map p.left).obj x) t
  have hmem := homSectionZeroSubstack_prop_iff P hP.1 taut.line_rank_eq hpL
    (taut.inclusion ≫ stackFiniteLocallyFree_pullbackMap p.left qL) hHom
  refine ⟨ι, ?_, _, e, hιp, he, heι, hLine, fun F _ x hx => (hmem _ x).2 hx⟩
  obtain ⟨hT, -, hi, -, -, -, -⟩ := chowLocalizationSequence P _ hP
  have hprop := dmStackProperComposition hP' hT hP e _
    (equiv_isProper_flat_pureDimensionZero hP' hT e he).1 hi
  have key : ∀ q : StackOver.Hom P' P, q.left = ι.left → IsProperMorphismDMStacks hP' hP q →
      IsProperMorphismDMStacks hP' hP ι := fun q h hq => by
    have hq' : q = ι := Over.OverMorphism.ext h
    exact hq' ▸ hq
  exact key _ heι hprop

end HodgeAtoms.Stack

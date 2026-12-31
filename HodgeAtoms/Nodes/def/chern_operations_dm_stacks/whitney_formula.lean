module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.chern_whitney_of_segre
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.chern_character_add_of_whitney

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Commutativity of Chern operations, the Whitney formula and additivity of the Chern character
on the rational Chow groups of a separated finite-type Deligne–Mumford stack `Y` over a field `K`.
The operations `c_j(F)` are taken as endomorphisms of `⨁_m CH_m(Y)_ℚ` (`chernOperationTotal`).
A short exact sequence `0 → E' → E → E'' → 0` of finite locally free modules of constant ranks is
one of sheaves of modules on the small étale site. For it, `c_k(E) = ∑_{i + j = k} c_i(E') c_j(E'')`
for all `k`, and `ch_j(E) = ch_j(E') + ch_j(E'')` for all `j`. -/
@[blueprint "def.chern_operations_dm_stacks.whitney_formula"]
theorem chernOperations_whitney
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y) :
    (∀ (F G : StackFiniteLocallyFreeModule Y.X) (r s : ℕ)
      (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t = r)
      (hG : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (G.pullback x).rank t = s)
      (i j : ℕ),
      chernOperationTotal Y hY F r hF i * chernOperationTotal Y hY G s hG j =
        chernOperationTotal Y hY G s hG j * chernOperationTotal Y hY F r hF i) ∧
    (∀ (E' E E'' : StackFiniteLocallyFreeModule Y.X) (r' r r'' : ℕ)
      (hE' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (E'.pullback x).rank t = r')
      (hE : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (E.pullback x).rank t = r)
      (hE'' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (E''.pullback x).rank t = r'')
      (f : stackFiniteLocallyFree_toEtale E' ⟶ stackFiniteLocallyFree_toEtale E)
      (g : stackFiniteLocallyFree_toEtale E ⟶ stackFiniteLocallyFree_toEtale E'')
      (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact →
      (∀ k : ℕ, chernOperationTotal Y hY E r hE k =
        ∑ p ∈ Finset.antidiagonal k,
          chernOperationTotal Y hY E' r' hE' p.1 * chernOperationTotal Y hY E'' r'' hE'' p.2) ∧
      (∀ (j : ℕ) (m : ℤ), (dmStackChernCharacter Y hY).1 E r hE j m =
        (dmStackChernCharacter Y hY).1 E' r' hE' j m +
          (dmStackChernCharacter Y hY).1 E'' r'' hE'' j m)) := by
  refine ⟨fun F G r s hF hG i j => chernOperationTotal_commute Y hY F G r s hF hG i j, ?_⟩
  intro E' E E'' r' r r'' hE' hE hE'' f g w hseq
  have hb := chernWhitney_of_segre_dm_stacks Y hY E' E E'' r' r r'' hE' hE hE''
    (segreWhitney_dm_stacks Y hY E' E E'' r' r r'' hE' hE hE'' f g w hseq)
  refine ⟨hb, fun j m => ?_⟩
  exact chernCharacterAdd_of_whitney_dm_stacks Y hY E' E E'' r' r r'' hE' hE hE'' f g w
    hseq hb j m

end HodgeAtoms.Stack

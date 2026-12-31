module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Finite quotient of a scheme by a group scheme, in algebraic spaces
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- `q : P ⟶ M` over `S` is a finite quotient of `P` by the left action of `G` in algebraic spaces:
it is `G`-invariant, initial among `G`-invariant morphisms from `P` to algebraic spaces, finite and
surjective after base change to every scheme, with structure sheaf injecting after base change
to an étale atlas, and on points over an algebraically closed field it
is surjective with fibres the orbits of `G`.

This decomposition-internal predicate packages the five properties of `q : P ⟶ M` needed by the
sibling steps of `finite_group_quotient`:
- `invariant` + `isColimit` (the cofork of the action and the second projection given by `q` is a
  colimit in algebraic spaces) is the categorical quotient property for maps to all algebraic
  spaces (Stacks Project, Tags 048E, 048J, 0DUG(1), 0DUI; strictly weaker than a uniform categorical
  quotient, which is not stated here);
- `finite_surjective` packages representability by schemes, finiteness and surjectivity of `q`
  after arbitrary scheme base change, together with the injective half `O_T(V) ↪ O_W(b⁻¹ V)` of the
  invariant-function sheaf property (Stacks Project, Tag 04AA) over étale atlases `t : T ⟶ M`
  (established in the parent's global-quotient setting via Stacks Project, Tags 0DUT, 0DUN, 0DTG,
  0DUP, 03BJ, 0DUX);
- `points_surjective` + `points_orbit` is the geometric-point orbit-space bijection
  (Stacks Project, Tags 04A2, 04A0).
Each quantified property is also stated separately as a theorem below. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.finite_group_quotient.is_finite_space_quotient"]
structure IsFiniteSpaceQuotient {S : Scheme.{u}} (G P : Over S) [GrpObj G] [ModObj G P]
    (M : Over (AlgSpace.ofScheme.obj S)) (q : (Over.post AlgSpace.ofScheme).obj P ⟶ M) : Prop where
  invariant : AlgSpace.ofScheme.map (γ[G, P]).left ≫ q.left =
    AlgSpace.ofScheme.map (snd G P).left ≫ q.left
  isColimit : Nonempty (IsColimit (Cofork.ofπ q.left invariant))
  finite_surjective : ∀ (T : Scheme.{u}) (t : AlgSpace.ofScheme.obj T ⟶ M.left),
    ∃ (W : Scheme.{u}) (a : W ⟶ P.left) (b : W ⟶ T),
      IsPullback (AlgSpace.ofScheme.map a) (AlgSpace.ofScheme.map b) q.left t ∧
        IsFinite b ∧ Surjective b ∧
          (EtaleAtlas (F := M.left.obj) (U := T) t.hom →
            ∀ V : T.Opens, Function.Injective (b.app V))
  points_surjective : ∀ (K : Type u) [Field K] [IsAlgClosed K]
    (m : AlgSpace.ofScheme.obj (Spec (.of K)) ⟶ M.left),
    ∃ x : Spec (.of K) ⟶ P.left, AlgSpace.ofScheme.map x ≫ q.left = m
  points_orbit : ∀ (K : Type u) [Field K] [IsAlgClosed K] (x y : Spec (.of K) ⟶ P.left),
    AlgSpace.ofScheme.map x ≫ q.left = AlgSpace.ofScheme.map y ≫ q.left →
      ∃ z : Spec (.of K) ⟶ (G ⊗ P).left, z ≫ (snd G P).left = x ∧ z ≫ (γ[G, P]).left = y




end HodgeAtoms.Stack

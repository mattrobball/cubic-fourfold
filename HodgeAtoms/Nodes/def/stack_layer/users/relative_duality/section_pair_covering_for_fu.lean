module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.covering_sieve_epimorphism
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_functor

/-!
# Covering sieves give epimorphic coproduct maps, indexed as `f_u` needs

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`sectionPairCoveringForFu` (stated there over `Spec ℂ` at universe 0; nothing in it uses the
complex numbers). The coproduct is indexed by pairs `(d, a)` of an object `d` of `X_et` and an
arrow `a : d ⟶ c` in the sieve, with the sieve condition inside the second component.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a covering sieve `S` on an object `c` of `X_et`, the canonical map from the coproduct of
the section-pair sheaves `u_g(d)`, indexed by objects `d` of `X_et` with an arrow `a : d ⟶ c` in
`S`, to `u_g(c)`, with components `u_g(a)`, is an epimorphism of sheaves on `X'_et`. -/
@[blueprint "def.stack_layer.users.relative_duality.section_pair_covering_for_fu"]
theorem sectionPairCoveringForFu {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') :
    let J := etaleTopology X'.toSchPseudofunctor
    letI : HasWeakSheafify J (Type (u + 1)) := (instHasSheafifyType (J := J)).isRightAdjoint
    letI : HasColimitsOfSize.{u + 1, u + 1} (Sheaf J (Type (u + 1))) := Sheaf.instHasColimitsOfSize
    ∀ (c : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (S : Sieve c),
      S ∈ etaleTopology X.toSchPseudofunctor c →
      Epi (Sigma.desc fun (i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        { a : d ⟶ c // S.arrows a }) => (sectionPairFunctor g hX hX').map i.2.1) := by
  intro J
  let : HasWeakSheafify J (Type (u + 1)) := (instHasSheafifyType (J := J)).isRightAdjoint
  let : HasColimitsOfSize.{u + 1, u + 1} (Sheaf J (Type (u + 1))) := Sheaf.instHasColimitsOfSize
  intro c S hS
  have := sectionPair_coveringSieve_epi g hX hX' c S hS
  let reindex := Sigma.desc (fun i : (S.arrows.uncurry : Type _) =>
    Sigma.ι (fun j : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      {a : d ⟶ c // S.arrows a} => (sectionPairFunctor g hX hX').obj j.1)
      ⟨i.1.1, ⟨i.1.2, i.2⟩⟩)
  apply epi_of_epi_fac (f := reindex) (h := Sigma.desc (fun i : (S.arrows.uncurry : Type _) =>
      (sectionPairFunctor g hX hX').map i.1.2))
  apply Sigma.hom_ext
  intro i
  simp [reindex]

end HodgeAtoms.Stack

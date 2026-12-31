module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_local_cover_lifting
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint

/-!
# The section-pair sheaves cover the terminal sheaf

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`sectionPair_globalCoproductEpi` (stated there over `Spec ℂ` at universe 0; nothing in it uses the
complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The canonical map from the coproduct of the section-pair sheaves `u_g(V)`, over all objects
`V` of `X_et`, to the terminal sheaf on `X'_et` is an epimorphism. -/
@[blueprint "def.stack_layer.users.relative_duality.global_coproduct_epimorphism"]
theorem sectionPair_globalCoproductEpi {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') :
    let J := etaleTopology X'.toSchPseudofunctor
    letI : HasWeakSheafify J (Type (u + 1)) := (instHasSheafifyType (J := J)).isRightAdjoint
    letI : HasColimitsOfSize.{u + 1, u + 1} (Sheaf J (Type (u + 1))) := Sheaf.instHasColimitsOfSize
    Epi (Sigma.desc fun V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor =>
      terminal.from ((sectionPairFunctor g hX hX').obj V)) := by
  intro J
  let _ : HasWeakSheafify J (Type (u + 1)) := (instHasSheafifyType (J := J)).isRightAdjoint
  let _ : HasColimitsOfSize.{u + 1, u + 1} (Sheaf J (Type (u + 1))) := Sheaf.instHasColimitsOfSize
  have hsub : ∀ W : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor,
      Subsingleton ((⊤_ Sheaf J (Type (u + 1))).obj.obj (Opposite.op W)) := by
    intro W
    have hT := IsTerminal.isTerminalObj
      (sheafToPresheaf J (Type (u + 1)) ⋙ (evaluation _ _).obj (Opposite.op W))
      (⊤_ Sheaf J (Type (u + 1))) terminalIsTerminal
    exact (Types.isTerminalEquivUnique _ hT).instSubsingleton
  have : Sheaf.IsLocallySurjective (Sigma.desc
      fun V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor =>
        terminal.from ((sectionPairFunctor g hX hX').obj V)) := by
    refine ⟨fun {c} t => ?_⟩
    obtain ⟨U, p, hpEt, _, π, R, hW, f, _, hcov, φ, s, _, _⟩ :=
      sectionPairLocalCoverLifting g hX hX' c
    refine J.superset_covering ?_ hcov
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨⟨⟩⟩
    exact ⟨(Sigma.ι (fun V => (sectionPairFunctor g hX hX').obj V)
      ⟨Spaces.AlgSpace.ofScheme.obj U, p, hpEt⟩).hom.app _ s, (hsub _).elim _ _⟩
  infer_instance

end HodgeAtoms.Stack

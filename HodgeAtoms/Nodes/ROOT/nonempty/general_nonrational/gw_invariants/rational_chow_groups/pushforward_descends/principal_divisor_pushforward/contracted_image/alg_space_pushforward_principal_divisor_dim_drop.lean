module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_divisor_coefficient
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.«def».chow.principal_divisor_degree_zero
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Proper pushforward of a principal divisor along a proper dominant morphism `g : M₁ ⟶ M₂` of
separated finite-type integral algebraic spaces over a field `K` with `dim M₁ = k + 1` and
`dim M₂ = k` (`0 ≤ k`) vanishes in `Z_k(M₂)_ℚ` (Stacks Project Tags 0EQC, 0EQ4, 02S2). -/
@[blueprint "contracted_image.alg_space_pushforward_principal_divisor_dim_drop"]
theorem algSpace_pushforward_principalDivisor_dim_drop {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) (hB_int : IsIntegral B)
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (hg_dense : DenseRange (Points.map g.left.hom))
    (r : (substackFunctionField (StackOver.ofAlgSpace M₁) MW₁)ˣ) :
    cyclePushforward hM₁ hM₂ gStack hg_proper k
      (cyclePushforward
        ⟨νM₁.sourceWhole.isDeligneMumford, νM₁.sourceWhole.isSeparated,
          νM₁.sourceWhole.isFiniteType⟩
        hM₁
        (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W)
        (normalization_pushforward_proper (StackOver.ofAlgSpace M₁) MW₁ νM₁) k
        (principalDivisor K (StackOver.ofAlgSpace M₁) k MW₁ hMW₁_dim νM₁ r)) = 0 := by
  classical
  let : IsIntegral B := hB_int
  obtain ⟨R, F, e, hF_int, hF_dim, hF_proper⟩ :=
    normalization_genericFibre_scheme k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB
      hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack
      hg_eq hg_proper hg_dense
  let : IsIntegral F := hF_int
  let c := yoneda.preimage (e.hom ≫ R.toBase)
  let : F.Over (Spec (B.residueField (genericPoint B))) := ⟨c⟩
  let : IsProper c := hF_proper
  let : IsLocallyNoetherian F := LocallyOfFiniteType.isLocallyNoetherian c
  let : CompactSpace F := (quasiCompact_iff_compactSpace c).mp inferInstance
  obtain ⟨φ, hcoeff⟩ :=
    genericFibre_principalDivisor_coefficient k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB
      hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack
      hg_eq hg_proper R F e hF_proper
  have hdegree : AlgebraicGeometry.AlgebraicCycle.degree c
      (TauCeti.AlgebraicGeometry.AlgebraicCycle.div (Units.map φ.toMonoidHom r)) = 0 := by
    let : IsProper (F ↘ Spec (B.residueField (genericPoint B))) := hF_proper
    exact HodgeAtoms.AlgebraicCycle.degree_div_eq_zero
      (B.residueField (genericPoint B)) hF_dim (Units.map φ.toMonoidHom r)
  apply Finsupp.ext
  intro V
  change _ = 0
  rw [hcoeff r V]
  exact_mod_cast hdegree

end HodgeAtoms.Stack

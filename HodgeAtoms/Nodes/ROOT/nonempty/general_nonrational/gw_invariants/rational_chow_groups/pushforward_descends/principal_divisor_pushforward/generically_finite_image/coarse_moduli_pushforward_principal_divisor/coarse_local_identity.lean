module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_local_identity.order_proportionality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_local_identity.degree_stabilizer

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The local coefficient identity at a divisor `V₁` of the coarse space `M`: in the coarse
package for `S = W~` with coarse moduli space `(M, π)`, given a comparison isomorphism `e`
of function fields (π factors through the whole substack of `M` by `π₀` with
`ν* ∘ e⁻¹` the pullback along `π₀`), a unit `f` of `K(W)`, a `k`-dimensional divisor `D`
of `S` and a `k`-dimensional divisor `D'` of the normalization source `M~` of the whole
substack of `M`, both having the same reduced image `V₁` in `M` (in the sense of
`cyclePushforward_single_spec`, with coarse degrees `d` and `d'`), the orders satisfy
`ord_D(f) · d · e(V₁) · e(W) · e(D') = ord_{D'}(e f) · d' · e(V₁) · e(D)` in `ℚ`, where
`e(·)` is the generic stabilizer order. This is the ramification-index times
residue-degree identity after base change to the strict henselization of `M` at `V₁`,
where `S ×_M Spec A ≃ [Spec B / G]` for a strictly henselian discrete valuation ring `B`
with `A = B^G`: writing `e` and `f` for the ramification index and residue degree of
`B` over `A`, one has `ord_D(f) = e · ord_V(e f)`, `[K(D_c) : K(V₁)] = f`, and
`|G| = e · f · e(D) / e(D')` with `e(W) = e(W~)`. -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_divisor_formula.divisor_formula_of_comparison.coarse_local_identity"]
theorem coarseDivisor_local_identity {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (k : ℤ) (hk : 0 ≤ k)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom ν.source (StackOver.ofAlgSpace M))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack ν.source
      ν.sourceWhole.isDeligneMumford ν.sourceWhole.isSeparated
      ν.sourceWhole.isFiniteType M.left π.left)
    (hπ : IsProperMorphismDMStacks
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
        ν.sourceWhole.isFiniteType⟩ hM π)
    (MWhole : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (hMtop : MWhole.W.objects.prop = ⊤)
    (hMdim : MWhole.dimension =
      if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM : normalizationDatum (StackOver.ofAlgSpace M) MWhole)
    (hstab : genericStabilizerOrder X W =
      genericStabilizerOrder ν.source ν.sourceWhole)
    (e : substackFunctionField X W ≃+*
      substackFunctionField (StackOver.ofAlgSpace M) MWhole)
    (he : ∃ π₀ : StackOver.Hom ν.source (MWhole.W.toStackOver (StackOver.ofAlgSpace M)),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (π₀.left.vcomp (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)
        π.left) ∧
      StackFunctionFieldPullback (StackOver.ofAlgSpace M) ν.source MWhole ν.sourceWhole π₀
        (ν.fieldIso.toRingHom.comp e.symm.toRingHom)) :
    ∀ (f : (substackFunctionField X W)ˣ)
      (i : {D : IntegralClosedSubstack ν.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (j : {D : IntegralClosedSubstack νM.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (V₁ V₂ : IntegralClosedSubstack (StackOver.ofAlgSpace M))
      (r : StackOver.Hom (i.1.W.toStackOver ν.source)
        (V₁.W.toStackOver (StackOver.ofAlgSpace M))) (d : ℕ)
      (r' : StackOver.Hom (j.1.W.toStackOver νM.source)
        (V₂.W.toStackOver (StackOver.ofAlgSpace M))) (d' : ℕ),
      (IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties ν.source i.1)
          (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V₁) r ∧
        Nonempty (((show i.1.W.toStack.toSchPseudofunctor ⟶
            V₁.W.toStack.toSchPseudofunctor from r.left) ≫
            (show V₁.W.toStack.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
          (show i.1.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
            (i.1.W.inclusionOver ν.source).left) ≫
            (show ν.source.X.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left)) ∧
        @Dense (dmFiniteTypeProperStacks.points V₁.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V₁.W.toStack)
          {y | ∃ a : StackFieldPoint i.1.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V₁.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
        HasCoarseDegree i.1 V₁ r d) →
      (IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties νM.source j.1)
          (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V₂) r' ∧
        Nonempty (((show j.1.W.toStack.toSchPseudofunctor ⟶
            V₂.W.toStack.toSchPseudofunctor from r'.left) ≫
            (show V₂.W.toStack.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (V₂.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
          (show j.1.W.toStack.toSchPseudofunctor ⟶ νM.source.X.toSchPseudofunctor from
            (j.1.W.inclusionOver νM.source).left) ≫
            (show νM.source.X.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (show νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver from νM.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)) ∧
        @Dense (dmFiniteTypeProperStacks.points V₂.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V₂.W.toStack)
          {y | ∃ a : StackFieldPoint j.1.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V₂.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (r'.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
        HasCoarseDegree j.1 V₂ r' d') →
      V₁ = V₂ →
      ((divisorialOrder K X W k hW ν i.1 (by simpa [i.2.2] using i.2.1)
          (Additive.ofMul f) : ℤ) : ℚ) * (d : ℚ) *
          (genericStabilizerOrder (StackOver.ofAlgSpace M) V₁ : ℚ) *
          (genericStabilizerOrder X W : ℚ) *
          (genericStabilizerOrder νM.source j.1 : ℚ) =
        ((divisorialOrder K (StackOver.ofAlgSpace M) MWhole k hMdim νM j.1
            (by simpa [j.2.2] using j.2.1)
            (Additive.ofMul (Units.map e.toMonoidHom f)) : ℤ) : ℚ) * (d' : ℚ) *
          (genericStabilizerOrder (StackOver.ofAlgSpace M) V₂ : ℚ) *
          (genericStabilizerOrder ν.source i.1 : ℚ) := by
  intro f i j V₁ V₂ r d r' d' h₁ h₂ hV
  obtain ⟨ε, ε', hε, hε', hprop⟩ := coarseLocalIdentity_order_proportionality k hk W hW ν M π
    hM hCoarse hπ MWhole hMtop hMdim νM hstab e he i j V₁ V₂ r d r' d' h₁ h₂ hV
  have hB := coarseLocalIdentity_degree_stabilizer k hk W hW ν M π hM hCoarse hπ MWhole
    hMtop hMdim νM hstab e he i j V₁ V₂ r d r' d' h₁ h₂ hV ε ε' hε hε' hprop
  have hA := hprop f
  subst hV
  have hε'Q : (ε' : ℚ) ≠ 0 := by exact_mod_cast hε'.ne'
  apply mul_right_cancel₀ hε'Q
  linear_combination
    ((genericStabilizerOrder (StackOver.ofAlgSpace M) V₁ : ℚ) * (d : ℚ) *
      (genericStabilizerOrder X W : ℚ) *
      (genericStabilizerOrder νM.source j.1 : ℚ)) * hA +
    (((divisorialOrder K (StackOver.ofAlgSpace M) MWhole k hMdim νM j.1
        (by simpa [j.2.2] using j.2.1)
        (Additive.ofMul (Units.map e.toMonoidHom f)) : ℤ) : ℚ) *
      (genericStabilizerOrder (StackOver.ofAlgSpace M) V₁ : ℚ)) * hB

end HodgeAtoms.Stack

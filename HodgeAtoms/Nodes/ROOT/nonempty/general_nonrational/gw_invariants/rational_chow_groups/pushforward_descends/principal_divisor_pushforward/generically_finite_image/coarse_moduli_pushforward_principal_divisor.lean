module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.normalization_proper_dense
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_package
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_divisor_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.induced_birational

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a normalization datum `ν : W~ ⟶ W` of an integral closed substack `W` of dimension `k + 1`
(`0 ≤ k`) over a field `K`: `ν` is proper with dense image; `W~` has a coarse moduli space `(M, π)`
whose pushforward sends `div_{W~}(r)` to `e(W)⁻¹ • div_M(e r)`; and `ν` induces a proper birational
morphism from `M` to any coarse moduli space `M_W` of `W`. In arbitrary characteristic, the
codimension-one calculation passes to the strict henselization `Spec A` of `M` at a codimension-one
point and presents `W~ ×_M Spec A ≃ [Spec B / G]` for a finite constant group `G` acting on a
strictly henselian DVR `Spec B` with `A = B^G` (Vistoli 1989, proof of Prop. 2.8, and Stacks Project
Tags 06N3, 04GG(13), 04GH, 04GK, 0DUT, 0DUG, 0DUP, 0DUR). -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor"]
theorem coarseModuli_pushforward_principalDivisor {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (k : ℤ) (hk : 0 ≤ k)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W) :
    let hWtilde : IsDeligneMumford ν.source.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack ν.source ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack ν.source :=
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩
    IsProperMorphismDMStacks hWtilde (closedSubstack_inherits_stack_properties X W) ν.nu ∧
    @Dense (dmFiniteTypeProperStacks.points W.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      {y | ∃ a : StackFieldPoint ν.source.X.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points W.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField,
            (ν.nu.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
    ∃ (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
      (π : StackOver.Hom ν.source (StackOver.ofAlgSpace M))
      (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
      (_ : coarseModuliSpaceDMStack ν.source hWtilde.1 hWtilde.2.1 hWtilde.2.2 M.left π.left)
      (hπ : IsProperMorphismDMStacks hWtilde hM π)
      (MWhole : IntegralClosedSubstack (StackOver.ofAlgSpace M))
      (_ : MWhole.W.objects.prop = ⊤)
      (hMdim : MWhole.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
      (νM : normalizationDatum (StackOver.ofAlgSpace M) MWhole)
      (e : substackFunctionField X W ≃+* substackFunctionField (StackOver.ofAlgSpace M) MWhole),
      (∀ r : (substackFunctionField X W)ˣ,
        cyclePushforward hWtilde hM π hπ k (principalDivisor K X k W hW ν r) =
          ((genericStabilizerOrder X W : ℚ)⁻¹) •
            cyclePushforward
              ⟨νM.sourceWhole.isDeligneMumford, νM.sourceWhole.isSeparated,
                νM.sourceWhole.isFiniteType⟩
              hM
              (show νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver from
                νM.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W)
              (normalization_pushforward_proper (StackOver.ofAlgSpace M) MWhole νM) k
              (principalDivisor K (StackOver.ofAlgSpace M) k MWhole hMdim νM
                (Units.map e.toMonoidHom r))) ∧
      ∀ (M_W : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
        (π_W : StackOver.Hom (W.W.toStackOver X) (StackOver.ofAlgSpace M_W))
        (hMW : IsDeligneMumford (StackOver.ofAlgSpace M_W).X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M_W) ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M_W))
        (_ : coarseModuliSpaceDMStack (W.W.toStackOver X)
          (closedSubstack_inherits_stack_properties X W).1
          (closedSubstack_inherits_stack_properties X W).2.1
          (closedSubstack_inherits_stack_properties X W).2.2 M_W.left π_W.left),
        ∃ (g : M ⟶ M_W)
          (gStack : StackOver.Hom (StackOver.ofAlgSpace M) (StackOver.ofAlgSpace M_W)),
          gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom ∧
          IsProperMorphismDMStacks hM hMW gStack ∧
          Nonempty (((show ν.source.X.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left) ≫ gStack.left) ≅
            (show ν.source.X.toSchPseudofunctor ⟶
              (W.W.toStackOver X).X.toSchPseudofunctor from ν.nu.left) ≫ π_W.left) ∧
          ∃ (U : Scheme.{u}) (j₁ : yoneda.obj U ⟶ M.left.obj) (j₂ : yoneda.obj U ⟶ M_W.left.obj),
            Nonempty U ∧
            (@IsOpenImmersion).presheaf j₁ ∧ DenseRange (Points.map j₁) ∧
            (@IsOpenImmersion).presheaf j₂ ∧ DenseRange (Points.map j₂) ∧
            j₁ ≫ g.left.hom = j₂ := by
  classical
  obtain ⟨hproper, hdense⟩ := coarseModuli_normalization_proper_dense W ν
  obtain ⟨M, π, hM, hCoarse, hπ, MWhole, hMtop, hMdim, νM, _abstractIso, hstab⟩ :=
    coarseModuli_package k hk W hW ν
  obtain ⟨⟨e, he, _⟩, hformula⟩ :=
    coarseModuli_divisor_formula k hk W hW ν M π hM hCoarse hπ MWhole hMtop hMdim νM hstab
  refine ⟨hproper, hdense, M, π, hM, hCoarse, hπ, MWhole, hMtop, hMdim, νM, e, hformula e he, ?_⟩
  exact coarseModuli_induced_birational k hk W hW ν M π hM hCoarse

end HodgeAtoms.Stack

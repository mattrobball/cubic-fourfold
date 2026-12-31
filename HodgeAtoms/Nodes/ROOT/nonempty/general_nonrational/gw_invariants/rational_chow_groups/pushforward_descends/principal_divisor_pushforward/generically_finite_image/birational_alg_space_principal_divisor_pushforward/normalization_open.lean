module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks

public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.normalization_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection
public import Mathlib.Data.Int.Interval

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The lift to the supplied normalizations is an isomorphism over a common dense scheme open
containing every generic point of a dimension-`k` integral closed substack of the target
normalization. -/
@[blueprint "birational_alg_space.normalization_open"]
theorem birational_algSpace_normalization_open {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (S : Scheme.{u}) [S.Over (Spec (.of K))]
    [IsIntegral S] [IsNormalScheme S]
    [IsSeparated (S ↘ Spec (.of K))]
    [LocallyOfFiniteType (S ↘ Spec (.of K))]
    [QuasiCompact (S ↘ Spec (.of K))]
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hS : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (SW : IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))))
    (hSW_top : SW.W.objects.prop = ⊤)
    (hSW_dim : SW.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νS : normalizationDatum
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))) SW)
    (MW : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (hMW_top : MW.W.objects.prop = ⊤)
    (hMW_dim : MW.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM : normalizationDatum (StackOver.ofAlgSpace M) MW)
    (h : Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))) ⟶ M)
    (hStack : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K)))))
      (StackOver.ofAlgSpace M))
    (hh_eq : hStack.left = HodgeAtoms.Stack.ofPresheafHom h.left.hom)
    (hh_proper : IsProperMorphismDMStacks hS hM hStack)
    (hh_birat : ∃ (U : Scheme.{u}) (i : U ⟶ S) (j : yoneda.obj U ⟶ M.left.obj),
      Nonempty U ∧ IsOpenImmersion i ∧ DenseRange i ∧
      (@IsOpenImmersion).presheaf j ∧ DenseRange (Points.map j) ∧
      yoneda.map i ≫ h.left.hom = j) :
    let hNS : IsDeligneMumford νS.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack νS.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack νS.source := ⟨νS.sourceWhole.isDeligneMumford, νS.sourceWhole.isSeparated,
      νS.sourceWhole.isFiniteType⟩
    let hNM : IsDeligneMumford νM.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack νM.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack νM.source := ⟨νM.sourceWhole.isDeligneMumford, νM.sourceWhole.isSeparated,
      νM.sourceWhole.isFiniteType⟩
    let nS : νS.source.toOver ⟶
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).toOver :=
      νS.nu ≫ ClosedSubstack.inclusionOver _ SW.W
    let nM : νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver :=
      νM.nu ≫ ClosedSubstack.inclusionOver _ MW.W
    ∃ (p : StackOver.Hom νS.source νM.source)
      (_ : IsProperMorphismDMStacks hNS hNM p)
      (_ : Nonempty
        (((show νS.source.X.toSchPseudofunctor ⟶ _ from nS.left) ≫
            (show _ ⟶ (StackOver.ofAlgSpace M).X.toSchPseudofunctor from hStack.left)) ≅
          ((show νS.source.X.toSchPseudofunctor ⟶ _ from p.left) ≫
            (show _ ⟶ (StackOver.ofAlgSpace M).X.toSchPseudofunctor from nM.left))))
      (U : Scheme.{u}) (_ : Nonempty U)
      (i : StackInGroupoids.Hom (schemeStack U) νS.source.X)
      (j : StackInGroupoids.Hom (schemeStack U) νM.source.X),
      representableOpenImmersion _ _ i ∧ representableOpenImmersion _ _ j ∧
      DenseRange (StackPoints.ofScheme i) ∧ DenseRange (StackPoints.ofScheme j) ∧
      Nonempty
        (((show (schemeStack U).toSchPseudofunctor ⟶ _ from i) ≫
            (show _ ⟶ νM.source.X.toSchPseudofunctor from p.left)) ≅
          (show (schemeStack U).toSchPseudofunctor ⟶ νM.source.X.toSchPseudofunctor from j)) ∧
      (∀ b : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left j).app ⟨b⟩).toFunctor.IsEquivalence) ∧
      ∀ (E : IntegralClosedSubstack νM.source),
        E.dimension = WithBot.some (Int.toNat k : ℕ∞) →
        ∃ z : U, IsGenericPoint (StackPoints.ofScheme j z) (Set.range E.W.pointsMap) := by
  intro hNS hNM nS nM
  obtain ⟨p, hp, hcomm, ⟨e, he⟩, hpRep, hDim, hBirat⟩ :=
    birational_algSpace_normalization_lift S M hS hM SW hSW_top νS MW hMW_top νM
      h hStack hh_eq hh_proper hh_birat
  have hDim' : νM.sourceWhole.dimension = ((k + 1).toNat : WithBot ℕ∞) := by
    rw [hDim, hMW_dim, ite_eq_left (Int.add_nonneg hk (by decide : 0 ≤ (1 : ℤ)))]
  obtain ⟨V, j, g, hj, hV, hg, hg_points, hProj, hGeneric⟩ :=
    birational_algSpace_codimension_one_open k hk νS.sourceWhole νS.source_is_whole
      νM.sourceWhole νM.source_is_whole hDim'
      νM.normal p hp hpRep hBirat
  obtain ⟨U, hU, i, jU, hi, hjU, hiDense, hjUDense, hij, hProjU, hRange⟩ :=
    birational_algSpace_scheme_open_from_projection e he p j hj hV g hg hg_points hProj
  refine ⟨p, hp, hcomm, U, hU, i, jU, hi, hjU, hiDense, hjUDense, hij, hProjU, ?_⟩
  intro E hE
  obtain ⟨v, hv⟩ := hGeneric E hE
  have hvRange : g v ∈ Set.range (StackPoints.ofScheme jU) := by
    rw [hRange]
    exact ⟨v, rfl⟩
  obtain ⟨z, hz⟩ := hvRange
  exact ⟨z, hz.symm ▸ hv⟩

end HodgeAtoms.Stack

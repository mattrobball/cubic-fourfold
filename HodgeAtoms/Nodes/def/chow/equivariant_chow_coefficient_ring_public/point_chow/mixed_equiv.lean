module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.flat_equiv
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.rank_one
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Equivalence

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a mixed product along an equivalence, the classifying line and the
line pulled back through the quotient induce the same Chow action. -/
theorem mixed_chowEquiv_line_action {K : Type u} [Field K]
    {Q T Y : StackOver (Spec (CommRingCat.of K))}
    (q : StackOver.Hom Q T) (c : StackOver.Hom Y T)
    (hq : q.left.IsFiberwiseEquiv) (f : StackInGroupoids.Hom Q.X Q.X)
    (τ : @Iso _ Pseudofunctor.StrongTrans.homCategory (f.vcomp q.left) q.left)
    (hY : IsSeparatedDMFiniteType Y)
    (hX : IsSeparatedDMFiniteType (StackOver.twoFibreProduct q c)) :
    let X := StackOver.twoFibreProduct q c
    let a := (StackOver.twoFibreProductFst q c).left.vcomp f
    ∃ E : ∀ d : ℤ, rationalChowGroup Y.X d ≃ₗ[ℚ] rationalChowGroup X.X d,
      (∀ d, E d (closedSubstackFundamentalChowClass Y hY (ClosedSubstack.top _) d) =
        closedSubstackFundamentalChowClass X hX (ClosedSubstack.top _) d) ∧
      ∀ (L : StackFiniteLocallyFreeModule T.X)
        (_ : ∀ (x : T.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (L.pullback x).rank t = 1)
        [_hB : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback c.left L))]
        (m : ℤ) (x : rationalChowGroup Y.X m),
        (Classical.choose (equivariantChernOperations_compatible (K := K))) X hX
          (stackFiniteLocallyFree_pullback a (stackFiniteLocallyFree_pullback q.left L))
          1 m (E m x) =
        E (m - 1) (firstChernChowOperation Y hY
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback c.left L)) m x) := by
  intro X a
  let g := StackOver.twoFibreProductSnd q c
  have hg : g.left.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff] at hq ⊢
    intro U
    have := hq U
    exact Limits.CategoricalPullback.isEquivalence_π₂ _ _
  obtain ⟨E, htop, hstep⟩ := rationalChowEquiv_preserving_top_and_chern hX hY g hg
  refine ⟨E, htop, ?_⟩
  intro L hL hB m x
  let B := stackFiniteLocallyFree_pullback c.left L
  let BX := stackFiniteLocallyFree_pullback a (stackFiniteLocallyFree_pullback q.left L)
  have hBX := stackFiniteLocallyFree_pullback_rank a _ 1
    (stackFiniteLocallyFree_pullback_rank q.left L 1 hL)
  have hBXinv : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale BX) :=
    etaleModuleHasRank_one_isInvertible _ (stackFiniteLocallyFree_toEtale_hasRank hX.1 BX 1 hBX)
  let p : X.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor :=
    (StackOver.twoFibreProductFst q c).left
  let q' : Q.X.toSchPseudofunctor ⟶ T.X.toSchPseudofunctor := q.left
  let f' : Q.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor := f
  let w : X.X.toSchPseudofunctor ⟶ T.X.toSchPseudofunctor := g.left.vcomp c.left
  have sq : p ≫ q' ≅ w := TauCeti.Stack.twoFiberProduct.iso _ _
  have τ' : f' ≫ q' ≅ q' := τ
  have σ : (p ≫ f') ≫ q' ≅ w :=
    Bicategory.associator p f' q' ≪≫ Bicategory.whiskerLeftIso p τ' ≪≫ sq
  obtain ⟨u⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso a q.left w σ L
  obtain ⟨v⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso g.left c.left w (Iso.refl _) L
  have iso : Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left B) ≅
      stackFiniteLocallyFree_toEtale BX) :=
    ⟨HodgeAtoms.stackFiniteLocallyFree_toEtaleIso_of_carrierIso (v ≪≫ u.symm)⟩
  have hC := (Classical.choose_spec (equivariantChernOperations_compatible (K := K))).1
  refine (LinearMap.congr_fun (hC X hX BX 1 m 1 hBX) (E m x)).trans ?_
  exact (chernOperationsDMStacks_rank_one X hX BX hBX
    (stackFiniteLocallyFree_toEtale BX) (Iso.refl _) m (E m x)).1.trans (@hstep B BX hB hBXinv iso m x)

end HodgeAtoms.Stack

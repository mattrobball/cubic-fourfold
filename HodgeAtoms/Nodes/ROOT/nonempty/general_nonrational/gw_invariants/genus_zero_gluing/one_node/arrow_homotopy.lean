module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.open_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.fibre_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.point_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.line_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.line_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.line_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.line_chow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.arrow_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.unit_action_pullback
import HodgeAtoms.Nodes.Concepts.relative_perfect_obstruction_theory_base_change
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.flat_and_pure_rel_dim_comp
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- **The virtual class depends only on the complex.** Two obstruction theories over the same smooth
base whose complexes are isomorphic in the derived category have the same virtual class. Nothing is
asked of their arrows to the cotangent complex. -/
theorem behrendFantechiVirtualClass_eq_of_arrows {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ s₁ s₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (E F : RelativePerfectObstructionTheory (X := X.X) (Y := B.X) p.left hX.1 hB.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (hF : BehrendFantechiConeWitness (E := F) hX hB p s₁ s₀)
    (θ : DerivedCategory.Q.obj F.resolution ≅ DerivedCategory.Q.obj E.resolution)
    (hd : b + (s₀ : ℤ) - s₁ = b + (r₀ : ℤ) - r₁) :
    rationalChowReindex (X := X.X) hd (behrendFantechiVirtualClass hX hB p F hF) =
      behrendFantechiVirtualClass hX hB p E hE := by
  have hXA := arrowHomotopyProdA1_isSeparatedDMFiniteType (K := K) X hX
  have hBA := lineProduct_smooth (K := K) hB
  have hA := arrowHomotopyA1Stack_isSeparatedDMFiniteType (K := K)
  have hPt := arrowHomotopyPtStack_isSeparatedDMFiniteType (K := K)
  -- both theories over `X × A¹`, with one cotangent presentation
  obtain ⟨⟨eP, sq0, apex, first, second, comm⟩, -⟩ := lineProduct_square (K := K) p
  obtain ⟨EA, -, cE, rE⟩ := E.exists_compatibleBaseChange (hX' := hXA.1) (hB' := hBA.1)
    (arrowHomotopyProdFst (K := K) X).left (arrowHomotopyProdFst (K := K) B).left eP
    sq0 apex first second comm
    (RelativeDmCotangentPresentation.ofSmoothAtlas hXA.1 hBA.1 hBA.1.nonempty_smoothAtlas.some)
  obtain ⟨FA, hFA, cF, -⟩ := F.exists_compatibleBaseChange (hX' := hXA.1) (hB' := hBA.1)
    (arrowHomotopyProdFst (K := K) X).left (arrowHomotopyProdFst (K := K) B).left eP
    sq0 apex first second comm EA.presentation
  obtain ⟨m⟩ : Nonempty (DerivedCategory.Q.obj EA.resolution ≅ DerivedCategory.Q.obj FA.resolution) := by
    obtain ⟨c, -⟩ := cE
    obtain ⟨c', -⟩ := cF
    exact ⟨c.symm ≪≫ (dmStackDerivedPullback _ hX.1 hXA.1).mapIso θ.symm ≪≫ c'⟩
  obtain ⟨φ, h0, h1, hφ⟩ := exists_secondArrow F FA cF hFA m
  -- the family of arrows and its open locus
  obtain ⟨σ, hσ⟩ := exists_lineCoordinate hXA.1 (arrowHomotopyProdSnd (K := K) X)
  obtain ⟨T, hU, G, κ, hr, hκ, hlift⟩ := exists_openTheory hXA hBA (arrowHomotopyProdMap (K := K) p) EA
    (rE _ _ hE.geometry.ranks) φ h0 h1 σ
  let U := (T.openComplement (arrowHomotopyProdA1 (K := K) X)).1
  let j : StackOver.Hom U (arrowHomotopyProdA1 (K := K) X) :=
    (T.openComplement (arrowHomotopyProdA1 (K := K) X)).2
  let q : StackOver.Hom U (arrowHomotopyProdA1 (K := K) B) :=
    @CategoryStruct.comp _ _ U.toOver (arrowHomotopyProdA1 (K := K) X).toOver
      (arrowHomotopyProdA1 (K := K) B).toOver j (arrowHomotopyProdMap (K := K) p)
  let r : StackOver.Hom U X :=
    @CategoryStruct.comp _ _ U.toOver (arrowHomotopyProdA1 (K := K) X).toOver X.toOver
      j (arrowHomotopyProdFst (K := K) X)
  obtain ⟨W⟩ := relativeBehrendFantechiConePresentation hU hBA q G (G.coneHypotheses_of_hasRanks hU hBA q hr)
  obtain ⟨flat, pure⟩ : IsFlatMorphismDMStacks r.left ∧ IsPureRelativeDimensionDMStacks r.left 1 := by
    obtain ⟨-, -, -, jf, jp, -⟩ := chowLocalizationSequence (arrowHomotopyProdA1 (K := K) X) T hXA
    obtain ⟨ff, fp⟩ := lineProduct_fst_flat_pure (K := K) hX
    exact flat_and_pure_rel_dim_comp hU hXA hX j (arrowHomotopyProdFst (K := K) X) jf ff 0 1 jp fp
  obtain ⟨α, hα⟩ := lineProduct_open_chow_surjective hX T hU r rfl flat pure (b + (r₀ : ℤ) - r₁)
    (rationalChowReindex (show b + 1 + (r₀ : ℤ) - r₁ = b + r₀ - r₁ + ((1 : ℕ) : ℤ) by push_cast; omega)
      (behrendFantechiVirtualClass hU hBA q G W))
  -- `σ` on the maps over the points `0` and `1`
  have sσ : ∀ {Q : StackOver (Spec (CommRingCat.of K))} (_ : IsDeligneMumford Q.X) (g : StackOver.Hom Q U)
      (i : StackOver.Hom (arrowHomotopyPtStack (K := K)) (arrowHomotopyA1Stack (K := K)))
      (h : StackOver.Hom Q (arrowHomotopyPtStack (K := K))),
      Nonempty ((g.left ≫ (q.left ≫ (arrowHomotopyProdSnd (K := K) B).left) :
        Q.X.toSchPseudofunctor ⟶ _) ≅ h.left ≫ i.left) →
      Nonempty (((g.left ≫ j.left) ≫ (arrowHomotopyProdSnd (K := K) X).left :
        Q.X.toSchPseudofunctor ⟶ _) ≅ h.left ≫ i.left) := by
    intro Q _ g i h c
    exact nonempty_iso_comp_of_comp_iso (Q := Q.X.toSchPseudofunctor) (U := U.X.toSchPseudofunctor)
      (X := (arrowHomotopyProdA1 (K := K) X).X.toSchPseudofunctor)
      (B := (arrowHomotopyProdA1 (K := K) B).X.toSchPseudofunctor)
      (A := (arrowHomotopyA1Stack (K := K)).X.toSchPseudofunctor) g.left j.left
      (arrowHomotopyProdMap (K := K) p).left (arrowHomotopyProdSnd (K := K) B).left
      (arrowHomotopyProdSnd (K := K) X).left (lineProduct_square (K := K) p).2 (h.left ≫ i.left) c
  -- the class at the point `0`
  have at0 : α = behrendFantechiVirtualClass hX hB p E hE := by
    refine virtualClass_eq_of_fibre hX hB p T hU (arrowHomotopyPt0A1Stack (K := K))
      arrowHomotopyPt0A1Stack_regular ?_ E hE G hr W flat pure rfl α ?_ ?_
    · exact hlift (twoFibreProduct_dmFiniteType hPt hA hXA _ _).1 _ (Or.inl ((hσ
        (twoFibreProduct_dmFiniteType hPt hA hXA (arrowHomotopyPt0A1Stack (K := K))
          (arrowHomotopyProdSnd (K := K) X)).1 _
        (StackOver.twoFibreProductSnd (arrowHomotopyProdSnd (K := K) X)
          (arrowHomotopyPt0A1Stack (K := K))).left).1
        ⟨TauCeti.Stack.twoFiberProduct.iso (arrowHomotopyProdSnd (K := K) X).left
          (arrowHomotopyPt0A1Stack (K := K)).left⟩))
    · refine Eq.trans ?_ (congrArg _ hα).symm
      exact ((rationalChowReindex_trans _ _ _).trans (rationalChowReindex_rfl _)).symm
    · intro Q C hQ hC g k f e F' ⟨h, c⟩ hF'
      exact isBaseChangeCompatible_of_common_arrow E EA.presentation G F' EA.morphism _ cE ⟨κ, hκ⟩ hF'
        (derivedPullback_map_step_of_zero (g.left ≫ j.left) hXA.1 hQ σ
          ((hσ hQ (g.left ≫ j.left) h.left).1 (sσ hQ g _ h c)) _ _)
  -- the class at the point `1`
  have at1 : rationalChowReindex hd.symm α = behrendFantechiVirtualClass hX hB p F hF := by
    refine virtualClass_eq_of_fibre hX hB p T hU (arrowHomotopyPt1A1Stack (K := K))
      arrowHomotopyPt1A1Stack_regular ?_ F hF G hr W flat pure (by omega) _ ?_ ?_
    · exact hlift (twoFibreProduct_dmFiniteType hPt hA hXA _ _).1 _ (Or.inr ((hσ
        (twoFibreProduct_dmFiniteType hPt hA hXA (arrowHomotopyPt1A1Stack (K := K))
          (arrowHomotopyProdSnd (K := K) X)).1 _
        (StackOver.twoFibreProductSnd (arrowHomotopyProdSnd (K := K) X)
          (arrowHomotopyPt1A1Stack (K := K))).left).2
        ⟨TauCeti.Stack.twoFiberProduct.iso (arrowHomotopyProdSnd (K := K) X).left
          (arrowHomotopyPt1A1Stack (K := K)).left⟩))
    · refine Eq.trans ?_ (congrArg _ (rationalChowFlatPullback_reindex hU hX r flat 1 pure hd.symm α)).symm
      refine Eq.trans ?_ (congrArg (fun x => rationalChowReindex _ (rationalChowReindex _ x)) hα).symm
      exact ((congrArg _ (rationalChowReindex_trans _ _ _)).trans
        ((rationalChowReindex_trans _ _ _).trans (rationalChowReindex_rfl _))).symm
    · intro Q C hQ hC g k f e F' ⟨h, c⟩ hF'
      exact isBaseChangeCompatible_of_common_arrow F EA.presentation G F' φ _ hφ ⟨κ, hκ⟩ hF'
        (derivedPullback_map_step_of_one (g.left ≫ j.left) hXA.1 hQ σ
          ((hσ hQ (g.left ≫ j.left) h.left).2 (sσ hQ g _ h c)) _ _)
  rw [← at1, ← at0]
  exact (rationalChowReindex_trans _ _ _).trans (rationalChowReindex_rfl _)

end HodgeAtoms.Stack

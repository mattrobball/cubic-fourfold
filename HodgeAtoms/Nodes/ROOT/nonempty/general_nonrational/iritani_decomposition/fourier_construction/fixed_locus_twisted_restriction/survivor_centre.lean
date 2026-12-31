module
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_psi
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_domains
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_mono
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack_is_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Pseudofunctor (CoGrothendieck)
namespace HodgeAtoms.Stack
open MarkedCurveSections
local notation "cm(" x ")" => CoGrothendieck.map x
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

/-- In a one-piece presentation the central psi line gives the ordinary line of the
stable domain, with the trivial character. -/
theorem bigJFixed_survivor_centre {Y F : SmoothProjectiveComplexVariety} {k m : ℕ}
    {Δ : H₂(Y)} {β : H₂(F)} {Q : StackOver (Spec (CommRingCat.of ℂ))}
    (x₁ : StackOver.Hom Q (stableMapDMRealization Y k Δ))
    (x₂ : StackOver.Hom Q (stableMapDMRealization F m β))
    {T₁ : PrestableTheory Y k Δ} (μ₁ : T₁.CurveModel)
    (ρ : Fin k → Fin m) :
    let A := cm(x₁.left)
    let B := cm(x₂.left)
    ∀ u : A ⋙ stableMapCurve Y k Δ ≅ B ⋙ stableMapCurve F m β,
      (∀ z, u.hom.app z ≫ stableMapCurveBase (B.obj z) = stableMapCurveBase (A.obj z)) →
      (∀ z l, (stableMapCurveMark l (A.obj z)).1 ≫ u.hom.app z =
        (stableMapCurveMark (ρ l) (B.obj z)).1) →
    ∀ (j : Fin k) (C : StackFiniteLocallyFreeModule (stableMapDMRealization F m β).X)
      (_ : stackFiniteLocallyFree_toEtale C ≅ stableMapPsiPowerCotangentModule F m β
        (stableMapDMRealization_dm F m β).1
        (chosenStableMapMarkedCotangentPresentation F m β (stableMapDMRealization_dm F m β).1) (ρ j)),
    BigJFixedSurvivor (x₁.left.vcomp T₁.p) (Iso.refl _) μ₁.b j
      (stackFiniteLocallyFree_pullback x₂.left C) (fun _ _ => 1) := by
  intro A B u hb hm j C hC
  have hG (l : ℕ) : IsGroupoidValued (markedCurveStack.{0} l) :=
    fun T => markedCurveStack_isGroupoid l (op T)
  obtain ⟨L,hL,_⟩ := prestableMarkedCotangentBundle j (hG k) (markedCurveStack_isStack k)
  obtain ⟨M,hM,_⟩ := prestableMarkedCotangentBundle (ρ j) (hG m) (markedCurveStack_isStack m)
  refine bigJFixed_survivor_refl _ _ _ _ hL ?_
  refine (bigJFixed_survivor_psi F m β (stableMapDMRealization_dm F m β) (ρ j) C hC hM).elim
    fun f hf => ?_
  refine hf.2.elim fun t ht => ?_
  let e := stackFiniteLocallyFree_pullbackCarrierIso x₂.left hf.1.some ≪≫
    stackFiniteLocallyFree_pullbackCompIso (Y := ⟨markedCurveStack m,hG m,markedCurveStack_isStack m⟩)
      x₂.left f M
  refine Nonempty.map (fun l => e ≪≫ l) ?_
  refine bigJFixed_survivor_domains (Q := Q.X) ((x₁.left.vcomp T₁.p) ≫ μ₁.b)
    (x₂.left ≫ f) hL hM u (fun z => μ₁.total (A.obj z)) (fun z => t (B.obj z))
    (fun z => stableMapCurveBase (A.obj z)) (fun z => stableMapCurveBase (B.obj z))
    (fun z => (stableMapCurveMark j (A.obj z)).1) (fun z => (stableMapCurveMark (ρ j) (B.obj z)).1)
    (fun z => μ₁.total_base _) (fun z => ht.1 _) (fun z => μ₁.total_mark _ j)
    (fun z => ht.2.1 _ (ρ j)) ?_ ?_ hb (fun z => hm z j)
  · intro z w h
    erw [coGrothendieck_map_comp_map,coGrothendieck_map_comp_map]
    have hn := μ₁.total_map (A.map h)
    erw [coGrothendieck_map_comp_map T₁.p μ₁.b] at hn
    exact hn
  · intro z w h
    erw [coGrothendieck_map_comp_map]
    have hn := ht.2.2 (B.map h)
    rw [markedCurveTotalMap_def] at hn
    exact hn
end HodgeAtoms.Stack

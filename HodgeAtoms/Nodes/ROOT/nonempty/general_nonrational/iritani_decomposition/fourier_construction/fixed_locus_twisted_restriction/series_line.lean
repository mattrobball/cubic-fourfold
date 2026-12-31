module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_psi
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_dual_to_etale_of_carrier_iso
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack_is_stack
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pullback_id

public section

set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open MarkedCurveSections

local notation "PB" => stackFiniteLocallyFree_pullback
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Isomorphic bundles have the same constant rank. -/
theorem bigJFixed_series_line_rank {Z : StackInGroupoids.{0}} {A B : StackFiniteLocallyFreeModule Z}
    (e : A.carrier ≅ B.carrier) {r : ℕ} (h : ∀ x t, (B.pullback x).rank t = r) :
    ∀ x t, (A.pullback x).rank t = r := by
  obtain ⟨φ,-⟩ := stackFiniteLocallyFree_pullbackIso_of_carrier_iso e
  intro x t
  exact (DFunLike.congr_fun (FiniteLocallyFreeSheaf.rank_eq_of_iso ((ObjectProperty.ι _).mapIso (φ x))) t).trans (h x t)

/-- A bundle on the stack of stable maps whose étale module is the marked cotangent line has
rank one. -/
theorem bigJFixed_series_psi_rank (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) (i : Fin n)
    (hM : IsSeparatedDMFiniteType (stableMapDMRealization Y n β))
    (B : StackFiniteLocallyFreeModule (stableMapDMRealization Y n β).X)
    (hB : Nonempty (stackFiniteLocallyFree_toEtale B ≅ stableMapPsiPowerCotangentModule Y n β hM.1
      (chosenStableMapMarkedCotangentPresentation Y n β hM.1) i)) :
    ∀ x t, (B.pullback x).rank t = 1 := by
  have hG : IsGroupoidValued (markedCurveStack.{0} n) := fun T => markedCurveStack_isGroupoid n (op T)
  obtain ⟨L,hL,-⟩ := prestableMarkedCotangentBundle i hG (markedCurveStack_isStack n)
  obtain ⟨g,⟨e⟩,-⟩ := bigJFixed_survivor_psi Y n β hM i B hB.some hL
  exact bigJFixed_series_line_rank e (stackFiniteLocallyFree_pullback_rank _ L 1 hL.rank_eq_one)

/-- A bundle on a stack equal to another one, pulled back along two maps, is the pullback of its
transport along any isomorphic map. -/
theorem bigJFixed_series_line {S : Scheme.{0}} {C D : StackOver S} (e : C = D)
    {U X : StackInGroupoids.{0}} (p : StackInGroupoids.Hom U X) (r : StackInGroupoids.Hom X D.X)
    (x : StackInGroupoids.Hom U C.X)
    (c : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := St U) (G := St C.X)) x
      ((p.vcomp r).vcomp (eqToHom (congrArg StackOver.toOver e.symm)).left)))
    (M : StackFiniteLocallyFreeModule D.X) :
    Nonempty ((PB p (PB r M)).carrier ≅
      (PB x (PB (eqToHom (congrArg StackOver.toOver e)).left M)).carrier) := by
  subst e
  obtain ⟨c⟩ := c
  obtain ⟨t⟩ := pullback_carrier_iso_of_modification (X := U)
    (c ≪≫ Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (p.vcomp r)) M
  change Nonempty (_ ≅ (PB x (PB (𝟙 (St C.X)) M)).carrier)
  rw [stackFiniteLocallyFree_pullback_id_eq]
  exact ⟨stackFiniteLocallyFree_pullbackCompIso p r M ≪≫ t⟩

/-- A survivor may be read on any isomorphic line. -/
theorem bigJFixed_series_line_survivor {Q B : StackInGroupoids.{0}} {n : ℕ}
    {E E' : StackFiniteLocallyFreeModule Q} (e : E'.carrier ≅ E.carrier)
    {x : St Q ⟶ St B} {v : x ≅ x} {b : St B ⟶ markedCurveStack n} {i : Fin n}
    {r : ∀ R : CommRingCat.{0}, (St Q).obj ⟨op (Spec R)⟩ → Γ(Spec R, ⊤)}
    (h : BigJFixedSurvivor x v b i E r) : BigJFixedSurvivor x v b i E' r := by
  obtain ⟨hG,hS,L,hL,⟨t⟩,hl⟩ := (BigJFixedSurvivor_iff ..).mp h
  exact (BigJFixedSurvivor_iff ..).mpr ⟨hG,hS,L,hL,⟨e ≪≫ t⟩,hl⟩

end HodgeAtoms.Stack

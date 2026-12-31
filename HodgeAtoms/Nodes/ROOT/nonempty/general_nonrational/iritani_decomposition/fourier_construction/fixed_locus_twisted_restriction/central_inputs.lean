module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_euler
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_psi
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_projection
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.commute_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pullback_id
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans.api
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack SchemeEtaleZariski

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)

open QRR
/-- Identify the stable-map realization with its degree slice and carry
the chosen resolution and marked cotangent lines to that slice. -/
theorem bigJFixed_central_inputs (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    {W : Finset ℤ} (V : W → FiniteLocallyFreeSheaf F.scheme)
    (U : StableMapUniversalCurve F n β)
    (R : ∀ α, StableMapIndexResolution U (stableMapDMRealization_dm F n β).1
      ((normalChartEtaleModule F.scheme).obj (V α).obj)) :
    let _hF := degreeStableMapProperty_isClosed F n β
    let H : FppfSliceStack S := ⟨(degreeStableMapProperty F n β).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F n β,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} F n β⟩
    let M := stableMapDMRealization F n β
    let hM := stableMapDMRealization_dm F n β
    ∃ (hH : IsSeparatedDMFiniteType (Base(H))) (p : StackOver.Hom M (Base(H))),
      (∃ e : M = Base(H), p = eqToHom (congrArg StackOver.toOver e)) ∧
      p.left.IsFiberwiseEquiv ∧ IsProperMorphismDMStacks hM hH p ∧
      ∃ (E G : W → StackFiniteLocallyFreeModule (Base(H)).X)
        (B : Fin n → StackFiniteLocallyFreeModule (Base(H)).X),
      (∀ α z w, ((E α).pullback z).rank w = (R α).rankA) ∧
      (∀ α z w, ((G α).pullback z).rank w = (R α).rankB) ∧
      (∀ α, Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left (E α)) ≅
        stackFiniteLocallyFree_toEtale (R α).EA)) ∧
      (∀ α, Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left (G α)) ≅
        stackFiniteLocallyFree_toEtale (R α).EB)) ∧
      (∀ i z t, ((B i).pullback z).rank t = 1) ∧
      (∀ i, Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left (B i)) ≅
        stableMapPsiPowerCotangentModule F n β hM.1
          (chosenStableMapMarkedCotangentPresentation F n β hM.1) i)) := by
  intro hF H M hM
  have eq : M = Base(H) := stableMapDMRealization_eq F n β
  have aux (X Y : StackOver S) (h : X = Y) :
      ∃ p : StackOver.Hom X Y, p = eqToHom (congrArg StackOver.toOver h) ∧ p.left.IsFiberwiseEquiv ∧
        ∀ (J : StackFiniteLocallyFreeModule X.X) (r : ℕ), (∀ z t, (J.pullback z).rank t = r) →
        ∃ K : StackFiniteLocallyFreeModule Y.X, (∀ z t, (K.pullback z).rank t = r) ∧
          stackFiniteLocallyFree_pullback p.left K = J := by
    subst Y
    refine ⟨𝟙 X.toOver, rfl, ?_, fun J r hj => ⟨J,hj,stackFiniteLocallyFree_pullback_id_eq J⟩⟩
    exact StackInGroupoids.Hom.isFiberwiseEquiv_id X.X
  obtain ⟨p,ep,he,tr⟩ := aux M (Base(H)) eq
  have hH : IsSeparatedDMFiniteType (Base(H)) := eq ▸ hM
  refine ⟨hH,p,⟨eq,ep⟩,he,properDMStack_hom_isProper hM hH
    (stableMapDMRealization_properties.{0} F n β).2.2.2.2.2 p,?_⟩
  choose E hE ea using fun α => tr (R α).EA _ (R α).rank_A
  choose G hG eb using fun α => tr (R α).EB _ (R α).rank_B
  choose J hJ eJ using fun i => stackFiniteLocallyFree_ofEtale_rank_one hM.1
    (stableMapPsiPowerCotangentModule F n β hM.1
      (chosenStableMapMarkedCotangentPresentation F n β hM.1) i)
  choose B hB eB using fun i => tr (J i) 1 (hJ i)
  exact ⟨E,G,B,hE,hG,fun α => ⟨eqToIso (congrArg stackFiniteLocallyFree_toEtale (ea α))⟩,
    fun α => ⟨eqToIso (congrArg stackFiniteLocallyFree_toEtale (eb α))⟩,hB,
    fun i => (eB i).symm ▸ eJ i⟩
end HodgeAtoms

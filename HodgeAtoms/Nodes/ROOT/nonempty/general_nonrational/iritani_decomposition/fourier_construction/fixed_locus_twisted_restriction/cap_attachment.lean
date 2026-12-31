module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_twist_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_product_unit
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- A nonzero attachment weight makes the Chern cap of the pulled arm line a unit. -/
theorem bigJFixed_cap_attachment
    (G : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hg : IsSeparatedDMFiniteType (Base(G)))
    {desc : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) G G
      (trivialCoherentAction (yonedaGrp.obj Tgrp) G.val) (𝟙 _) desc)
    (Q : AffineEquivariantDMStack ℂ 1) {Z : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom (Quo[Q]).X Z) (inc : StackInGroupoids.Hom (Base(G)).X Z)
    (D : StackFiniteLocallyFreeModule Z) (hD : ∀ x t, (D.pullback x).rank t = 1)
    (b : ULift.{0} (Fin 1) →₀ ℤ) (hb : b ≠ 0) :
    let X := trivialEquivariantDMStack G hg 1
    let q := (trivialActionQuotientProjection Tgrp G desc hd).left
    let UQ := stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback π D)
      (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp Q.stack Q.action).left
        (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm b))
    ∀ i : X.action.action ⟶ Q.action.action,
    @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp inc)
      ((equivariantQuotientMap X Q i).vcomp π) →
    IsUnit (localizedEquivariantChernCap X
      (stackFiniteLocallyFree_pullback (equivariantQuotientMap X Q i) UQ) 1) := by
  intro X q UQ i sq
  let κ := Finsupp.embDomain (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) b
  have eq : Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) κ = b := by
    apply Finsupp.ext
    rintro ⟨j⟩
    change Finsupp.embDomain _ _ (Equiv.ulift.symm.toEmbedding j) = _
    rw [Finsupp.embDomain_apply_self]
    change Finsupp.embDomain _ _ (Equiv.ulift.toEmbedding (ULift.up j)) = _
    rw [Finsupp.embDomain_apply_self]
  have hk : κ ≠ 0 := by
    intro h
    exact hb (eq.symm.trans (by rw [h, Finsupp.embDomain_zero]))
  obtain ⟨hr,⟨iso⟩⟩ := bigJFixed_arm_twist_pull X Q q π inc i sq D hD b κ eq
  let B := stackFiniteLocallyFree_pullback inc D
  have hu := (bigJFixed_cap_twist Q _ (stackFiniteLocallyFree_pullback_rank π D 1 hD) b).1
  have ht := bigJFixed_cap_twist X _ (stackFiniteLocallyFree_pullback_rank q B 1 hr) b
  rw [eq] at iso
  rw [localizedEquivariantChernCap_eq_of_carrierIso X _ _ 1
    (stackFiniteLocallyFree_pullback_rank _ UQ 1 hu) ht.1 iso 1, ht.2]
  apply (Module.End.isUnit_iff _).mpr
  have e := bigJFixed_weight_product_unit G hg hd [-κ] (by simp [hk])
    (fun _ => B) (fun _ => 1) (fun _ => hr)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, neg_neg, eq] at e
  exact e

end HodgeAtoms

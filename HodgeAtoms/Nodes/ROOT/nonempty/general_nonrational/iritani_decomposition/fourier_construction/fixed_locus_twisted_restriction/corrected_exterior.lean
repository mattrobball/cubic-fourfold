module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_word
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.corrected_weights
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.factor_commute
public noncomputable section
open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicTopology
open HodgeAtoms.Stack Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct
namespace HodgeAtoms
open QRR
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap(" X ")" => Module.End Λ (LocalizedEquivariantChow X)

local notation "Idx" => (Fin 1 →₀ ℤ)
local notation "Wts(" A ")" => Idx → StackFiniteLocallyFreeModule (Base(A)).X
local notation "PB(" π "," B ")" => stackFiniteLocallyFree_pullback π B


/-- Move the Euler corrections into a pair of comparison algebras
using the two comparison cells of an exterior product. The split Euler
equation is in tail then head order. -/
theorem bigJFixed_corrected_exterior {X C P : StackOver S₀}
    (p₁ : StackOver.Hom P X) (p₂ : StackOver.Hom P C)
    (H K D' : FppfSliceStack S₀)
    (hH : IsSeparatedDMFiniteType (Base(H))) (hK : IsSeparatedDMFiniteType (Base(K)))
    (hD : IsSeparatedDMFiniteType (Base(D')))
    {dH : _} (hdH : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
      (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) dH)
    {dK : _} (hdK : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) K K
      (trivialCoherentAction (yonedaGrp.obj Tgrp) K.val) (𝟙 _) dK)
    {dD : _} (hdD : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) D' D'
      (trivialCoherentAction (yonedaGrp.obj Tgrp) D'.val) (𝟙 _) dD)
    (ρH : StackOver.Hom P (Base(H))) (ρK : StackOver.Hom X (Base(K)))
    (ρD : StackOver.Hom C (Base(D'))) :
    let ZH := trivialEquivariantDMStack H hH 1
    let ZK := trivialEquivariantDMStack K hK 1
    let ZD := trivialEquivariantDMStack D' hD 1
    ∀ (U : Subalgebra Λ (Cap(ZH) × Cap(ZK))) (V : Subalgebra Λ (Cap(ZH) × Cap(ZD))),
      (∀ (E : StackFiniteLocallyFreeModule (Base(H)).X) (G : StackFiniteLocallyFreeModule (Base(K)).X)
        (n : ℕ), (∀ o t, (E.pullback o).rank t = n) → (∀ o t, (G.pullback o).rank t = n) →
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ρH.left E) ≅
          stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₁.left
            (stackFiniteLocallyFree_pullback ρK.left G))) → ∀ k : ℕ,
        (localizedEquivariantChernCap ZH (stackFiniteLocallyFree_pullback
            (trivialActionQuotientProjection Tgrp H dH hdH).left E) k,
         localizedEquivariantChernCap ZK (stackFiniteLocallyFree_pullback
            (trivialActionQuotientProjection Tgrp K dK hdK).left G) k) ∈ U) →
      (∀ (E : StackFiniteLocallyFreeModule (Base(H)).X) (G : StackFiniteLocallyFreeModule (Base(D')).X)
        (n : ℕ), (∀ o t, (E.pullback o).rank t = n) → (∀ o t, (G.pullback o).rank t = n) →
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ρH.left E) ≅
          stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p₂.left
            (stackFiniteLocallyFree_pullback ρD.left G))) → ∀ k : ℕ,
        (localizedEquivariantChernCap ZH (stackFiniteLocallyFree_pullback
            (trivialActionQuotientProjection Tgrp H dH hdH).left E) k,
         localizedEquivariantChernCap ZD (stackFiniteLocallyFree_pullback
            (trivialActionQuotientProjection Tgrp D' dD hdD).left G) k) ∈ V) →
    ∀ (pK : StackInGroupoids.Hom (Base(H)).X (Base(K)).X)
      (pD : StackInGroupoids.Hom (Base(H)).X (Base(D')).X),
    (@Iso _ Pseudofunctor.StrongTrans.homCategory (ρH.left.vcomp pK) (p₁.left.vcomp ρK.left)) →
    (@Iso _ Pseudofunctor.StrongTrans.homCategory (ρH.left.vcomp pD) (p₂.left.vcomp ρD.left)) →
    ∀ (B₁ B₀ : Wts(K)) (C₁ C₀ : Wts(D')) (r₁ r₀ s₁ s₀ : Idx → ℕ),
    (∀ i x, ∀ t : x.base, ((B₁ i).pullback x).rank t = r₁ i) →
    (∀ i x, ∀ t : x.base, ((B₀ i).pullback x).rank t = r₀ i) →
    (∀ i x, ∀ t : x.base, ((C₁ i).pullback x).rank t = s₁ i) →
    (∀ i x, ∀ t : x.base, ((C₀ i).pullback x).rank t = s₀ i) →
    ∀ list : List Idx, 0 ∉ list →
    let χ := fun i : Idx =>
      Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    let projH := (trivialActionQuotientProjection Tgrp H dH hdH).left
    let eH := fun (B : Wts(H)) (ρ : Idx → ℕ) =>
      (list.map fun i => localizedEquivariantChowCap ZH
        (characterWeightEulerFactor ZH (PB(projH, B i)) (ρ i) (χ i))).prod
    let projK := (trivialActionQuotientProjection Tgrp K dK hdK).left
    let eK := fun (B : Wts(K)) (ρ : Idx → ℕ) =>
      (list.map fun i => localizedEquivariantChowCap ZK
        (characterWeightEulerFactor ZK (PB(projK, B i)) (ρ i) (χ i))).prod
    let projD := (trivialActionQuotientProjection Tgrp D' dD hdD).left
    let eD := fun (B : Wts(D')) (ρ : Idx → ℕ) =>
      (list.map fun i => localizedEquivariantChowCap ZD
        (characterWeightEulerFactor ZD (PB(projD, B i)) (ρ i) (χ i))).prod
    let pk := fun (B : Wts(K)) i => PB(pK,B i)
    let pd := fun (C : Wts(D')) i => PB(pD,C i)
    ∀ (x z : LocalizedEquivariantChow ZH) (y w : LocalizedEquivariantChow ZK)
      (o t : LocalizedEquivariantChow ZD),
    (eH (pk B₀) r₀ * eH (pd C₀) s₀) z = (eH (pk B₁) r₁ * eH (pd C₁) s₁) x →
    eK B₀ r₀ w = eK B₁ r₁ y → eD C₀ s₀ t = eD C₁ s₁ o →
    ∀ α ∈ U, ∀ β ∈ V,
    Commute β.1 (eH (pk B₀) r₀) → Commute β.1 (eH (pk B₁) r₁) →
    ∃ a ∈ U, ∃ b ∈ V, a.1 (b.1 x) = α.1 (β.1 z) ∧ a.2 y = α.2 w ∧ b.2 o = β.2 t := by
  intro ZH ZK ZD U V hU hV pK pD cpK cpD B₁ B₀ C₁ C₀ r₁ r₀ s₁ s₀ hB₁ hB₀ hC₁ hC₀ list hlist
    χ projH eH projK eK projD eD pk pd x z y w o t hz hw ht α hα β hβ hd₀ hd₁
  have comm (b : Wts(K)) (c : Wts(D')) (m n : Idx → ℕ)
      (hb : ∀ i x, ∀ t : x.base, ((b i).pullback x).rank t = m i)
      (hc : ∀ i x, ∀ t : x.base, ((c i).pullback x).rank t = n i) :
      Commute (eH (pk b) m) (eH (pd c) n) := by
    refine Commute.list_prod_left _ _ fun a ha => Commute.list_prod_right _ _ fun b hb' => ?_
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb'
    exact commute_localizedEquivariantChowCap_characterWeightEulerFactor ZH _ _
      (stackFiniteLocallyFree_pullback_rank projH _ _ (stackFiniteLocallyFree_pullback_rank pK _ _ (hb i)))
      (stackFiniteLocallyFree_pullback_rank projH _ _ (stackFiniteLocallyFree_pullback_rank pD _ _ (hc j))) _ _ _ _
  rw [(comm _ _ _ _ hB₀ hC₀).eq,(comm _ _ _ _ hB₁ hC₁).eq] at hz
  refine bigJFixed_corrected_weights H K D' hH hK hD hdH hdK hdD
    pK pD B₁ B₀ C₁ C₀ r₁ r₀ s₁ s₀ hB₁ hB₀ hC₁ hC₀ list hlist U V ?_ ?_ x z y w o t hz hw ht
    α hα β hβ hd₀ hd₁
  · intro E rank hrank j
    obtain ⟨e⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso ρH.left pK
      (p₁.left.vcomp ρK.left) cpK E
    exact hU _ E rank (stackFiniteLocallyFree_pullback_rank pK E rank hrank) hrank
      (stackFiniteLocallyFree_toEtaleIso_of_carrierIso
        (e ≪≫ (stackFiniteLocallyFree_pullbackCompIso p₁.left ρK.left E).symm)) j
  · intro E rank hrank j
    obtain ⟨e⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso ρH.left pD
      (p₂.left.vcomp ρD.left) cpD E
    exact hV _ E rank (stackFiniteLocallyFree_pullback_rank pD E rank hrank) hrank
      (stackFiniteLocallyFree_toEtaleIso_of_carrierIso
        (e ≪≫ (stackFiniteLocallyFree_pullbackCompIso p₂.left ρD.left E).symm)) j

end HodgeAtoms

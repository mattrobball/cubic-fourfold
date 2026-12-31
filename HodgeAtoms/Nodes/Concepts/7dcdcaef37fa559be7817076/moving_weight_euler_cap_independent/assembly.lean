module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.moving_weight_bundle_presentation
public import HodgeAtoms.Nodes.Concepts.moving_weight_euler_cap
public import HodgeAtoms.Nodes.Concepts.character_weight_euler_factor
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.assembly.api
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.factor_commute
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.list_congr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.foundations
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.presentation_lemmas
public import HodgeAtoms.Nodes.def.chow.localized_equivariant_chow_cap.api
public import HodgeAtoms.Nodes.def.chow.equivariant_chow_homology_public.EquivariantChowGroup.api
public import HodgeAtoms.Nodes.def.chow.equivariant_chow_coefficient_ring.api
public import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public import HodgeAtoms.Nodes.def.chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum

namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tgrp" k:max r:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

universe u

/-- The moving Euler cap of a presentation on a trivially acted-on stack, computed with an
arbitrary projection to the stack, is independent of the presentation. -/
theorem movingWeightEulerCap_independent_of_presentation
    {k : Type u} [Field k] {r : ℕ}
    {F : FppfSliceStack (Spec (CommRingCat.of k))}
    (hF : IsSeparatedDMFiniteType (OnBase F))
    {H : DifferentialStackModules (OnBase F).X}
    {hH : (SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) H}
    {lin : DmStackModuleLinearization (Spec (CommRingCat.of k))
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X hF.1
      (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F)
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      H}
    (N N' : MovingWeightBundlePresentation r F hF.1 H hH lin)
    (p : StackInGroupoids.Hom (stackActionQuotient (Tgrp k r)
      (trivialEquivariantDMStack F hF r).stack
      (trivialEquivariantDMStack F hF r).action).X (OnBase F).X) :
    movingWeightEulerCap (trivialEquivariantDMStack F hF r) p
        N.characters N.bundle N.rank N.hasRank =
      movingWeightEulerCap (trivialEquivariantDMStack F hF r) p
        N'.characters N'.bundle N'.rank N'.hasRank := by
  classical
  let X : AffineEquivariantDMStack k r := trivialEquivariantDMStack F hF r
  by_cases hgp : Nonempty (GeometricPoint (OnBase F).X)
  · obtain ⟨gp⟩ := hgp
    let factorN : {χ // χ ∈ N.characters} → equivariantOperationalChowRing X :=
      fun χ => characterWeightEulerFactor X
        (stackFiniteLocallyFree_pullback p (N.bundle χ)) (N.rank χ)
        (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
          (-χ.val))
    let factorN' : {χ // χ ∈ N'.characters} → equivariantOperationalChowRing X :=
      fun χ => characterWeightEulerFactor X
        (stackFiniteLocallyFree_pullback p (N'.bundle χ)) (N'.rank χ)
        (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
          (-χ.val))
    let capFactorN : {χ // χ ∈ N.characters} →
        Module.End (Localization (equivariantChowDenominators.{u} r))
          (LocalizedEquivariantChow X) :=
      fun χ => localizedEquivariantChowCap X (factorN χ)
    let capFactorN' : {χ // χ ∈ N'.characters} →
        Module.End (Localization (equivariantChowDenominators.{u} r))
          (LocalizedEquivariantChow X) :=
      fun χ => localizedEquivariantChowCap X (factorN' χ)
    let fN : (Fin r →₀ ℤ) → Module.End
        (Localization (equivariantChowDenominators.{u} r)) (LocalizedEquivariantChow X) :=
      fun χ => if h : χ ∈ N.characters then capFactorN ⟨χ, h⟩ else 1
    let fN' : (Fin r →₀ ℤ) → Module.End
        (Localization (equivariantChowDenominators.{u} r)) (LocalizedEquivariantChow X) :=
      fun χ => if h : χ ∈ N'.characters then capFactorN' ⟨χ, h⟩ else 1
    have hfold : ∀ (l : List (Fin r →₀ ℤ))
        (factor : {χ // χ ∈ l} → equivariantOperationalChowRing X),
        ((l.attach.map factor).map (fun a => localizedEquivariantChowCap X a)).foldr (· * ·) 1 =
          (l.map (fun χ => if h : χ ∈ l then
            localizedEquivariantChowCap X (factor ⟨χ, h⟩) else 1)).prod := by
      intro l factor
      rw [← List.prod_eq_foldr]
      let Fsub : {χ // χ ∈ l} → Module.End
          (Localization (equivariantChowDenominators.{u} r)) (LocalizedEquivariantChow X) :=
        fun χ => localizedEquivariantChowCap X (factor χ)
      let g : (Fin r →₀ ℤ) → Module.End
          (Localization (equivariantChowDenominators.{u} r)) (LocalizedEquivariantChow X) :=
        fun χ => if h : χ ∈ l then Fsub ⟨χ, h⟩ else 1
      have hmap : (l.attach.map factor).map (fun a => localizedEquivariantChowCap X a) =
          l.attach.map Fsub := by
        simp only [List.map_map, Function.comp_def, Fsub]
      rw [hmap]
      have h1 : l.attach.map Fsub = l.attach.unattach.map g :=
        List.map_subtype (p := fun χ => χ ∈ l) (l := l.attach) (f := Fsub) (g := g)
          (by intro x hx; simp only [g, hx, dif_pos])
      rw [h1, List.unattach_attach]
    have hcapN : movingWeightEulerCap X p
        N.characters N.bundle N.rank N.hasRank =
        localizedEquivariantChowCap X (N.characters.attach.map factorN).prod := by
      rw [HodgeAtoms.movingWeightEulerCap_eq]
    have hcapN' : movingWeightEulerCap X p
        N'.characters N'.bundle N'.rank N'.hasRank =
        localizedEquivariantChowCap X (N'.characters.attach.map factorN').prod := by
      rw [HodgeAtoms.movingWeightEulerCap_eq]
    have hprod : (N.characters.map fN).prod = (N'.characters.map fN').prod := by
      apply List.prod_map_congr_of_eq_on_inter_comm
        (l₁ := N.characters) (l₂ := N'.characters) (f := fN) (g := fN')
        N.distinct N'.distinct
      · intro a ha hna
        dsimp only [fN]
        rw [dif_pos ha]
        dsimp only [capFactorN, factorN]
        have hrank0 : N.rank ⟨a, ha⟩ = 0 :=
          movingWeightBundlePresentation_rank_eq_zero_of_mem_notMem hF.1 N N' a ha hna gp
        have hVa : ∀ (x : (stackActionQuotient (Tgrp k r) X.stack X.action).X.toSchPseudofunctor.CoGrothendieck)
            (t : x.base),
            ((stackFiniteLocallyFree_pullback p (N.bundle ⟨a, ha⟩)).pullback x).rank t = 0 := by
          intro x t
          have h := stackFiniteLocallyFree_pullback_rank p (N.bundle ⟨a, ha⟩)
            (N.rank ⟨a, ha⟩) (N.hasRank ⟨a, ha⟩) x t
          rw [h, hrank0]
        have hfac : localizedEquivariantChowCap X
            (characterWeightEulerFactor X
              (stackFiniteLocallyFree_pullback p (N.bundle ⟨a, ha⟩))
              (N.rank ⟨a, ha⟩)
              (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
                (-a))) = 1 := by
          rw [hrank0]
          exact localizedEquivariantChowCap_characterWeightEulerFactor_zero X _ _
            (by simpa only [hrank0] using hVa)
        exact hfac
      · intro b hb hnb
        dsimp only [fN']
        rw [dif_pos hb]
        dsimp only [capFactorN', factorN']
        have hrank0 : N'.rank ⟨b, hb⟩ = 0 :=
          movingWeightBundlePresentation_rank_eq_zero_of_mem_notMem hF.1 N' N b hb hnb gp
        have hVb : ∀ (x : (stackActionQuotient (Tgrp k r) X.stack X.action).X.toSchPseudofunctor.CoGrothendieck)
            (t : x.base),
            ((stackFiniteLocallyFree_pullback p (N'.bundle ⟨b, hb⟩)).pullback x).rank t = 0 := by
          intro x t
          have h := stackFiniteLocallyFree_pullback_rank p (N'.bundle ⟨b, hb⟩)
            (N'.rank ⟨b, hb⟩) (N'.hasRank ⟨b, hb⟩) x t
          rw [h, hrank0]
        have hfac : localizedEquivariantChowCap X
            (characterWeightEulerFactor X
              (stackFiniteLocallyFree_pullback p (N'.bundle ⟨b, hb⟩))
              (N'.rank ⟨b, hb⟩)
              (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
                (-b))) = 1 := by
          rw [hrank0]
          exact localizedEquivariantChowCap_characterWeightEulerFactor_zero X _ _
            (by simpa only [hrank0] using hVb)
        exact hfac
      · intro a ha ha'
        dsimp only [fN, fN']
        rw [dif_pos ha, dif_pos ha']
        dsimp only [capFactorN, capFactorN', factorN, factorN']
        have hrank : N.rank ⟨a, ha⟩ = N'.rank ⟨a, ha'⟩ :=
          movingWeightBundlePresentation_rank_eq_of_mem hF.1 N N' a ha ha' gp
        obtain ⟨eY⟩ := movingWeightBundlePresentation_carrierIso_of_mem hF.1 N N' a ha ha'
        have eQ : (stackFiniteLocallyFree_pullback p (N.bundle ⟨a, ha⟩)).carrier ≅
            (stackFiniteLocallyFree_pullback p (N'.bundle ⟨a, ha'⟩)).carrier :=
          HodgeAtoms.stackFiniteLocallyFree_pullbackCarrierIso p eY
        have hfac : characterWeightEulerFactor X
            (stackFiniteLocallyFree_pullback p (N.bundle ⟨a, ha⟩))
            (N.rank ⟨a, ha⟩)
            (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r)) (-a)) =
            characterWeightEulerFactor X
              (stackFiniteLocallyFree_pullback p (N'.bundle ⟨a, ha'⟩))
              (N'.rank ⟨a, ha'⟩)
              (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r)) (-a)) :=
          characterWeightEulerFactor_eq_of_carrierIso X _ _ hrank ⟨eQ⟩ _
        exact congrArg (localizedEquivariantChowCap X) hfac
      · intro a ha b hb
        dsimp only [fN, fN']
        rw [dif_pos ha, dif_pos hb]
        dsimp only [capFactorN, capFactorN', factorN, factorN']
        have hVa : ∀ (x : (stackActionQuotient (Tgrp k r) X.stack X.action).X.toSchPseudofunctor.CoGrothendieck)
            (t : x.base),
            ((stackFiniteLocallyFree_pullback p (N.bundle ⟨a, ha⟩)).pullback x).rank t =
              N.rank ⟨a, ha⟩ :=
          fun x t => stackFiniteLocallyFree_pullback_rank p (N.bundle ⟨a, ha⟩)
            (N.rank ⟨a, ha⟩) (N.hasRank ⟨a, ha⟩) x t
        have hWb : ∀ (x : (stackActionQuotient (Tgrp k r) X.stack X.action).X.toSchPseudofunctor.CoGrothendieck)
            (t : x.base),
            ((stackFiniteLocallyFree_pullback p (N'.bundle ⟨b, hb⟩)).pullback x).rank t =
              N'.rank ⟨b, hb⟩ :=
          fun x t => stackFiniteLocallyFree_pullback_rank p (N'.bundle ⟨b, hb⟩)
            (N'.rank ⟨b, hb⟩) (N'.hasRank ⟨b, hb⟩) x t
        exact commute_localizedEquivariantChowCap_characterWeightEulerFactor X
          (stackFiniteLocallyFree_pullback p (N.bundle ⟨a, ha⟩))
          (stackFiniteLocallyFree_pullback p (N'.bundle ⟨b, hb⟩))
          hVa hWb (N.rank ⟨a, ha⟩) (N'.rank ⟨b, hb⟩)
          (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r)) (-a))
          (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r)) (-b))
    rw [hcapN, hcapN',
      ← HodgeAtoms.localizedEquivariantChowCap_prod_list X (N.characters.attach.map factorN),
      ← HodgeAtoms.localizedEquivariantChowCap_prod_list X (N'.characters.attach.map factorN')]
    calc
      (((N.characters.attach.map factorN).map
          (fun a => localizedEquivariantChowCap X a)).foldr (· * ·) 1) =
          (N.characters.map fN).prod := hfold N.characters factorN
      _ = (N'.characters.map fN').prod := hprod
      _ = (((N'.characters.attach.map factorN').map
          (fun a => localizedEquivariantChowCap X a)).foldr (· * ·) 1) :=
        (hfold N'.characters factorN').symm
  · have hgp' : ¬ Nonempty (GeometricPoint X.toStackOver.X) := by
      intro h
      exact hgp h
    have hsub : Subsingleton (LocalizedEquivariantChow X) := by
      have htot : Subsingleton (equivariantChowTotalModule X : Type _) := by
        constructor
        intro a b
        apply DFinsupp.ext
        intro i
        haveI : Subsingleton (EquivariantChowGroup X i) :=
          equivariantChowGroup_subsingleton X i hgp'
        exact Subsingleton.elim _ _
      have hall : ∀ z : LocalizedEquivariantChow X, z = 0 := by
        intro z
        induction z using LocalizedEquivariantChow.inductionOn with
        | tmul c x =>
            have hx : x = 0 := Subsingleton.elim _ _
            rw [hx]
            exact LocalizedEquivariantChow.tmul_zero X c
        | add z₁ z₂ ih₁ ih₂ =>
            rw [ih₁, ih₂, add_zero]
      constructor
      intro a b
      rw [hall a, hall b]
    apply LinearMap.ext
    intro z
    exact Subsingleton.elim _ _

end HodgeAtoms.Stack

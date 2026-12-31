module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.biprod
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.cap_algebra.api
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_final
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.api
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
public import HodgeAtoms.Nodes.Concepts.moving_weight_euler_cap
public import HodgeAtoms.Nodes.Concepts.character_weight_euler_factor
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap.api
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homogeneous_operation
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_chern_pullback
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_cap_commutes_character
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter.coefficient_map.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import all HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
import all HodgeAtoms.Nodes.Concepts.moving_weight_euler_cap
import all HodgeAtoms.Nodes.Concepts.character_weight_euler_factor
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_homogeneous_operation

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

section CapAlgebra

variable {k : Type u} [Field k] {r : ℕ}

/-- The moving Euler cap is the localized Chow cap by the product of the character-twisted
Chern polynomials of the presentation's pieces. -/
theorem movingWeightEulerCap_eq
    (X : AffineEquivariantDMStack k r) {Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X Z)
    (characters : List (Fin r →₀ ℤ))
    (bundle : {χ // χ ∈ characters} → StackFiniteLocallyFreeModule Z)
    (rank : {χ // χ ∈ characters} → ℕ)
    (hasRank : ∀ χ x, ∀ t : x.base, ((bundle χ).pullback x).rank t = rank χ) :
    movingWeightEulerCap X p characters bundle rank hasRank =
      localizedEquivariantChowCap X (characters.attach.map fun χ =>
        characterWeightEulerFactor X (stackFiniteLocallyFree_pullback p (bundle χ))
          (rank χ)
          (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
            (-χ.val))).prod := by
  rfl

/-- Cap after localization by a list product is the foldr product of the caps. -/
theorem localizedEquivariantChowCap_prod_list (X : AffineEquivariantDMStack k r)
    (L : List (equivariantOperationalChowRing X)) :
    (L.map (fun a => localizedEquivariantChowCap X a)).foldr (· * ·) 1 =
      localizedEquivariantChowCap X L.prod := by
  induction L with
  | nil =>
      simp only [List.map_nil, List.foldr_nil, List.prod_nil]
      exact (localizedEquivariantChowCap_one X).symm
  | cons a L ih =>
      simp only [List.map_cons, List.foldr_cons, List.prod_cons]
      rw [ih, localizedEquivariantChowCap_mul]

/-- Cap after localization by a finite sum is the sum of the caps. -/
theorem localizedEquivariantChowCap_finset_sum (X : AffineEquivariantDMStack k r)
    {J : Type*} (s : Finset J) (f : J → equivariantOperationalChowRing X) :
    localizedEquivariantChowCap X (∑ i ∈ s, f i) =
      ∑ i ∈ s, localizedEquivariantChowCap X (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact localizedEquivariantChowCap_zero X
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        localizedEquivariantChowCap_add, ih]

/-- Cap after localization by a power of an operational class is the power of its cap. -/
theorem localizedEquivariantChowCap_pow (X : AffineEquivariantDMStack k r)
    (a : equivariantOperationalChowRing X) (n : ℕ) :
    localizedEquivariantChowCap X (a ^ n) =
      (localizedEquivariantChowCap X a) ^ n := by
  induction n with
  | zero =>
      rw [pow_zero, pow_zero]
      exact localizedEquivariantChowCap_one X
  | succ n ih =>
      rw [pow_succ, pow_succ, localizedEquivariantChowCap_mul, ih]

/-- Localized cap by the ring inclusion of a homogeneous operational class is the localized cap
by the class itself. -/
theorem localizedEquivariantChowCap_homogeneousOperation (X : AffineEquivariantDMStack k r)
    (p : ℤ) (c : EquivariantOperationalChowClass X p) :
    localizedEquivariantChowCap X (equivariantChowHomogeneousOperation X p c) =
      localizedEquivariantChowCap X
        ⟨c.val, equivariantOperationalChowClass_mem_ring X p c⟩ := by
  exact congrArg (localizedEquivariantChowCap X) (Subtype.ext rfl)

/-- The localized first Chern cap of the character line is the localized cap by the
corresponding character generator. -/
theorem characterLine_localizedChernCap_eq (X : AffineEquivariantDMStack k r)
    (χ : ULift.{u} (Fin r) →₀ ℤ) :
    localizedEquivariantChernCap X
        (stackFiniteLocallyFree_pullback
          (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))
            X.stack X.action).left
          (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ)) 1 =
      localizedEquivariantChowCap X
        (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ)) := by
  let G := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))
  let S := Spec (CommRingCat.of k)
  let Pt := Over.mk (𝟙 S)
  let split := (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm
  let P : AffineEquivariantDMStack k r := equivariantChowPoint (k := k) r
  let f : X.action.action ⟶ P.action.action := equivariantChowToPoint X
  let E : StackFiniteLocallyFreeModule
      (quotientStackOver G.X Pt).X :=
    torusCharacterLine split χ
  let L_X : StackFiniteLocallyFreeModule
      (stackActionQuotient G X.stack X.action).X :=
    stackFiniteLocallyFree_pullback
      (stackActionQuotientForget G X.stack X.action).left E
  let L_P : StackFiniteLocallyFreeModule
      (stackActionQuotient G P.stack P.action).X :=
    stackFiniteLocallyFree_pullback
      (stackActionQuotientForget G P.stack P.action).left E
  let qmap : (stackActionQuotient G X.stack X.action).X.toSchPseudofunctor ⟶
      (stackActionQuotient G P.stack P.action).X.toSchPseudofunctor :=
    (stackActionQuotientMap G X.stack P.stack X.action P.action f).left
  let qforgetP : (stackActionQuotient G P.stack P.action).X.toSchPseudofunctor ⟶
      (quotientStackOver G.X Pt).X.toSchPseudofunctor :=
    (stackActionQuotientForget G P.stack P.action).left
  let qforgetX : (stackActionQuotient G X.stack X.action).X.toSchPseudofunctor ⟶
      (quotientStackOver G.X Pt).X.toSchPseudofunctor :=
    (stackActionQuotientForget G X.stack X.action).left
  let B' : StackFiniteLocallyFreeModule
      (stackActionQuotient G X.stack X.action).X :=
    stackFiniteLocallyFree_pullback qmap L_P
  have hpoint :
      equivariantChowCoefficientRing (k := k) (r := r)
          (equivariantChowCharacterGenerator χ) =
        ⟨(equivariantChowChernClass P L_P 1).val,
          equivariantOperationalChowClass_mem_ring P 1
            (equivariantChowChernClass P L_P 1)⟩ :=
    Subtype.ext (equivariantChowCoefficientRing_characterGenerator χ)
  have hcoeff0 :
      equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ) =
        equivariantOpPullback f ⟨(equivariantChowChernClass P L_P 1).val,
          equivariantOperationalChowClass_mem_ring P 1
            (equivariantChowChernClass P L_P 1)⟩ := by
    apply Subtype.ext
    have hleft := equivariantChowCoefficientMap_val X (equivariantChowCharacterGenerator χ)
    have hright :
        (equivariantOpPullback f ⟨(equivariantChowChernClass P L_P 1).val,
          equivariantOperationalChowClass_mem_ring P 1
            (equivariantChowChernClass P L_P 1)⟩).val =
        equivariantChowFamilyPullback (equivariantChowToPoint X)
          (equivariantChowChernClass P L_P 1).val := rfl
    exact hleft.trans
      ((congrArg (equivariantChowFamilyPullback (equivariantChowToPoint X))
          (equivariantChowCoefficientRing_characterGenerator χ)).trans hright.symm)
  have hchern := equivariantOpPullback_equivariantChowChernClass P X f L_P 1
  have hcoeff :
      equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ) =
        ⟨(equivariantChowChernClass X B' 1).val,
          equivariantOperationalChowClass_mem_ring X 1
            (equivariantChowChernClass X B' 1)⟩ :=
    hcoeff0.trans (Subtype.ext (congrArg Subtype.val hchern))
  have groupoid : ∀ U : (Over S)ᵒᵖ,
      IsGroupoid ((quotientSlice G.X Pt).obj ⟨U⟩) := fun U => by
    change IsGroupoid (QuotientStackObj G.X Pt U.unop)
    infer_instance
  let Pslice := stackActionQuotientSlicePresentation G X.stack X.action
  let Qslice := stackActionQuotientSlicePresentation G P.stack P.action
  have hPstk := stackActionQuotient_isStack G X.stack X.action
    Pslice.1 Pslice.2.val Pslice.2.property
  have hQstk := stackActionQuotient_isStack G P.stack P.action
    Qslice.1 Qslice.2.val Qslice.2.property
  have hcomp : Nonempty
      (@Iso
        ((stackActionQuotient G X.stack X.action).X.toSchPseudofunctor ⟶
          (quotientStackOver G.X Pt).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (qmap ≫ qforgetP) qforgetX) :=
    ⟨StackOver.ofSliceMapComp
      (F := Pslice.1) (H := Qslice.1) (K := quotientSlice G.X Pt)
      hPstk.1 hQstk.1 groupoid hPstk.2 hQstk.2
      (quotientSlice_isStack G.X Pt)
      (stackActionQuotientSliceMap G X.stack P.stack X.action P.action f)
      (stackActionQuotientSliceForget G P.stack P.action)
      (stackActionQuotientSliceForget G X.stack X.action)
      (stackActionQuotientSliceForgetComparison G X.stack P.stack X.action P.action f)
      (stackActionQuotientSliceForgetComparison_base G X.stack P.stack X.action P.action f)⟩
  obtain ⟨eMaps⟩ := hcomp
  obtain ⟨e1⟩ := pullback_carrier_iso_of_modification
    (f := qmap ≫ qforgetP) (g := qforgetX) eMaps E
  have eCarrier : B'.carrier ≅ L_X.carrier :=
    (stackFiniteLocallyFree_pullbackCompIso qmap qforgetP E) ≪≫ e1.symm
  have rankE : ∀ x, ∀ t : x.base, (E.pullback x).rank t = 1 :=
    fun x t => torusCharacterLine_rank χ x t
  have rankL_X : ∀ x, ∀ t : x.base, (L_X.pullback x).rank t = 1 :=
    fun x t => stackFiniteLocallyFree_pullback_rank qforgetX E 1 rankE x t
  have rankL_P : ∀ x, ∀ t : x.base, (L_P.pullback x).rank t = 1 :=
    fun x t => stackFiniteLocallyFree_pullback_rank qforgetP E 1 rankE x t
  have rankB' : ∀ x, ∀ t : x.base, (B'.pullback x).rank t = 1 :=
    fun x t => stackFiniteLocallyFree_pullback_rank qmap L_P 1 rankL_P x t
  have hcap := localizedEquivariantChernCap_eq_of_carrierIso X B' L_X 1
    rankB' rankL_X eCarrier 1
  have hcapB := localizedEquivariantChernCap_eq X B' 1
  exact hcap.symm.trans (hcapB.trans
    (congrArg (localizedEquivariantChowCap X) hcoeff.symm))

/-- The top Chern cap of a bundle tensored with a character line is the localized cap by the
character-twisted Chern polynomial. -/
theorem localizedEquivariantChernCap_tensor_line_character
    (X : AffineEquivariantDMStack k r)
    (V : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))) X.stack X.action).X)
    (d : ℕ)
    (hV : ∀ x, ∀ t : x.base, (V.pullback x).rank t = d)
    (χ : ULift.{u} (Fin r) →₀ ℤ) :
    localizedEquivariantChernCap X
        (stackFiniteLocallyFree_tensor V
          (stackFiniteLocallyFree_pullback
            (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))
              X.stack X.action).left
            (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ))) d =
      localizedEquivariantChowCap X (characterWeightEulerFactor X V d χ) := by
  let G := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))
  let split := (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm
  let L : StackFiniteLocallyFreeModule
      (stackActionQuotient G X.stack X.action).X :=
    stackFiniteLocallyFree_pullback
      (stackActionQuotientForget G X.stack X.action).left
      (torusCharacterLine split χ)
  have hL : ∀ x, ∀ t : x.base, (L.pullback x).rank t = 1 := by
    intro x t
    exact stackFiniteLocallyFree_pullback_rank
      (stackActionQuotientForget G X.stack X.action).left
      (torusCharacterLine split χ) 1
      (fun y s => torusCharacterLine_rank χ y s) x t
  have hfactor : characterWeightEulerFactor X V d χ =
      (Finset.range (d + 1)).sum (fun j =>
        equivariantChowHomogeneousOperation X (j : ℤ) (equivariantChowChernClass X V j) *
          (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ)) ^ (d - j)) := by
    rfl
  symm
  rw [localizedEquivariantChernCap_tensor_line X V L d hV hL]
  rw [hfactor, localizedEquivariantChowCap_finset_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [localizedEquivariantChowCap_mul, localizedEquivariantChowCap_pow]
  have hVj : localizedEquivariantChowCap X
        (equivariantChowHomogeneousOperation X (j : ℤ) (equivariantChowChernClass X V j)) =
      localizedEquivariantChernCap X V j := by
    rw [localizedEquivariantChowCap_homogeneousOperation]
    exact (localizedEquivariantChernCap_eq X V j).symm
  have hL1 : localizedEquivariantChowCap X
        (equivariantChowCoefficientMap X (equivariantChowCharacterGenerator χ)) =
      localizedEquivariantChernCap X L 1 := by
    exact (characterLine_localizedChernCap_eq X χ).symm
  rw [hVj, hL1]

/-- The top Chern cap of a moving weight bundle at the sum of the ranks is the localized cap by
the product of the character-twisted Chern polynomials of its pieces. -/
theorem localizedEquivariantChernCap_movingWeightBundle
    (X : AffineEquivariantDMStack k r) {Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))) X.stack X.action).X Z)
    (characters : List (Fin r →₀ ℤ))
    (bundle : {χ // χ ∈ characters} → StackFiniteLocallyFreeModule Z)
    (rank : {χ // χ ∈ characters} → ℕ)
    (hasRank : ∀ χ x, ∀ t : x.base, ((bundle χ).pullback x).rank t = rank χ) :
    localizedEquivariantChernCap X
        (movingWeightBundle X p characters bundle)
        ((characters.attach.map rank).sum) =
      localizedEquivariantChowCap X (characters.attach.map fun χ =>
        characterWeightEulerFactor X (stackFiniteLocallyFree_pullback p (bundle χ))
          (rank χ)
          (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
            (-χ.val))).prod := by
  let G := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))
  let split := (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm
  let charNeg : {χ // χ ∈ characters} → ULift.{u} (Fin r) →₀ ℤ :=
    fun χ => Finsupp.embDomain
      (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r)) (-χ.val)
  let Lχ : {χ // χ ∈ characters} → StackFiniteLocallyFreeModule
      (stackActionQuotient G X.stack X.action).X :=
    fun χ => stackFiniteLocallyFree_pullback
      (stackActionQuotientForget G X.stack X.action).left
      (torusCharacterLine split (charNeg χ))
  let Aχ : {χ // χ ∈ characters} → StackFiniteLocallyFreeModule
      (stackActionQuotient G X.stack X.action).X :=
    fun χ => stackFiniteLocallyFree_tensor
      (stackFiniteLocallyFree_pullback p (bundle χ)) (Lχ χ)
  let L : List (StackFiniteLocallyFreeModule
      (stackActionQuotient G X.stack X.action).X × ℕ) :=
    characters.attach.map fun χ => (Aχ χ, rank χ)
  have hrank : ∀ q ∈ L, ∀ x, ∀ t : x.base, (q.1.pullback x).rank t = q.2 := by
    intro q hq x t
    simp only [L, List.mem_map, List.mem_attach, true_and] at hq
    obtain ⟨χ, rfl⟩ := hq
    refine stackFiniteLocallyFree_tensor_rank_one
      (stackFiniteLocallyFree_pullback p (bundle χ)) (Lχ χ) (rank χ) ?_ ?_ x t
    · intro y s
      exact stackFiniteLocallyFree_pullback_rank p (bundle χ) (rank χ) (hasRank χ) y s
    · intro y s
      exact stackFiniteLocallyFree_pullback_rank
        (stackActionQuotientForget G X.stack X.action).left
        (torusCharacterLine split (charNeg χ)) 1
        (fun z w => torusCharacterLine_rank (charNeg χ) z w) y s
  have hfold := localizedTopChernCap_foldr_biprod X L hrank
  have h1 : L.map Prod.fst = characters.attach.map (fun χ => Aχ χ) := by
    simp only [L, List.map_map, Function.comp_def]
  have h2 : L.map Prod.snd = characters.attach.map rank := by
    simp only [L, List.map_map, Function.comp_def]
  have hfold' : localizedEquivariantChernCap X
        (((characters.attach.map fun χ => Aχ χ).foldr
          stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)))
        ((characters.attach.map rank).sum) =
      (L.map (fun q => localizedEquivariantChernCap X q.1 q.2)).foldr (· * ·) 1 := by
    rw [← h1, ← h2]
    exact hfold
  have hmap : L.map (fun q => localizedEquivariantChernCap X q.1 q.2) =
      characters.attach.map (fun χ => localizedEquivariantChowCap X
        (characterWeightEulerFactor X (stackFiniteLocallyFree_pullback p (bundle χ))
          (rank χ) (charNeg χ))) := by
    have hLmap : L.map (fun q => localizedEquivariantChernCap X q.1 q.2) =
        characters.attach.map
          (fun χ => localizedEquivariantChernCap X (Aχ χ) (rank χ)) := by
      simp only [L, List.map_map, Function.comp_def]
    rw [hLmap]
    apply List.map_congr_left
    intro χ hχ
    exact localizedEquivariantChernCap_tensor_line_character X
      (stackFiniteLocallyFree_pullback p (bundle χ)) (rank χ)
      (fun y s => stackFiniteLocallyFree_pullback_rank p (bundle χ) (rank χ)
        (hasRank χ) y s)
      (charNeg χ)
  have hmap' : (L.map (fun q => localizedEquivariantChernCap X q.1 q.2)).foldr (· * ·) 1 =
      (characters.attach.map fun χ => localizedEquivariantChowCap X
        (characterWeightEulerFactor X (stackFiniteLocallyFree_pullback p (bundle χ))
          (rank χ) (charNeg χ))).foldr (· * ·) 1 :=
    congrArg (fun l => l.foldr (· * ·) 1) hmap
  have hprod' : (characters.attach.map fun χ => localizedEquivariantChowCap X
        (characterWeightEulerFactor X (stackFiniteLocallyFree_pullback p (bundle χ))
          (rank χ) (charNeg χ))).foldr (· * ·) 1 =
      localizedEquivariantChowCap X (characters.attach.map fun χ =>
        characterWeightEulerFactor X (stackFiniteLocallyFree_pullback p (bundle χ))
          (rank χ) (charNeg χ)).prod := by
    simpa only [List.map_map, Function.comp_def] using
      (localizedEquivariantChowCap_prod_list X (characters.attach.map fun χ =>
        characterWeightEulerFactor X (stackFiniteLocallyFree_pullback p (bundle χ))
          (rank χ) (charNeg χ)))
  have h0 := congrArg (fun E => localizedEquivariantChernCap X E
      ((characters.attach.map rank).sum))
    (movingWeightBundle_eq X p characters bundle)
  exact h0.trans (hfold'.trans (hmap'.trans hprod'))

end CapAlgebra

section TrivialQuotient

set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
set_option quotPrecheck false in
local notation "GTor" k:max r:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

variable {k : Type u} [Field k] {r : ℕ}
  {F : FppfSliceStack (Spec (CommRingCat.of k))}
  (hF : IsSeparatedDMFiniteType (OnBase F))

/-- The moving bundle on the trivial-action quotient is the moving weight bundle. -/
theorem movingBundleOnTrivialQuotient_eq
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
    (N : MovingWeightBundlePresentation r F hF.1 H hH lin)
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 (GTor k r)) F F
      (trivialCoherentAction (yonedaGrp.obj (GTor k r)) F.val) (𝟙 _) desc) :
    movingBundleOnTrivialQuotient F hF N hdesc =
      movingWeightBundle (trivialEquivariantDMStack F hF r)
        (trivialActionQuotientProjection (GTor k r) F desc hdesc).left N.characters N.bundle := by
  rfl

end TrivialQuotient

end HodgeAtoms

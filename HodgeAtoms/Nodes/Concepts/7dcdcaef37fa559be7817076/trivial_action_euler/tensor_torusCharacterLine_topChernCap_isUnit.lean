module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homogeneous_operation
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.def.stack_layer.split_torus_over_spec_iso
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_public.stackActionQuotient
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_chern_pullback
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_cap_commutes_character
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter.coefficient_map.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_lof_gen
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_iter
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api

import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_final
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.biprod
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.cap_algebra.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap.api
import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_cap.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

/-- The top Chern cap of a constant-rank bundle on a trivial-action quotient, tensored with
the pullback of the torus character line of a nonzero character, is invertible on
character-localized equivariant Chow homology, provided the positive-degree localized
Chern caps of the bundle are nilpotent. The top class is the
sum of `c_j(V) * w^(d-j)` with `w` the coefficient of the character (the twist formula);
`w` is inverted by the localization, and the remaining terms form a nilpotent
perturbation of `1`. -/
@[blueprint "tensor_torusCharacterLine_topChernCap_isUnit"]
theorem tensor_torusCharacterLine_topChernCap_isUnit
    (X : AffineEquivariantDMStack k r)
    (V : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X)
    (d : ℕ) (hV : ∀ x, ∀ t : x.base, (V.pullback x).rank t = d)
    (χ : ULift.{u} (Fin r) →₀ ℤ) (hχ : χ ≠ 0)
    (hnil : ∀ j ∈ Finset.Icc 1 d,
      IsNilpotent (localizedEquivariantChernCap X V j)) :
    IsUnit (localizedEquivariantChernCap X
      (stackFiniteLocallyFree_tensor V
        (stackFiniteLocallyFree_pullback (stackActionQuotientForget
            (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).left
          (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin r))).symm χ))) d) := by
  classical
  let kType : Type u := k
  let Tgrp := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
  let L : StackFiniteLocallyFreeModule
      (stackActionQuotient Tgrp X.stack X.action).X :=
    stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp X.stack X.action).left
      (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin r))).symm χ)
  change IsUnit (localizedEquivariantChernCap X (stackFiniteLocallyFree_tensor V L) d)
  have hL : ∀ x, ∀ t : x.base, (L.pullback x).rank t = 1 := by
    intro x t
    exact stackFiniteLocallyFree_pullback_rank
      (stackActionQuotientForget Tgrp X.stack X.action).left
      (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin r))).symm χ) 1
      (fun y s => torusCharacterLine_rank χ y s) x t
  let R := Localization (equivariantChowDenominators.{u} r)
  let M := LocalizedEquivariantChow X
  have htwist := localizedEquivariantChernCap_tensor_line X V L d hV hL
  rw [htwist]
  -- The first Chern class of the character line is the coefficient class generator.
  have hc1 :
      localizedEquivariantChernCap X L 1 =
        localizedEquivariantChowCap X
          (equivariantChowCoefficientMap X
            (equivariantChowCharacterGenerator (r := r) χ)) := by
    let P := equivariantChowPoint (k := k) r
    let f := equivariantChowToPoint X
    let fmap := stackActionQuotientMap Tgrp X.stack P.stack X.action P.action f
    let fgtP := stackActionQuotientForget Tgrp P.stack P.action
    let fgtX := stackActionQuotientForget Tgrp X.stack X.action
    let E0 := torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin r))).symm χ
    let EP := stackFiniteLocallyFree_pullback fgtP.left E0
    let L' := stackFiniteLocallyFree_pullback fmap.left EP
    have hEP : ∀ x, ∀ t : x.base, (EP.pullback x).rank t = 1 := by
      intro x t
      exact stackFiniteLocallyFree_pullback_rank fgtP.left E0 1
        (fun y s => torusCharacterLine_rank χ y s) x t
    have hL' : ∀ x, ∀ t : x.base, (L'.pullback x).rank t = 1 := by
      intro x t
      exact stackFiniteLocallyFree_pullback_rank fmap.left EP 1 hEP x t
    have hcarrier : Nonempty (L'.carrier ≅ L.carrier) := by
      let SX := stackActionQuotientSlicePresentation Tgrp X.stack X.action
      let SP := stackActionQuotientSlicePresentation Tgrp P.stack P.action
      let K := quotientSlice Tgrp.X (Over.mk (𝟙 (Spec (CommRingCat.of k))))
      have hSX := stackActionQuotient_isStack Tgrp X.stack X.action SX.1 SX.2.val SX.2.property
      have hSP := stackActionQuotient_isStack Tgrp P.stack P.action SP.1 SP.2.val SP.2.property
      have hKG : ∀ U : (Over (Spec (CommRingCat.of k)))ᵒᵖ, IsGroupoid (K.obj ⟨U⟩) := by
        intro U
        change IsGroupoid (QuotientStackObj Tgrp.X
          (Over.mk (𝟙 (Spec (CommRingCat.of k)))) U.unop)
        infer_instance
      have hKS : K.IsStack (Scheme.fppfTopology.over (Spec (CommRingCat.of k))) :=
        quotientSlice_isStack Tgrp.X (Over.mk (𝟙 (Spec (CommRingCat.of k))))
      let α := stackActionQuotientSliceMap Tgrp X.stack P.stack X.action P.action f
      let β := stackActionQuotientSliceForget Tgrp P.stack P.action
      let δ := stackActionQuotientSliceForget Tgrp X.stack X.action
      let eSlice := stackActionQuotientSliceForgetComparison Tgrp X.stack P.stack
        X.action P.action f
      have heSlice := stackActionQuotientSliceForgetComparison_base Tgrp X.stack P.stack
        X.action P.action f
      obtain ⟨eMap⟩ := StackOver.ofSliceMap_iso_ofSlice_map_exists
        hSX.1 hSP.1 hSX.2 hSP.2 α
      obtain ⟨eFgtP⟩ := StackOver.ofSliceMap_iso_ofSlice_map_exists
        hSP.1 hKG hSP.2 hKS β
      obtain ⟨eFgtX⟩ := StackOver.ofSliceMap_iso_ofSlice_map_exists
        hSX.1 hKG hSX.2 hKS δ
      let uL := (Classical.choose (StackOver.ofSlice_map_exists
        hSX.1 hSP.1 hSX.2 hSP.2 α)).left
      let qYL := (Classical.choose (StackOver.ofSlice_map_exists
        hSP.1 hKG hSP.2 hKS β)).left
      let qXL := (Classical.choose (StackOver.ofSlice_map_exists
        hSX.1 hKG hSX.2 hKS δ)).left
      have hChosen : Nonempty
          ((stackFiniteLocallyFree_pullback uL
              (stackFiniteLocallyFree_pullback qYL E0)).carrier ≅
            (stackFiniteLocallyFree_pullback qXL E0).carrier) := by
        rcases StackOver.ofSlice_map_comp_exists hSX.1 hSP.1 hKG hSX.2 hSP.2 hKS
          α β δ eSlice heSlice with ⟨θ, -⟩
        exact stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso
          uL qYL qXL θ E0
      obtain ⟨eChosen⟩ := hChosen
      have hStep1 : Nonempty (L'.carrier ≅
          (stackFiniteLocallyFree_pullback uL EP).carrier) := by
        obtain ⟨e⟩ := pullback_carrier_iso_of_modification eMap EP
        exact ⟨e.symm⟩
      have hStep2 : Nonempty
          ((stackFiniteLocallyFree_pullback uL EP).carrier ≅
            (stackFiniteLocallyFree_pullback uL
              (stackFiniteLocallyFree_pullback qYL E0)).carrier) := by
        obtain ⟨e⟩ := pullback_carrier_iso_of_modification eFgtP E0
        exact ⟨(stackFiniteLocallyFree_pullbackCarrierIso uL e).symm⟩
      have hStep4 : Nonempty
          ((stackFiniteLocallyFree_pullback qXL E0).carrier ≅ L.carrier) := by
        obtain ⟨e⟩ := pullback_carrier_iso_of_modification eFgtX E0
        exact ⟨e⟩
      obtain ⟨e1⟩ := hStep1
      obtain ⟨e2⟩ := hStep2
      obtain ⟨e4⟩ := hStep4
      exact ⟨e1 ≪≫ e2 ≪≫ eChosen ≪≫ e4⟩
    obtain ⟨eCarrier⟩ := hcarrier
    have hcarrierCap : localizedEquivariantChernCap X L' 1 =
        localizedEquivariantChernCap X L 1 :=
      localizedEquivariantChernCap_eq_of_carrierIso X L' L 1 hL' hL eCarrier 1
    have hpull : equivariantChowFamilyPullback f
        (equivariantChowChernClass P EP 1).val =
        (equivariantChowChernClass X L' 1).val := by
      have h := congrArg Subtype.val
        (equivariantOpPullback_equivariantChowChernClass P X f EP 1)
      change equivariantChowFamilyPullback f
          (equivariantChowChernClass P EP 1).val =
        (equivariantChowChernClass X
          (stackFiniteLocallyFree_pullback
            (stackActionQuotientMap Tgrp X.stack P.stack X.action P.action f).left EP) 1).val at h
      exact h
    have hring :
        equivariantChowHomogeneousOperation X (1 : ℤ)
          (equivariantChowChernClass X L' 1) =
        equivariantChowCoefficientMap X (equivariantChowCharacterGenerator (r := r) χ) := by
      let χ' : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r))) := χ
      have hgen := equivariantChowCoefficientRing_characterGenerator (k := k) (r := r) χ'
      have hgen' : (equivariantChowCoefficientRing (k := k) (r := r)
          (equivariantChowCharacterGenerator (r := r) χ)).val =
          (equivariantChowChernClass P EP 1).val := by
        convert hgen using 2 <;> rfl
      apply Subtype.ext
      rw [equivariantChowHomogeneousOperation_coe]
      rw [equivariantChowCoefficientMap_val]
      change (equivariantChowChernClass X L' 1).val =
        equivariantChowFamilyPullback (equivariantChowToPoint X)
          ((equivariantChowCoefficientRing (k := k) (r := r)
            (equivariantChowCharacterGenerator (r := r) χ)).val)
      rw [hgen']
      exact hpull.symm
    have hcapL' :
        localizedEquivariantChernCap X L' 1 =
          localizedEquivariantChowCap X
            (equivariantChowHomogeneousOperation X (1 : ℤ)
              (equivariantChowChernClass X L' 1)) := by
      refine (localizedEquivariantChernCap_eq X L' 1).trans ?_
      congr 1
      exact Subtype.ext (equivariantChowHomogeneousOperation_coe X (1 : ℤ)
        (equivariantChowChernClass X L' 1)).symm
    calc
      localizedEquivariantChernCap X L 1
          = localizedEquivariantChernCap X L' 1 := hcarrierCap.symm
      _ = localizedEquivariantChowCap X
            (equivariantChowHomogeneousOperation X (1 : ℤ)
              (equivariantChowChernClass X L' 1)) := hcapL'
      _ = localizedEquivariantChowCap X
            (equivariantChowCoefficientMap X
              (equivariantChowCharacterGenerator (r := r) χ)) := by rw [hring]
  have hcapL_scalar :
      localizedEquivariantChernCap X L 1 =
        algebraMap R (Module.End R M)
          (algebraMap (EquivariantChowCoefficients.{u} r) R
            (equivariantChowCharacterGenerator (r := r) χ)) := by
    rw [hc1]
    apply LinearMap.ext
    intro z
    rw [localizedEquivariantChowCap_coefficientMap, Module.algebraMap_end_apply]
  have hcapL_pow : ∀ n : ℕ,
      (localizedEquivariantChernCap X L 1) ^ n =
        algebraMap R (Module.End R M)
          ((algebraMap (EquivariantChowCoefficients.{u} r) R
            (equivariantChowCharacterGenerator (r := r) χ)) ^ n) := by
    intro n
    rw [hcapL_scalar, ← map_pow]
  have hw_unit : IsUnit (algebraMap (EquivariantChowCoefficients.{u} r) R
      (equivariantChowCharacterGenerator (r := r) χ)) :=
    isUnit_algebraMap_characterGenerator hχ
  have hcapL_unit : IsUnit (localizedEquivariantChernCap X L 1) := by
    rw [hcapL_scalar]
    exact hw_unit.map (algebraMap R (Module.End R M))
  have hcapV_zero : localizedEquivariantChernCap X V 0 = 1 :=
    localizedEquivariantChernCap_zero X V d hV
  have hcap_eq_op : ∀ j : ℕ,
      localizedEquivariantChernCap X V j =
        localizedEquivariantChowCap X
          (equivariantChowHomogeneousOperation X j
            (equivariantChowChernClass X V j)) := by
    intro j
    rw [localizedEquivariantChernCap_eq]
    congr 1
    exact Subtype.ext (equivariantChowHomogeneousOperation_coe X j
      (equivariantChowChernClass X V j)).symm
  have hcomm : ∀ j ∈ Finset.Icc 1 d, ∀ k ∈ Finset.Icc 1 d,
      Commute (localizedEquivariantChernCap X V j)
        (localizedEquivariantChernCap X V k) := by
    intro j hj k hk
    let Cs : ℕ → equivariantOperationalChowRing X := fun s =>
      ⟨(equivariantChowChernClass X V s).val,
        equivariantOperationalChowClass_mem_ring X (s : ℤ)
          (equivariantChowChernClass X V s)⟩
    have hAj : equivariantChowHomogeneousOperation X (j : ℤ)
        (equivariantChowChernClass X V j) = Cs j := by
      apply Subtype.ext
      exact equivariantChowHomogeneousOperation_coe X (j : ℤ) _
    have hAk : equivariantChowHomogeneousOperation X (k : ℤ)
        (equivariantChowChernClass X V k) = Cs k := by
      apply Subtype.ext
      exact equivariantChowHomogeneousOperation_coe X (k : ℤ) _
    have hop : Commute (equivariantOpCap X (Cs j)) (equivariantOpCap X (Cs k)) := by
      show (equivariantOpCap X (Cs j)) * (equivariantOpCap X (Cs k)) =
        (equivariantOpCap X (Cs k)) * (equivariantOpCap X (Cs j))
      apply DirectSum.linearMap_ext
      intro m
      apply LinearMap.ext
      intro x
      change equivariantOpCap X (Cs j)
          (equivariantOpCap X (Cs k)
            (DirectSum.lof ℚ ℤ (fun q => EquivariantChowGroup X q) m x)) =
        equivariantOpCap X (Cs k)
          (equivariantOpCap X (Cs j)
            (DirectSum.lof ℚ ℤ (fun q => EquivariantChowGroup X q) m x))
      by_cases hX : Nonempty (GeometricPoint X.toStackOver.X)
      · let D : ℤ := X.toStackOver.chowDimension
        let eR : ℤ := m - (j : ℤ) - (k : ℤ)
        obtain ⟨c, hc⟩ := exists_nat_gt (D - eR)
        have hbm : D - m < (c : ℤ) := by omega
        have hbmk : D - (m - (k : ℤ)) < (c : ℤ) := by omega
        have hbmkj : D - ((m - (k : ℤ)) - (j : ℤ)) < (c : ℤ) := by omega
        have hbmj : D - (m - (j : ℤ)) < (c : ℤ) := by omega
        have hbmjk : D - ((m - (j : ℤ)) - (k : ℤ)) < (c : ℤ) := by omega
        let b0 : EdidinGrahamStablePair (K := kType) r eR D :=
          mkStandardStablePair eR D c hc
        let bOf : ∀ (v : ℤ), D - v < (c : ℤ) →
            EdidinGrahamStablePair (K := kType) r v D :=
          fun v hv => ⟨c, hv, b0.pair, b0.classifying, b0.classifies⟩
        let forg := stackActionQuotientForget Tgrp X.stack X.action
        let M := (bOf m hbm).mixed forg
        let dim : ℤ := b0.pair.dimension
        let Fm := stackFiniteLocallyFree_pullback ((bOf m hbm).toQuotient forg).left V
        have hFm : ∀ y, ∀ t : y.base, (Fm.pullback y).rank t = d := by
          intro y t
          exact stackFiniteLocallyFree_pullback_rank ((bOf m hbm).toQuotient forg).left V d hV y t
        let hM : IsSeparatedDMFiniteType M :=
          (X.comparisons m).mixedDM (bOf m hbm)
        have hcapStep : ∀ (s : ℕ) (v : ℤ) (hv : D - v < (c : ℤ))
            (hvs : D - (v - (s : ℤ)) < (c : ℤ))
            (hdeg : v + dim - (r : ℤ) - (s : ℤ) =
              v - (s : ℤ) + dim - (r : ℤ))
            (y : EquivariantChowGroup X v),
            equivariantOpCap X (Cs s)
                (DirectSum.lof ℚ ℤ (fun q => EquivariantChowGroup X q) v y) =
              DirectSum.lof ℚ ℤ (fun q => EquivariantChowGroup X q) (v - (s : ℤ))
                ((equivariantChowEval X (v - (s : ℤ)) hX
                  (bOf (v - (s : ℤ)) hvs)).symm
                  (rationalChowReindex (X := ((bOf v hv).mixed forg).X) hdeg
                    (chernOperationsDMStacks ((bOf v hv).mixed forg) hM
                      (stackFiniteLocallyFree_pullback ((bOf v hv).toQuotient forg).left V)
                      d hFm s (v + dim - (r : ℤ))
                      (equivariantChowEval X v hX (bOf v hv) y)))) := by
          intro s v hv hvs hdeg y
          have h := equivariantOpCap_chernClass_lof_gen X V d s hV v hX
            (bOf v hv) hvs hM hFm hdeg y
          simpa only [Cs] using h
        have hstepK := hcapStep k m hbm hbmk (by ring) x
        let eval_m := equivariantChowEval X m hX (bOf m hbm) x
        let hdegK : m + dim - (r : ℤ) - (k : ℤ) =
            m - (k : ℤ) + dim - (r : ℤ) := by ring
        let hdegJ : m + dim - (r : ℤ) - (j : ℤ) =
            m - (j : ℤ) + dim - (r : ℤ) := by ring
        let hdegJK : (m - (k : ℤ)) + dim - (r : ℤ) - (j : ℤ) =
            (m - (k : ℤ)) - (j : ℤ) + dim - (r : ℤ) := by ring
        let hdegKJ : (m - (j : ℤ)) + dim - (r : ℤ) - (k : ℤ) =
            (m - (j : ℤ)) - (k : ℤ) + dim - (r : ℤ) := by ring
        let zk := chernOperationsDMStacks M hM Fm d hFm k
          (m + dim - (r : ℤ)) eval_m
        let γk := rationalChowReindex (X := M.X) hdegK zk
        let yk := (equivariantChowEval X (m - (k : ℤ)) hX
          (bOf (m - (k : ℤ)) hbmk)).symm γk
        let yk_eval : equivariantChowEval X (m - (k : ℤ)) hX
            (bOf (m - (k : ℤ)) hbmk) yk = γk :=
          LinearEquiv.apply_symm_apply _ _
        have hstepJ := hcapStep j (m - (k : ℤ)) hbmk hbmkj hdegJK yk
        rw [yk_eval] at hstepJ
        let zjk := chernOperationsDMStacks M hM Fm d hFm j
          ((m - (k : ℤ)) + dim - (r : ℤ)) γk
        let yjk := (equivariantChowEval X ((m - (k : ℤ)) - (j : ℤ)) hX
          (bOf ((m - (k : ℤ)) - (j : ℤ)) hbmkj)).symm
          (rationalChowReindex (X := M.X) hdegJK zjk)
        let γj := rationalChowReindex (X := M.X) hdegJ
          (chernOperationsDMStacks M hM Fm d hFm j
            (m + dim - (r : ℤ)) eval_m)
        let yj := (equivariantChowEval X (m - (j : ℤ)) hX
          (bOf (m - (j : ℤ)) hbmj)).symm γj
        let yj_eval : equivariantChowEval X (m - (j : ℤ)) hX
            (bOf (m - (j : ℤ)) hbmj) yj = γj :=
          LinearEquiv.apply_symm_apply _ _
        have hstepJ0 := hcapStep j m hbm hbmj hdegJ x
        have hstepK2 := hcapStep k (m - (j : ℤ)) hbmj hbmjk hdegKJ yj
        rw [yj_eval] at hstepK2
        let zkj := chernOperationsDMStacks M hM Fm d hFm k
          ((m - (j : ℤ)) + dim - (r : ℤ)) γj
        let ykj := (equivariantChowEval X ((m - (j : ℤ)) - (k : ℤ)) hX
          (bOf ((m - (j : ℤ)) - (k : ℤ)) hbmjk)).symm
          (rationalChowReindex (X := M.X) hdegKJ zkj)
        -- rewrite the two sides into the canonical summands
        have hLcalc : equivariantOpCap X (Cs j)
            (equivariantOpCap X (Cs k)
              (DirectSum.lof ℚ ℤ (fun q => EquivariantChowGroup X q) m x)) =
            DirectSum.lof ℚ ℤ (fun q => EquivariantChowGroup X q)
              ((m - (k : ℤ)) - (j : ℤ)) yjk := by
          rw [hstepK]
          change equivariantOpCap X (Cs j)
            (DirectSum.lof ℚ ℤ (fun q => EquivariantChowGroup X q)
              (m - (k : ℤ)) yk) = _
          rw [hstepJ]
          rfl
        have hRcalc : equivariantOpCap X (Cs k)
            (equivariantOpCap X (Cs j)
              (DirectSum.lof ℚ ℤ (fun q => EquivariantChowGroup X q) m x)) =
            DirectSum.lof ℚ ℤ (fun q => EquivariantChowGroup X q)
              ((m - (j : ℤ)) - (k : ℤ)) ykj := by
          rw [hstepJ0]
          change equivariantOpCap X (Cs k)
            (DirectSum.lof ℚ ℤ (fun q => EquivariantChowGroup X q)
              (m - (j : ℤ)) yj) = _
          rw [hstepK2]
          rfl
        rw [hLcalc, hRcalc]
        -- ordinary Chern commutativity
        let hOrd : ((m + dim - (r : ℤ)) - (k : ℤ)) - (j : ℤ) =
            ((m + dim - (r : ℤ)) - (j : ℤ)) - (k : ℤ) := by omega
        have htot : ∀ γ : rationalChowGroup M.X (m + dim - (r : ℤ)),
            cast (congrArg (fun q => rationalChowGroup M.X q) hOrd)
              (chernOperationsDMStacks M hM Fm d hFm j
                ((m + dim - (r : ℤ)) - (k : ℤ))
                (chernOperationsDMStacks M hM Fm d hFm k
                  (m + dim - (r : ℤ)) γ)) =
            chernOperationsDMStacks M hM Fm d hFm k
              ((m + dim - (r : ℤ)) - (j : ℤ))
              (chernOperationsDMStacks M hM Fm d hFm j
                (m + dim - (r : ℤ)) γ) := by
          intro γ
          have hcommTot := (chernOperationTotal_commute M hM Fm Fm d d hFm hFm j k).eq
          have hval := LinearMap.congr_fun hcommTot
            (DirectSum.lof ℚ ℤ (fun q => rationalChowGroup M.X q)
              (m + dim - (r : ℤ)) γ)
          rw [Module.End.mul_apply, Module.End.mul_apply] at hval
          rw [chernOperationTotal_lof M hM Fm d hFm k
                (m + dim - (r : ℤ)) γ,
            chernOperationTotal_lof M hM Fm d hFm j
                ((m + dim - (r : ℤ)) - (k : ℤ))
                (chernOperationsDMStacks M hM Fm d hFm k
                  (m + dim - (r : ℤ)) γ),
            chernOperationTotal_lof M hM Fm d hFm j
                (m + dim - (r : ℤ)) γ,
            chernOperationTotal_lof M hM Fm d hFm k
                ((m + dim - (r : ℤ)) - (j : ℤ))
                (chernOperationsDMStacks M hM Fm d hFm j
                  (m + dim - (r : ℤ)) γ)] at hval
          have lofCast : ∀ {a b : ℤ} (h : a = b)
              (z : rationalChowGroup M.X a),
              DirectSum.lof ℚ ℤ (fun q => rationalChowGroup M.X q) b
                (cast (congrArg (fun q => rationalChowGroup M.X q) h) z) =
              DirectSum.lof ℚ ℤ (fun q => rationalChowGroup M.X q) a z := by
            intro a b h z
            cases h
            rfl
          have lofInj : ∀ {q : ℤ} (u v : rationalChowGroup M.X q),
              DirectSum.lof ℚ ℤ (fun q => rationalChowGroup M.X q) q u =
                DirectSum.lof ℚ ℤ (fun q => rationalChowGroup M.X q) q v →
              u = v := by
            intro q u v huv
            have := congrArg
              (DirectSum.component ℚ ℤ (fun q => rationalChowGroup M.X q) q) huv
            simpa only [DirectSum.component.lof_self] using this
          apply lofInj
          calc
            DirectSum.lof ℚ ℤ (fun q => rationalChowGroup M.X q)
                (((m + dim - (r : ℤ)) - (j : ℤ)) - (k : ℤ))
                (cast (congrArg (fun q => rationalChowGroup M.X q) hOrd) _)
                = DirectSum.lof ℚ ℤ (fun q => rationalChowGroup M.X q)
                    (((m + dim - (r : ℤ)) - (k : ℤ)) - (j : ℤ)) _ :=
                  lofCast hOrd _
            _ = DirectSum.lof ℚ ℤ (fun q => rationalChowGroup M.X q)
                    (((m + dim - (r : ℤ)) - (j : ℤ)) - (k : ℤ)) _ := hval
        -- evaluation of the two elements
        let hEq : ((m - (k : ℤ)) - (j : ℤ)) = ((m - (j : ℤ)) - (k : ℤ)) := by omega
        let hCastDeg : (((m - (k : ℤ)) - (j : ℤ)) + dim - (r : ℤ)) =
            (((m - (j : ℤ)) - (k : ℤ)) + dim - (r : ℤ)) := by omega
        let eL := ((m - (k : ℤ)) - (j : ℤ))
        let eRk := ((m - (j : ℤ)) - (k : ℤ))
        let HL : (((m + dim - (r : ℤ)) - (k : ℤ)) - (j : ℤ)) =
            ((m - (j : ℤ)) - (k : ℤ)) + dim - (r : ℤ) := by omega
        let HR : (((m + dim - (r : ℤ)) - (j : ℤ)) - (k : ℤ)) =
            ((m - (j : ℤ)) - (k : ℤ)) + dim - (r : ℤ) := by omega
        have castEval : equivariantChowEval X eRk hX (bOf eRk hbmjk)
              (cast (congrArg (fun q : ℤ => ↥(EquivariantChowGroup X q)) hEq) yjk) =
            rationalChowReindex (X := M.X) hCastDeg
              (equivariantChowEval X eL hX (bOf eL hbmkj) yjk) := by
          have hcast : ∀ {a b : ℤ} (h : a = b)
              (z : EquivariantChowGroup X a) (hvA : D - a < (c : ℤ))
              (hvB : D - b < (c : ℤ)),
              equivariantChowEval X b hX (bOf b hvB)
                (cast (congrArg (fun q : ℤ => ↥(EquivariantChowGroup X q)) h) z) =
              rationalChowReindex (X := M.X)
                (show a + dim - (r : ℤ) = b + dim - (r : ℤ) by omega)
                (equivariantChowEval X a hX (bOf a hvA) z) := by
            intro a b h z hvA hvB
            cases h
            rfl
          exact hcast hEq yjk hbmkj hbmjk
        have hyjkEval : equivariantChowEval X eL hX (bOf eL hbmkj) yjk =
            rationalChowReindex (X := M.X) hdegJK zjk :=
          LinearEquiv.apply_symm_apply _ _
        have hykjEval : equivariantChowEval X eRk hX (bOf eRk hbmjk) ykj =
            rationalChowReindex (X := M.X) hdegKJ zkj :=
          LinearEquiv.apply_symm_apply _ _
        have hzkReindex : chernOperationsDMStacks M hM Fm d hFm j
              ((m - (k : ℤ)) + dim - (r : ℤ)) γk =
            rationalChowReindex (X := M.X)
              (show ((m + dim - (r : ℤ)) - (k : ℤ)) - (j : ℤ) =
                ((m - (k : ℤ)) + dim - (r : ℤ)) - (j : ℤ) by omega)
              (chernOperationsDMStacks M hM Fm d hFm j
                ((m + dim - (r : ℤ)) - (k : ℤ)) zk) := by
          have := chernOperationsDMStacks_rationalChowReindex M hM Fm d hFm j
            (m := m + dim - (r : ℤ) - (k : ℤ))
            (n := (m - (k : ℤ)) + dim - (r : ℤ))
            hdegK zk
          exact this
        have hzjReindex : chernOperationsDMStacks M hM Fm d hFm k
              ((m - (j : ℤ)) + dim - (r : ℤ)) γj =
            rationalChowReindex (X := M.X)
              (show ((m + dim - (r : ℤ)) - (j : ℤ)) - (k : ℤ) =
                ((m - (j : ℤ)) + dim - (r : ℤ)) - (k : ℤ) by omega)
              (chernOperationsDMStacks M hM Fm d hFm k
                ((m + dim - (r : ℤ)) - (j : ℤ))
                (chernOperationsDMStacks M hM Fm d hFm j
                  (m + dim - (r : ℤ)) eval_m)) := by
          have := chernOperationsDMStacks_rationalChowReindex M hM Fm d hFm k
            (m := m + dim - (r : ℤ) - (j : ℤ))
            (n := (m - (j : ℤ)) + dim - (r : ℤ))
            hdegJ (chernOperationsDMStacks M hM Fm d hFm j
              (m + dim - (r : ℤ)) eval_m)
          exact this
        have hLval : equivariantChowEval X eRk hX (bOf eRk hbmjk)
              (cast (congrArg (fun q : ℤ => ↥(EquivariantChowGroup X q)) hEq) yjk) =
            rationalChowReindex (X := M.X) HL
              (chernOperationsDMStacks M hM Fm d hFm j
                ((m + dim - (r : ℤ)) - (k : ℤ)) zk) := by
          rw [castEval, hyjkEval]
          rw [rationalChowReindex_trans_apply (X := M.X) hdegJK hCastDeg zjk]
          change rationalChowReindex (X := M.X) (hdegJK.trans hCastDeg)
              (chernOperationsDMStacks M hM Fm d hFm j
                ((m - (k : ℤ)) + dim - (r : ℤ)) γk) =
            rationalChowReindex (X := M.X) HL
              (chernOperationsDMStacks M hM Fm d hFm j
                ((m + dim - (r : ℤ)) - (k : ℤ)) zk)
          rw [hzkReindex]
          rw [rationalChowReindex_trans_apply (X := M.X)
            (show (((m + dim - (r : ℤ)) - (k : ℤ)) - (j : ℤ)) =
              ((m - (k : ℤ)) + dim - (r : ℤ)) - (j : ℤ) by omega)
            (hdegJK.trans hCastDeg) _]
        have hRval : equivariantChowEval X eRk hX (bOf eRk hbmjk) ykj =
            rationalChowReindex (X := M.X) HR
              (chernOperationsDMStacks M hM Fm d hFm k
                ((m + dim - (r : ℤ)) - (j : ℤ))
                (chernOperationsDMStacks M hM Fm d hFm j
                  (m + dim - (r : ℤ)) eval_m)) := by
          rw [hykjEval]
          change rationalChowReindex (X := M.X) hdegKJ
              (chernOperationsDMStacks M hM Fm d hFm k
                ((m - (j : ℤ)) + dim - (r : ℤ)) γj) =
            rationalChowReindex (X := M.X) HR
              (chernOperationsDMStacks M hM Fm d hFm k
                ((m + dim - (r : ℤ)) - (j : ℤ))
                (chernOperationsDMStacks M hM Fm d hFm j
                  (m + dim - (r : ℤ)) eval_m))
          rw [hzjReindex]
          rw [rationalChowReindex_trans_apply (X := M.X)
            (show (((m + dim - (r : ℤ)) - (j : ℤ)) - (k : ℤ)) =
              ((m - (j : ℤ)) + dim - (r : ℤ)) - (k : ℤ) by omega)
            hdegKJ _]
        -- identify the two reindexed ordinary operations by commutation
        have hOrdReindex : rationalChowReindex (X := M.X) hOrd
            (chernOperationsDMStacks M hM Fm d hFm j
              ((m + dim - (r : ℤ)) - (k : ℤ)) zk) =
            chernOperationsDMStacks M hM Fm d hFm k
              ((m + dim - (r : ℤ)) - (j : ℤ))
              (chernOperationsDMStacks M hM Fm d hFm j
                (m + dim - (r : ℤ)) eval_m) := by
          have hz : zk = chernOperationsDMStacks M hM Fm d hFm k
              (m + dim - (r : ℤ)) eval_m := rfl
          rw [hz]
          rw [rationalChowReindex_apply (X := M.X) hOrd]
          exact htot eval_m
        -- finish the element equality
        have hElem :
            cast (congrArg (fun q : ℤ => ↥(EquivariantChowGroup X q)) hEq) yjk = ykj := by
          apply (equivariantChowEval X eRk hX (bOf eRk hbmjk)).injective
          rw [hLval, hRval]
          rw [show HL = hOrd.trans HR from Subsingleton.elim _ _]
          calc
            rationalChowReindex (X := M.X) (hOrd.trans HR)
                (chernOperationsDMStacks M hM Fm d hFm j
                  ((m + dim - (r : ℤ)) - (k : ℤ)) zk)
                = rationalChowReindex (X := M.X) HR
                    (rationalChowReindex (X := M.X) hOrd
                      (chernOperationsDMStacks M hM Fm d hFm j
                        ((m + dim - (r : ℤ)) - (k : ℤ)) zk)) :=
                  (rationalChowReindex_trans_apply hOrd HR _).symm
            _ = rationalChowReindex (X := M.X) HR
                  (chernOperationsDMStacks M hM Fm d hFm k
                    ((m + dim - (r : ℤ)) - (j : ℤ))
                    (chernOperationsDMStacks M hM Fm d hFm j
                      (m + dim - (r : ℤ)) eval_m)) := by
                  rw [hOrdReindex]
        -- apply lof cast and injectivity
        have lofCastEq : ∀ {a b : ℤ} (h : a = b)
            (z : EquivariantChowGroup X a),
            DirectSum.lof ℚ ℤ (fun q => EquivariantChowGroup X q) b
              (cast (congrArg (fun q : ℤ => ↥(EquivariantChowGroup X q)) h) z) =
            DirectSum.lof ℚ ℤ (fun q => EquivariantChowGroup X q) a z := by
          intro a b h z
          cases h
          rfl
        have lofInjEq : ∀ {q : ℤ} (u v : EquivariantChowGroup X q),
            DirectSum.lof ℚ ℤ (fun q => EquivariantChowGroup X q) q u =
              DirectSum.lof ℚ ℤ (fun q => EquivariantChowGroup X q) q v →
            u = v := by
          intro q u v huv
          have := congrArg
            (DirectSum.component ℚ ℤ (fun q => EquivariantChowGroup X q) q) huv
          simpa only [DirectSum.component.lof_self] using this
        rw [← lofCastEq hEq yjk]
        rw [hElem]
      · have hsub : Subsingleton (EquivariantChowGroup X m) :=
          equivariantChowGroup_subsingleton X m hX
        have hx : x = 0 := @Subsingleton.elim _ hsub x 0
        subst hx
        rw [map_zero (DirectSum.lof ℚ ℤ (fun q => EquivariantChowGroup X q) m)]
        exact (congrArg (equivariantOpCap X (Cs j))
            (map_zero (equivariantOpCap X (Cs k)))).trans
          ((map_zero (equivariantOpCap X (Cs j))).trans
            ((map_zero (equivariantOpCap X (Cs k))).symm.trans
              (congrArg (equivariantOpCap X (Cs k))
                (map_zero (equivariantOpCap X (Cs j))).symm)))
    rw [hcap_eq_op j, hcap_eq_op k, hAj, hAk]
    change Commute (localizedEquivariantChowCap X (Cs j))
      (localizedEquivariantChowCap X (Cs k))
    show localizedEquivariantChowCap X (Cs j) * localizedEquivariantChowCap X (Cs k) =
      localizedEquivariantChowCap X (Cs k) * localizedEquivariantChowCap X (Cs j)
    apply LinearMap.ext
    intro z
    induction z using LocalizedEquivariantChow.inductionOn with
    | tmul coeff y =>
        simp only [mul_apply_eq_comp, localizedEquivariantChowCap_tmul]
        refine congrArg (LocalizedEquivariantChow.tmul X coeff) ?_
        have hxy := congrArg (fun f : Module.End ℚ (equivariantChowTotalModule X : Type _) =>
          f y) hop.eq
        simpa only [mul_apply_eq_comp] using hxy
    | add z₁ z₂ ih₁ ih₂ =>
        simp only [map_add, ih₁, ih₂]
  have hQnil : ∀ j ∈ Finset.Icc 1 d,
      IsNilpotent (localizedEquivariantChernCap X V j *
        (localizedEquivariantChernCap X L 1) ^ (d - j)) := by
    intro j hj
    have hcapnil : IsNilpotent (localizedEquivariantChernCap X V j) := hnil j hj
    have hcomm_scalar : Commute (localizedEquivariantChernCap X V j)
        ((localizedEquivariantChernCap X L 1) ^ (d - j)) := by
      rw [hcapL_pow]
      exact Algebra.commute_algebraMap_right _ _
    exact hcomm_scalar.isNilpotent_mul_right hcapnil
  have hQcomm : ∀ j ∈ Finset.Icc 1 d, ∀ k ∈ Finset.Icc 1 d,
      Commute (localizedEquivariantChernCap X V j *
          (localizedEquivariantChernCap X L 1) ^ (d - j))
        (localizedEquivariantChernCap X V k *
          (localizedEquivariantChernCap X L 1) ^ (d - k)) := by
    intro j hj k hk
    rw [hcapL_pow (d - j), hcapL_pow (d - k)]
    have hV := hcomm j hj k hk
    have hVs : Commute (localizedEquivariantChernCap X V j)
        (algebraMap R (Module.End R M)
          ((algebraMap (EquivariantChowCoefficients.{u} r) R
            (equivariantChowCharacterGenerator (r := r) χ)) ^ (d - j))) :=
      Algebra.commute_algebraMap_right _ _
    have hVt : Commute (localizedEquivariantChernCap X V j)
        (algebraMap R (Module.End R M)
          ((algebraMap (EquivariantChowCoefficients.{u} r) R
            (equivariantChowCharacterGenerator (r := r) χ)) ^ (d - k))) :=
      Algebra.commute_algebraMap_right _ _
    have hsa : Commute
        (algebraMap R (Module.End R M)
          ((algebraMap (EquivariantChowCoefficients.{u} r) R
            (equivariantChowCharacterGenerator (r := r) χ)) ^ (d - j)))
        (localizedEquivariantChernCap X V k) :=
      Algebra.commute_algebraMap_left _ _
    have hst : Commute
        (algebraMap R (Module.End R M)
          ((algebraMap (EquivariantChowCoefficients.{u} r) R
            (equivariantChowCharacterGenerator (r := r) χ)) ^ (d - j)))
        (algebraMap R (Module.End R M)
          ((algebraMap (EquivariantChowCoefficients.{u} r) R
            (equivariantChowCharacterGenerator (r := r) χ)) ^ (d - k))) :=
      Algebra.commute_algebraMap_left _ _
    exact (hV.mul_right hVt).mul_left (hsa.mul_right hst)
  -- prepare the algebra sum
  let f : ℕ → Module.End R M := fun j =>
    localizedEquivariantChernCap X V j *
      (localizedEquivariantChernCap X L 1) ^ (d - j)
  have hsplit :
      (∑ j ∈ Finset.range (d + 1), f j) =
        f 0 + ∑ k ∈ Finset.range d, f (k + 1) := by
    rw [Finset.sum_range_succ' f d, add_comm]
  have hf0 : f 0 = (localizedEquivariantChernCap X L 1) ^ d := by
    simp only [f, hcapV_zero, one_mul, Nat.sub_zero]
  have hsum_nil : IsNilpotent (∑ k ∈ Finset.range d, f (k + 1)) := by
    refine Commute.isNilpotent_sum ?_ ?_
    · intro k hk
      have hkI : k + 1 ∈ Finset.Icc 1 d := by
        simp only [Finset.mem_range] at hk
        exact Finset.mem_Icc.mpr ⟨Nat.succ_pos k, by omega⟩
      exact hQnil (k + 1) hkI
    · intro i j hi hj
      have hiI : i + 1 ∈ Finset.Icc 1 d := by
        simp only [Finset.mem_range] at hi
        exact Finset.mem_Icc.mpr ⟨Nat.succ_pos i, by omega⟩
      have hjI : j + 1 ∈ Finset.Icc 1 d := by
        simp only [Finset.mem_range] at hj
        exact Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by omega⟩
      exact hQcomm (i + 1) hiI (j + 1) hjI
  rw [hsplit, hf0]
  have hunit_pow : IsUnit ((localizedEquivariantChernCap X L 1) ^ d) :=
    hcapL_unit.pow d
  have hcomm_unit : Commute (∑ k ∈ Finset.range d, f (k + 1))
      ((localizedEquivariantChernCap X L 1) ^ d) := by
    rw [hcapL_pow]
    exact Algebra.commute_algebraMap_right _ _
  exact IsNilpotent.isUnit_add_left_of_commute hsum_nil hunit_pow hcomm_unit

end HodgeAtoms.Stack

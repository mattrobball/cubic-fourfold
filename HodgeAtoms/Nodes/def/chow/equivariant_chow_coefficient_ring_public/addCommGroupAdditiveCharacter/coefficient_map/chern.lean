module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter.coefficient_map.api
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».chow.equivariant_operational_chow_class_mem_ring
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_cap_commutes_character
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_chern_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.carrier_iso
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.class
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- The equivariant Chern class of a bundle depends only on the isomorphism class of its carrier. -/
theorem equivariantChowChernClass_eq_of_carrierIso
    (X : AffineEquivariantDMStack k r)
    {E E' : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X}
    (h : Nonempty (E.carrier ≅ E'.carrier)) (j : ℕ) :
    equivariantChowChernClass X E j = equivariantChowChernClass X E' j := by
  classical
  apply Subtype.ext
  funext a
  apply equivariantChowEnd_ext a.source
  intro i x
  change ((equivariantChowChernClass X E j).val a)
      ((DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup a.source v) i) x) =
    ((equivariantChowChernClass X E' j).val a)
      ((DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup a.source v) i) x)
  by_cases ha : Nonempty (GeometricPoint a.source.toStackOver.X)
  · let b := chosenStablePair a.source j i
    have hb := chosenStablePair_spec a.source j i
    rw [equivariantChowChernClass_eq_choose X E j,
      equivariantChowChernClass_eq_choose X E' j]
    have hL := Classical.choose_spec (equivariantChowChernClass_exists X E j)
      a i ha b hb x
    have hR := Classical.choose_spec (equivariantChowChernClass_exists X E' j)
      a i ha b hb x
    rw [hL, hR]
    let qforget := stackActionQuotientForget Tgrp a.source.stack a.source.action
    let qg := stackActionQuotientMap Tgrp a.source.stack X.stack a.source.action X.action a.hom
    let p := (b.toQuotient qforget).left.vcomp qg.left
    let F1 := stackFiniteLocallyFree_pullback p E
    let F2 := stackFiniteLocallyFree_pullback p E'
    obtain ⟨e⟩ := h
    have hcarrier : Nonempty (F1.carrier ≅ F2.carrier) :=
      ⟨HodgeAtoms.stackFiniteLocallyFree_pullbackCarrierIsoAux p e⟩
    have hM := (a.source.comparisons i).mixedDM b
    have hord := LinearMap.congr_fun
      ((Classical.choose_spec (equivariantChernOperations_compatible (K := k))).2.2.2.2
        (b.mixed qforget) hM F1 F2 j _ hcarrier)
      (equivariantChowEval a.source i ha b x)
    exact congrArg (fun y => inc[a.source, i - (j : ℤ)]
      ((equivariantChowEval a.source (i - (j : ℤ)) ha
        ⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩).symm
        (rationalChowReindex (by
          show i + (b.pair.dimension : ℤ) - (r : ℤ) - (j : ℤ) =
            i - (j : ℤ) + (b.pair.dimension : ℤ) - (r : ℤ)
          omega) y))) hord
  · have : ∀ i, Subsingleton (EquivariantChowGroup a.source i) := fun i =>
      equivariantChowGroup_subsingleton a.source i ha
    have : Subsingleton (equivariantChowTotalModule a.source : Type _) := by
      constructor
      intro x y
      apply DFinsupp.ext
      intro i
      exact Subsingleton.elim _ _
    exact Subsingleton.elim _ _

/-- The coefficient map sends a character generator to the first equivariant Chern class of
the associated character line on the action quotient. -/
theorem equivariantChowCoefficientMap_characterGenerator_eq_chernClass
    (X : AffineEquivariantDMStack k r)
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    equivariantChowCoefficientMap (k := k) X
        (equivariantChowCharacterGenerator (r := r) χ) =
      ⟨(equivariantChowChernClass X
          (stackFiniteLocallyFree_pullback
            (stackActionQuotientForget Tgrp X.stack X.action).left
            (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ)) 1).val,
        equivariantOperationalChowClass_mem_ring X 1 _⟩ := by
  classical
  let G := Tgrp
  let S := Spec (CommRingCat.of k)
  let Pt := Over.mk (𝟙 S)
  let split := (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm
  let P : AffineEquivariantDMStack k r := equivariantChowPoint (k := k) r
  let f : X.action.action ⟶ P.action.action := equivariantChowToPoint X
  let E : StackFiniteLocallyFreeModule (quotientStackOver G.X Pt).X :=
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
  have hChern : equivariantChowChernClass X B' 1 =
      equivariantChowChernClass X L_X 1 :=
    equivariantChowChernClass_eq_of_carrierIso X ⟨eCarrier⟩ 1
  rw [hcoeff]
  apply Subtype.ext
  exact congrArg (fun c : ↥(EquivariantOperationalChowClass X 1) =>
    (c : EquivariantChowOperators X)) hChern

end HodgeAtoms.Stack

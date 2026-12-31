module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.curve_forgetting_reindex
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.def.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.target_map_relabel
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward

public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.rescaling

import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.families.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.scheme_stack_smooth_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.smooth_scheme_stack_has_dimension_at
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts

import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.total.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.base
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.lift
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.stable_map_lines_action.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.reindex_perm

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.comp
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.degree
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.principal.api
public noncomputable section
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension Opposite CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local instance] stableMapObjectProperty_isClosed
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Undoing the relabelling of a pulled back mixed family gives a natural family. -/
theorem mixedSwap_natural
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] (n : ℕ) :
    ∀ (s : ℕ)
        (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)),
        let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
        let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
        let M := X.toStackOver
        let q := stackActionQuotientForget T X.stack X.action
        let D := absoluteEdidinGrahamMixedSpaces q
        let j := M.chowDimension + 1
        let ap := mkStandardStablePair (k := ℂ) (r := 1) j M.chowDimension (s + 1) (by dsimp [j]; omega)
        let hM := (X.comparisons j).mixedDM ap
        ∀ (Z : Over ap.pair.quotient.left)
          (cover : ap.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map ap.pair.quotient.hom).obj Z)
          (_ : letI := ap.pair.torsorObject.act
            IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := ap.pair.torsorObject.E))
              (((𝟙 T : T ⟶ T).hom.hom ▷ Y.over) ≫ ModObj.smul (M := (T).X) (X := Y.over))
              ap.pair.torsorObject.π Z cover)
          (σ : Equiv.Perm (Fin n)),
          letI := degreeStableMapProperty_isClosed Y n β
          let A := degreeStableMapCoherentAction Y T hT n β
          ∀ (t : A.action ⟶ A.action),
      (∀ i, t.app i = (markedMapReindexSliceApp Y.structureMap n (degreeStableMapProperty Y n β) σ
        (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h) ⟨i.as.base⟩).toCatHom) →
      (∀ {i j} (f : i ⟶ j) (x : A.action.obj i),
        HEq ((t.naturality f).hom.toNatTrans.app x)
          (𝟙 ((markedMapReindexSliceApp Y.structureMap n (degreeStableMapProperty Y n β) σ
            (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h) ⟨j.as.base⟩).toCatHom.toFunctor.obj
            ((A.action.map f).toFunctor.obj x)))) →
      let r : StackOver.Hom (ap.mixed q) (ap.mixed q) :=
        stackActionMixedQuotientMapAlong T X.stack X.action ap.classifying X.stack X.action
          (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map (𝟙 T)) (A := A) (A' := A) t)
      let bm := (StackOver.twoFibreProductSnd q ap.classifying).left
      ∀ (Φ : (ap.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Z.hom n)),
        Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Z.hom n)) ≅ bm) →
        IsNaturalMixedStableMap Y T hT (𝟙 T) n β ap Z cover Φ →
        r.left.vcomp bm = bm ∧
        ∃ (Ψ : (ap.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Z.hom n))
          (hP : ∀ (U : LocallyDiscrete (Over ap.pair.quotient.left)ᵒᵖ)
            (ξ₀ : (markedMapSlicePseudofunctor Z.hom n).obj U),
            (stableMapObjectProperty Z.hom n).prop U ξ₀ →
            (stableMapObjectProperty Z.hom n).prop U
              ⟨⟨ξ₀.of.obj.reindex σ.toEmbedding, ξ₀.of.property⟩⟩),
          Nonempty ((Ψ ≫ sliceToBase (stableMapSlicePseudofunctor Z.hom n)) ≅ bm) ∧
          IsNaturalMixedStableMap Y T hT (𝟙 T) n β ap Z cover Ψ ∧
          Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
            (F := (ap.mixed q).X.toSchPseudofunctor) (G := sliceExtension (stableMapSlicePseudofunctor Z.hom n)))
            (r.left.vcomp Φ) (Ψ.vcomp (sliceExtensionMap
              (markedMapReindexSlice Z.hom n (stableMapObjectProperty Z.hom n) σ hP)))) := by
  intro s β hT X M q D j ap hM Z cover hZ σ
  letI := degreeStableMapProperty_isClosed Y n β
  intro A t ht hn r bm Φ hΦ hNat
  let t' := CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map (𝟙 T)) (A := A) (A' := A) t
  have hb : r.left.vcomp bm = bm := mixedSwap_projection ap X.stack X.action t'
  have hP : ∀ (τ : Equiv.Perm (Fin n)) (U : LocallyDiscrete (Over ap.pair.quotient.left)ᵒᵖ)
      (ξ : (markedMapSlicePseudofunctor Z.hom n).obj U),
      (stableMapObjectProperty Z.hom n).prop U ξ →
      (stableMapObjectProperty Z.hom n).prop U ⟨⟨ξ.of.obj.reindex τ.toEmbedding, ξ.of.property⟩⟩ :=
    fun τ _ ξ h => stableMapObjectProperty_prop_iff.mpr
      (isStableMap_reindex_perm ξ.of.obj τ (stableMapObjectProperty_prop_iff.mp h))
  let R := markedMapReindexSlice Z.hom n (stableMapObjectProperty Z.hom n) σ.symm (hP σ.symm)
  let R' := markedMapReindexSlice Z.hom n (stableMapObjectProperty Z.hom n) σ (hP σ)
  let Ψ := (r.left.vcomp Φ).vcomp (sliceExtensionMap R)
  refine ⟨hb, Ψ, hP σ, mixedSwap_reindex_base bm r.left Φ R hb hΦ, ?_, ?_⟩
  · let RX := markedMapReindexSlice Y.structureMap n (degreeStableMapProperty Y n β) σ.symm
      (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ.symm h)
    let RX' := markedMapReindexSlice Y.structureMap n (degreeStableMapProperty Y n β) σ
      (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h)
    have hres := mixedSwap_degree Y n β hT σ t ht hn
    have hK := markedMapReindexSlice_cancel Y.structureMap n (degreeStableMapProperty Y n β)
      σ.symm (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ.symm h)
        (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h)
    change RX'.vcomp RX = _ at hK
    have hK := (congrArg (fun g => Pseudofunctor.StrongTrans.vcomp g RX) hres).trans hK
    have ht' : ∀ i, (t'.app i).toFunctor.IsEquivalence := by
      have hw : ∀ b, (t.app b).toFunctor.IsEquivalence := by
        intro b
        rw [ht]
        have hh := markedMapReindexSlice_isEquivalence Y.structureMap n
          (degreeStableMapProperty Y n β) σ
          (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h)
          (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ.symm h) b.as.base.unop
        rw [markedMapReindexSlice_app] at hh
        exact hh
      unfold t'
      rw [CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft]
      intro i
      exact hw _
    exact mixedSwap_principal Y n β hT ap Z cover σ (hP σ.symm) t' ht' hK Φ hb hNat
  · have h := sliceExtensionMap_comp_eq_id R R'
      (markedMapReindexSlice_cancel Z.hom n (stableMapObjectProperty Z.hom n) σ (hP σ) (hP σ.symm))
    have e := (strongTrans_vcomp_assoc (r.left.vcomp Φ) (sliceExtensionMap R) (sliceExtensionMap R')).trans
      (congrArg (r.left.vcomp Φ).vcomp h)
    exact ⟨(Pseudofunctor.StrongTrans.rightUnitor (show (ap.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Z.hom n) from r.left.vcomp Φ)).symm ≪≫ eqToIso e.symm⟩

end HodgeAtoms

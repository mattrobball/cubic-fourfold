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

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_marked_lines
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.natural
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.relabel.api

import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public noncomputable section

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

/-- Proper transport of the inverse cone class along the labelled mixed equivalence. -/
theorem mixedSwap_virtual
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
          (smooth : SmoothAlgebraicStackOfDimension (ap.mixed D.baseAction) (s : ℤ))
          (f₁ : StackOver.Hom (ap.mixed q) (ap.mixed D.baseAction))
          (E₁ : RelativePerfectObstructionTheory f₁.left hM.1 smooth.1)
          (r₁₁ r₀₁ : ℕ)
          (H₁ : BehrendFantechiConeWitness hM smooth f₁ E₁ r₁₁ r₀₁)
          (_ : ap.pair.dimension = s + 1)
          (sm : SmoothAlgebraicStackOfDimension (ap.mixed D.baseAction) (0 + ap.pair.dimension - 1))
          (_ : IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β ap Z cover hM
            (ap.mixed D.baseAction) sm f₁ E₁)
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
      ∀ (hr : IsProperMorphismDMStacks hM hM r), r.left.IsFiberwiseEquiv →
      let k := (r₀₁ : ℤ) - r₁₁ + s
      let hk : k = (s : ℤ) + r₀₁ - r₁₁ := by dsimp [k]; omega
      let G := H₁.presentation
      let z := (Equiv.ofBijective _ (hk.symm ▸ G.homotopy)).symm
        (closedSubstackFundamentalChowClass G.bundle G.bundleDM
          (G.cone.subcone.inverseImage G.quotient.left) (k + r₁₁))
      chowProperPushforward ℂ k hM hM r hr z = z := by
  intro s β hT X M q D j ap hM Z cover hZ smooth f₁ E₁ r₁₁ r₀₁ H₁ hDim sm hRaw σ A t ht hn r hr he k hk G z
  have hDim' : (0 : ℤ) + ap.pair.dimension - 1 = (s : ℤ) := by
    have : (ap.pair.dimension : ℤ) = (s : ℤ) + 1 := by exact_mod_cast hDim
    omega
  have hArrow : IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β ap Z cover hM
      (ap.mixed D.baseAction) smooth f₁ E₁ := by
    let B := ap.mixed (absoluteEdidinGrahamMixedSpaces q).baseAction
    have hGen : ∀ (d₁ d₂ : ℤ) (hd : d₁ = d₂)
        (sm₁ : SmoothAlgebraicStackOfDimension B d₁)
        (sm₂ : SmoothAlgebraicStackOfDimension B d₂)
        (f : StackOver.Hom (ap.mixed q) B)
        (E : RelativePerfectObstructionTheory f.left hM.1 sm₁.1),
        IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β ap Z cover hM B sm₁ f E →
        IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β ap Z cover hM B sm₂ f E := by
      rintro d₁ _ rfl sm₁ sm₂ f E h
      exact h
    exact hGen _ _ hDim' sm smooth f₁ E₁ hRaw
  obtain ⟨hY, Φ₁, hΦ₁, hn₁, p₀₁, mp₁, hBG, hBS, hCG, hCS, h₁⟩ :=
    (isMixedStableMapObstructionArrow_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hArrow
  have hdim := pair_quotient_smoothOfRelativeDimension 1 ap
  let u := schemeStackMap ap.pair.quotient.hom
  have hs : ((ap.pair.dimension - 1 : ℕ) : ℤ) = s := by
    rw [show ap.pair.dimension = s + 1 from mkStandardStablePair_rankOne_dimension j M.chowDimension s _]
    simp
  have hB : SmoothAlgebraicStackOfDimension ⟨schemeStack ap.pair.quotient.left, u⟩ s := by
    rw [← hs]
    exact ⟨(schemeStack_isDeligneMumford _).isAlgebraicStack,
      schemeStack_smoothOver ap.pair.quotient.hom
        (SmoothOfRelativeDimension.smooth (ap.pair.dimension - 1) ap.pair.quotient.hom),
      smoothSchemeStack_hasDimensionAt ap.pair.quotient.hom hdim⟩
  let p : StackOver.Hom (ap.mixed q) ⟨schemeStack ap.pair.quotient.left, u⟩ :=
    StackOver.twoFibreProductSnd q ap.classifying
  obtain ⟨hb, Ψ, hP, hΨ, hnΨ, ⟨e⟩⟩ :=
    mixedSwap_natural Y n s β Z cover hZ σ t ht hn Φ₁ hΦ₁ hn₁
  obtain ⟨τ, hτ, ft, dt, hp, hid, ⟨eτ⟩⟩ :=
    exists_mixed_stable_map_rescaling Y n β hT ap Z cover hZ hM Ψ Φ₁ hΨ hΦ₁ hnΨ hn₁
  let g : StackOver.Hom (ap.mixed q) (ap.mixed q) :=
    CategoryStruct.comp (X := (ap.mixed q).toOver) (Y := (ap.mixed q).toOver)
      (Z := (ap.mixed q).toOver) τ r
  have hg : g.left.IsFiberwiseEquiv := hτ.comp he
  obtain ⟨pg, fg, dg⟩ := equiv_isProper_flat_pureDimensionZero hM hM g hg
  have bg : g.left.vcomp p.left = p.left := by
    change (τ.left.vcomp r.left).vcomp p.left = p.left
    rw [strongTrans_vcomp_assoc]
    rw [show r.left.vcomp p.left = p.left from hb]
    exact hp
  have hv := IsStableMapSquareObstructionArrow.virtualClass_eq_of_relabel Z n
    ((n : ℤ) - 3 + s) u hM hB smooth p f₁ E₁ H₁ Φ₁ p₀₁ mp₁ hBG hBS hCG hCS g hg fg dg bg σ hP
    (by
      let R := sliceExtensionMap (markedMapReindexSlice Z.hom n (stableMapObjectProperty Z.hom n) σ hP)
      exact (Bicategory.associator (B := SchPseudofunctor.{0}) τ.left r.left Φ₁) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) τ.left e ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) τ.left Ψ R).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) eτ.symm R) h₁
  let y := behrendFantechiVirtualClass hM smooth f₁ E₁ H₁
  have pt := (equiv_isProper_flat_pureDimensionZero hM hM τ hτ).1
  have hty : chowProperPushforward ℂ _ hM hM τ pt y = y :=
    (congrArg (chowProperPushforward ℂ _ hM hM τ pt) (hid _ y).symm).trans
      (chowProperPushforward_flatPullback_of_equiv hM hM τ hτ pt ft dt _ y)
  have hgy : chowProperPushforward ℂ _ hM hM g pg y = y :=
    (congrArg (chowProperPushforward ℂ _ hM hM g pg) hv).trans
      (chowProperPushforward_flatPullback_of_equiv hM hM g hg pg fg dg _ y)
  rw [chowProperPushforward_of_comp_eq hM hM hM _ τ r g rfl pt hr pg y, hty] at hgy
  have hz : z = rationalChowReindex hk.symm y :=
    coneWitness_homotopy_symm_eq_behrendFantechiVirtualClass hM smooth f₁ E₁ H₁ k hk
  rw [hz, chowProperPushforward_reindex hM hM r hr, hgy]

end HodgeAtoms

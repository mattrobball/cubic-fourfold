module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
import all HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.genus_zero_stable_map
public import HodgeAtoms.Nodes.«def».stack_layer.complex_algebraic_space_realization
import all HodgeAtoms.Nodes.«def».stack_layer.complex_algebraic_space_realization
public import HodgeAtoms.Nodes.«def».stack_layer.coarse_moduli_factor_over
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.change.stable_map_slice_marked_evaluation
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action.api.degreeEvaluationOver_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.Scheme
import Hironaka.Scheme.Defs
import TauCeti.AlgebraicGeometry.ResidueField
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.FunctionFieldEssFiniteType
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.equivariant_cover
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.atlas_str_vcomp
import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.IntersectionComponentStalks

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option linter.concreteInstances false
set_option linter.style.haveILetI false
set_option quotPrecheck false in
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- A point of the coarse space of a fixed component lifts to a stable map whose marked
evaluations are the coarse evaluations of the point. -/
theorem isStableMapFixedComponentValue_lift (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T) [ModObj (T).X Y.over] [IsFiltered (TorusReparametrizations T)] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (R : ReparametrizedHomotopyFixedData (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).stack (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).action)
    {c : ConnectedComponents (StackPoints R.stackOver.X)}
    (I : FixedComponentLocalizationInclusion (stableMapEquivariantChowStack Y T hT n β (𝟙 T)) R.toOriginalOver c)
    {U : Over (AlgSpace.ofScheme.obj S)}
    (π : StackOver.Hom (trivialEquivariantDMStack I.stack I.isDM 1).toStackOver (StackOver.ofAlgSpace U))
    (hc : coarseModuliSpaceDMStack (trivialEquivariantDMStack I.stack I.isDM 1).toStackOver I.isDM.1 I.isDM.2.1 I.isDM.2.2 U.left π.left)
    (u : complexAlgebraicSpaceRealization.obj U) :
    letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 S))
    ∃ f : GenusZeroStableMap Y.over n β (Over.mk (𝟙 S)),
      ∀ i, f.toStableMap.obj.of.obj.ev i ≫
          Limits.pullback.fst Y.structureMap (𝟙 S) = ((fun j : Fin n =>
          let mark := (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) j))
          let f := (coarseModuliFactorOver I.isDM π hc
            (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component mark)).val
          (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
            (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)).symm.toContinuousMap.comp
            (complexAlgebraicSpaceRealization.map f).hom) i u).left := by
  letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  obtain ⟨z, hzπ⟩ := hc.2.exists_obj ℂ u.val
  set t : (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).toStackOver.X.toSchPseudofunctor.obj ⟨op S⟩ :=
    ((@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component R.toOriginalOver).left.app ⟨op S⟩).toFunctor.obj z with htdef
  have ht : ∀ i, pt (yoneda.obj Y.scheme)
      (((stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i).left.app
        ⟨op S⟩).toFunctor.obj t) = ((fun j : Fin n =>
          let mark := (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) j))
          let f := (coarseModuliFactorOver I.isDM π hc
            (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component mark)).val
          (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
            (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)).symm.toContinuousMap.comp
            (complexAlgebraicSpaceRealization.map f).hom) i u).left := by
    intro i
    obtain ⟨α⟩ := (coarseModuliFactorOver I.isDM π hc
      (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component
        (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ R.toOriginalOver
          (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i)))).property
    have hα := hom_eq (yoneda.obj Y.scheme) ((α.app ⟨op S⟩).toNatTrans.app z)
    have hz_i : complexAlgebraicSpaceSchemeMap Y.over (𝟙 _) ((fun j : Fin n =>
          let mark := (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) j))
          let f := (coarseModuliFactorOver I.isDM π hc
            (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component mark)).val
          (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
            (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)).symm.toContinuousMap.comp
            (complexAlgebraicSpaceRealization.map f).hom) i u) =
        (complexAlgebraicSpaceRealization.map
          (coarseModuliFactorOver I.isDM π hc
            (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component
              (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ R.toOriginalOver
                (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i)))).val).hom u :=
      (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)).apply_symm_apply _
    have he_i : (coarseModuliFactorOver I.isDM π hc
        (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component
          (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ R.toOriginalOver
            (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i)))).val.left.hom.app
          (op S) u.val =
        ((fun j : Fin n =>
          let mark := (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) j))
          let f := (coarseModuliFactorOver I.isDM π hc
            (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component mark)).val
          (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
            (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)).symm.toContinuousMap.comp
            (complexAlgebraicSpaceRealization.map f).hom) i u).left ≫ 𝟙 Y.scheme :=
      congrArg (fun y : complexAlgebraicSpaceRealization.obj
        ((Over.post AlgSpace.ofScheme).obj Y.over) => (y.val : S ⟶ Y.scheme)) hz_i.symm
    rw [← hzπ] at he_i
    exact hα.symm.trans he_i
  obtain ⟨u₀, q, hq⟩ := exists_inclFibre_obj_eq
    (F := (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).stack.val) (V := S) t
  have hgt : SliceExtension.g t = SliceExtension.g z := by
    have hw := congrArg (fun k :
        (trivialEquivariantDMStack I.stack I.isDM 1).toStackOver.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor =>
        pt (yoneda.obj S) ((k.app ⟨op S⟩).toFunctor.obj z))
      (Over.w (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component R.toOriginalOver))
    exact hw
  have hgz : SliceExtension.g z = 𝟙 S := by
    have hw := congrArg (fun k :
        (trivialEquivariantDMStack I.stack I.isDM 1).toStackOver.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor =>
        pt (yoneda.obj S) ((k.app ⟨op S⟩).toFunctor.obj z)) (Over.w π)
    calc SliceExtension.g z
        = pt (yoneda.obj S)
            (((π.left.vcomp (StackOver.ofAlgSpace U).toBase).app ⟨op S⟩).toFunctor.obj z) :=
          hw.symm
      _ = U.hom.hom.app (op S)
            (pt U.left.obj ((π.left.app ⟨op S⟩).toFunctor.obj z)) := rfl
      _ = U.hom.hom.app (op S) u.val := by rw [hzπ]
      _ = 𝟙 S := u.2
  have hu : u₀ = 𝟙 S := by
    have h1 : SliceExtension.g t = u₀ :=
      congrArg SliceExtension.g hq.symm
    rw [← h1, hgt, hgz]
  subst hu
  let _ := degreeStableMapProperty_isClosed Y n β
  let q' : (degreeStableMapProperty Y n β).fullsubcategory.obj
      ⟨op (Over.mk (𝟙 S))⟩ := q
  have hd := degreeStableMapProperty_degree q'.property
  have hs := degreeStableMapProperty_stable q'.property
  let _ := Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  have hc' := markedMapDegreeLocus_eq_univ_of_prop Y.scheme Y.structureMap n
    (Over.mk (𝟙 S)) q'.obj β hd
  refine ⟨⟨⟨q'.obj, hs⟩, hc'⟩, fun i => ?_⟩
  have heq : (degreeEvaluationOver Y n β (Over.mk (𝟙 S)) i q).left =
      ((fun j : Fin n =>
          let mark := (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) j))
          let f := (coarseModuliFactorOver I.isDM π hc
            (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component mark)).val
          (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
            (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)).symm.toContinuousMap.comp
            (complexAlgebraicSpaceRealization.map f).hom) i u).left := by
    let e : (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).stack.val ⟶
        Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.over) :=
      stableMapSliceMarkedEvaluation Y n β i
    have h := (sliceStackMapToScheme (X := (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).stack) e).property
      (Over.mk (𝟙 S)) q
    have h' := eq_of_heq h
    have ht0 := (congrArg (fun z => pt (yoneda.obj Y.scheme)
      (((stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i).left.app
        ⟨op S⟩).toFunctor.obj z)) hq).trans (ht i)
    have hpt := congrArg (fun w => pt (yoneda.obj Y.scheme) w) h'
    have hm := congrArg (fun a : Over.mk (𝟙 S) ⟶ Y.over => a.left)
      (stableMapSliceMarkedEvaluation_obj Y n β i (Over.mk (𝟙 S)) q)
    exact hm.symm.trans (hpt.symm.trans ht0)
  have heval := degreeEvaluationOver_left Y n β (Over.mk (𝟙 S)) i q'
  rw [← Category.assoc, PrestableMap.marking_comp_map] at heval
  exact heval.symm.trans heq

/-- The residue field at a closed point of a locally finite type complex scheme is finite
dimensional over the complex numbers. -/
theorem finiteDimensional_residueField_of_isClosed
    (X : Over (Spec (CommRingCat.of ℂ))) [LocallyOfFiniteType X.hom] (x : X.left)
    (hx : IsClosed ({x} : Set X.left)) :
    letI : Algebra ℂ (X.left.residueField x) :=
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ X.hom.appTop ≫
        X.left.Γevaluation x).hom.toAlgebra
    FiniteDimensional ℂ (X.left.residueField x) :=
  Stacks.Curves.module_finite_residueField_of_isClosed X.hom x hx

/-- A closed point with finite residue field is the image of the closed point of
`Spec ℂ` under a morphism over `Spec ℂ`. -/
theorem exists_specMap_eq_of_isClosed (X : Over (Spec (CommRingCat.of ℂ)))
    [LocallyOfFiniteType X.hom] (x : X.left) (hx : IsClosed ({x} : Set X.left)) :
    ∃ f : Spec (CommRingCat.of ℂ) ⟶ X.left,
      f (IsLocalRing.closedPoint ℂ) = x ∧ f ≫ X.hom = 𝟙 _ := by
  letI : Algebra ℂ (X.left.residueField x) :=
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ X.hom.appTop ≫
      X.left.Γevaluation x).hom.toAlgebra
  haveI : Module.Finite ℂ (X.left.residueField x) :=
    Stacks.Curves.module_finite_residueField_of_isClosed X.hom x hx
  haveI : FiniteDimensional ℂ (X.left.residueField x) := inferInstance
  let e : ℂ ≃ₐ[ℂ] X.left.residueField x :=
    AlgEquiv.ofBijective (Algebra.ofId ℂ _)
      ⟨FaithfulSMul.algebraMap_injective ℂ _,
        IsSepClosed.algebraMap_surjective ℂ _⟩
  refine ⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
    X.left.fromSpecResidueField x, ?_, ?_⟩
  · exact X.left.fromSpecResidueField_apply x _
  · rw [Category.assoc, Stacks.AlgebraicGeometry.fromSpecResidueField_comp,
      ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext c
    show e.symm (algebraMap ℂ (X.left.residueField x) c) = c
    exact e.symm_apply_apply c

/-- A complex point morphism factors through a closed immersion exactly when its image
point lies in the closed subscheme. -/
theorem factor_through_closedImmersion_of_mem_range
    {F Y : Over (Spec (CommRingCat.of ℂ))} (f : F ⟶ Y)
    [IsClosedImmersion f.left] {K : Type} [Field K] [Algebra ℂ K]
    (φ : Spec (.of K) ⟶ Y.left) (y : Y.left)
    (hφ : φ (IsLocalRing.closedPoint K) = y) (hy : ∃ x : F.left, f.left x = y) :
    ∃ ψ : Spec (.of K) ⟶ F.left, ψ ≫ f.left = φ := by
  obtain ⟨xF, hxF⟩ := hy
  subst hxF
  set e := SpecToEquivOfLocalRing Y.left (.of K) φ with he
  have hφy : e.1 = φ (IsLocalRing.closedPoint K) :=
    SpecToEquivOfLocalRing_apply_fst Y.left (.of K) φ
  have hφeq : φ = Spec.map e.2.1 ≫
      Y.left.fromSpecStalk (φ (IsLocalRing.closedPoint K)) := by
    have h2 := SpecToEquivOfLocalRing_symm_apply Y.left (.of K) e
    exact (Equiv.symm_apply_apply _ φ).symm.trans h2
  refine ⟨IsClosedImmersion.lift f.left φ ?_, IsClosedImmersion.lift_fac _ _ _⟩
  show Scheme.Hom.ker f.left ≤
    Scheme.IdealSheafData.ofIdeals (fun U => RingHom.ker (φ.app U).hom)
  rw [Scheme.IdealSheafData.le_ofIdeals_iff]
  intro U s hs
  have hs0 : (f.left.app U).hom s = 0 :=
    RingHom.mem_ker.mp (Scheme.Hom.ideal_ker_le f.left U hs)
  rw [RingHom.mem_ker]
  by_cases hfxU : f.left xF ∈ (U : Set Y.left)
  · have hyU : φ (IsLocalRing.closedPoint K) ∈ (U : Set Y.left) :=
      hφ.symm ▸ hfxU
    have hpre : φ ⁻¹ᵁ U = ⊤ := by
      ext q
      constructor
      · intro _
        trivial
      · intro _
        have hq : q = IsLocalRing.closedPoint K := Subsingleton.elim _ _
        have hqq : φ q = f.left xF := by rw [hq]; exact hφ
        show φ q ∈ (U : Set Y.left)
        rw [hqq]
        exact hfxU
    have hgerm0gen : ∀ (z : Y.left) (hz : z ∈ (U : Set Y.left)),
        (∃ x : F.left, f.left x = z) →
        (Y.left.presheaf.germ U z hz).hom s ∈
          IsLocalRing.maximalIdeal (Y.left.presheaf.stalk z) := by
      rintro z hz ⟨x, hx⟩
      subst hx
      rw [IsLocalRing.mem_maximalIdeal]
      show ¬ IsUnit ((Y.left.presheaf.germ U (f.left x) hz).hom s)
      intro hunit
      have hgs := ConcreteCategory.congr_hom
        (Scheme.Hom.germ_stalkMap f.left U x hz) s
      have h1 : (f.left.stalkMap x).hom
          ((Y.left.presheaf.germ U (f.left x) hz).hom s) = 0 := by
        rw [← ConcreteCategory.comp_apply, hgs]
        simp [hs0]
      exact not_isUnit_zero (h1 ▸ hunit.map _)
    have hgerm0 : (Y.left.presheaf.germ U (φ (IsLocalRing.closedPoint K)) hyU).hom s ∈
        IsLocalRing.maximalIdeal
          (Y.left.presheaf.stalk (φ (IsLocalRing.closedPoint K))) :=
      hgerm0gen _ hyU ⟨xF, hφ.symm⟩
    have hsc : e.2.1 = φ.stalkMap (IsLocalRing.closedPoint K) ≫
        (stalkClosedPointIso (CommRingCat.of K)).hom := rfl
    have he20 : e.2.1.hom
        ((Y.left.presheaf.germ U (φ (IsLocalRing.closedPoint K)) hyU).hom s) = 0 := by
      have h2 : (φ.stalkMap (IsLocalRing.closedPoint K)).hom
          ((Y.left.presheaf.germ U (φ (IsLocalRing.closedPoint K)) hyU).hom s) = 0 := by
        have hmem : (φ.stalkMap (IsLocalRing.closedPoint K)).hom
            ((Y.left.presheaf.germ U (φ (IsLocalRing.closedPoint K)) hyU).hom s) ∈
            IsLocalRing.maximalIdeal _ := by
          rw [IsLocalRing.mem_maximalIdeal]
          show ¬ IsUnit _
          intro hu
          exact ((IsLocalRing.mem_maximalIdeal _).mp hgerm0)
            ((inferInstance : IsLocalHom (φ.stalkMap (IsLocalRing.closedPoint K)).hom).map_nonunit _ hu)
        have hmax : ∀ z : (Spec (.of K)).presheaf.stalk (IsLocalRing.closedPoint K),
            z ∈ IsLocalRing.maximalIdeal _ → z = 0 := by
          intro z hz
          rw [IsLocalRing.mem_maximalIdeal] at hz
          by_contra hz0
          apply hz
          have hne : (stalkClosedPointIso (CommRingCat.of K)).hom.hom z ≠ 0 := by
            intro h0
            apply hz0
            have h1 := ConcreteCategory.congr_hom
              (stalkClosedPointIso (CommRingCat.of K)).hom_inv_id z
            simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id,
              RingHom.id_apply] at h1
            rw [h0, map_zero] at h1
            exact h1.symm
          have hunit : IsUnit ((stalkClosedPointIso (CommRingCat.of K)).hom.hom z) :=
            isUnit_iff_ne_zero.mpr hne
          have h2 := hunit.map (stalkClosedPointIso (CommRingCat.of K)).inv.hom
          have h3 := ConcreteCategory.congr_hom
            (stalkClosedPointIso (CommRingCat.of K)).hom_inv_id z
          simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id,
            RingHom.id_apply] at h3
          rw [h3] at h2
          exact h2
        exact hmax _ hmem
      have h4 := congrArg (stalkClosedPointIso (CommRingCat.of K)).hom.hom h2
      rw [map_zero] at h4
      rw [hsc, CommRingCat.hom_comp, RingHom.comp_apply]
      exact h4
    have happ : (Scheme.ΓSpecIso (CommRingCat.of K)).hom (hpre ▸ (φ.app U).hom s) =
        e.2.1.hom
          ((Y.left.presheaf.germ U (φ (IsLocalRing.closedPoint K)) hyU).hom s) := by
      rw [hsc]
      simp only [CommRingCat.hom_comp, RingHom.comp_apply]
      rw [← germ_stalkClosedPointIso_hom]
      simp only [CommRingCat.hom_comp, RingHom.comp_apply]
      congr 1
      have key : ∀ (V : (Spec (.of K)).Opens) (hV : φ ⁻¹ᵁ U = V)
          (t : Γ(Spec (.of K), φ ⁻¹ᵁ U)) (h1 : IsLocalRing.closedPoint K ∈ V)
          (h2 : IsLocalRing.closedPoint K ∈ φ ⁻¹ᵁ U),
          (Spec (.of K)).presheaf.germ V (IsLocalRing.closedPoint K) h1 (hV ▸ t) =
            (Spec (.of K)).presheaf.germ (φ ⁻¹ᵁ U) (IsLocalRing.closedPoint K) h2 t := by
        intro V hV t h1 h2
        cases hV
        rfl
      rw [key ⊤ hpre _ _ _]
      have hgg := ConcreteCategory.congr_hom
        (Scheme.Hom.germ_stalkMap φ U (IsLocalRing.closedPoint K) hyU) s
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hgg
      exact hgg.symm
    have ht0 : (φ.app U).hom s = 0 := by
      have h3 : (Scheme.ΓSpecIso (CommRingCat.of K)).hom (hpre ▸ (φ.app U).hom s) = 0 := by
        rw [happ, he20]
      have hT : hpre ▸ (φ.app U).hom s = 0 := by
        have h0 := congrArg (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom h3
        simpa using h0
      have key : ∀ (V : (Spec (.of K)).Opens) (hV : φ ⁻¹ᵁ U = V)
          (t : Γ(Spec (.of K), φ ⁻¹ᵁ U)), hV ▸ t = 0 → t = 0 := by
        intro V hV t ht
        cases hV
        exact ht
      exact key ⊤ hpre _ hT
    exact ht0
  · have hpre : φ ⁻¹ᵁ U = ⊥ := by
      ext q
      constructor
      · intro hq
        have hq2 : q = IsLocalRing.closedPoint K := Subsingleton.elim _ _
        have hqq : φ q = f.left xF := by rw [hq2]; exact hφ
        have hq' : φ q ∈ (U : Set Y.left) := hq
        rw [hqq] at hq'
        exact absurd hq' hfxU
      · intro hq
        simp at hq
    haveI : Subsingleton Γ(Spec (.of K), φ ⁻¹ᵁ U) :=
      hpre.symm ▸ (inferInstance : Subsingleton Γ(Spec (.of K), ⊥))
    exact Subsingleton.elim _ _

end HodgeAtoms

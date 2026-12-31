module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.genus_zero_stable_map
public import HodgeAtoms.Nodes.«def».stack_layer.complex_algebraic_space_realization
import all HodgeAtoms.Nodes.«def».stack_layer.complex_algebraic_space_realization
public import HodgeAtoms.Nodes.«def».stack_layer.coarse_moduli_factor_over
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value.zero.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_immersion_points_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_immersion_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.schemeStackObj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.schemeStackObj.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_scaling_base
import all HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Hironaka.Algebra.RegularSmooth.SmoothAt
import TauCeti.AlgebraicGeometry.ResidueField

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofObj_app_schemeMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.atlas_str_vcomp
import StacksFrontier.AlgebraicGeometry.Spaces.InfiniteFibreContractedPiece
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
set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- Every nonempty Zariski open subset of a locally finite type complex scheme contains
a closed point which is the image of the closed point of `Spec ℂ` under a morphism over
`Spec ℂ`. -/
theorem exists_isClosed_specMap_point_mem_open {W : Scheme.{0}}
    {f : W ⟶ Spec (CommRingCat.of ℂ)} [LocallyOfFiniteType f]
    {U : Set W} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ t ∈ U, IsClosed ({t} : Set W) ∧
      ∃ φ : Spec (CommRingCat.of ℂ) ⟶ W,
        φ (IsLocalRing.closedPoint ℂ) = t ∧ φ ≫ f = 𝟙 _ := by
  haveI : JacobsonSpace W := Stacks.AlgebraicGeometry.jacobsonSpace_of_locallyOfFiniteType_over_field f
  obtain ⟨t, ht, hc⟩ := nonempty_inter_closedPoints hne hU.isLocallyClosed
  letI : LocallyOfFiniteType (Over.mk f).hom := inferInstanceAs (LocallyOfFiniteType f)
  exact ⟨t, ht, hc, exists_specMap_eq_of_isClosed (Over.mk f) t hc⟩

/-- The point of a scheme attached to a field point of its represented stack: the image
of a chosen point of the field scheme under the morphism of the field point. -/
noncomputable def schemeStackPoint {W : Scheme.{0}}
    (ξ : StackPoints (schemeStack W)) : W :=
  StackPoints.liftOn ξ
    (fun a => schemeStackObj a.x (Classical.choice (show Nonempty a.S from by
      rcases a.isSpecOfField with ⟨K, hK, ⟨e⟩⟩
      letI := hK.toField
      exact ⟨e.inv ⟨⊥, Ideal.isPrime_bot⟩⟩)))
    (by
      intro a b hab
      obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp hab
      have hsub : ∀ {Z : Scheme.{0}} (_ : IsSpecOfField Z) (x y : Z), x = y := by
        intro Z hT x y
        obtain ⟨K, hK, ⟨e⟩⟩ := hT
        letI := hK.toField
        have hbot : ∀ p : PrimeSpectrum K, p.asIdeal = ⊥ := by
          intro p
          rcases Ideal.eq_bot_or_top p.asIdeal with h | h
          · exact h
          · exact absurd h p.isPrime.ne_top
        have hxy : e.hom x = e.hom y := by
          apply PrimeSpectrum.ext
          rw [hbot (show PrimeSpectrum K from e.hom x),
            hbot (show PrimeSpectrum K from e.hom y)]
        calc x = e.inv (e.hom x) := by simp
          _ = e.inv (e.hom y) := by rw [hxy]
          _ = y := by simp
      have hmap : ∀ {V V' : Scheme.{0}} (f : V' ⟶ V)
          (x : (schemeStack W).toSchPseudofunctor.obj ⟨op V⟩),
          schemeStackObj
              (((schemeStack W).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) =
            f ≫ schemeStackObj x := by
        intro V V' f x
        obtain ⟨⟨g⟩⟩ := x
        show schemeStackObj (⟨⟨f ≫ g⟩⟩ :
            (schemeStack W).toSchPseudofunctor.obj ⟨op V'⟩) =
          f ≫ schemeStackObj (⟨⟨g⟩⟩ :
            (schemeStack W).toSchPseudofunctor.obj ⟨op V⟩)
        rw [schemeStackObj_mk, schemeStackObj_mk]
      have hmor : i ≫ schemeStackObj a.x = j ≫ schemeStackObj b.x := by
        have h := Cones.schemeStackObj_iso e
        rwa [hmap i a.x, hmap j b.x] at h
      calc (schemeStackObj a.x)
            (Classical.choice (show Nonempty a.S from by
              rcases a.isSpecOfField with ⟨K, hK, ⟨e⟩⟩
              letI := hK.toField
              exact ⟨e.inv ⟨⊥, Ideal.isPrime_bot⟩⟩))
          = (i ≫ schemeStackObj a.x)
              (Classical.choice (show Nonempty L from by
                rcases hL with ⟨K, hK, ⟨e⟩⟩
                letI := hK.toField
                exact ⟨e.inv ⟨⊥, Ideal.isPrime_bot⟩⟩)) :=
            (congrArg _ (hsub a.isSpecOfField _ _)).symm
        _ = (j ≫ schemeStackObj b.x)
              (Classical.choice (show Nonempty L from by
                rcases hL with ⟨K, hK, ⟨e⟩⟩
                letI := hK.toField
                exact ⟨e.inv ⟨⊥, Ideal.isPrime_bot⟩⟩)) := by rw [hmor]
        _ = (schemeStackObj b.x)
            (Classical.choice (show Nonempty b.S from by
              rcases b.isSpecOfField with ⟨K, hK, ⟨e⟩⟩
              letI := hK.toField
              exact ⟨e.inv ⟨⊥, Ideal.isPrime_bot⟩⟩)) :=
            congrArg _ (hsub b.isSpecOfField _ _))

/-- The map on stack points induced by a morphism of stacks in groupoids is continuous
for the finest topologies making scheme points continuous. -/
theorem Stack.stackPointsMap_continuous {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) :
    @Continuous _ _ (StackPoints.instTopologicalSpace X)
      (StackPoints.instTopologicalSpace Y) (stackPointsMap φ) := by
  refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun p => ?_
  rw [continuous_coinduced_dom]
  have hcomp : ∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) X) (s : U),
      stackPointsMap φ (StackPoints.ofScheme p s) =
        StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp p φ) s := by
    intro U p s
    rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj,
      stackPointsMap_ofObj_eq]
    rfl
  have hfun : stackPointsMap φ ∘ StackPoints.ofScheme p =
      StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp p φ) :=
    funext (hcomp U p)
  rw [hfun]
  exact continuous_iSup_rng (i := U)
    (continuous_iSup_rng (i := Pseudofunctor.StrongTrans.vcomp p φ)
      continuous_coinduced_rng)

/-- The complex point of the coarse space of a fixed component attached to a complex
point of the component stack, by the coarse moduli map. -/
noncomputable def coarseRealizationPointOfObject (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T) [ModObj (T).X Y.over] [IsFiltered (TorusReparametrizations T)] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (R : ReparametrizedHomotopyFixedData (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).stack (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).action)
    {c : ConnectedComponents (StackPoints R.stackOver.X)}
    (I : FixedComponentLocalizationInclusion (stableMapEquivariantChowStack Y T hT n β (𝟙 T)) R.toOriginalOver c)
    {U : Over (AlgSpace.ofScheme.obj S)}
    (π : StackOver.Hom (trivialEquivariantDMStack I.stack I.isDM 1).toStackOver (StackOver.ofAlgSpace U))
    (hc : coarseModuliSpaceDMStack (trivialEquivariantDMStack I.stack I.isDM 1).toStackOver I.isDM.1 I.isDM.2.1 I.isDM.2.2 U.left π.left)
    (z : (OnBase I.stack).X.toSchPseudofunctor.obj ⟨op S⟩)
    (hz : SliceExtension.g z = 𝟙 S) :
    complexAlgebraicSpaceRealization.obj U := by
  unfold complexAlgebraicSpaceRealization
  exact ⟨pt (U.left.obj) ((π.left.app ⟨op S⟩).toFunctor.obj z), by
    have hobj := congrArg (fun φ : (OnBase I.stack).X.toSchPseudofunctor ⟶
        (schemeStack S).toSchPseudofunctor => (φ.app ⟨op S⟩).toFunctor.obj z)
      (Over.w π)
    have h2 : U.hom.hom.app (op S)
        (pt (U.left.obj) ((π.left.app ⟨op S⟩).toFunctor.obj z)) =
        SliceExtension.g z :=
      congrArg (fun o => o.down.as) hobj
    rw [hz] at h2
    exact h2⟩

/-- The marked evaluation of a complex point of a fixed component stack is the coarse
evaluation of its coarse point, at every marking. -/
theorem evaluation_coarseRealizationPointOfObject (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T) [ModObj (T).X Y.over] [IsFiltered (TorusReparametrizations T)] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (R : ReparametrizedHomotopyFixedData (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).stack (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).action)
    {c : ConnectedComponents (StackPoints R.stackOver.X)}
    (I : FixedComponentLocalizationInclusion (stableMapEquivariantChowStack Y T hT n β (𝟙 T)) R.toOriginalOver c)
    {U : Over (AlgSpace.ofScheme.obj S)}
    (π : StackOver.Hom (trivialEquivariantDMStack I.stack I.isDM 1).toStackOver (StackOver.ofAlgSpace U))
    (hc : coarseModuliSpaceDMStack (trivialEquivariantDMStack I.stack I.isDM 1).toStackOver I.isDM.1 I.isDM.2.1 I.isDM.2.2 U.left π.left)
    (z : (OnBase I.stack).X.toSchPseudofunctor.obj ⟨op S⟩)
    (hz : SliceExtension.g z = 𝟙 S) (i : Fin n) :
    pt (yoneda.obj Y.scheme)
      (((stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i).left.app ⟨op S⟩).toFunctor.obj
        (((@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component R.toOriginalOver).left.app ⟨op S⟩).toFunctor.obj z)) =
    ((fun j : Fin n =>
      let mark := (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) j))
      let f := (coarseModuliFactorOver I.isDM π hc
        (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component mark)).val
      (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)).symm.toContinuousMap.comp
        (complexAlgebraicSpaceRealization.map f).hom) i
      (coarseRealizationPointOfObject Y hT n β R I π hc z hz)).left := by
  let u := coarseRealizationPointOfObject Y hT n β R I π hc z hz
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
  exact hα.symm.trans he_i

/-- Complex points of a fixed component stack meet every nonempty open subset of its
point space. -/
theorem exists_ofObj_mem_open_of_isOpen (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T) [ModObj (T).X Y.over] [IsFiltered (TorusReparametrizations T)] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (R : ReparametrizedHomotopyFixedData (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).stack (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).action)
    {c : ConnectedComponents (StackPoints R.stackOver.X)}
    (I : FixedComponentLocalizationInclusion (stableMapEquivariantChowStack Y T hT n β (𝟙 T)) R.toOriginalOver c)
    {O : Set (StackPoints (OnBase I.stack).X)} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ z : (OnBase I.stack).X.toSchPseudofunctor.obj ⟨op S⟩,
      SliceExtension.g z = 𝟙 S ∧
        StackPoints.ofObj z (IsLocalRing.closedPoint ℂ) ∈ O := by
  let X := OnBase I.stack
  obtain ⟨-, A, -, ht⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff X).mp I.isDM.2.2
  obtain ⟨hcont, -, hsurj⟩ := points_atlas_and_space_agreement.2 (X := X.X) A
  change Continuous (StackPoints.ofScheme A.map) at hcont
  change Function.Surjective (StackPoints.ofScheme A.map) at hsurj
  obtain ⟨p, hp⟩ := hne
  obtain ⟨a, ha⟩ := hsurj p
  obtain ⟨t, htO, -, φ, hφ, hbase⟩ := exists_isClosed_specMap_point_mem_open
    (f := X.atlasStr A) (U := StackPoints.ofScheme A.map ⁻¹' O)
    (hO.preimage hcont) ⟨a, show StackPoints.ofScheme A.map a ∈ O from ha.symm ▸ hp⟩
  refine ⟨(A.map.app ⟨op S⟩).toFunctor.obj ⟨⟨φ⟩⟩, ?_, ?_⟩
  · have h := congrArg (fun r : StackInGroupoids.Hom (schemeStack A.U) (schemeStack S) =>
      pt (yoneda.obj S) ((r.app ⟨op S⟩).toFunctor.obj ⟨⟨φ⟩⟩))
      (vcomp_eq_schemeStackMap_atlasStr (B := X) A)
    exact h.trans hbase
  · rw [StackPoints.ofObj_app_schemeMap, hφ]
    exact htO

/-- The coarse space of a fixed component is nonempty. -/
theorem isStableMapFixedComponentValue_nonempty_coarse (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T) [ModObj (T).X Y.over] [IsFiltered (TorusReparametrizations T)] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (R : ReparametrizedHomotopyFixedData (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).stack (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).action)
    {c : ConnectedComponents (StackPoints R.stackOver.X)}
    (I : FixedComponentLocalizationInclusion (stableMapEquivariantChowStack Y T hT n β (𝟙 T)) R.toOriginalOver c)
    {U : Over (AlgSpace.ofScheme.obj S)}
    (π : StackOver.Hom (trivialEquivariantDMStack I.stack I.isDM 1).toStackOver (StackOver.ofAlgSpace U))
    (hc : coarseModuliSpaceDMStack (trivialEquivariantDMStack I.stack I.isDM 1).toStackOver I.isDM.1 I.isDM.2.1 I.isDM.2.2 U.left π.left) :
    Nonempty (complexAlgebraicSpaceRealization.obj U) := by
  obtain ⟨eta, heta⟩ := ConnectedComponents.surjective_coe c
  have hrange := isStackConnectedComponentInclusion_range_eq I.isComponent
  have hmem : eta ∈ Set.range (stackPointsMap I.component.left) := by
    rw [hrange]
    exact heta
  obtain ⟨ξ, -⟩ := hmem
  obtain ⟨z, hz, -⟩ := exists_ofObj_mem_open_of_isOpen Y hT n β R I isOpen_univ ⟨ξ, Set.mem_univ ξ⟩
  exact ⟨coarseRealizationPointOfObject Y hT n β R I π hc z hz⟩

theorem schemeStackPoint_ofObj {W V : Scheme.{0}}
    (a : (schemeStack W).toSchPseudofunctor.obj ⟨op V⟩) (v : V) :
    schemeStackPoint (StackPoints.ofObj a v) = (show V ⟶ W from pt (yoneda.obj W) a) v := by
  obtain ⟨⟨f⟩⟩ := a
  unfold schemeStackPoint StackPoints.liftOn
  let t := Classical.choice (show Nonempty (Spec (V.residueField v)) from
    ⟨⟨⊥, Ideal.isPrime_bot⟩⟩)
  change schemeStackObj (W := W) (⟨⟨V.fromSpecResidueField v ≫ f⟩⟩ :
    (schemeStack W).toSchPseudofunctor.obj ⟨op (Spec (V.residueField v))⟩) t = (show V ⟶ W from f) v
  rw [schemeStackObj_mk, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]

theorem schemeStackPoint_continuous {W : Scheme.{0}} :
    Continuous (schemeStackPoint (W := W)) := by
  refine continuous_iSup_dom.2 fun V => continuous_iSup_dom.2 fun p => ?_
  rw [continuous_coinduced_dom]
  rw [show schemeStackPoint ∘ StackPoints.ofScheme p =
    ⇑(show V ⟶ W from pt (yoneda.obj W) ((p.app ⟨op V⟩).toFunctor.obj ⟨⟨𝟙 V⟩⟩)) from by
      funext v
      rw [Function.comp_apply, StackPoints.ofScheme_eq_ofObj, schemeStackPoint_ofObj]]
  exact Scheme.Hom.continuous _

theorem fixedComponent_preconnected {F X : StackInGroupoids.{0}}
    {i : StackInGroupoids.Hom F X} {c : ConnectedComponents (StackPoints X)}
    (h : IsStackConnectedComponentInclusion i c) :
    IsPreconnected (Set.univ : Set (StackPoints F)) := by
  have he := stackPointsMap_isEmbedding_of_isClosedImmersion i
    (isStackConnectedComponentInclusion_isClosedImmersion h)
  change @Topology.IsEmbedding (StackPoints F) (StackPoints X) _ _ (stackPointsMap i) at he
  apply he.isInducing.isPreconnected_image.mp
  rw [Set.image_univ, isStackConnectedComponentInclusion_range_eq h]
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [show {x : StackPoints X | ConnectedComponents.mk x = (p : ConnectedComponents _)} =
    connectedComponent p from Set.ext (fun _ => ConnectedComponents.coe_eq_coe')]
  exact isPreconnected_connectedComponent

theorem ComplexPoint_mem_closedRange {F Y : Over S} (i : F ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion i.left] (a : ComplexPoint Y) :
    a.left (IsLocalRing.closedPoint ℂ) ∈ Set.range i.left ↔ ∃ q, Point.map i q = a := by
  constructor
  · intro ha
    obtain ⟨ψ, hψ⟩ := factor_through_closedImmersion_of_mem_range i a.left _ rfl ha
    have hh : ψ ≫ F.hom = 𝟙 S := by
      rw [← Over.w i, ← Category.assoc, hψ]
      exact Over.w a
    exact ⟨Over.homMk ψ hh, Over.OverMorphism.ext hψ⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q.left (IsLocalRing.closedPoint ℂ), rfl⟩

theorem closedRange_of_complex_disjoint {F₁ F₂ Y : Over S} [LocallyOfFiniteType Y.hom]
    (i₁ : F₁ ⟶ Y) (i₂ : F₂ ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion i₁.left] [AlgebraicGeometry.IsClosedImmersion i₂.left]
    (hd : ∀ q₁ q₂, Point.map i₁ q₁ ≠ Point.map i₂ q₂) :
    Disjoint (Set.range i₁.left) (Set.range i₂.left) := by
  haveI : JacobsonSpace Y.left :=
    Stacks.AlgebraicGeometry.jacobsonSpace_of_locallyOfFiniteType_over_field Y.hom
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨t, ⟨ht, ht'⟩, hc⟩ := nonempty_inter_closedPoints
    (Z := Set.range i₁.left ∩ Set.range i₂.left) ⟨x, hx, hx'⟩
    (i₁.left.isClosedEmbedding.isClosed_range.inter
      i₂.left.isClosedEmbedding.isClosed_range).isLocallyClosed
  obtain ⟨φ, rfl, hφ⟩ := exists_specMap_eq_of_isClosed Y t hc
  let a : ComplexPoint Y := Over.homMk φ hφ
  obtain ⟨q₁, h₁⟩ := (ComplexPoint_mem_closedRange i₁ a).mp ht
  obtain ⟨q₂, h₂⟩ := (ComplexPoint_mem_closedRange i₂ a).mp ht'
  exact hd q₁ q₂ (h₁.trans h₂.symm)

/-- The coarse evaluations of a fixed component are not separated by two disjoint
closed subschemes of the target: at every marking, the evaluations lie in one side. -/
theorem isStableMapFixedComponentValue_nonsep (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T) [ModObj (T).X Y.over] [IsFiltered (TorusReparametrizations T)] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (R : ReparametrizedHomotopyFixedData (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).stack (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).action)
    {c : ConnectedComponents (StackPoints R.stackOver.X)}
    (I : FixedComponentLocalizationInclusion (stableMapEquivariantChowStack Y T hT n β (𝟙 T)) R.toOriginalOver c)
    {U : Over (AlgSpace.ofScheme.obj S)}
    (π : StackOver.Hom (trivialEquivariantDMStack I.stack I.isDM 1).toStackOver (StackOver.ofAlgSpace U))
    (hc : coarseModuliSpaceDMStack (trivialEquivariantDMStack I.stack I.isDM 1).toStackOver I.isDM.1 I.isDM.2.1 I.isDM.2.2 U.left π.left)
    (ev : Fin n → C(complexAlgebraicSpaceRealization.obj U, ComplexPoint Y.over))
    (hev : ∀ (i : Fin n) (z : (OnBase I.stack).X.toSchPseudofunctor.obj ⟨op S⟩)
        (hz : SliceExtension.g z = 𝟙 S),
      pt (yoneda.obj Y.scheme)
        (((stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i).left.app ⟨op S⟩).toFunctor.obj
          (((@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component R.toOriginalOver).left.app ⟨op S⟩).toFunctor.obj z)) =
      (ev i (coarseRealizationPointOfObject Y hT n β R I π hc z hz)).left) :
    ∀ i, ∀ (F₁ F₂ : Over S) (i₁ : F₁ ⟶ Y.over) (i₂ : F₂ ⟶ Y.over)
          [IsClosedImmersion i₁.left] [IsClosedImmersion i₂.left],
          (∀ q₁ q₂, Point.map i₁ q₁ ≠ Point.map i₂ q₂) →
          (∀ u, (∃ q, Point.map i₁ q = ev i u) ∨ ∃ q, Point.map i₂ q = ev i u) →
          (∀ u, ∃ q, Point.map i₁ q = ev i u) ∨ ∀ u, ∃ q, Point.map i₂ q = ev i u := by
  intro i F₁ F₂ i₁ i₂ _ _ hd hcover
  let X := OnBase I.stack
  let g := (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
    I.component R.toOriginalOver).left.vcomp (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i).left
  let f : StackPoints X.X → Y.scheme := schemeStackPoint ∘ stackPointsMap g
  have hcont : Continuous f := schemeStackPoint_continuous.comp (Stack.stackPointsMap_continuous g)
  have hf : ∀ (z : X.X.toSchPseudofunctor.obj ⟨op S⟩) (hz : SliceExtension.g z = 𝟙 S),
      f (StackPoints.ofObj z (IsLocalRing.closedPoint ℂ)) =
        (ev i (coarseRealizationPointOfObject Y hT n β R I π hc z hz)).left
          (IsLocalRing.closedPoint ℂ) := by
    intro z hz
    unfold f
    rw [Function.comp_apply, stackPointsMap_ofObj_eq, schemeStackPoint_ofObj]
    exact congrArg (fun q : S ⟶ Y.scheme => q (IsLocalRing.closedPoint ℂ)) (hev i z hz)
  have hu : ∀ u, (ev i u).left (IsLocalRing.closedPoint ℂ) ∈ Set.range f := by
    intro u
    obtain ⟨z, hzπ⟩ := hc.2.exists_obj ℂ u.val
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
    have hzu : coarseRealizationPointOfObject Y hT n β R I π hc z hgz = u :=
      Subtype.ext hzπ
    exact ⟨_, (hf z hgz).trans (congrArg
      (fun t => (ev i t).left (IsLocalRing.closedPoint ℂ)) hzu)⟩
  have h₁ := i₁.left.isClosedEmbedding.isClosed_range
  have h₂ := i₂.left.isClosedEmbedding.isClosed_range
  have him : Set.range f ⊆ Set.range i₁.left ∪ Set.range i₂.left := by
    rintro _ ⟨p, rfl⟩
    by_contra hn
    obtain ⟨z, hz, ho⟩ := exists_ofObj_mem_open_of_isOpen Y hT n β R I
      ((h₁.union h₂).isOpen_compl.preimage hcont) ⟨p, hn⟩
    apply ho
    change f _ ∈ _
    rw [hf z hz]
    exact (hcover (coarseRealizationPointOfObject Y hT n β R I π hc z hz)).imp
      (ComplexPoint_mem_closedRange i₁ _).mpr (ComplexPoint_mem_closedRange i₂ _).mpr
  have hconn : _root_.IsPreconnected (Set.range f) := by
    rw [← Set.image_univ]
    exact (fixedComponent_preconnected I.isComponent).image f hcont.continuousOn
  have hd' := closedRange_of_complex_disjoint i₁ i₂ hd
  classical
  by_contra! hn
  obtain ⟨⟨u, hu₁⟩, ⟨v, hv₂⟩⟩ := hn
  have hu₂ := (hcover u).resolve_left (fun ⟨q, hq⟩ => hu₁ q hq)
  have hv₁ := (hcover v).resolve_right (fun ⟨q, hq⟩ => hv₂ q hq)
  obtain ⟨t, -, ht, ht'⟩ := isPreconnected_closed_iff.mp hconn _ _ h₁ h₂ him
    ⟨_, hu v, (ComplexPoint_mem_closedRange i₁ _).mpr hv₁⟩
    ⟨_, hu u, (ComplexPoint_mem_closedRange i₂ _).mpr hu₂⟩
  exact Set.disjoint_left.mp hd' ht ht'

end HodgeAtoms

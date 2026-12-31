module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.bicategorical_colimit
public import HodgeAtoms.Nodes.«def».stack_layer.bicategorical_discrete_cocone
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.bicategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
public import Hironaka.AnalyticSpace.KSpace
public import TauCeti.AlgebraicGeometry.Morphisms.Separated

import Mathlib.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.stable_degree_property.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.descended_degree_open.api
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open.api.coe
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.smoothing_target.fibre_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.postcomp_iff

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open HodgeAtoms.Nodes.def.stack_layer.slice_extension (sliceExtension)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- Postcomposition by a closed inclusion preserves stability and pushes the fixed homology degree of a marked map forward to the ambient target. -/
@[blueprint "HodgeAtoms.markedMapTargetHom_degree_closed"]
theorem markedMapTargetHom_degree_closed
    {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) [Smooth sY] [IsProjective sY]
    (V : SmoothProjectiveComplexVariety) (i : V.over ⟶ Over.mk sY)
    [IsClosedImmersion i.left] (n : ℕ)
    (b : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over))
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (Over.mk sY)))
    (hb : (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 2).obj
      (AddCommGrpCat.of ℤ)).map (TopCat.ofHom (Point.continuousMap i))).hom b = β)
    (postcomp : (markedMapSlicePseudofunctor V.structureMap n).StrongTrans (markedMapSlicePseudofunctor sY n)) :
    let Base := Spec (CommRingCat.of ℂ)
    (∀ T : LocallyDiscrete (Over Base)ᵒᵖ,
      let g := T.as.unop.hom
      let incT : pullback V.structureMap g ⟶ pullback sY g :=
        pullback.map V.structureMap g sY g i.left (𝟙 _) (𝟙 Base)
          (by rw [Category.comp_id]; exact i.w.symm)
          (by rw [Category.comp_id, Category.id_comp])
      (postcomp.app T).toFunctor ⋙ 
          Core.inclusion _ ⋙ ObjectProperty.ι _ =
         Core.inclusion _ ⋙ ObjectProperty.ι _ ⋙
          PrestableMap.postcompFunctor incT
            (by
              dsimp only [incT, g]
              rw [pullback.map, pullback.lift_snd, Category.comp_id])) →
    ∀ {T} {M : (markedMapSlicePseudofunctor V.structureMap n).obj T},
      (degreeStableMapProperty V n b).prop T M →
      (markedStableMapDegreeObjectProperty sY n β).prop T ((postcomp.app T).toFunctor.obj M) := by
  intro Base hcomp T M hM
  have mkNatIso :
      ∀ {A B : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (a : A ⟶ B)
        (x : (markedMapSlicePseudofunctor V.structureMap n).obj A),
        (postcomp.app B).toFunctor.obj
            (((markedMapSlicePseudofunctor V.structureMap n).map a).toFunctor.obj x) ≅
          ((markedMapSlicePseudofunctor sY n).map a).toFunctor.obj
            ((postcomp.app A).toFunctor.obj x) := fun a x =>
    { hom := (postcomp.naturality a).hom.toNatTrans.app x
      inv := (postcomp.naturality a).inv.toNatTrans.app x
      hom_inv_id := by
        have h := congrArg (fun η => η.toNatTrans.app x) (postcomp.naturality a).hom_inv_id
        rw [Cat.Hom.toNatTrans_comp, Cat.Hom.toNatTrans_id] at h
        exact h
      inv_hom_id := by
        have h := congrArg (fun η => η.toNatTrans.app x) (postcomp.naturality a).inv_hom_id
        rw [Cat.Hom.toNatTrans_comp, Cat.Hom.toNatTrans_id] at h
        exact h }
  have hopen_le :
      ∀ (B : Over (Spec (.of ℂ))) [LocallyOfFiniteType B.hom]
        (η : (markedMapSlicePseudofunctor V.structureMap n).obj (LocallyDiscrete.mk (op B))),
        finiteTypeHomologicalDegreeOpen V.scheme V.structureMap n B η b ≤
          finiteTypeHomologicalDegreeOpen Y sY n B
            ((postcomp.app (LocallyDiscrete.mk (op B))).toFunctor.obj η) β := by
    intro B _ η
    let η' : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op B)) :=
      (postcomp.app (LocallyDiscrete.mk (op B))).toFunctor.obj η
    change (finiteTypeHomologicalDegreeOpen V.scheme V.structureMap n B η b : Set B.left) ⊆
      (finiteTypeHomologicalDegreeOpen Y sY n B η' β : Set B.left)
    rw [coe_finiteTypeHomologicalDegreeOpen, coe_finiteTypeHomologicalDegreeOpen]
    intro t ht
    rw [Stack.mem_markedMapDegreeLocus_iff] at ht ⊢
    obtain ⟨Z, hZcomp, htZ, hZdeg⟩ := ht
    refine ⟨Z, hZcomp, htZ, fun s hs => ?_⟩
    let P : Over (Spec (.of ℂ)) := Over.mk (𝟙 (Spec (.of ℂ)))
    let TP : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ := LocallyDiscrete.mk (op P)
    let η_s : (markedMapSlicePseudofunctor V.structureMap n).obj TP :=
      ((markedMapSlicePseudofunctor V.structureMap n).map s.op.toLoc).toFunctor.obj η
    have hnat_deg :
        markedMapFibreDegree Y sY n
            (((markedMapSlicePseudofunctor sY n).map s.op.toLoc).toFunctor.obj η') =
          markedMapFibreDegree Y sY n ((postcomp.app TP).toFunctor.obj η_s) :=
      (markedMapFibreDegree_eq_of_iso Y sY n (mkNatIso s.op.toLoc η)).symm
    let θ : pullback V.structureMap (𝟙 (Spec (.of ℂ))) ⟶
        pullback sY (𝟙 (Spec (.of ℂ))) :=
      pullback.map V.structureMap (𝟙 (Spec (.of ℂ))) sY (𝟙 (Spec (.of ℂ)))
        i.left (𝟙 _) (𝟙 (Spec (.of ℂ)))
        (by rw [Category.comp_id]; exact i.w.symm)
        rfl
    have hθ : θ ≫ pullback.snd sY (𝟙 (Spec (.of ℂ))) =
        pullback.snd V.structureMap (𝟙 (Spec (.of ℂ))) := by
      dsimp only [θ]
      rw [pullback.map, pullback.lift_snd, Category.comp_id]
    have hθfst : θ ≫ pullback.fst sY (𝟙 (Spec (.of ℂ))) =
        pullback.fst V.structureMap (𝟙 (Spec (.of ℂ))) ≫ i.left := by
      dsimp only [θ]
      rw [pullback.map, pullback.lift_fst]
    have hobjP :
        ((postcomp.app TP).toFunctor.obj η_s).of.obj =
          (PrestableMap.postcompFunctor (n := n) θ hθ).obj η_s.of.obj :=
      congrArg (fun F => F.obj η_s) (hcomp TP)
    have heqP :
        (postcomp.app TP).toFunctor.obj η_s =
          (⟨⟨(PrestableMap.postcompFunctor (n := n) θ hθ).obj η_s.of.obj,
            η_s.of.property⟩⟩ : Stack.MarkedMapObject sY (𝟙 (Spec (.of ℂ))) n) := by
      cases h : (postcomp.app TP).toFunctor.obj η_s with
      | mk x =>
        cases x with
        | mk F hF =>
          have hF' : F = (PrestableMap.postcompFunctor (n := n) θ hθ).obj η_s.of.obj := by
            simpa [h] using hobjP
          subst hF'
          rfl
    have hpost_deg :
        markedMapFibreDegree Y sY n ((postcomp.app TP).toFunctor.obj η_s) =
          IntegralKronecker.integralHomologyMap 2
            (complexAnalytification.map
              (Over.homMk i.left i.w : Over.mk V.structureMap ⟶ Over.mk sY))
            (markedMapFibreDegree V.scheme V.structureMap n η_s) := by
      rw [heqP]
      exact markedMapFibreDegree_postcomp_hom V.structureMap sY i.left i.w θ hθ hθfst n η_s
    have hi : (Over.homMk i.left i.w : Over.mk V.structureMap ⟶ Over.mk sY) = i := by
      apply Over.OverMorphism.ext
      rfl
    rw [hnat_deg, hpost_deg, hi, IntegralKronecker.integralHomologyMap_def, hZdeg s hs]
    exact hb
  rw [markedStableMapDegreeObjectProperty_prop_iff]
  refine ⟨?_, ?_⟩
  · have hdegV : markedMapDescendedDegreeOpen V.structureMap n T.as.unop M b = ⊤ :=
      degreeStableMapProperty_degree hM
    show markedMapDescendedDegreeOpen sY n T.as.unop ((postcomp.app T).toFunctor.obj M) β = ⊤
    rw [eq_top_iff, ← hdegV, markedMapDescendedDegreeOpen_def, markedMapDescendedDegreeOpen_def]
    refine iSup₂_le fun U hU => iSup_le fun m => ?_
    let U₀ := Over.mk (U.ι ≫ T.as.unop.hom)
    let iU : U₀ ⟶ T.as.unop := Over.homMk U.ι rfl
    let eta' : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op m.T)) :=
      (postcomp.app (LocallyDiscrete.mk (op m.T))).toFunctor.obj m.eta
    have hnat_m :
        ((markedMapSlicePseudofunctor sY n).map m.phi.op.toLoc).toFunctor.obj eta' ≅
          (postcomp.app (LocallyDiscrete.mk (op U₀))).toFunctor.obj
            (((markedMapSlicePseudofunctor V.structureMap n).map m.phi.op.toLoc).toFunctor.obj
              m.eta) :=
      (mkNatIso m.phi.op.toLoc m.eta).symm
    have hnat_i :
        (postcomp.app (LocallyDiscrete.mk (op U₀))).toFunctor.obj
            (((markedMapSlicePseudofunctor V.structureMap n).map iU.op.toLoc).toFunctor.obj M) ≅
          ((markedMapSlicePseudofunctor sY n).map iU.op.toLoc).toFunctor.obj
            ((postcomp.app T).toFunctor.obj M) :=
      mkNatIso iU.op.toLoc M
    let htheta' :
        ((markedMapSlicePseudofunctor sY n).map m.phi.op.toLoc).toFunctor.obj eta' ≅
          ((markedMapSlicePseudofunctor sY n).map iU.op.toLoc).toFunctor.obj
            ((postcomp.app T).toFunctor.obj M) :=
      hnat_m ≪≫
        Functor.mapIso (postcomp.app (LocallyDiscrete.mk (op U₀))).toFunctor m.theta ≪≫
        hnat_i
    let m' : FiniteTypeModelData sY n U₀
        (((markedMapSlicePseudofunctor sY n).map iU.op.toLoc).toFunctor.obj
          ((postcomp.app T).toFunctor.obj M)) :=
      { T := m.T
        finiteType := m.finiteType
        eta := eta'
        phi := m.phi
        theta := htheta' }
    have hopen :
        letI := m.finiteType.1
        finiteTypeHomologicalDegreeOpen V.scheme V.structureMap n m.T m.eta b ≤
          finiteTypeHomologicalDegreeOpen Y sY n m'.T m'.eta β := by
      have : LocallyOfFiniteType m.T.hom := m.finiteType.1
      exact hopen_le m.T m.eta
    have hmono :
        letI := m.finiteType.1
        U.ι ''ᵁ (m.phi.left ⁻¹ᵁ finiteTypeHomologicalDegreeOpen V.scheme V.structureMap n m.T m.eta b) ≤
          U.ι ''ᵁ (m'.phi.left ⁻¹ᵁ finiteTypeHomologicalDegreeOpen Y sY n m'.T m'.eta β) := by
      have : LocallyOfFiniteType m.T.hom := m.finiteType.1
      exact Scheme.Hom.image_mono U.ι (Scheme.Hom.preimage_mono m.phi.left hopen)
    exact le_trans hmono (le_iSup₂_of_le U hU (le_iSup_of_le m' le_rfl))
  · have hstabV : (stableMapObjectProperty V.structureMap n).prop T M :=
      degreeStableMapProperty_stable hM
    rw [stableMapObjectProperty_prop_iff] at hstabV ⊢
    let g := T.as.unop.hom
    let incT : pullback V.structureMap g ⟶ pullback sY g :=
      pullback.map V.structureMap g sY g i.left (𝟙 _) (𝟙 (Spec (.of ℂ)))
        (by rw [Category.comp_id]; exact i.w.symm)
        (by rw [Category.comp_id, Category.id_comp])
    have hincT_snd : incT ≫ pullback.snd sY g = pullback.snd V.structureMap g := by
      dsimp only [incT, g]
      rw [pullback.map, pullback.lift_snd, Category.comp_id]
    have hincT_fst : incT ≫ pullback.fst sY g = pullback.fst V.structureMap g ≫ i.left := by
      dsimp only [incT, g]
      rw [pullback.map, pullback.lift_fst]
    have hobjT :
        ((postcomp.app T).toFunctor.obj M).of.obj =
          M.of.obj.postcomp incT hincT_snd :=
      congrArg (fun F => F.obj M) (hcomp T)
    have hpb_right : IsPullback (pullback.snd sY g) (pullback.fst sY g) g sY :=
      (IsPullback.of_hasPullback sY g).flip
    have hiw : i.left ≫ sY = V.structureMap := i.w
    have hpb_outer :
        IsPullback (incT ≫ pullback.snd sY g) (pullback.fst V.structureMap g) g (i.left ≫ sY) := by
      rw [hincT_snd, hiw]
      exact (IsPullback.of_hasPullback V.structureMap g).flip
    have hpb_left :
        IsPullback incT (pullback.fst V.structureMap g) (pullback.fst sY g) i.left :=
      (IsPullback.paste_horiz_iff hpb_right hincT_fst).mp hpb_outer
    have : IsClosedImmersion incT :=
      MorphismProperty.of_isPullback (P := @IsClosedImmersion) hpb_left.flip inferInstance
    have : IsPreimmersion incT := inferInstance
    rw [hobjT]
    exact (isStableMap_postcomp_iff M.of.obj incT hincT_snd).mpr hstabV

/-- Postcomposition by a clopen inclusion preserves stability and pushes the fixed homology degree of a marked map forward to the ambient target. -/
theorem markedMapTargetHom_degree
    {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) [Smooth sY] [IsProjective sY]
    (V : SmoothProjectiveComplexVariety) (i : V.over ⟶ Over.mk sY)
    [IsOpenImmersion i.left] [IsClosedImmersion i.left] (n : ℕ)
    (b : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over))
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (Over.mk sY)))
    (hb : (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 2).obj
      (AddCommGrpCat.of ℤ)).map (TopCat.ofHom (Point.continuousMap i))).hom b = β)
    (postcomp : (markedMapSlicePseudofunctor V.structureMap n).StrongTrans (markedMapSlicePseudofunctor sY n)) :
    let Base := Spec (CommRingCat.of ℂ)
    (∀ T : LocallyDiscrete (Over Base)ᵒᵖ,
      let g := T.as.unop.hom
      let incT : pullback V.structureMap g ⟶ pullback sY g :=
        pullback.map V.structureMap g sY g i.left (𝟙 _) (𝟙 Base)
          (by rw [Category.comp_id]; exact i.w.symm)
          (by rw [Category.comp_id, Category.id_comp])
      (postcomp.app T).toFunctor ⋙ 
          Core.inclusion _ ⋙ ObjectProperty.ι _ =
         Core.inclusion _ ⋙ ObjectProperty.ι _ ⋙
          PrestableMap.postcompFunctor incT
            (by
              dsimp only [incT, g]
              rw [pullback.map, pullback.lift_snd, Category.comp_id])) →
    ∀ {T} {M : (markedMapSlicePseudofunctor V.structureMap n).obj T},
      (degreeStableMapProperty V n b).prop T M →
      (markedStableMapDegreeObjectProperty sY n β).prop T ((postcomp.app T).toFunctor.obj M) := by
  exact markedMapTargetHom_degree_closed sY V i n b β hb postcomp

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.stack_over_of_slice_representable_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.standard_three_point_projective_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.smooth_three_point_constant_map_stable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.constant_marked_map_homological_degree_zero
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
import Mathlib.Topology.List

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "Cell(" X "," Z ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor X) (G := StackInGroupoids.toSchPseudofunctor Z)) f g

/-- Existence of the constant morphism with the family description on T-points: the image of
`y : T → Y` is the stable degree-zero family `P^1_T` with markings `0,1,∞` and map `y`. -/
@[blueprint "degree_zero_three_point_constant_family_family"]
theorem degreeZero_threePoint_constantFamily_family (Y : SmoothProjectiveComplexVariety) :
    let S := Spec (CommRingCat.of ℂ)
    let YStack : StackOver S := schemeOverStack Y.over
    let M₃ := stableMapDMRealization Y 3 0
    let Yn₃ := schemePower Y.over 3
    let Yn₃Stack : StackOver S := schemeOverStack Yn₃
    let diagonal := schemePowerLift Y.over 3 (fun _ => 𝟙 Y.over)
    let diagonalStack : StackOver.Hom YStack Yn₃Stack :=
      StackOver.Hom.mk' (schemeStackMap diagonal.left) (fun _ _ => by
        change _ ≫ diagonal.left ≫ Yn₃.hom = _ ≫ Y.over.hom
        rw [Over.w diagonal])
    let line := ProjectiveSpace.toBase (Fin 2) S
    let coordinates : Fin 3 → Fin 2 → ℂ := ![![1, 0], ![1, 1], ![0, 1]]
    let marks : Fin 3 → (S ⟶ ProjectiveSpace (Fin 2) S) := fun i =>
      ComplexProjectiveSpace.vectorToProjectiveSpace (n := 1) (coordinates i) (by
        intro h
        fin_cases i <;> first
        | simpa [coordinates] using congrFun h (0 : Fin 2)
        | simpa [coordinates] using congrFun h (1 : Fin 2))
    letI := degreeStableMapProperty_isClosed Y 3 0
    let threePointFamilies := (degreeStableMapProperty Y 3 0).fullsubcategory
    ∃ constant : StackOver.Hom YStack M₃,
      ∀ (T : Over S) (y : T ⟶ Y.over),
        let yPoint : YStack.X.toSchPseudofunctor.obj ⟨op T.left⟩ := ⟨⟨y.left⟩⟩
        let image := ((constant.left.app ⟨op T.left⟩).toFunctor.obj yPoint)
        ∃ ξ : threePointFamilies.obj ⟨op (Over.mk T.hom)⟩,
          (inclFibre (F := threePointFamilies) T.left T.hom).obj ξ = image ∧
          let family := ξ.obj.of.obj
          ∃ e : family.curve.total ≅ pullback line T.hom,
            e.hom ≫ pullback.snd line T.hom = family.curve.toBase ∧
            (∀ i, family.curve.marking i ≫ e.hom ≫ pullback.fst line T.hom = T.hom ≫ marks i) ∧
            family.map ≫ pullback.fst Y.structureMap T.hom =
              e.hom ≫ pullback.snd line T.hom ≫ y.left := by
  intro S YStack M₃ Yn₃ Yn₃Stack diagonal diagonalStack line coordinates marks
    threePointFamilies
  have hUniversal :
      ∃ ξ : threePointFamilies.obj ⟨op Y.over⟩,
        ∃ e : ξ.obj.of.obj.curve.total ≅ pullback line Y.structureMap,
          e.hom ≫ pullback.snd line Y.structureMap = ξ.obj.of.obj.curve.toBase ∧
          (∀ i, ξ.obj.of.obj.curve.marking i ≫ e.hom ≫ pullback.fst line Y.structureMap =
            Y.structureMap ≫ marks i) ∧
          ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap Y.structureMap =
            e.hom ≫ pullback.snd line Y.structureMap := by
    obtain ⟨hProper, hSmooth, hConnected, hGenus, hDisjoint⟩ :=
      standardThreePoint_projectiveLine
    let : IsProper line := hProper
    let : SmoothOfRelativeDimension 1 line := hSmooth
    let : GeometricallyConnected line := hConnected
    let : Smooth line := SmoothOfRelativeDimension.smooth (n := 1) line
    have hSection (i : Fin 3) : marks i ≫ line = 𝟙 S :=
      ComplexProjectiveSpace.vectorToProjectiveSpace_toBase _ _
    let P := PointedPrestableFamily.ofSmooth line marks hSection hDisjoint
    let PY := P.pullback Y.structureMap
    let σ := pullback.lift (𝟙 Y.scheme) (𝟙 Y.scheme)
      (show 𝟙 Y.scheme ≫ Y.structureMap = 𝟙 Y.scheme ≫ Y.structureMap from rfl)
    have hσ : σ ≫ pullback.snd Y.structureMap Y.structureMap = 𝟙 Y.scheme :=
      pullback.lift_snd _ _ _
    let F := PrestableMap.const PY σ hσ
    have hGenusY : Stack.GenusZero PY.toBase :=
      Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback P.toBase Y.structureMap) hGenus
    have : Smooth PY.toBase := by
      change Smooth (pullback.snd line Y.structureMap)
      infer_instance
    let ξ : MarkedMapObject Y.structureMap Y.structureMap 3 := ⟨⟨F, hGenusY⟩⟩
    have hDegree := constantMarkedMap_homologicalDegreeZero Y.structureMap Y.over ξ σ rfl
    have : Smooth F.curve.toBase := ‹Smooth PY.toBase›
    have hStable := smoothPointed_isStableMap F le_rfl
    let ξ₀ : threePointFamilies.obj ⟨op Y.over⟩ := ⟨ξ, degreeStableMapProperty_intro hDegree hStable⟩
    refine ⟨ξ₀, Iso.refl _, by simp; rfl, ?_, ?_⟩
    · intro i
      change PY.marking i ≫ 𝟙 _ ≫ pullback.fst line Y.structureMap =
        Y.structureMap ≫ marks i
      exact (congrArg (PY.marking i ≫ ·)
        (Category.id_comp (pullback.fst line Y.structureMap))).trans
          (P.pullback_marking_fst Y.structureMap i)
    · change (pullback.snd line Y.structureMap ≫ σ) ≫ pullback.fst _ _ =
        𝟙 _ ≫ pullback.snd line Y.structureMap
      simp [σ]
  obtain ⟨ξ, e, hBase, hMarks, hMap⟩ := hUniversal
  have hPullbacks :
      ∀ (T : Over S) (y : T ⟶ Y.over),
        let η := (threePointFamilies.map y.op.toLoc).toFunctor.obj ξ
        ∃ eT : η.obj.of.obj.curve.total ≅ pullback line T.hom,
          eT.hom ≫ pullback.snd line T.hom = η.obj.of.obj.curve.toBase ∧
          (∀ i, η.obj.of.obj.curve.marking i ≫ eT.hom ≫ pullback.fst line T.hom =
            T.hom ≫ marks i) ∧
          η.obj.of.obj.map ≫ pullback.fst Y.structureMap T.hom =
            eT.hom ≫ pullback.snd line T.hom ≫ y.left := by
    intro T y η
    let F : PrestableMap (pullback.snd Y.structureMap Y.structureMap) 3 := ξ.obj.of.obj
    let a : T.left ⟶ Y.scheme := y.left
    have ha : a ≫ Y.structureMap = T.hom := Over.w y
    let q := pullback.snd line Y.structureMap
    let m := pullback.map F.curve.toBase a q a e.hom (𝟙 _) (𝟙 _)
      (by simpa [q] using hBase.symm) (by simp)
    let eT := asIso m ≪≫ pullbackLeftPullbackSndIso line Y.structureMap a ≪≫
      pullback.congrHom rfl ha
    have hfst : eT.hom ≫ pullback.fst line T.hom =
        pullback.fst F.curve.toBase a ≫ e.hom ≫ pullback.fst line Y.structureMap := by
      simp [eT, m, q]
    have hsnd : eT.hom ≫ pullback.snd line T.hom = pullback.snd F.curve.toBase a := by
      simp [eT, m, q]
    refine ⟨eT, hsnd, ?_, ?_⟩
    · intro i
      change (F.curve.pullback a).marking i ≫ eT.hom ≫ pullback.fst line T.hom =
        T.hom ≫ marks i
      calc
        _ = (F.curve.pullback a).marking i ≫
              (pullback.fst F.curve.toBase a ≫ e.hom ≫ pullback.fst line Y.structureMap) :=
          congrArg ((F.curve.pullback a).marking i ≫ ·) hfst
        _ = (a ≫ F.curve.marking i) ≫ e.hom ≫ pullback.fst line Y.structureMap :=
          (Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ e.hom ≫ pullback.fst line Y.structureMap)
              (F.curve.pullback_marking_fst a i))
        _ = T.hom ≫ marks i := by
          rw [Category.assoc, show F.curve.marking i ≫ e.hom ≫
            pullback.fst line Y.structureMap = _ from hMarks i, ← Category.assoc, ha]
    · let targetMap := pullback.map (pullback.snd Y.structureMap Y.structureMap) a
        Y.structureMap T.hom (pullback.fst Y.structureMap Y.structureMap) (𝟙 _)
        Y.structureMap (by simp [pullback.condition]) (by simp [ha])
      change ((F.pullback a).map ≫ targetMap) ≫ pullback.fst Y.structureMap T.hom =
        eT.hom ≫ pullback.snd line T.hom ≫ a
      simp only [Category.assoc, targetMap, pullback.map, pullback.lift_fst, Category.comp_id]
      have hMapBase : F.map ≫ pullback.fst Y.structureMap Y.structureMap = F.curve.toBase :=
        hMap.trans hBase
      have hSquare :
          pullback.fst F.curve.toBase a ≫ F.curve.toBase =
            pullback.snd F.curve.toBase a ≫ a :=
        pullback.condition (f := F.curve.toBase) (g := a)
      have hProjection :
          pullback.snd F.curve.toBase a ≫ a = eT.hom ≫ pullback.snd line T.hom ≫ a :=
        (congrArg (· ≫ a) hsnd.symm).trans (Category.assoc _ _ _)
      exact (F.pullback_map_fst_assoc a (pullback.fst Y.structureMap Y.structureMap)).trans
        ((congrArg (pullback.fst F.curve.toBase a ≫ ·) hMapBase).trans
          (hSquare.trans hProjection))
  obtain ⟨constant, hConstant⟩ := stackOver_ofSlice_representablePoint Y.structureMap
    threePointFamilies (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y 3 0)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y 3 0) ξ
  refine ⟨constant, ?_⟩
  intro T y yPoint image
  refine ⟨(threePointFamilies.map y.op.toLoc).toFunctor.obj ξ, ?_, hPullbacks T y⟩
  exact (hConstant T.left T.hom y).symm

end HodgeAtoms

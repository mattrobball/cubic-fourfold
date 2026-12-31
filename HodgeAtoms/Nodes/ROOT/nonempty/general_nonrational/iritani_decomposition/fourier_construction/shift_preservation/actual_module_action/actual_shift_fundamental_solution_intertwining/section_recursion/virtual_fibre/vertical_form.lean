module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.vertical_inclusion
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_contracted_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.vertical_descent
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_projection
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_atlas_coverage
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_slice_ff
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_evaluation_at_mark
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_lift_of_fully_faithful
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.comp.incl.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry_nonconstant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- The map to `S` of an object of the slice extension, written with its underlying scheme over `S`. -/
theorem sliceExtension_g_eq_eqToHom {S : Scheme.{0}} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {T : Scheme.{0}} (a : (totalProj F).Fiber T) :
    SliceExtension.g a = eqToHom a.2.symm ≫ a.1.base.hom := by
  obtain ⟨A, rfl⟩ := a
  exact (Category.id_comp _).symm

/-- The properties of the inclusion of the stable maps to the fibres of `p : Y ⟶ B`: it is fully faithful, it
keeps the curve and the map to `Y`, and its image contains every stable map to `Y` which lies over a map from
its base to `B`. -/
theorem verticalInclusion_spec {S B Y : Scheme.{0}} (p : Y ⟶ B) (b : B ⟶ S) (n : ℕ) (m : Fin n) :
    let α := verticalInclusion p b (p ≫ b) rfl n m
    (∀ U : Scheme.{0}, (α.app ⟨op U⟩).toFunctor.Full ∧ (α.app ⟨op U⟩).toFunctor.Faithful) ∧
    (∀ (U : Scheme.{0}) (z : (sliceExtension (stableMapSlicePseudofunctor p n)).obj ⟨op U⟩),
      let w := (α.app ⟨op U⟩).toFunctor.obj z
      ∃ (g : w.val.base ≅ (Over.map b).obj z.val.base)
        (k : w.val.fiber.obj.of.obj.curve.total ≅ z.val.fiber.obj.of.obj.curve.total),
        g.hom.left ≫ eqToHom z.property = eqToHom w.property ∧
        k.hom ≫ z.val.fiber.obj.of.obj.curve.toBase =
          w.val.fiber.obj.of.obj.curve.toBase ≫ g.hom.left ∧
        w.val.fiber.obj.of.obj.map ≫ pullback.fst (p ≫ b) w.val.base.hom =
          k.hom ≫ z.val.fiber.obj.of.obj.map ≫ pullback.fst p z.val.base.hom) ∧
    ∀ (U : Scheme.{0})
      (z : (sliceExtension (stableMapObjectProperty (p ≫ b) n).fullsubcategory).obj ⟨op U⟩),
      let ξ := z.val.fiber.obj.of.obj
      ∀ y : z.val.base.left ⟶ B, y ≫ b = z.val.base.hom →
        ξ.map ≫ pullback.fst (p ≫ b) z.val.base.hom ≫ p = ξ.curve.toBase ≫ y →
        (α.app ⟨op U⟩).toFunctor.essImage z := by
  rw [verticalInclusion_rfl]
  obtain ⟨ff, -, -, -, -, -, hfib, hess⟩ := (verticalStableMapComparison p b n m).choose_spec
  exact ⟨ff, hfib, hess⟩

/-- A stable map to the fibres of `p : Y ⟶ B`, seen as a stable map to `Y`, lies over the map to `B` of its
base. -/
theorem verticalInclusion_over {S B Y : Scheme.{0}} (p : Y ⟶ B) (b : B ⟶ S) (n : ℕ) (m : Fin n)
    (U : Scheme.{0}) (z : (sliceExtension (stableMapSlicePseudofunctor p n)).obj ⟨op U⟩) :
    let w := ((verticalInclusion p b (p ≫ b) rfl n m).app ⟨op U⟩).toFunctor.obj z
    (w.val.fiber.obj.of.obj.map ≫ pullback.fst (p ≫ b) w.val.base.hom ≫ p =
      w.val.fiber.obj.of.obj.curve.toBase ≫ w.val.fiber.obj.of.obj.curve.marking m ≫
        w.val.fiber.obj.of.obj.map ≫ pullback.fst (p ≫ b) w.val.base.hom ≫ p) ∧
    (eqToHom w.property.symm ≫ w.val.fiber.obj.of.obj.curve.marking m ≫
        w.val.fiber.obj.of.obj.map ≫ pullback.fst (p ≫ b) w.val.base.hom ≫ p =
      SliceExtension.g z) ∧
    SliceExtension.g w = SliceExtension.g z ≫ b := by
  intro w
  obtain ⟨g, k, h1, h2, h3⟩ := (verticalInclusion_spec p b n m).2.1 U z
  have hz : z.val.fiber.obj.of.obj.map ≫ pullback.fst p z.val.base.hom ≫ p =
      z.val.fiber.obj.of.obj.curve.toBase ≫ z.val.base.hom := by
    rw [pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ z.val.base.hom) z.val.fiber.obj.of.obj.w
  have e : w.val.fiber.obj.of.obj.map ≫ pullback.fst (p ≫ b) w.val.base.hom ≫ p =
      w.val.fiber.obj.of.obj.curve.toBase ≫ g.hom.left ≫ z.val.base.hom := by
    have a := congrArg (· ≫ p) h3
    have c := congrArg (· ≫ z.val.base.hom) h2
    simp only [Category.assoc] at a c
    exact a.trans ((congrArg (k.hom ≫ ·) hz).trans c)
  have hm : w.val.fiber.obj.of.obj.curve.marking m ≫ w.val.fiber.obj.of.obj.map ≫
      pullback.fst (p ≫ b) w.val.base.hom ≫ p = g.hom.left ≫ z.val.base.hom := by
    rw [e, ← Category.assoc, w.val.fiber.obj.of.obj.curve.marking_comp_toBase]
    exact Category.id_comp _
  have hg : eqToHom w.property.symm ≫ g.hom.left = eqToHom z.property.symm := by
    rw [← cancel_mono (eqToHom z.property), Category.assoc, h1]
    simp
  have hbase : g.hom.left ≫ z.val.base.hom ≫ b = w.val.base.hom := g.hom.w
  refine ⟨?_, ?_, ?_⟩
  · rw [hm]
    exact e
  · rw [hm, ← Category.assoc, hg]
    exact (sliceExtension_g_eq_eqToHom z).symm
  · rw [sliceExtension_g_eq_eqToHom, sliceExtension_g_eq_eqToHom, ← hbase, ← Category.assoc, hg,
      Category.assoc]

/-- A stable map to `Y` which lies over a map from its base to `B` is a stable map to the fibres of
`p : Y ⟶ B`. -/
theorem verticalInclusion_essImage {S B Y : Scheme.{0}} (p : Y ⟶ B) (b : B ⟶ S) (n : ℕ) (m : Fin n)
    (U : Scheme.{0})
    (z : (sliceExtension (stableMapObjectProperty (p ≫ b) n).fullsubcategory).obj ⟨op U⟩)
    (h : z.val.fiber.obj.of.obj.map ≫ pullback.fst (p ≫ b) z.val.base.hom ≫ p =
      z.val.fiber.obj.of.obj.curve.toBase ≫ z.val.fiber.obj.of.obj.curve.marking m ≫
        z.val.fiber.obj.of.obj.map ≫ pullback.fst (p ≫ b) z.val.base.hom ≫ p) :
    ((verticalInclusion p b (p ≫ b) rfl n m).app ⟨op U⟩).toFunctor.essImage z := by
  refine (verticalInclusion_spec p b n m).2.2 U z _ ?_ h
  have c := pullback.condition (f := p ≫ b) (g := z.val.base.hom)
  have w := z.val.fiber.obj.of.obj.w
  have t := z.val.fiber.obj.of.obj.curve.marking_comp_toBase m
  simp only [Category.assoc] at c ⊢
  rw [c, ← Category.assoc (z.val.fiber.obj.of.obj.map), w, ← Category.assoc, t]
  exact Category.id_comp _

/-- Maps to a smooth projective variety are a groupoid. -/
theorem markedMapSlice_isGroupoid {S Y : Scheme.{0}} (c : Y ⟶ S) (n : ℕ) (U : (Over S)ᵒᵖ) :
    IsGroupoid ((markedMapSlicePseudofunctor c n).obj ⟨U⟩) := by
  constructor
  intro x y l
  exact (Core.isoMk l.iso).isIso_hom

/-- Let `Y` be a smooth projective variety over a smooth projective variety `B` and let `c` be a class which
is contracted in `B`. Then every stable map of class `c` comes from a stable map to the fibres of `Y` over
`B`. -/
theorem contracted_mem_verticalInclusion (B : SmoothProjectiveComplexVariety)
    (Y : Over B.scheme) [IsIntegral Y.left] [IsProjective (Y.hom ≫ B.structureMap)]
    [Smooth (Y.hom ≫ B.structureMap)] (n : ℕ) (m : Fin n) :
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Y.left, structureMap := Y.hom ≫ B.structureMap, smooth := inferInstance }
    let p : V.over ⟶ B.over := Over.homMk Y.hom rfl
    let Q := stableMapObjectProperty V.structureMap n
    let α := verticalInclusion Y.hom B.structureMap V.structureMap rfl n m
    ∀ c : IntegralSingularHomology 2 (ComplexPoint V.over),
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map p) c = 0 →
      let D := degreeStableMapProperty V n c
      letI : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n c
      ∀ (A : Scheme.{0}) (x : (sliceExtension D.fullsubcategory).obj ⟨op A⟩),
        ((α ≫ sliceExtensionMap Q.ι).app ⟨op A⟩).toFunctor.essImage
          (((sliceExtensionMap D.ι).app ⟨op A⟩).toFunctor.obj x) := by
  intro V p Q α c hc D A x
  let hd : D.IsClosedUnderMapObj := degreeStableMapProperty_isClosed V n c
  let j := sliceExtensionMap D.ι
  let i := sliceExtensionMap Q.ι
  have hX := (stableMapDMRealization_properties.{0} V n c).2.2.1
  have cov := finiteTypeAtlasCoverage (stableMapDMRealization V n c) hX
    (θ := j) (fun _ : Unit => α ≫ i) (by
      intro T y hy t
      obtain ⟨L, f, v, w, u, hv, fl, fp, -, -, -, ⟨l⟩⟩ := verticalContractedPreimage B Y (𝟙 B.over) n α
        (fun U z => (verticalInclusion_over Y.hom B.structureMap n m U z).2.2)
        (verticalInclusion_spec Y.hom B.structureMap n m).2.2 c hc T y hy t
      exact ⟨L, f, v, (), hv, fl, fp, ((α ≫ i).mem_localImageSieve_iff _ _).mpr
        ⟨w, ⟨l ≪≫ j.naturalityObjIso f.op.toLoc y⟩⟩⟩) A x
  obtain ⟨⟨⟨R, ⟨⟨⟩⟩, g⟩, ξ⟩, e⟩ := x
  change R = A at e
  subst R
  let x := (inclFibre (F := D.fullsubcategory) A g).obj ξ
  let y := (inclFibre (F := Q.fullsubcategory) A g).obj
    ⟨ξ.obj, degreeStableMapProperty_stable ξ.property⟩
  have he : (i.app ⟨op A⟩).toFunctor.obj y ≅ (j.app ⟨op A⟩).toFunctor.obj x := by
    refine eqToIso ?_
    dsimp only [x, y, j, i]
    rw [sliceMap_obj_inclFibre_eq, sliceMap_obj_inclFibre_eq]
    rfl
  have hQ := sliceExtensionMap_fullyFaithful Q.ι (markedMapSlice_isGroupoid V.structureMap n)
    (fun U => ⟨inferInstanceAs (Q.prop ⟨op U⟩).ι.Full, inferInstanceAs (Q.prop ⟨op U⟩).ι.Faithful⟩)
  have cov' (t : A) : ∃ (L : Scheme.{0}) (f : L ⟶ A) (v : L)
      (w : (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).obj ⟨op L⟩),
      f v = t ∧ Flat f ∧ Nonempty ((α.app ⟨op L⟩).toFunctor.obj w ≅
        ((sliceExtension Q.fullsubcategory).map f.op.toLoc).toFunctor.obj y) := by
    obtain ⟨L, f, v, -, hv, fl, -, hs⟩ := cov t
    obtain ⟨w, ⟨l⟩⟩ := ((α ≫ i).mem_localImageSieve_iff _ _).mp hs
    have := (hQ L).1
    have := (hQ L).2
    exact ⟨L, f, v, w, hv, fl, ⟨(i.app ⟨op L⟩).toFunctor.preimageIso
      (l ≪≫ ((sliceExtension (markedMapSlicePseudofunctor V.structureMap n)).map
        f.op.toLoc).toFunctor.mapIso he.symm ≪≫ (i.naturalityObjIso f.op.toLoc y).symm)⟩⟩
  choose L f v w hv fl l using cov'
  let φ (t : A) : (⟨L t, (α.app ⟨op (L t)⟩).toFunctor.obj (w t)⟩ :
      (sliceExtension Q.fullsubcategory).CoGrothendieck) ⟶ ⟨A, y⟩ := ⟨f t, (l t).some.hom⟩
  let M (t : A) := (sliceExtensionTotalComparison Q.fullsubcategory).map (φ t)
  have hM (t : A) : eqToHom ((α.app ⟨op (L t)⟩).toFunctor.obj (w t)).2.symm ≫ (M t).base.left =
      f t := by
    have h := sliceExtensionTotalComparison_map_base_left Q.fullsubcategory (φ t)
    exact (congrArg (eqToHom _ ≫ ·) (Category.comp_id _).symm).trans h
  have hMflat (t : A) : Flat (M t).base.left := by
    have h : (M t).base.left = eqToHom ((α.app ⟨op (L t)⟩).toFunctor.obj (w t)).2 ≫ f t := by
      rw [← hM t, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have := fl t
    rw [h]
    infer_instance
  have key := markedMap_over_of_flat_cover Q Y.hom m (y := y.val) (J := A) _ M hMflat
    (fun t => ⟨t, eqToHom ((α.app ⟨op (L t)⟩).toFunctor.obj (w t)).2.symm (v t), by
      have h : (eqToHom ((α.app ⟨op (L t)⟩).toFunctor.obj (w t)).2.symm ≫ (M t).base.left) (v t) =
          t := by
        rw [hM t]
        exact hv t
      exact h⟩)
    (fun t => (verticalInclusion_over Y.hom B.structureMap n m (L t) (w t)).1)
  obtain ⟨z, ⟨k⟩⟩ := verticalInclusion_essImage Y.hom B.structureMap n m A y key
  exact ⟨z, ⟨(i.app ⟨op A⟩).toFunctor.mapIso k ≪≫ he⟩⟩

/-- The inclusion of the stable maps to the fibres is fully faithful. -/
theorem verticalInclusion_fullyFaithful {S B Y : Scheme.{0}} (p : Y ⟶ B) (b : B ⟶ S) (c : Y ⟶ S)
    (h : p ≫ b = c) (n : ℕ) (m : Fin n) (T : Scheme.{0}) :
    ((verticalInclusion p b c h n m).app ⟨op T⟩).toFunctor.Full ∧
      ((verticalInclusion p b c h n m).app ⟨op T⟩).toFunctor.Faithful := by
  subst h
  exact (verticalInclusion_spec p b n m).1 T

/-- The value in `B` of a stable map to a fibre at a marking is the map to `B` of its base. -/
theorem verticalInclusion_marking {S B Y : Scheme.{0}} (p : Y ⟶ B) (b : B ⟶ S) (c : Y ⟶ S)
    (h : p ≫ b = c) (n : ℕ) (m : Fin n) (T : Scheme.{0})
    (z : (sliceExtension (stableMapSlicePseudofunctor p n)).obj ⟨op T⟩) :
    let w := ((verticalInclusion p b c h n m).app ⟨op T⟩).toFunctor.obj z
    eqToHom w.property.symm ≫ w.val.fiber.obj.of.obj.curve.marking m ≫
        w.val.fiber.obj.of.obj.map ≫ pullback.fst c w.val.base.hom ≫ p =
      SliceExtension.g z := by
  subst h
  exact (verticalInclusion_over p b n m T z).2.1

/-- The value at a marking of a family of marked maps over `T` depends only on the family. -/
theorem markedMapFibre_marking_congr {S Y : Scheme.{0}} {c : Y ⟶ S} {n : ℕ} (m : Fin n) {T : Scheme.{0}}
    (w : (totalProj (markedMapSlicePseudofunctor c n)).Fiber T)
    (v : (markedMapSlicePseudofunctor c n).CoGrothendieck) (h : w.val = v) (hv : v.base.left = T) :
    eqToHom w.property.symm ≫ w.val.fiber.of.obj.curve.marking m ≫
        w.val.fiber.of.obj.map ≫ pullback.fst c w.val.base.hom =
      eqToHom hv.symm ≫ v.fiber.of.obj.curve.marking m ≫ v.fiber.of.obj.map ≫
        pullback.fst c v.base.hom := by
  subst h
  rfl

/-- Forgetting that a family of marked maps has a given property does not change its value at a marking. -/
theorem sliceExtensionMap_ι_marking {S Y : Scheme.{0}} {c : Y ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor c n).ObjectProperty) [P.IsClosedUnderMapObj] (m : Fin n)
    (T : Scheme.{0}) (z : (sliceExtension P.fullsubcategory).obj ⟨op T⟩) :
    let w := ((sliceExtensionMap P.ι).app ⟨op T⟩).toFunctor.obj z
    eqToHom w.property.symm ≫ w.val.fiber.of.obj.curve.marking m ≫
        w.val.fiber.of.obj.map ≫ pullback.fst c w.val.base.hom =
      eqToHom z.property.symm ≫ z.val.fiber.obj.of.obj.curve.marking m ≫
        z.val.fiber.obj.of.obj.map ≫ pullback.fst c z.val.base.hom := by
  obtain ⟨⟨⟨R, ⟨⟨⟩⟩, g⟩, ξ⟩, e⟩ := z
  change R = T at e
  subst R
  have h : (((sliceExtensionMap P.ι).app ⟨op T⟩).toFunctor.obj
      ((inclFibre (F := P.fullsubcategory) T g).obj ξ)).val =
      (⟨Over.mk g, ξ.obj⟩ : (markedMapSlicePseudofunctor c n).CoGrothendieck) :=
    congrArg Subtype.val (sliceMap_obj_inclFibre_eq P.ι T g ξ)
  exact markedMapFibre_marking_congr m _ ⟨Over.mk g, ξ.obj⟩ h rfl

/-- Let `p : V ⟶ B` be a map of smooth projective varieties and let `β` be a class of curves which are
contracted in `B`. Then every stable map of class `β` comes from a stable map to the fibres of `p`. -/
theorem contracted_mem_verticalInclusion_of_class {B : Scheme.{0}} (b₀ : B ⟶ SC) [Smooth b₀]
    [IsProjective b₀] [IsIntegral B] (V : SmoothProjectiveComplexVariety) (p : V.scheme ⟶ B)
    (hp : p ≫ b₀ = V.structureMap) [IsProper p] (n : ℕ) (m : Fin n)
    (δ : effectiveNumericalCurveClasses V.structureMap)
    (hδ : properNumericalCurvePushforward (v := V.structureMap) (w := b₀) p hp δ.val = 0)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (hβ : β ∈ representedStableMapHomologyClasses V.over δ) (T : Scheme.{0})
    (x : (sliceExtension (degreeStableMapProperty V n β).fullsubcategory).obj ⟨op T⟩) :
    ((verticalInclusion p b₀ V.structureMap hp n m ≫
      sliceExtensionMap (stableMapObjectProperty V.structureMap n).ι).app ⟨op T⟩).toFunctor.essImage
        (((sliceExtensionMap (degreeStableMapProperty V n β).ι).app ⟨op T⟩).toFunctor.obj x) := by
  obtain @⟨X, hI, f, hS, hP⟩ := V
  change X ⟶ B at p
  change p ≫ b₀ = f at hp
  subst hp
  let B' : SmoothProjectiveComplexVariety := { scheme := B, structureMap := b₀ }
  let V : SmoothProjectiveComplexVariety := { scheme := X, structureMap := p ≫ b₀ }
  let q : V.over ⟶ B'.over := Over.homMk p rfl
  have : IsProper q.left := inferInstanceAs (IsProper p)
  obtain ⟨A, hA⟩ := exists_isAmple_of_smoothProjectiveComplexVariety B'
  have hc : IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map q) β = 0 :=
    contracted_stable_map_integral_pushforward_zero V B' q rfl A hA δ hδ hβ
  have : IsIntegral (Over.mk p).left := hI
  have : IsProjective ((Over.mk p).hom ≫ B'.structureMap) := hP
  have : Smooth ((Over.mk p).hom ≫ B'.structureMap) := hS
  exact contracted_mem_verticalInclusion B' (Over.mk p) n m β hc T x

/-- Let `Y` be smooth over a smooth projective variety `B` and let `β` be a class of curves which are
contracted in `B`. Then the universal stable map of class `β` is a stable map to the fibres of `Y` over `B`,
over the map to `B` given by any marking. -/
@[blueprint "HodgeAtoms.Stack.exists_verticalForm"]
theorem exists_verticalForm {B : Scheme.{0}} (b₀ : B ⟶ SC) [Smooth b₀] [IsProjective b₀] [IsIntegral B]
    (V : SmoothProjectiveComplexVariety) (p : V.scheme ⟶ B) (hp : p ≫ b₀ = V.structureMap) [IsProper p]
    (n : ℕ) (m : Fin n) (δ : effectiveNumericalCurveClasses V.structureMap)
    (hδ : properNumericalCurvePushforward (v := V.structureMap) (w := b₀) p hp δ.val = 0)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (hβ : β ∈ representedStableMapHomologyClasses V.over δ)
    (bm : St[(stableMapDMRealization V n β).X] ⟶ St[schemeStack B])
    (hbm : Nonempty (bm ≅
      (show St[(stableMapDMRealization V n β).X] ⟶ St[schemeStack (schemePower V.over n).left] from
        (evaluationProductMorphism V n β).left) ≫
      (show St[schemeStack (schemePower V.over n).left] ⟶ St[schemeStack B] from
        schemeStackMap (WidePullback.π (fun _ : Fin n => V.over.hom) m ≫ p)))) :
    ∃ Φ : St[(stableMapDMRealization V n β).X] ⟶ sliceExtension (stableMapSlicePseudofunctor p n),
      Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor p n)) ≅ bm) ∧
      IsVerticalForm V p b₀ hp n m β Φ ∧
      ∀ T : Scheme.{0}, (Φ.app ⟨op T⟩).toFunctor.Full ∧ (Φ.app ⟨op T⟩).toFunctor.Faithful := by
  let D := degreeStableMapProperty V n β
  let Q := stableMapObjectProperty V.structureMap n
  let α := verticalInclusion p b₀ V.structureMap hp n m
  let i := sliceExtensionMap Q.ι
  let j : St[(stableMapDMRealization V n β).X] ⟶
    sliceExtension (markedMapSlicePseudofunctor V.structureMap n) := sliceExtensionMap D.ι
  have hα := verticalInclusion_fullyFaithful p b₀ V.structureMap hp n m
  have hQ := sliceExtensionMap_fullyFaithful Q.ι (markedMapSlice_isGroupoid V.structureMap n)
    (fun U => ⟨inferInstanceAs (Q.prop ⟨op U⟩).ι.Full, inferInstanceAs (Q.prop ⟨op U⟩).ι.Faithful⟩)
  have hD (T : Scheme.{0}) : (j.app ⟨op T⟩).toFunctor.Full ∧ (j.app ⟨op T⟩).toFunctor.Faithful :=
    sliceExtensionMap_fullyFaithful D.ι (markedMapSlice_isGroupoid V.structureMap n)
      (fun U => ⟨inferInstanceAs (D.prop ⟨op U⟩).ι.Full,
        inferInstanceAs (D.prop ⟨op U⟩).ι.Faithful⟩) T
  have hαi (T : Scheme.{0}) : ((α ≫ i).app ⟨op T⟩).toFunctor.Full ∧
      ((α ≫ i).app ⟨op T⟩).toFunctor.Faithful := by
    have := (hα T).1
    have := (hα T).2
    have := (hQ T).1
    have := (hQ T).2
    change ((α.app ⟨op T⟩).toFunctor ⋙ (i.app ⟨op T⟩).toFunctor).Full ∧
      ((α.app ⟨op T⟩).toFunctor ⋙ (i.app ⟨op T⟩).toFunctor).Faithful
    exact ⟨inferInstance, inferInstance⟩
  obtain ⟨Φ, ⟨e⟩⟩ := exists_strongTrans_lift_of_fullyFaithful j (α ≫ i)
    (fun U => by
      have := (hαi U.as.unop).1
      have := (hαi U.as.unop).2
      exact Functor.FullyFaithful.ofFullyFaithful _)
    (by
      rintro ⟨⟨T⟩⟩ x
      exact contracted_mem_verticalInclusion_of_class b₀ V p hp n m δ hδ β hβ T x)
  have E (T : Scheme.{0}) : (Φ.app ⟨op T⟩).toFunctor ⋙ ((α ≫ i).app ⟨op T⟩).toFunctor ≅
      (j.app ⟨op T⟩).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op T⟩)
  have hv : Nonempty (j ≅ (Φ ≫ α) ≫ i) := ⟨e.symm ≪≫ (Bicategory.associator Φ α i).symm⟩
  have hb : Nonempty (Φ ≫ sliceToBase (stableMapSlicePseudofunctor p n) ≅ bm) := by
    obtain ⟨h⟩ := hbm
    refine ⟨eqToIso ?_ ≪≫ h.symm⟩
    apply strongTrans_eq_of_pt
    intro T x
    refine Eq.trans ?_ (pt_schemeStackMap_apply _ _).symm
    have h1 := verticalEvaluationAtMark V n β T x
      ((i.app ⟨op T⟩).toFunctor.obj ((α.app ⟨op T⟩).toFunctor.obj ((Φ.app ⟨op T⟩).toFunctor.obj x)))
      ⟨((E T).app x).symm⟩ m
    have h2 := verticalInclusion_marking p b₀ V.structureMap hp n m T ((Φ.app ⟨op T⟩).toFunctor.obj x)
    have h3 := congrArg (· ≫ p) (h1.trans (sliceExtensionMap_ι_marking Q m T
      ((α.app ⟨op T⟩).toFunctor.obj ((Φ.app ⟨op T⟩).toFunctor.obj x))))
    simp only [Category.assoc] at h3
    exact (h3.trans h2).symm
  have hf (T : Scheme.{0}) : (Φ.app ⟨op T⟩).toFunctor.Full ∧ (Φ.app ⟨op T⟩).toFunctor.Faithful := by
    have := (hαi T).1
    have := (hαi T).2
    have := (hD T).1
    have := (hD T).2
    exact ⟨Functor.Full.of_comp_faithful_iso (E T), (E T).faithful_of_comp⟩
  exact ⟨Φ, hb, ⟨hv⟩, hf⟩

end HodgeAtoms.Stack

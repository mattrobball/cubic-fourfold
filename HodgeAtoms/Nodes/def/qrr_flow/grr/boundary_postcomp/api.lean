module

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.family_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.postcomp_iff
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_iso
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open.api.coe
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β

section QrrPostcomp

variable (Y A : SmoothProjectiveComplexVariety) (j : Y.over ⟶ A.over)
  [AlgebraicGeometry.IsClosedImmersion j.left] (n : ℕ) (β : H₂(Y))

/-- The map between base-changed targets induced by a morphism of targets over the complex
numbers. -/
noncomputable def qrrPostcompTarget (U : Over (Spec (.of ℂ))) :
    pullback Y.structureMap U.hom ⟶ pullback A.structureMap U.hom :=
  pullback.map Y.structureMap U.hom A.structureMap U.hom j.left (𝟙 U.left) (𝟙 (Spec (.of ℂ)))
    (by rw [Category.comp_id]; exact j.w.symm) (by simp)

/-- The base-changed target map commutes with the second projection to the base. -/
theorem qrrPostcompTarget_snd (U : Over (Spec (.of ℂ))) :
    qrrPostcompTarget Y A j U ≫ pullback.snd A.structureMap U.hom =
      pullback.snd Y.structureMap U.hom := by
  unfold qrrPostcompTarget
  simp [pullback.map]

/-- The base-changed target map commutes with the first projection, postcomposed with the
morphism of targets. -/
theorem qrrPostcompTarget_fst (U : Over (Spec (.of ℂ))) :
    qrrPostcompTarget Y A j U ≫ pullback.fst A.structureMap U.hom =
      pullback.fst Y.structureMap U.hom ≫ j.left := by
  unfold qrrPostcompTarget
  simp [pullback.map]

/-- The base-changed target map of a closed immersion of targets is a closed immersion. -/
theorem qrrPostcompTarget_isClosedImmersion (U : Over (Spec (.of ℂ))) :
    IsClosedImmersion (qrrPostcompTarget Y A j U) := by
  have hY : IsPullback U.hom (𝟙 U.left) (𝟙 (Spec (.of ℂ))) U.hom :=
    IsPullback.of_id_snd
  have sq := IsPullback.pullback_map_fst (pX' := Y.structureMap) (pY' := U.hom)
    (pX := A.structureMap) (pY := U.hom) (iX := j.left) (iY := 𝟙 U.left)
    (f := 𝟙 (Spec (.of ℂ))) (by rw [Category.comp_id]; exact j.w.symm) hY
  exact MorphismProperty.of_isPullback sq.flip inferInstance

/-- Postcomposition of marked maps over a base with the base-changed target map of a morphism
of targets. -/
noncomputable def qrrPostcompApp (U : Over (Spec (.of ℂ))) :
    MarkedMapObject Y.structureMap U.hom n ⥤ MarkedMapObject A.structureMap U.hom n :=
  Functor.core (ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ PrestableMap.postcompFunctor (n := n)
      (qrrPostcompTarget Y A j U) (qrrPostcompTarget_snd Y A j U)) (fun F => F.property))

/-- The underlying prestable map of a postcomposed marked map is the postcomposition of the
original prestable map. -/
theorem qrrPostcompApp_obj_of_obj (U : Over (Spec (.of ℂ)))
    (η : MarkedMapObject Y.structureMap U.hom n) :
    ((qrrPostcompApp Y A j n U).obj η).of.obj =
      (PrestableMap.postcompFunctor (n := n)
        (qrrPostcompTarget Y A j U) (qrrPostcompTarget_snd Y A j U)).obj η.of.obj := by
  rfl

/-- Postcomposition of marked maps does not change the underlying pointed curve. -/
theorem qrrPostcompApp_obj_curve (U : Over (Spec (.of ℂ)))
    (η : MarkedMapObject Y.structureMap U.hom n) :
    ((qrrPostcompApp Y A j n U).obj η).of.obj.curve = η.of.obj.curve := by
  unfold qrrPostcompApp
  exact PrestableMap.postcompFunctor_obj_curve
    (qrrPostcompTarget Y A j U) (qrrPostcompTarget_snd Y A j U) η.of.obj

/-- The induced target map changing the target after pullback along a slice morphism. -/
noncomputable def qrrPostcompPullTarget (V : SmoothProjectiveComplexVariety)
    {U' U : Over (Spec (.of ℂ))} (a : U' ⟶ U) :
    pullback (pullback.snd V.structureMap U.hom) a.left ⟶ pullback V.structureMap U'.hom :=
  pullback.map (pullback.snd V.structureMap U.hom) a.left V.structureMap U'.hom
    (pullback.fst V.structureMap U.hom) (𝟙 U'.left) U.hom (by simp [pullback.condition]) (by simp)

/-- The pullback target map commutes with the second projection to the smaller base. -/
theorem qrrPostcompPullTarget_snd (V : SmoothProjectiveComplexVariety)
    {U' U : Over (Spec (.of ℂ))} (a : U' ⟶ U) :
    qrrPostcompPullTarget V a ≫ pullback.snd V.structureMap U'.hom =
      pullback.snd (pullback.snd V.structureMap U.hom) a.left := by
  unfold qrrPostcompPullTarget
  simp [pullback.map]

/-- The base change of the target postcomposition map along a slice morphism. -/
noncomputable def qrrPostcompBaseChangeTarget {U' U : Over (Spec (.of ℂ))} (a : U' ⟶ U) :
    pullback (pullback.snd Y.structureMap U.hom) a.left ⟶
      pullback (pullback.snd A.structureMap U.hom) a.left :=
  pullback.map (pullback.snd Y.structureMap U.hom) a.left (pullback.snd A.structureMap U.hom) a.left
    (qrrPostcompTarget Y A j U) (𝟙 U'.left) (𝟙 U.left)
    (by simpa using (qrrPostcompTarget_snd Y A j U).symm) (by simp)

/-- Postcomposition with the base-changed target map commutes with pullback of targets along
a slice morphism. -/
theorem qrrPostcompTarget_pullback_square {U' U : Over (Spec (.of ℂ))} (a : U' ⟶ U) :
    qrrPostcompBaseChangeTarget Y A j a ≫ qrrPostcompPullTarget A a =
      qrrPostcompPullTarget Y a ≫ qrrPostcompTarget Y A j U' := by
  apply Limits.pullback.hom_ext
  · unfold qrrPostcompBaseChangeTarget qrrPostcompPullTarget qrrPostcompTarget
    simp only [pullback.map, Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst]
  · unfold qrrPostcompBaseChangeTarget qrrPostcompPullTarget qrrPostcompTarget
    simp only [pullback.map, Category.assoc, pullback.lift_snd, Category.comp_id]

/-- Objects of a core category with equal underlying objects are equal. -/
theorem qrrPostcompCore_eq_of_of_eq {C : Type*} [Category C] {a b : Core C} (h : a.of = b.of) :
    a = b := by
  cases a; cases b; cases h; rfl

/-- The underlying prestable map of a pulled-back marked map is the pullback prestable map
postcomposed with the pullback target map. -/
theorem qrrPostcompPull_obj_of_obj (V : SmoothProjectiveComplexVariety)
    {U' U : Over (Spec (.of ℂ))} (a : U' ⟶ U)
    (η : MarkedMapObject V.structureMap U.hom n) :
    ((markedMapPull V.structureMap n a).obj η).of.obj =
      (η.of.obj.pullback a.left).postcomp (qrrPostcompPullTarget V a)
        (qrrPostcompPullTarget_snd V a) := by
  unfold markedMapPull
  rfl

/-- Postcomposition with the base-changed target map commutes with pullback of prestable maps
along a slice morphism, as prestable maps. -/
theorem qrrPostcompPrestable_obj_eq {U' U : Over (Spec (.of ℂ))} (a : U' ⟶ U)
    (F : PrestableMap (pullback.snd Y.structureMap U.hom) n) :
    (((F.pullback a.left).postcomp (qrrPostcompPullTarget Y a)
          (qrrPostcompPullTarget_snd Y a)).postcomp
        (qrrPostcompTarget Y A j U') (qrrPostcompTarget_snd Y A j U')) =
      (((F.postcomp (qrrPostcompTarget Y A j U) (qrrPostcompTarget_snd Y A j U)).pullback
          a.left).postcomp
        (qrrPostcompPullTarget A a) (qrrPostcompPullTarget_snd A a)) := by
  rw [PrestableMap.mk.injEq]
  refine ⟨rfl, ?_⟩
  have hmap : ((F.postcomp (qrrPostcompTarget Y A j U)
        (qrrPostcompTarget_snd Y A j U)).pullback a.left).map =
      (F.pullback a.left).map ≫ qrrPostcompBaseChangeTarget Y A j a := by
    unfold qrrPostcompBaseChangeTarget qrrPostcompTarget
    dsimp only [PrestableMap.pullback, PrestableMap.postcomp, PointedPrestableFamily.pullback]
    ext <;> simp [pullback.map]
  have h1 : (((F.pullback a.left).map ≫ qrrPostcompPullTarget Y a) ≫
        qrrPostcompTarget Y A j U') =
        (F.pullback a.left).map ≫ (qrrPostcompPullTarget Y a ≫ qrrPostcompTarget Y A j U') :=
      Category.assoc _ _ _
  have h2 : (F.pullback a.left).map ≫
          (qrrPostcompPullTarget Y a ≫ qrrPostcompTarget Y A j U') =
        (F.pullback a.left).map ≫
          (qrrPostcompBaseChangeTarget Y A j a ≫ qrrPostcompPullTarget A a) :=
      congrArg (fun x => (F.pullback a.left).map ≫ x)
        (qrrPostcompTarget_pullback_square Y A j a).symm
  have h3 : (F.pullback a.left).map ≫
          (qrrPostcompBaseChangeTarget Y A j a ≫ qrrPostcompPullTarget A a) =
        ((F.pullback a.left).map ≫ qrrPostcompBaseChangeTarget Y A j a) ≫
          qrrPostcompPullTarget A a :=
      (Category.assoc _ _ _).symm
  have h4 : (((F.pullback a.left).map ≫ qrrPostcompBaseChangeTarget Y A j a) ≫
          qrrPostcompPullTarget A a) =
        ((((F.postcomp (qrrPostcompTarget Y A j U)
          (qrrPostcompTarget_snd Y A j U)).pullback a.left).map)) ≫
          qrrPostcompPullTarget A a := by
      rw [hmap]
  exact (heq_of_eq h1).trans ((heq_of_eq h2).trans ((heq_of_eq h3).trans (heq_of_eq h4)))

/-- Postcomposition with the base-changed target map commutes with pullback of marked maps
along a slice morphism. -/
theorem qrrPostcompPull_app_eq {U' U : Over (Spec (.of ℂ))} (a : U' ⟶ U)
    (η : MarkedMapObject Y.structureMap U.hom n) :
    ((markedMapPull A.structureMap n a).obj ((qrrPostcompApp Y A j n U).obj η)) =
      ((qrrPostcompApp Y A j n U').obj ((markedMapPull Y.structureMap n a).obj η)) := by
  apply qrrPostcompCore_eq_of_of_eq
  apply ObjectProperty.FullSubcategory.ext
  rw [qrrPostcompPull_obj_of_obj n A a ((qrrPostcompApp Y A j n U).obj η),
    qrrPostcompApp_obj_of_obj Y A j n U η,
    qrrPostcompApp_obj_of_obj Y A j n U' ((markedMapPull Y.structureMap n a).obj η),
    qrrPostcompPull_obj_of_obj n Y a η]
  exact (qrrPostcompPrestable_obj_eq Y A j n a η.of.obj).symm

/-- At a complex point, postcomposition with the base-changed target map pushes the integral
fibre degree forward along the morphism of targets. -/
theorem qrrPostcompFibreDegree_point
    (η : MarkedMapObject Y.structureMap (𝟙 (Spec (.of ℂ))) n) :
    markedMapFibreDegree A.scheme A.structureMap n
        ((qrrPostcompApp Y A j n (Over.mk (𝟙 (Spec (.of ℂ))))).obj η) =
      IntegralKronecker.integralHomologyMap 2
        (complexAnalytification.map (Over.homMk j.left j.w :
          Over.mk Y.structureMap ⟶ Over.mk A.structureMap))
        (markedMapFibreDegree Y.scheme Y.structureMap n η) := by
  let P : Over (Spec (.of ℂ)) := Over.mk (𝟙 (Spec (.of ℂ)))
  let ηexp : MarkedMapObject A.structureMap (𝟙 (Spec (.of ℂ))) n :=
    ⟨⟨(PrestableMap.postcompFunctor (n := n) (qrrPostcompTarget Y A j P)
        (qrrPostcompTarget_snd Y A j P)).obj η.of.obj,
      by
        rw [PrestableMap.postcompFunctor_obj_curve]
        exact η.of.property⟩⟩
  have hEq : (qrrPostcompApp Y A j n P).obj η ≅ ηexp :=
    Core.isoMk (ObjectProperty.isoMk _
      (eqToIso (qrrPostcompApp_obj_of_obj Y A j n P η)))
  refine (markedMapFibreDegree_eq_of_iso A.scheme A.structureMap n hEq).trans ?_
  exact markedMapFibreDegree_postcomp_hom Y.structureMap A.structureMap j.left j.w
    (qrrPostcompTarget Y A j P) (qrrPostcompTarget_snd Y A j P)
    (qrrPostcompTarget_fst Y A j P) n η

/-- An arrow of families of stable maps to `Y` gives an arrow of the postcomposed families
to `A`, over the same arrow of bases and with the same map of source curves. -/
theorem qrrPostcompArrow {z w : Pseudofunctor.CoGrothendieck (M(Y,n,β)).X.toSchPseudofunctor}
    (f : z ⟶ w) :
    ∃ φ : (⟨((stableMapFamily Y n β).obj z).base,
        ⟨⟨((stableMapFamily Y n β).obj z).fiber.of.obj.postcomp
            (qrrPostcompTarget Y A j ((stableMapFamily Y n β).obj z).base)
            (qrrPostcompTarget_snd Y A j ((stableMapFamily Y n β).obj z).base),
          ((stableMapFamily Y n β).obj z).fiber.of.property⟩⟩⟩ :
        Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor A.structureMap n)) ⟶
      ⟨((stableMapFamily Y n β).obj w).base,
        ⟨⟨((stableMapFamily Y n β).obj w).fiber.of.obj.postcomp
            (qrrPostcompTarget Y A j ((stableMapFamily Y n β).obj w).base)
            (qrrPostcompTarget_snd Y A j ((stableMapFamily Y n β).obj w).base),
          ((stableMapFamily Y n β).obj w).fiber.of.property⟩⟩⟩,
      φ.base = ((stableMapFamily Y n β).map f).base ∧
        markedMapCurveMap φ = markedMapCurveMap ((stableMapFamily Y n β).map f) := by
  obtain ⟨sq, hm, hf⟩ := markedMapCurveMap_cartesian ((stableMapFamily Y n β).map f)
  let hc0 : ((stableMapFamily Y n β).obj z).fiber.of.obj.curve.total ⟶
      ((stableMapFamily Y n β).obj w).fiber.of.obj.curve.total :=
    markedMapCurveMap ((stableMapFamily Y n β).map f)
  refine markedMapCurveMap_exists
    (a := ⟨((stableMapFamily Y n β).obj z).base,
      ⟨⟨((stableMapFamily Y n β).obj z).fiber.of.obj.postcomp
          (qrrPostcompTarget Y A j ((stableMapFamily Y n β).obj z).base)
          (qrrPostcompTarget_snd Y A j ((stableMapFamily Y n β).obj z).base),
        ((stableMapFamily Y n β).obj z).fiber.of.property⟩⟩⟩)
    (b := ⟨((stableMapFamily Y n β).obj w).base,
      ⟨⟨((stableMapFamily Y n β).obj w).fiber.of.obj.postcomp
          (qrrPostcompTarget Y A j ((stableMapFamily Y n β).obj w).base)
          (qrrPostcompTarget_snd Y A j ((stableMapFamily Y n β).obj w).base),
        ((stableMapFamily Y n β).obj w).fiber.of.property⟩⟩⟩)
    ((stableMapFamily Y n β).map f).base hc0 ?_ ?_ ?_
  · exact sq
  · intro i
    exact hm i
  · have hmapw : ((⟨⟨((stableMapFamily Y n β).obj w).fiber.of.obj.postcomp
            (qrrPostcompTarget Y A j ((stableMapFamily Y n β).obj w).base)
            (qrrPostcompTarget_snd Y A j ((stableMapFamily Y n β).obj w).base),
          ((stableMapFamily Y n β).obj w).fiber.of.property⟩⟩ :
        MarkedMapObject A.structureMap ((stableMapFamily Y n β).obj w).base.hom n)).of.obj.map =
        ((stableMapFamily Y n β).obj w).fiber.of.obj.map ≫
          qrrPostcompTarget Y A j ((stableMapFamily Y n β).obj w).base := by
      show ((PrestableMap.postcompFunctor (qrrPostcompTarget Y A j ((stableMapFamily Y n β).obj w).base)
          (qrrPostcompTarget_snd Y A j ((stableMapFamily Y n β).obj w).base)).obj
            ((stableMapFamily Y n β).obj w).fiber.of.obj).map = _
      exact PrestableMap.postcompFunctor_obj_map _ _ _
    have hmapz : ((⟨⟨((stableMapFamily Y n β).obj z).fiber.of.obj.postcomp
            (qrrPostcompTarget Y A j ((stableMapFamily Y n β).obj z).base)
            (qrrPostcompTarget_snd Y A j ((stableMapFamily Y n β).obj z).base),
          ((stableMapFamily Y n β).obj z).fiber.of.property⟩⟩ :
        MarkedMapObject A.structureMap ((stableMapFamily Y n β).obj z).base.hom n)).of.obj.map =
        ((stableMapFamily Y n β).obj z).fiber.of.obj.map ≫
          qrrPostcompTarget Y A j ((stableMapFamily Y n β).obj z).base := by
      show ((PrestableMap.postcompFunctor (qrrPostcompTarget Y A j ((stableMapFamily Y n β).obj z).base)
          (qrrPostcompTarget_snd Y A j ((stableMapFamily Y n β).obj z).base)).obj
            ((stableMapFamily Y n β).obj z).fiber.of.obj).map = _
      exact PrestableMap.postcompFunctor_obj_map _ _ _
    rw [hmapw, hmapz]
    simp only [Category.assoc]
    rw [qrrPostcompTarget_fst Y A j ((stableMapFamily Y n β).obj w).base,
      qrrPostcompTarget_fst Y A j ((stableMapFamily Y n β).obj z).base]
    simpa only [Category.assoc] using congrArg (· ≫ j.left) hf

end QrrPostcomp

/-- Postcomposition with a closed immersion of targets gives a morphism of stable-map stacks
of the pushed-forward class, acting by composition with the immersion on each family over its
original base. -/
theorem qrrFlowGRRPostcomp_exists (Y A : SmoothProjectiveComplexVariety)
    (j : Y.over ⟶ A.over) [AlgebraicGeometry.IsClosedImmersion j.left] (n : ℕ) (β : H₂(Y)) :
    ∃ g : StackOver.Hom M(Y,n,β)
      M(A,n,(IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β)),
      QrrFlowGRRPostcomp j g := by
  choose φ hb hc using fun {z w} (f : z ⟶ w) => qrrPostcompArrow Y A j n β f
  let H : Pseudofunctor.CoGrothendieck (M(Y,n,β)).X.toSchPseudofunctor ⥤
      Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor A.structureMap n) :=
    { obj := fun z => ⟨((stableMapFamily Y n β).obj z).base,
          ⟨⟨((stableMapFamily Y n β).obj z).fiber.of.obj.postcomp
              (qrrPostcompTarget Y A j ((stableMapFamily Y n β).obj z).base)
              (qrrPostcompTarget_snd Y A j ((stableMapFamily Y n β).obj z).base),
            ((stableMapFamily Y n β).obj z).fiber.of.property⟩⟩⟩
      map := φ
      map_id := fun z => by
        apply markedMapCurveMap_ext
        · exact (hb (𝟙 z)).trans (congrArg (fun t => t.base) ((stableMapFamily Y n β).map_id z))
        · simp only [hc, (stableMapFamily Y n β).map_id, markedMapCurveMap_id,
            PrestableMap.postcomp]
      map_comp := fun {z w t} f g => by
        apply markedMapCurveMap_ext
        · exact (hb (f ≫ g)).trans ((congrArg (fun s => s.base) ((stableMapFamily Y n β).map_comp f g)).trans (by show ((stableMapFamily Y n β).map f).base ≫ ((stableMapFamily Y n β).map g).base = (φ f).base ≫ (φ g).base; rw [hb, hb]))
        · rw [hc, (stableMapFamily Y n β).map_comp, markedMapCurveMap_comp, markedMapCurveMap_comp, ← hc f, ← hc g] }
  have hHbase : ∀ z, (H.obj z).base = ((stableMapFamily Y n β).obj z).base := fun z => rfl
  have hHfiber : ∀ z, (H.obj z).fiber =
      (qrrPostcompApp Y A j n ((stableMapFamily Y n β).obj z).base).obj
        ((stableMapFamily Y n β).obj z).fiber := fun z => by
    unfold qrrPostcompApp
    rfl
  have hHmapbase : ∀ {z w} (f : z ⟶ w), (H.map f).base = ((stableMapFamily Y n β).map f).base :=
    fun f => hb f
  have hHcurve : ∀ {z w} (f : z ⟶ w), markedMapCurveMap (H.map f) =
      markedMapCurveMap ((stableMapFamily Y n β).map f) := fun f => hc f
  have hH : H ⋙ Pseudofunctor.CoGrothendieck.forget (markedMapSlicePseudofunctor A.structureMap n) ⋙
        Over.forget (Spec (.of ℂ)) =
      Pseudofunctor.CoGrothendieck.forget (M(Y,n,β)).X.toSchPseudofunctor := by
    haveI := degreeStableMapProperty_isClosed Y n β
    refine CategoryTheory.Functor.ext
      (fun z => (congrArg Over.left (hHbase z)).trans z.fiber.2) (fun {z w} f => ?_)
    have k := sliceExtensionTotalComparison_map_base_left
      (degreeStableMapProperty Y n β).fullsubcategory f
    have k' : eqToHom z.fiber.2.symm ≫ ((stableMapFamily Y n β).map f).base.left ≫
        eqToHom w.fiber.2 = f.base := k
    have k2 : ((stableMapFamily Y n β).map f).base.left =
        eqToHom z.fiber.2 ≫ f.base ≫ eqToHom w.fiber.2.symm := by
      apply (cancel_epi (eqToHom z.fiber.2.symm)).mp
      calc eqToHom z.fiber.2.symm ≫ ((stableMapFamily Y n β).map f).base.left
          = (eqToHom z.fiber.2.symm ≫ ((stableMapFamily Y n β).map f).base.left ≫
              eqToHom w.fiber.2) ≫ eqToHom w.fiber.2.symm := by
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        _ = f.base ≫ eqToHom w.fiber.2.symm := by rw [k']
        _ = eqToHom z.fiber.2.symm ≫ eqToHom z.fiber.2 ≫ f.base ≫
              eqToHom w.fiber.2.symm := by
            simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    show ((H.map f).base).left =
      eqToHom ((congrArg Over.left (hHbase z)).trans z.fiber.2) ≫ f.base ≫
        eqToHom ((congrArg Over.left (hHbase w)).trans w.fiber.2).symm
    rw [hHmapbase f, k2]
  have hs : ∀ z, (H.obj z).base.hom =
      eqToHom (Functor.congr_obj hH z) ≫ (M(Y,n,β)).str z.fiber := by
    intro z
    haveI := degreeStableMapProperty_isClosed Y n β
    have key (T : Scheme.{0}) (v : (totalProj (degreeStableMapProperty Y n β).fullsubcategory).Fiber T) :
        eqToHom v.2 ≫ (M(Y,n,β)).str v = v.1.base.hom := by
      obtain ⟨v, rfl⟩ := v
      exact Category.id_comp _
    exact (key z.base z.fiber).symm
  have hP : ∀ z, (degreeStableMapProperty A n
        (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β)).prop
      ⟨op (H.obj z).base⟩ (H.obj z).fiber := by
    intro z
    have hξ : (degreeStableMapProperty Y n β).prop
        ⟨op ((stableMapFamily Y n β).obj z).base⟩ ((stableMapFamily Y n β).obj z).fiber :=
      z.fiber.1.fiber.property
    change (degreeStableMapProperty A n
        (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β)).prop
      ⟨op ((stableMapFamily Y n β).obj z).base⟩
      ((qrrPostcompApp Y A j n ((stableMapFamily Y n β).obj z).base).obj
        ((stableMapFamily Y n β).obj z).fiber)
    apply degreeStableMapProperty_intro
    · have hdegY : markedMapDescendedDegreeOpen Y.structureMap n
          ((stableMapFamily Y n β).obj z).base ((stableMapFamily Y n β).obj z).fiber β = ⊤ :=
        degreeStableMapProperty_degree hξ
      change markedMapDescendedDegreeOpen A.structureMap n
        ((stableMapFamily Y n β).obj z).base
        ((qrrPostcompApp Y A j n ((stableMapFamily Y n β).obj z).base).obj
          ((stableMapFamily Y n β).obj z).fiber)
        (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β) = ⊤
      rw [eq_top_iff, ← hdegY]
      refine iSup₂_le fun U hU => iSup_le fun m => ?_
      let U₀ := Over.mk (U.ι ≫ ((stableMapFamily Y n β).obj z).base.hom)
      let i : U₀ ⟶ ((stableMapFamily Y n β).obj z).base := Over.homMk U.ι rfl
      let eta' := (qrrPostcompApp Y A j n m.T).obj m.eta
      have htheta : (((markedMapSlicePseudofunctor A.structureMap n).map m.phi.op.toLoc).toFunctor.obj eta') ≅
          (((markedMapSlicePseudofunctor A.structureMap n).map i.op.toLoc).toFunctor.obj
            ((qrrPostcompApp Y A j n ((stableMapFamily Y n β).obj z).base).obj
              ((stableMapFamily Y n β).obj z).fiber)) :=
        (eqToIso (qrrPostcompPull_app_eq Y A j n m.phi m.eta)).trans
          ((Functor.mapIso (qrrPostcompApp Y A j n U₀) m.theta).trans
            (eqToIso (qrrPostcompPull_app_eq Y A j n i ((stableMapFamily Y n β).obj z).fiber)).symm)
      let m' : FiniteTypeModelData A.structureMap n U₀
          (((markedMapSlicePseudofunctor A.structureMap n).map i.op.toLoc).toFunctor.obj
            ((qrrPostcompApp Y A j n ((stableMapFamily Y n β).obj z).base).obj
              ((stableMapFamily Y n β).obj z).fiber)) :=
        { T := m.T, finiteType := m.finiteType, eta := eta', phi := m.phi, theta := htheta }
      haveI : LocallyOfFiniteType m.T.hom := m.finiteType.1
      have hopen_le : finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n m.T m.eta β ≤
          finiteTypeHomologicalDegreeOpen A.scheme A.structureMap n m.T eta'
            (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β) := by
        haveI : LocallyOfFiniteType m.T.hom := m.finiteType.1
        intro t ht
        change t ∈ (↑(finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n m.T m.eta β) :
          Set m.T.left) at ht
        change t ∈ (↑(finiteTypeHomologicalDegreeOpen A.scheme A.structureMap n m.T eta'
          (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β)) :
          Set m.T.left)
        rw [coe_finiteTypeHomologicalDegreeOpen] at ht ⊢
        rw [mem_markedMapDegreeLocus_iff] at ht ⊢
        obtain ⟨Z, hZ, htZ, hfib⟩ := ht
        refine ⟨Z, hZ, htZ, fun s hs => ?_⟩
        have e := qrrPostcompPull_app_eq Y A j n s m.eta
        exact (congrArg (markedMapFibreDegree A.scheme A.structureMap n) e).trans
          ((qrrPostcompFibreDegree_point Y A j n _).trans (congrArg _ (hfib s hs)))
      refine le_trans ?_ (le_iSup₂_of_le U hU (le_iSup_of_le m' le_rfl))
      intro t ht
      obtain ⟨x, hx, rfl⟩ := ht
      exact ⟨x, hopen_le hx, rfl⟩
    · have hstabY := degreeStableMapProperty_stable hξ
      rw [stableMapObjectProperty_prop_iff] at hstabY ⊢
      rw [qrrPostcompApp_obj_of_obj]
      change PrestableMap.IsStableMap
        (((stableMapFamily Y n β).obj z).fiber.of.obj.postcomp
          (qrrPostcompTarget Y A j ((stableMapFamily Y n β).obj z).base)
          (qrrPostcompTarget_snd Y A j ((stableMapFamily Y n β).obj z).base))
      haveI : IsClosedImmersion (qrrPostcompTarget Y A j ((stableMapFamily Y n β).obj z).base) :=
        qrrPostcompTarget_isClosedImmersion Y A j _
      exact (isStableMap_postcomp_iff _ _ _).mpr hstabY
  obtain ⟨g, ε, hε⟩ := stableMapHom_of_family A n
    (IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β) H hH hs hP
  refine ⟨g, fun z => ⟨markedMapCurveMap (ε.inv.app z), markedMapCurveMap (ε.hom.app z),
      by
        show markedMapCurveMap (ε.inv.app z) ≫ markedMapCurveMap (ε.hom.app z) =
          𝟙 ((stableMapFamily Y n β).obj z).fiber.of.obj.curve.total
        simp only [← markedMapCurveMap_comp, ε.inv_hom_id_app, markedMapCurveMap_id]
        show 𝟙 (((stableMapFamily Y n β).obj z).fiber.of.obj.postcomp
            (qrrPostcompTarget Y A j ((stableMapFamily Y n β).obj z).base)
            (qrrPostcompTarget_snd Y A j ((stableMapFamily Y n β).obj z).base)).curve.total =
          𝟙 ((stableMapFamily Y n β).obj z).fiber.of.obj.curve.total
        simp only [PrestableMap.postcomp],
      by rw [← markedMapCurveMap_comp, ε.hom_inv_id_app, markedMapCurveMap_id]⟩,
    fun z => ⟨(ε.inv.app z).base, (ε.hom.app z).base,
      congrArg (fun t => t.base) (ε.inv_hom_id_app z),
      congrArg (fun t => t.base) (ε.hom_inv_id_app z)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨q, hq⟩ := hε z
    refine ⟨q.symm, ?_⟩
    show (ε.inv.app z).base.left = eqToHom q.symm
    have k : (ε.inv.app z).base.left ≫ (ε.hom.app z).base.left = 𝟙 _ :=
      congrArg (fun t => t.base.left) (ε.inv_hom_id_app z)
    rw [hq] at k
    rw [← cancel_mono (eqToHom q), k, eqToHom_trans, eqToHom_refl]
  · intro z
    have h := (markedMapCurveMap_cartesian (ε.inv.app z)).1.w
    exact h
  · intro z i
    have h := (markedMapCurveMap_cartesian (ε.inv.app z)).2.1 i
    exact h
  · intro z
    have h1 := (markedMapCurveMap_cartesian (ε.inv.app z)).2.2
    have hmapz : ((H.obj z).fiber.of.obj).map =
        ((stableMapFamily Y n β).obj z).fiber.of.obj.map ≫
          qrrPostcompTarget Y A j ((stableMapFamily Y n β).obj z).base := by
      show ((PrestableMap.postcompFunctor (qrrPostcompTarget Y A j ((stableMapFamily Y n β).obj z).base)
          (qrrPostcompTarget_snd Y A j ((stableMapFamily Y n β).obj z).base)).obj
            ((stableMapFamily Y n β).obj z).fiber.of.obj).map = _
      exact PrestableMap.postcompFunctor_obj_map _ _ _
    calc (markedMapCurveMap (ε.inv.app z)) ≫
          (fam(g,A,n,(IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β)).obj z).fiber.of.obj.map ≫
            pullback.fst A.structureMap
              (fam(g,A,n,(IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β)).obj z).base.hom =
        ((H.obj z).fiber.of.obj).map ≫
          pullback.fst A.structureMap ((stableMapFamily Y n β).obj z).base.hom := h1
      _ = ((stableMapFamily Y n β).obj z).fiber.of.obj.map ≫
            pullback.fst Y.structureMap ((stableMapFamily Y n β).obj z).base.hom ≫ j.left := by
        simp only [hmapz]
        simp only [Category.assoc]
        rw [qrrPostcompTarget_fst]
  · intro z w f
    have n1 := congrArg markedMapCurveMap (ε.inv.naturality f)
    rw [markedMapCurveMap_comp, markedMapCurveMap_comp, hHcurve f] at n1
    exact n1.symm

end HodgeAtoms




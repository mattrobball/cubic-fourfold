module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.marked_map_slice_pseudofunctor.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.postcomp_iff
public import HodgeAtoms.Nodes.def.concept.gw.finite_type_homological_degree_open.api.coe
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.marked_map_fibre_degree_postcomp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.integral_homology_map_iso
public import HodgeAtoms.Nodes.def.concept.gw.marked_map_fibre_degree_eq_of_iso
public import HodgeAtoms.Nodes.def.concept.gw.marked_map_fibre_degree_map_comp
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers

noncomputable section

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open AlgebraicTopology AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

variable {Y Y' : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (sY' : Y' ⟶ Spec (.of ℂ))
  (e : Y ≅ Y') (he : e.hom ≫ sY' = sY) (n : ℕ)

/-- The postcomposition map on the base-changed target for a target isomorphism. -/
def markedMapPostcompTarget (U : Over (Spec (.of ℂ))) :
    pullback sY U.hom ⟶ pullback sY' U.hom :=
  pullback.map sY U.hom sY' U.hom e.hom (𝟙 U.left) (𝟙 (Spec (.of ℂ)))
    (by rw [Category.comp_id, he]) (by simp)

theorem markedMapPostcompTarget_snd (U : Over (Spec (.of ℂ))) :
    markedMapPostcompTarget sY sY' e he U ≫ pullback.snd sY' U.hom =
      pullback.snd sY U.hom := by
  unfold markedMapPostcompTarget
  simp [pullback.map]

theorem markedMapPostcompTarget_fst (U : Over (Spec (.of ℂ))) :
    markedMapPostcompTarget sY sY' e he U ≫ pullback.fst sY' U.hom =
      pullback.fst sY U.hom ≫ e.hom := by
  unfold markedMapPostcompTarget
  simp [pullback.map]

/-- The induced target map changing `Y` to `Y'` after pullback along a slice morphism. -/
def markedMapPostcompPullTarget {U' U : Over (Spec (.of ℂ))} (a : U' ⟶ U) :
    pullback (pullback.snd sY U.hom) a.left ⟶ pullback sY U'.hom :=
  pullback.map (pullback.snd sY U.hom) a.left sY U'.hom (pullback.fst sY U.hom)
    (𝟙 U'.left) U.hom (by simp [pullback.condition]) (by simp)

theorem markedMapPostcompPullTarget_snd {U' U : Over (Spec (.of ℂ))} (a : U' ⟶ U) :
    markedMapPostcompPullTarget sY a ≫ pullback.snd sY U'.hom =
      pullback.snd (pullback.snd sY U.hom) a.left := by
  unfold markedMapPostcompPullTarget
  simp [pullback.map]

/-- The base-change of the target postcomposition map along a slice morphism. -/
def markedMapPostcompBaseChangeTarget {U' U : Over (Spec (.of ℂ))} (a : U' ⟶ U) :
    pullback (pullback.snd sY U.hom) a.left ⟶
      pullback (pullback.snd sY' U.hom) a.left :=
  pullback.map (pullback.snd sY U.hom) a.left (pullback.snd sY' U.hom) a.left
    (markedMapPostcompTarget sY sY' e he U) (𝟙 U'.left) (𝟙 U.left)
    (by simpa using (markedMapPostcompTarget_snd sY sY' e he U).symm) (by simp)

theorem markedMapPostcompBaseChangeTarget_snd {U' U : Over (Spec (.of ℂ))} (a : U' ⟶ U) :
    markedMapPostcompBaseChangeTarget sY sY' e he a ≫
        pullback.snd (pullback.snd sY' U.hom) a.left =
      pullback.snd (pullback.snd sY U.hom) a.left := by
  unfold markedMapPostcompBaseChangeTarget
  simp [pullback.map]

theorem markedMapPostcompTarget_pullback_square
    {U' U : Over (Spec (.of ℂ))} (a : U' ⟶ U) :
    markedMapPostcompBaseChangeTarget sY sY' e he a ≫ markedMapPostcompPullTarget sY' a =
      markedMapPostcompPullTarget sY a ≫ markedMapPostcompTarget sY sY' e he U' := by
  apply Limits.pullback.hom_ext
  · unfold markedMapPostcompBaseChangeTarget markedMapPostcompPullTarget
      markedMapPostcompTarget
    simp only [pullback.map, Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst]
  · unfold markedMapPostcompBaseChangeTarget markedMapPostcompPullTarget
    simp only [pullback.map, Category.assoc, pullback.lift_snd_assoc, pullback.lift_snd,
      Category.comp_id]
    simp [markedMapPostcompTarget_snd]

/-- Postcomposition with the base-changed target map on marked maps over `U`. -/
def markedMapPostcompApp (U : Over (Spec (.of ℂ))) :
    MarkedMapObject sY U.hom n ⥤ MarkedMapObject sY' U.hom n :=
  Functor.core (ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ PrestableMap.postcompFunctor (n := n)
      (markedMapPostcompTarget sY sY' e he U)
      (markedMapPostcompTarget_snd sY sY' e he U))
    (fun F => F.property))

theorem markedMapPostcompApp_obj_of_obj (U : Over (Spec (.of ℂ)))
    (η : MarkedMapObject sY U.hom n) :
    ((markedMapPostcompApp sY sY' e he n U).obj η).of.obj =
      (PrestableMap.postcompFunctor (n := n)
        (markedMapPostcompTarget sY sY' e he U)
        (markedMapPostcompTarget_snd sY sY' e he U)).obj η.of.obj := by
  rfl

theorem markedMapPostcompApp_obj_curve (U : Over (Spec (.of ℂ)))
    (η : MarkedMapObject sY U.hom n) :
    ((markedMapPostcompApp sY sY' e he n U).obj η).of.obj.curve = η.of.obj.curve := by
  unfold markedMapPostcompApp
  exact PrestableMap.postcompFunctor_obj_curve
    (markedMapPostcompTarget sY sY' e he U)
    (markedMapPostcompTarget_snd sY sY' e he U) η.of.obj

theorem markedMapPostcompApp_map_curve_heq (U : Over (Spec (.of ℂ)))
    {X X' : MarkedMapObject sY U.hom n} (φ : X ⟶ X') :
    HEq ((markedMapPostcompApp sY sY' e he n U).map φ).iso.hom.hom.curve.hom
      φ.iso.hom.hom.curve.hom := by
  unfold markedMapPostcompApp
  exact HEq.rfl

/-- `markedMapPull` on underlying curves is the base-change map of curves. -/
lemma markedMapPull_map_curve_hom
    {B Y : Scheme.{u}} (sY : Y ⟶ B) (m : ℕ)
    {A B' : Over B} (a : B' ⟶ A) {X X' : MarkedMapObject sY A.hom m} (ψ : X ⟶ X') :
    ((markedMapPull sY m a).map ψ).iso.hom.hom.curve.hom =
      Limits.pullback.map X.of.obj.curve.toBase a.left X'.of.obj.curve.toBase a.left
        ψ.iso.hom.hom.curve.hom (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, ψ.iso.hom.hom.curve.hom_comp_toBase]) (by simp) := by
  simp only [markedMapPull, Functor.core_map_iso_hom, ObjectProperty.lift_map,
    ObjectProperty.homMk_hom, Functor.comp_map, ObjectProperty.ι_map,
    TauCeti.AlgebraicGeometry.PrestableMap.pullbackFunctor_map]
  dsimp only [TauCeti.AlgebraicGeometry.PrestableMap.postcompFunctor]
  simp only [TauCeti.AlgebraicGeometry.PrestableMap.pullbackMap_curve,
    TauCeti.AlgebraicGeometry.PointedPrestableFamily.pullbackMap_hom]
  rfl

/-- `markedMapPull` on underlying prestable maps. -/
theorem markedMapPull_obj_of_obj {U' U : Over (Spec (.of ℂ))} (a : U' ⟶ U)
    (η : MarkedMapObject sY U.hom n) :
    ((markedMapPull sY n a).obj η).of.obj =
      (η.of.obj.pullback a.left).postcomp
        (markedMapPostcompPullTarget sY a) (markedMapPostcompPullTarget_snd sY a) := by
  rfl

theorem markedMapPull_obj_of_obj_map {U' U : Over (Spec (.of ℂ))} (a : U' ⟶ U)
    (η : MarkedMapObject sY U.hom n) :
    ((markedMapPull sY n a).obj η).of.obj.map =
      (η.of.obj.pullback a.left).map ≫ markedMapPostcompPullTarget sY a := by
  unfold markedMapPull
  rfl

theorem prestableMap_hom_eq_of_heq {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F₁ F₂ G₁ G₂ : PrestableMap q n} (hF : F₁ = F₂) (hG : G₂ = G₁)
    (φ : F₁ ⟶ G₁) (ψ : F₂ ⟶ G₂) (h : HEq φ.curve ψ.curve) :
    φ = eqToHom hF ≫ ψ ≫ eqToHom hG := by
  subst hF; subst hG; apply PrestableMap.hom_ext; simpa using eq_of_heq h

theorem core_eq_of_of_eq {C : Type*} [Category C] {a b : Core C} (h : a.of = b.of) :
    a = b := by
  cases a; cases b; cases h; rfl

/-- Postcomposition with a target isomorphism commutes with pullback on underlying prestable
maps. -/
theorem prestableMapPostcompSlice_pullback
    {U' U : Over (Spec (.of ℂ))} (a : U' ⟶ U) :
    PrestableMap.pullbackFunctor (q := pullback.snd sY U.hom) (n := n) a.left ⋙
        PrestableMap.postcompFunctor (n := n) (markedMapPostcompPullTarget sY a)
          (markedMapPostcompPullTarget_snd sY a) ⋙
        PrestableMap.postcompFunctor (n := n) (markedMapPostcompTarget sY sY' e he U')
          (markedMapPostcompTarget_snd sY sY' e he U') =
      PrestableMap.postcompFunctor (n := n) (markedMapPostcompTarget sY sY' e he U)
          (markedMapPostcompTarget_snd sY sY' e he U) ⋙
        PrestableMap.pullbackFunctor (q := pullback.snd sY' U.hom) (n := n) a.left ⋙
        PrestableMap.postcompFunctor (n := n) (markedMapPostcompPullTarget sY' a)
          (markedMapPostcompPullTarget_snd sY' a) := by
  refine CategoryTheory.Functor.ext (h_obj := fun F => ?_) (h_map := fun F F' φ => ?_)
  · rw [PrestableMap.mk.injEq]
    refine ⟨rfl, ?_⟩
    have hmap : ((F.postcomp (markedMapPostcompTarget sY sY' e he U)
          (markedMapPostcompTarget_snd sY sY' e he U)).pullback a.left).map =
        (F.pullback a.left).map ≫ markedMapPostcompBaseChangeTarget sY sY' e he a := by
      unfold markedMapPostcompBaseChangeTarget markedMapPostcompTarget
      dsimp only [PrestableMap.pullback, PrestableMap.postcomp, PointedPrestableFamily.pullback]
      ext <;> simp [pullback.map]
    have h1 : (((F.pullback a.left).map ≫ markedMapPostcompPullTarget sY a) ≫
        markedMapPostcompTarget sY sY' e he U') =
        (F.pullback a.left).map ≫
          (markedMapPostcompPullTarget sY a ≫ markedMapPostcompTarget sY sY' e he U') :=
      Category.assoc _ _ _
    have h2 : (F.pullback a.left).map ≫
          (markedMapPostcompPullTarget sY a ≫ markedMapPostcompTarget sY sY' e he U') =
        (F.pullback a.left).map ≫
          (markedMapPostcompBaseChangeTarget sY sY' e he a ≫
            markedMapPostcompPullTarget sY' a) :=
      congrArg (fun x => (F.pullback a.left).map ≫ x)
        (markedMapPostcompTarget_pullback_square sY sY' e he a).symm
    have h3 : (F.pullback a.left).map ≫
          (markedMapPostcompBaseChangeTarget sY sY' e he a ≫
            markedMapPostcompPullTarget sY' a) =
        ((F.pullback a.left).map ≫ markedMapPostcompBaseChangeTarget sY sY' e he a) ≫
          markedMapPostcompPullTarget sY' a :=
      (Category.assoc _ _ _).symm
    have h4 : (((F.pullback a.left).map ≫ markedMapPostcompBaseChangeTarget sY sY' e he a) ≫
          markedMapPostcompPullTarget sY' a) =
        ((((F.postcomp (markedMapPostcompTarget sY sY' e he U)
          (markedMapPostcompTarget_snd sY sY' e he U)).pullback a.left).map)) ≫
          markedMapPostcompPullTarget sY' a := by
      rw [hmap]
      rfl
    exact (heq_of_eq h1).trans ((heq_of_eq h2).trans ((heq_of_eq h3).trans (heq_of_eq h4)))
  · exact prestableMap_hom_eq_of_heq _ _ _ _ (by
      simp only [PrestableMap.postcompFunctor, PrestableMap.pullbackFunctor,
        Functor.comp_map, PrestableMap.pullbackMap_curve]
      rfl)

/-- Postcomposition with a target isomorphism commutes with pullback on marked maps. -/
theorem markedMapPostcompApp_pullback
    {U' U : Over (Spec (.of ℂ))} (a : U' ⟶ U) :
    markedMapPull sY n a ⋙ markedMapPostcompApp sY sY' e he n U' =
      markedMapPostcompApp sY sY' e he n U ⋙ markedMapPull sY' n a := by
  refine CategoryTheory.Functor.ext (h_obj := fun X => ?_) (h_map := fun X X' φ => ?_)
  · apply core_eq_of_of_eq
    apply ObjectProperty.FullSubcategory.ext
    exact congrArg (fun F => F.obj X.of.obj)
      (prestableMapPostcompSlice_pullback sY sY' e he n a)
  · exact markedMap_hom_eq_of_heq _ _ _ _ (by
      simp only [markedMapPostcompApp, markedMapPull,
        Functor.comp_map, Functor.core_map_iso_hom, ObjectProperty.lift_map,
        ObjectProperty.homMk_hom, ObjectProperty.ι_map, PrestableMap.pullbackFunctor_map]
      dsimp only [PrestableMap.postcompFunctor]
      simp only [PrestableMap.pullbackMap_curve]
      rfl)

/-- Object-level equality underlying the commutativity of target postcomposition with
pullback. -/
theorem prestableMapPostcompSlice_obj_eq
    {U' U : Over (Spec (.of ℂ))} (a : U' ⟶ U)
    (F : PrestableMap (pullback.snd sY U.hom) n) :
    (((F.pullback a.left).postcomp (markedMapPostcompPullTarget sY a)
          (markedMapPostcompPullTarget_snd sY a)).postcomp
        (markedMapPostcompTarget sY sY' e he U')
        (markedMapPostcompTarget_snd sY sY' e he U')) =
      (((F.postcomp (markedMapPostcompTarget sY sY' e he U)
          (markedMapPostcompTarget_snd sY sY' e he U)).pullback a.left).postcomp
        (markedMapPostcompPullTarget sY' a) (markedMapPostcompPullTarget_snd sY' a)) := by
  rw [PrestableMap.mk.injEq]
  refine ⟨rfl, ?_⟩
  have hmap : ((F.postcomp (markedMapPostcompTarget sY sY' e he U)
        (markedMapPostcompTarget_snd sY sY' e he U)).pullback a.left).map =
      (F.pullback a.left).map ≫ markedMapPostcompBaseChangeTarget sY sY' e he a := by
    unfold markedMapPostcompBaseChangeTarget markedMapPostcompTarget
    dsimp only [PrestableMap.pullback, PrestableMap.postcomp, PointedPrestableFamily.pullback]
    ext <;> simp [pullback.map]
  have h1 : (((F.pullback a.left).map ≫ markedMapPostcompPullTarget sY a) ≫
      markedMapPostcompTarget sY sY' e he U') =
      (F.pullback a.left).map ≫
        (markedMapPostcompPullTarget sY a ≫ markedMapPostcompTarget sY sY' e he U') :=
    Category.assoc _ _ _
  have h2 : (F.pullback a.left).map ≫
        (markedMapPostcompPullTarget sY a ≫ markedMapPostcompTarget sY sY' e he U') =
      (F.pullback a.left).map ≫
        (markedMapPostcompBaseChangeTarget sY sY' e he a ≫
          markedMapPostcompPullTarget sY' a) :=
    congrArg (fun x => (F.pullback a.left).map ≫ x)
      (markedMapPostcompTarget_pullback_square sY sY' e he a).symm
  have h3 : (F.pullback a.left).map ≫
        (markedMapPostcompBaseChangeTarget sY sY' e he a ≫
          markedMapPostcompPullTarget sY' a) =
      ((F.pullback a.left).map ≫ markedMapPostcompBaseChangeTarget sY sY' e he a) ≫
        markedMapPostcompPullTarget sY' a :=
    (Category.assoc _ _ _).symm
  have h4 : (((F.pullback a.left).map ≫ markedMapPostcompBaseChangeTarget sY sY' e he a) ≫
        markedMapPostcompPullTarget sY' a) =
      ((((F.postcomp (markedMapPostcompTarget sY sY' e he U)
        (markedMapPostcompTarget_snd sY sY' e he U)).pullback a.left).map)) ≫
        markedMapPostcompPullTarget sY' a := by
    rw [hmap]
    rfl
  exact (heq_of_eq h1).trans ((heq_of_eq h2).trans ((heq_of_eq h3).trans (heq_of_eq h4)))

/-- Component isomorphism for postcomposition naturality along a slice morphism. -/
noncomputable def markedMapPostcompNatObj
    {A B : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (f : A ⟶ B)
    (η : (markedMapSlicePseudofunctor sY n).obj A) :
    ((markedMapPull sY n f.as.unop ⋙
        markedMapPostcompApp sY sY' e he n B.as.unop).obj η) ≅
      ((markedMapPostcompApp sY sY' e he n A.as.unop ⋙
        markedMapPull sY' n f.as.unop).obj η) := by
  let F0 : PrestableMap (pullback.snd sY A.as.unop.hom) n := η.of.obj
  have hobj := prestableMapPostcompSlice_obj_eq sY sY' e he n f.as.unop F0
  have hmapHEq := (PrestableMap.mk.inj hobj).2
  have hmap : (((F0.pullback f.as.unop.left).postcomp (markedMapPostcompPullTarget sY f.as.unop)
        (markedMapPostcompPullTarget_snd sY f.as.unop)).postcomp
        (markedMapPostcompTarget sY sY' e he B.as.unop)
        (markedMapPostcompTarget_snd sY sY' e he B.as.unop)).map =
      (((F0.postcomp (markedMapPostcompTarget sY sY' e he A.as.unop)
        (markedMapPostcompTarget_snd sY sY' e he A.as.unop)).pullback f.as.unop.left).postcomp
      (markedMapPostcompPullTarget sY' f.as.unop)
      (markedMapPostcompPullTarget_snd sY' f.as.unop)).map :=
    eq_of_heq hmapHEq
  refine Core.isoMk (ObjectProperty.isoMk _ (PrestableMap.isoMk
    (PointedPrestableFamily.isoMk (Iso.refl _) (Category.id_comp _)
      (fun _ => Category.comp_id _)) ?_))
  erw [PointedPrestableFamily.isoMk_hom_hom, Category.id_comp]
  exact hmap.symm

theorem markedMapPostcompNatObj_hom_curve_heq
    {A B : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (f : A ⟶ B)
    (η : (markedMapSlicePseudofunctor sY n).obj A) :
    HEq (markedMapPostcompNatObj sY sY' e he n f η).hom.iso.hom.hom.curve.hom
      (𝟙 (η.of.obj.curve.pullback f.as.unop.left).total) := by
  unfold markedMapPostcompNatObj
  dsimp only
  simp only [Core.isoMk_hom_iso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
    PrestableMap.isoMk_hom_curve]
  erw [PointedPrestableFamily.isoMk_hom_hom]
  rfl

end HodgeAtoms

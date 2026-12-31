module

public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.three_pointed_line_trivial
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_unique_values
import HodgeAtoms.Nodes.«def».stack_layer.constant_strong_trans
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.family_coordinate_to_line
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.api

/-!
# The marked cotangent line of class-zero three-marked stable maps is trivial
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The components of the morphism between equal pseudofunctors are casts. -/
theorem eqToHom_strongTrans_app_obj {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Cat} (h : F = G)
    (a : B) (x : F.obj a) :
    ((eqToHom h : F ⟶ G).app a).toFunctor.obj x =
      cast (congrArg (fun H : B ⥤ᵖ Cat => (H.obj a : Type _)) h) x := by
  subst h
  rfl

/-- Functors which agree up to an equality of their sources have the same values. -/
theorem exists_obj_eq_of_heq {X Y C : Cat.{1, 1}} (h : X = Y) {F : X ⥤ C} {G : Y ⥤ C}
    (hFG : F ≍ G) (x : X) : ∃ y : Y, F.obj x = G.obj y := by
  subst h
  exact ⟨x, by rw [eq_of_heq hFG]⟩

set_option backward.isDefEq.respectTransparency false in
/-- The values of a universe-lifted morphism followed by a whiskered one. -/
theorem liftStrongTrans_comp_whiskerLeft_app_obj {K K' : Type 1} [Bicategory.{0, 0} K]
    [Bicategory.{0, 0} K'] (π : K' ⥤ᵖ K) {M : K ⥤ᵖ Cat.{0, 1}} {N : K ⥤ᵖ Cat.{1, 1}}
    {A : K' ⥤ᵖ Cat.{0, 1}} (d : A ⟶ π.comp M)
    (ha : (π.comp M).comp catULift.{1} = π.comp (M.comp catULift.{1}))
    (W : M.comp catULift.{1} ⟶ N) (a : K') (ζ : A.obj a) :
    ((liftStrongTrans.{1} d ≫ eqToHom ha ≫ π.whiskerLeft W).app a).toFunctor.obj
        (ULiftHom.objUp.{1, 1} ζ) =
      (W.app (π.obj a)).toFunctor.obj (ULiftHom.objUp.{1, 1} ((d.app a).toFunctor.obj ζ)) := by
  let z : ((π.comp M).comp catULift.{1}).obj a := ULiftHom.objUp.{1, 1} ((d.app a).toFunctor.obj ζ)
  have h : ((eqToHom ha).app a).toFunctor.obj z = z := by
    rw [eqToHom_strongTrans_app_obj]
    exact eq_of_heq (cast_heq _ _)
  exact congrArg (W.app (π.obj a)).toFunctor.obj h

set_option backward.isDefEq.respectTransparency false in
/-- If a universe-lifted morphism followed by a whiskered one agrees on a fibre with a second
morphism, up to an equality of the source fibres, then its values there are values of the second. -/
theorem exists_app_obj_eq_of_heq {K K' : Type 1} [Bicategory.{0, 0} K]
    [Bicategory.{0, 0} K'] (π : K' ⥤ᵖ K) {M : K ⥤ᵖ Cat.{0, 1}} {N : K ⥤ᵖ Cat.{1, 1}}
    {A : K' ⥤ᵖ Cat.{0, 1}} {A' : K ⥤ᵖ Cat.{0, 1}} (d : A ⟶ π.comp M)
    (ha : (π.comp M).comp catULift.{1} = π.comp (M.comp catULift.{1}))
    (W : M.comp catULift.{1} ⟶ N) (g : A'.comp catULift.{1} ⟶ N) (a : K')
    (hA : A.obj a = A'.obj (π.obj a))
    (h : ((liftStrongTrans.{1} d ≫ eqToHom ha ≫ π.whiskerLeft W).app a).toFunctor ≍
      (g.app (π.obj a)).toFunctor) (ζ : A.obj a) :
    ∃ y : (A'.comp catULift.{1}).obj (π.obj a),
      (W.app (π.obj a)).toFunctor.obj (ULiftHom.objUp.{1, 1} ((d.app a).toFunctor.obj ζ)) =
        (g.app (π.obj a)).toFunctor.obj y := by
  obtain ⟨y, hy⟩ := exists_obj_eq_of_heq (congrArg catULift.{1}.obj hA) h
    (ULiftHom.objUp.{1, 1} ζ)
  exact ⟨y, (liftStrongTrans_comp_whiskerLeft_app_obj π d ha W a ζ).symm.trans hy⟩

/-- The fibres of a coherent action are the fibres of the pseudofunctor acted on. -/
theorem coherentGroupPresheafAction_obj_eq {C : Type*} [Category* C] {G : Cᵒᵖ ⥤ GrpCat}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} (A : CoherentGroupPresheafAction G F) (a) :
    A.action.obj a = F.obj ⟨a.as.base⟩ := by
  obtain ⟨⟨b, x⟩⟩ := a
  exact congrArg (fun H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat => H.obj ⟨b⟩) A.restrict

/-- The curve underlying a value of the forgetful morphism of a pullback-closed family of maps. -/
theorem forgetfulMorphismOn_app_obj_of {S Y : Scheme.{0}} {sY : Y ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (T : LocallyDiscrete (Over S)ᵒᵖ) (x : (P.fullsubcategory.comp catULift.{1}).obj T) :
    (((forgetfulMorphismOn P).app T).toFunctor.obj x).obj.of =
      MarkedCurveFamily.ofPointed (ULiftHom.objDown.{1, 1} x : P.fullsubcategory.obj T).obj.of.obj.curve :=
  rfl

/-- The family underlying an object of the stack of marked curves. -/
theorem markedCurveStackLiftToFamilies_app_obj_of (n : ℕ) (S : Scheme.{0})
    (T : LocallyDiscrete (Over S)ᵒᵖ) (z : (prestableCurveStack n S).obj T) :
    (((markedCurveStackLiftToFamilies n S).app T).toFunctor.obj (ULiftHom.objUp.{1, 1} z)).obj.of =
      (ShrinkHoms.fromShrinkHoms z).obj.of :=
  rfl

section Value

variable (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) (a)
    (ζ : (degreeStableMapCoherentAction Y T hT n β).action.obj a)

/-- The value of the labelled forgetting is a value of the ordinary one. -/
theorem stableMapLabelledCurveForgetting_app_obj :
    letI := degreeStableMapProperty_isClosed Y n β
    ∃ y : ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}).obj ⟨a.as.base⟩,
      ((markedCurveStackLiftToFamilies n (Spec (CommRingCat.of ℂ))).app ⟨a.as.base⟩).toFunctor.obj
        (ULiftHom.objUp.{1, 1}
          (((stableMapLabelledCurveForgetting Y T hT n β).choose.app a).toFunctor.obj ζ)) =
      ((degreeForgetfulMorphism Y n β).app ⟨a.as.base⟩).toFunctor.obj y := by
  let := degreeStableMapProperty_isClosed Y n β
  exact exists_app_obj_eq_of_heq
    (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
    (stableMapLabelledCurveForgetting Y T hT n β).choose _
    (markedCurveStackLiftToFamilies n (Spec (CommRingCat.of ℂ))) (degreeForgetfulMorphism Y n β) a
    (coherentGroupPresheafAction_obj_eq (degreeStableMapCoherentAction Y T hT n β) a)
    ((stableMapLabelledCurveForgetting Y T hT n β).choose_spec.1.1 a) ζ

/-- The labelled forgetting of the target sends a stable map to its curve. -/
theorem stableMapLabelledCurveForgetting_value :
    letI := degreeStableMapProperty_isClosed Y n β
    ∃ ζ' : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨a.as.base⟩,
      Nonempty ((ShrinkHoms.fromShrinkHoms
        (((stableMapLabelledCurveForgetting Y T hT n β).choose.app a).toFunctor.obj ζ)).obj.of ≅
        MarkedCurveFamily.ofPointed ζ'.obj.of.obj.curve) := by
  let := degreeStableMapProperty_isClosed Y n β
  obtain ⟨y, hy⟩ := stableMapLabelledCurveForgetting_app_obj Y T hT n β a ζ
  exact ⟨ULiftHom.objDown.{1, 1} y, ⟨eqToIso
    ((markedCurveStackLiftToFamilies_app_obj_of n (Spec (CommRingCat.of ℂ)) ⟨a.as.base⟩ _).symm.trans
      ((congrArg (fun w => w.obj.of) hy).trans
        (forgetfulMorphismOn_app_obj_of (degreeStableMapProperty Y n β) ⟨a.as.base⟩ y)))⟩⟩

end Value

/-- Every object of the extension of a pseudofunctor on a slice comes from the slice. -/
theorem exists_inclFibre_obj_eq {S : Scheme.{0}} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {V : Scheme.{0}} (x : (totalProj F).Fiber V) :
    ∃ (g : V ⟶ S) (q : F.obj ⟨op (Over.mk g)⟩), (inclFibre (F := F) V g).obj q = x :=
  ⟨SliceExtension.g x, _, SliceExtension.mk_eta x⟩

variable (Y : SmoothProjectiveComplexVariety) (T : Grp (Over (Spec (CommRingCat.of ℂ))))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)

set_option backward.isDefEq.respectTransparency false in
/-- On the quotient of the stack of three-marked stable maps of class zero, the cotangent line at
each marking is trivial: the curves are all the projective line with the same three markings. -/
theorem IsStableMapQuotientMarkedLine.nonempty_iso_unit_of_class_zero (i : Fin 3)
    (L : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)))
      (stableMapEquivariantChowStack Y T hT 3 0 ρ).stack
      (stableMapEquivariantChowStack Y T hT 3 0 ρ).action).X)
    (h : IsStableMapQuotientMarkedLine Y T hT 3 0 ρ i L) :
    Nonempty (L.carrier ≅ (stackFiniteLocallyFree_unit _).carrier) := by
  obtain ⟨hG, hS, hB, d, j, b, curveLine, hev, ⟨hj, -⟩, ⟨e⟩, hrep, ⟨l⟩⟩ :=
    (isStableMapQuotientMarkedLine_iff Y T hT 3 0 ρ i L).mp h
  obtain ⟨ξ, hξ⟩ := exists_smooth_three_pointed_complex
  letI := degreeStableMapProperty_isClosed Y 3 0
  let P := stackActionQuotientSlicePresentation (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)))
      (stableMapEquivariantChowStack Y T hT 3 0 ρ).stack
      (stableMapEquivariantChowStack Y T hT 3 0 ρ).action
  obtain ⟨d', hd'⟩ := exists_constant_strongTrans P.1
    (prestableCurveStack 3 (Spec (CommRingCat.of ℂ))) ξ
  have line' (U : Over (Spec (CommRingCat.of ℂ))) (x : P.1.obj ⟨op U⟩) :=
    markedCurveStack_smooth_of_iso (hd' ⟨op U⟩ x (Over.mkIdTerminal.from U)).some.symm
      (markedCurveStack_map_smooth (Over.mkIdTerminal.from U).left ξ hξ)
  obtain ⟨ε, -⟩ := hev.existsIso_of_unique_values (d' := d') (by
    intro t k ζ f
    obtain ⟨ζ', hζ⟩ := stableMapLabelledCurveForgetting_value Y T hT 3 0 k ζ
    exact nonempty_unique_markedCurveStack_hom k.as.base.unop.hom _ _
      (markedCurveStack_map_smooth f.left _ (line' t.base t.fiber))
      ⟨ζ'.obj.of.obj.curve, ζ'.obj.of.property,
        smooth_curve_of_degree_zero_three_pointed Y k.as.base.unop ζ', hζ⟩)
  have line (U : Over (Spec (CommRingCat.of ℂ))) (x : P.1.obj ⟨op U⟩) := by
    let t : P.1.CoGrothendieck := ⟨U, x⟩
    let f := ε.hom.app t
    have : IsIso f.fiber := (hB.1 (op U)).all_isIso f.fiber
    exact markedCurveStack_smooth_of_iso (asIso f.fiber).symm
      (markedCurveStack_map_smooth f.base.left _ (line' U x))
  obtain ⟨u⟩ := stackLine_pullback_iso_unit_of_smooth_three_pointed
    (stackActionQuotient (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)))
      (stableMapEquivariantChowStack Y T hT 3 0 ρ).stack
      (stableMapEquivariantChowStack Y T hT 3 0 ρ).action) hG hS b curveLine hrep.rank_eq_one (by
    intro V x
    obtain ⟨g, q, rfl⟩ := exists_inclFibre_obj_eq (F := P.1) x
    have h1 := CategoryTheory.Functor.congr_obj (hj (Over.mk g)) q
    have e' := ((Cat.Hom.toNatIso ((Pseudofunctor.StrongTrans.isoApp e ⟨op (Over.mk g)⟩))).app q)
    exact markedCurveStack_smooth_of_iso
      (e'.symm ≪≫ (b.app ⟨op V⟩).toFunctor.mapIso (eqToIso h1)) (line (Over.mk g) q))
  exact ⟨l ≪≫ u⟩

end HodgeAtoms.Stack

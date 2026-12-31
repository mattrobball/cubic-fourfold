module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_stack
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.evaluation_reindex
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.forgetful_reindex.naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice.naturality_app.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.action_reindex
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.concrete_eqs
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.exists_unique
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.exists_unique_generic
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.witness
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Base" => Spec (CommRingCat.of ℂ)
variable (Y : SmoothProjectiveComplexVariety) (T : Grp (Over Base)) (hT : IsSplitTorusOver T)
  [ModObj T.X Y.over] (n : ℕ)
  (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))

/-- Abstract specialization of `exists_unique_of_lift_eq` to a folded witness and an opaque
composite `L = reassoc ≫ π.whiskerLeft W`, avoiding kernel unfolding of `B'` or `L`. -/
private theorem lift_witness_spec
    {K K' : Type 1} [Bicategory.{0, 0} K] [Bicategory.{0, 0} K']
    (π : K' ⥤ᵖ K)
    (A : K' ⥤ᵖ Cat.{0, 1}) (A' : K ⥤ᵖ Cat.{0, 1}) (B : K ⥤ᵖ Cat.{0, 1})
    (B' : K' ⥤ᵖ Cat.{0, 1}) (hB' : B' = π.comp B)
    (F : K ⥤ᵖ Cat.{1, 1}) (W : B.comp catULift.{1} ⟶ F)
    (ord : (A'.comp catULift.{1}) ⟶ F)
    (ha : (π.comp B).comp catULift.{1} = π.comp (B.comp catULift.{1}))
    (reassoc : B'.comp catULift.{1} ⟶ π.comp (B.comp catULift.{1}))
    (hreassoc : HEq reassoc (eqToHom ha))
    (L : B'.comp catULift.{1} ⟶ π.comp F)
    (hL : L = reassoc ≫ π.whiskerLeft W)
    (d₀ : A ⟶ B')
    (baseObj : K' → K) (hbaseObj : ∀ a, baseObj a = π.obj a)
    (tr : ∀ a : K', (A.comp catULift.{1}).obj a → (A'.comp catULift.{1}).obj (π.obj a))
    (hing : ∃ R : ∀ T : K, B.obj T ⥤ F.obj T,
      (∀ T : K, ∀ {X Y : B.obj T}, (R T).obj X = (R T).obj Y → X = Y) ∧
      (∀ T : K, ∀ {X Y : B.obj T} (f g : X ⟶ Y), (R T).map f = (R T).map g → f = g) ∧
      (∀ T : K, (W.app T).toFunctor =
        (ULiftHom.down : ULiftHom.{1} (B.obj T) ⥤ B.obj T) ⋙ R T) ∧
      (∀ {T₁ T₂ : K} (g : T₁ ⟶ T₂) (z : B.obj T₁),
        (F.map g).toFunctor.obj ((R T₁).obj z) = (R T₂).obj ((B.map g).toFunctor.obj z)) ∧
      (∀ {T₁ T₂ : K} (g : T₁ ⟶ T₂) (z : B.obj T₁),
        (W.naturality g).hom.toNatTrans.app (ULiftHom.objUp.{1, 1} z) ≍
          𝟙 ((R T₂).obj ((B.map g).toFunctor.obj z))) ∧
      (∀ a : K',
        ((ULiftHom.down : ULiftHom.{1} (A.obj a) ⥤ A.obj a) ⋙ (d₀.app a).toFunctor ⋙
          (ULiftHom.up : B'.obj a ⥤ ULiftHom.{1} (B'.obj a)) ⋙
          (eqToHom (congrArg (fun P : K' ⥤ᵖ Cat.{0, 1} => (P.comp catULift.{1}).obj a) hB')).toFunctor ⋙
          (W.app (π.obj a)).toFunctor) ≍ (ord.app (π.obj a)).toFunctor) ∧
      (∀ {a b : K'} (f : a ⟶ b) (ξ : (A.comp catULift.{1}).obj a),
        (R (π.obj b)).map
          ((eqToHom (congrArg (fun P : K' ⥤ᵖ Cat.{0, 1} => P.obj b) hB')).toFunctor.map
            ((d₀.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{1, 1} ξ))) ≍
          (ord.naturality (π.map f)).hom.toNatTrans.app (tr a ξ))) :
    let lifted := liftStrongTrans.{1} d₀ ≫ L
    (∀ a, (lifted.app a).toFunctor ≍ (ord.app (baseObj a)).toFunctor) ∧
    ∀ {a b} (f : a ⟶ b) (ξ : (A.comp catULift.{1}).obj a),
      (lifted.naturality f).hom.toNatTrans.app ξ ≍
        (ord.naturality (π.map f)).hom.toNatTrans.app (tr a ξ) := by
  subst hL
  subst hB'
  obtain rfl : reassoc = eqToHom ha := eq_of_heq hreassoc
  obtain ⟨R, hRobj, hRmap, hWapp, hRnat, hWnat, hApp₀, hNat₀⟩ := hing
  have hApp₀' : ∀ a : K',
      ((ULiftHom.down : ULiftHom.{1} (A.obj a) ⥤ A.obj a) ⋙ (d₀.app a).toFunctor ⋙
        (ULiftHom.up : B.obj (π.obj a) ⥤ ULiftHom.{1} (B.obj (π.obj a))) ⋙
        (W.app (π.obj a)).toFunctor) ≍ (ord.app (π.obj a)).toFunctor := by
    intro a
    have h := hApp₀ a
    rw [eqToHom_refl] at h
    exact (heq_of_eq (congrArg
      (fun G => ULiftHom.down ⋙ (d₀.app a).toFunctor ⋙ ULiftHom.up ⋙ G)
      (Functor.id_comp (W.app (π.obj a)).toFunctor).symm)).trans h
  have hNat₀' : ∀ {a b : K'} (f : a ⟶ b) (ξ : (A.comp catULift.{1}).obj a),
      (R (π.obj b)).map ((d₀.naturality f).hom.toNatTrans.app
          (ULiftHom.objDown.{1, 1} ξ)) ≍
        (ord.naturality (π.map f)).hom.toNatTrans.app (tr a ξ) := by
    intro a b f ξ
    simpa [eqToHom_refl] using hNat₀ f ξ
  exact ⟨exists_app_of_lift_eq π A A' B F W ord ha d₀ baseObj hbaseObj tr R
      hRobj hRmap hWapp hRnat hWnat hApp₀' hNat₀',
    exists_nat_of_lift_eq π A A' B F W ord ha d₀ baseObj hbaseObj tr R
      hRobj hRmap hWapp hRnat hWnat hApp₀' hNat₀'⟩

set_option backward.isDefEq.respectTransparency false in
/-- Middle-layer specialization of `lift_witness_spec` over opaque `P`, `F`, `W`, `ordinary`,
`d₀`, and `L`, mirroring `stableMapLabelledCurveForgetting_lift` so the kernel never unfolds the
concrete stacks while matching `choose_spec.2`. -/
private theorem stableMapLabelledCurveForgetting_lift_witness
    :
    let S := Base
    letI := degreeStableMapProperty_isClosed Y n β
    let A := degreeStableMapCoherentAction Y T hT n β
    ∀ (P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}),
    let B := trivialCoherentAction (yonedaGrp.obj T) P
    let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
    ∀ (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1})
      (W : P.comp catULift.{1} ⟶ F)
      (ordinary : (degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1} ⟶ F)
      (d₀ : A.action ⟶ B.action),
    let hB := trivialCoherentAction_action_eq (yonedaGrp.obj T) P
    (∃ R : ∀ U : LocallyDiscrete (Over S)ᵒᵖ, P.obj U ⥤ F.obj U,
      (∀ U, ∀ {X₁ X₂ : P.obj U}, (R U).obj X₁ = (R U).obj X₂ → X₁ = X₂) ∧
      (∀ U, ∀ {X₁ X₂ : P.obj U} (f g : X₁ ⟶ X₂), (R U).map f = (R U).map g → f = g) ∧
      (∀ U, (W.app U).toFunctor =
        (ULiftHom.down : ULiftHom.{1} (P.obj U) ⥤ P.obj U) ⋙ R U) ∧
      (∀ {U₁ U₂ : LocallyDiscrete (Over S)ᵒᵖ} (g : U₁ ⟶ U₂) (z : P.obj U₁),
        (F.map g).toFunctor.obj ((R U₁).obj z) = (R U₂).obj ((P.map g).toFunctor.obj z)) ∧
      (∀ {U₁ U₂ : LocallyDiscrete (Over S)ᵒᵖ} (g : U₁ ⟶ U₂) (z : P.obj U₁),
        (W.naturality g).hom.toNatTrans.app (ULiftHom.objUp.{1, 1} z) ≍
          𝟙 ((R U₂).obj ((P.map g).toFunctor.obj z))) ∧
      (∀ a : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T))),
        ((ULiftHom.down : ULiftHom.{1} (A.action.obj a) ⥤ A.action.obj a) ⋙ (d₀.app a).toFunctor ⋙
          (ULiftHom.up : B.action.obj a ⥤ ULiftHom.{1} (B.action.obj a)) ⋙
          (eqToHom (congrArg (fun Q : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T))) ⥤ᵖ Cat.{0, 1} =>
            (Q.comp catULift.{1}).obj a) hB)).toFunctor ⋙
          (W.app (π.obj a)).toFunctor) ≍ (ordinary.app (π.obj a)).toFunctor) ∧
      (∀ {a b : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T)))} (f : a ⟶ b)
          (ξ : (A.action.comp catULift.{1}).obj a),
        (R (π.obj b)).map
          ((eqToHom (congrArg (fun Q : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T))) ⥤ᵖ Cat.{0, 1} =>
            Q.obj b) hB)).toFunctor.map
            ((d₀.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{1, 1} ξ))) ≍
          (ordinary.naturality (π.map f)).hom.toNatTrans.app ξ)) →
    have ha : (π.comp P).comp catULift.{1} =
          π.comp (P.comp catULift.{1}) := by
        simp only [Pseudofunctor.comp, Pseudofunctor.mk.injEq]
        constructor
        · rfl
        · constructor <;> apply heq_of_eq <;> funext <;> apply Iso.ext <;>
            simp [PrelaxFunctor.map₂Iso] <;> rfl
    let reassoc := eqToHom ha
    ∀ (L : B.action.comp catULift.{1} ⟶ π.comp F),
      L = reassoc ≫ π.whiskerLeft W →
    let lifted := liftStrongTrans.{1} d₀ ≫ L
    (∀ a, (lifted.app a).toFunctor ≍ (ordinary.app ⟨a.as.base⟩).toFunctor) ∧
    ∀ {a b} (f : a ⟶ b) (ξ : (A.action.comp catULift.{1}).obj a),
      (lifted.naturality f).hom.toNatTrans.app ξ ≍
        (ordinary.naturality (π.map f)).hom.toNatTrans.app ξ := by
  let := degreeStableMapProperty_isClosed Y n β
  refine fun P F W ordinary d₀ ingredients => ?_
  intro ha _reassoc L hL
  exact lift_witness_spec
    (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
    (degreeStableMapCoherentAction Y T hT n β).action
    (degreeStableMapProperty Y n β).fullsubcategory
    P (trivialCoherentAction (yonedaGrp.obj T) P).action
    (trivialCoherentAction_action_eq (yonedaGrp.obj T) P)
    F W ordinary ha (eqToHom ha) HEq.rfl L hL d₀
    (fun a => ⟨a.as.base⟩) (deloopedPresheaf_forget_obj_eq (yonedaGrp.obj T))
    (fun _ ξ => ξ) ingredients

set_option backward.isDefEq.respectTransparency false in
/-- The unique transformation chosen by `stableMapLabelledCurveForgetting` equals its explicit
witness `stableMapLabelledCurveForgettingWitness`. -/
theorem stableMapLabelledCurveForgetting_choose_eq_witness :
    letI := degreeStableMapProperty_isClosed Y n β
    (stableMapLabelledCurveForgetting Y T hT n β).choose =
      stableMapLabelledCurveForgettingWitness Y T hT n β := by
  let := degreeStableMapProperty_isClosed Y n β
  refine ((stableMapLabelledCurveForgetting Y T hT n β).choose_spec.2
    (stableMapLabelledCurveForgettingWitness Y T hT n β) ?_).symm
  extract_lets +onlyGivenNames ha reassoc
  generalize hL : (CategoryStruct.comp
      (X := (trivialCoherentAction (yonedaGrp.obj T)
        (prestableCurveStack n Base)).action.comp catULift.{1})
      (Y := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor.comp
        ((prestableCurveStack n Base).comp catULift.{1}))
      (Z := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor.comp
        ((Over.forget Base).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)))
      reassoc ((Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor.whiskerLeft
        (markedCurveStackLiftToFamilies n Base))) = L
  exact stableMapLabelledCurveForgetting_lift_witness Y T hT n β
    (prestableCurveStack n Base)
    ((Over.forget Base).op.toPseudofunctor.comp (markedCurveFamilies.{0} n))
    (markedCurveStackLiftToFamilies n Base)
    (degreeForgetfulMorphism Y n β)
    (stableMapLabelledCurveForgettingWitness Y T hT n β)
    (stableMapLabelledCurveForgetting_ingredients_folded Y T hT n β)
    L hL.symm

set_option backward.isDefEq.respectTransparency false in
/-- On each Grothendieck fibre, lifting the chosen labelled curve-forgetting transformation and
applying `markedCurveStackLiftToFamilies` is heterogeneously equal to the component functor of
`degreeForgetfulMorphism`. -/
private theorem stableMapLabelledCurveForgetting_choose_app_heq
    (a : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T)))) :
    letI := degreeStableMapProperty_isClosed Y n β
    let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
    HEq
      ((ULiftHom.down : ULiftHom.{1} ((degreeStableMapCoherentAction Y T hT n β).action.obj a) ⥤
          (degreeStableMapCoherentAction Y T hT n β).action.obj a) ⋙
        ((stableMapLabelledCurveForgetting Y T hT n β).choose.app a).toFunctor ⋙
        (ULiftHom.up : (prestableCurveStack n Base).obj (π.obj a) ⥤
          ULiftHom.{1} ((prestableCurveStack n Base).obj (π.obj a))) ⋙
        ((markedCurveStackLiftToFamilies n Base).app (π.obj a)).toFunctor)
      ((degreeForgetfulMorphism Y n β).app ⟨a.as.base⟩).toFunctor := by
  let := degreeStableMapProperty_isClosed Y n β
  rw [stableMapLabelledCurveForgetting_choose_eq_witness]
  exact stableMapLabelledCurveForgettingWitness_app_toFunctor Y T hT n β a

set_option backward.isDefEq.respectTransparency false in
/-- Along any Grothendieck arrow, unshrinking the forward naturality component of the chosen
labelled curve-forgetting transformation is heterogeneously equal to that of
`degreeForgetfulMorphism`. -/
private theorem stableMapLabelledCurveForgetting_choose_naturality_heq
    {a b : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T)))} (f : a ⟶ b)
    (x : (degreeStableMapCoherentAction Y T hT n β).action.obj a) :
    letI := degreeStableMapProperty_isClosed Y n β
    let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
    HEq
      ((ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
        ((Over.forget Base).op.toPseudofunctor.obj (π.obj b)))).map
        (((stableMapLabelledCurveForgetting Y T hT n β).choose.naturality f).hom.toNatTrans.app x))
      (((degreeForgetfulMorphism Y n β).naturality (π.map f)).hom.toNatTrans.app
        (ULiftHom.objUp.{1, 1} x)) := by
  let := degreeStableMapProperty_isClosed Y n β
  rw [stableMapLabelledCurveForgetting_choose_eq_witness]
  exact stableMapLabelledCurveForgettingWitness_naturality_app Y T hT n β f (ULiftHom.objUp.{1, 1} x)

set_option backward.isDefEq.respectTransparency false in
/-- On each object of a fibre, relabelling stable maps and then forgetting the map gives the same
marked curve family as forgetting the map and then renumbering the markings. -/
private theorem curveForgetting_reindex_obj
    (a : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T))))
    (t : (degreeStableMapCoherentAction Y T hT n β).action ⟶
      (degreeStableMapCoherentAction Y T hT n β).action)
    (σ : Equiv.Perm (Fin n)) :
    letI := degreeStableMapProperty_isClosed Y n β
    t.app a = (markedMapReindexSliceApp Y.structureMap n
        (degreeStableMapProperty Y n β) σ
        (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h)
        ⟨a.as.base⟩).toCatHom →
    ∀ (x : (degreeStableMapCoherentAction Y T hT n β).action.obj a),
    ((t ≫ (stableMapLabelledCurveForgetting Y T hT n β).choose).app a).toFunctor.obj x =
      (((stableMapLabelledCurveForgetting Y T hT n β).choose ≫
        (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor.whiskerLeft
          ((Over.forget Base).op.toPseudofunctor.whiskerLeft
            (markedCurveStackReindex.{0} n σ))).app a).toFunctor.obj x := by
  let := degreeStableMapProperty_isClosed Y n β
  intro ht x
  let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
  let p := (Over.forget Base).op.toPseudofunctor
  let c := (stableMapLabelledCurveForgetting Y T hT n β).choose
  let Tbase := p.obj (π.obj a)
  let inv := ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj Tbase)
  have obj_eq_of_heq {C₁ C₂ D : Cat.{1, 1}} {F₁ : C₁ ⥤ D} {F₂ : C₂ ⥤ D}
      (hC : C₁ = C₂) (hF : HEq F₁ F₂) {x₁ : C₁} {x₂ : C₂} (hx : HEq x₁ x₂) :
      F₁.obj x₁ = F₂.obj x₂ := by
    subst hC
    cases eq_of_heq hF
    cases eq_of_heq hx
    rfl
  have hObj_eq : ∀ {X Z : (markedCurveFamilies.{0} n).obj Tbase},
      X.obj.of = Z.obj.of → X = Z := by
    intro X Z h
    apply ObjectProperty.FullSubcategory.ext
    cases hx : X.obj with
    | mk xof =>
      cases hz : Z.obj with
      | mk zof =>
        simp only [hx, hz] at h
        simp only [h]
  have hC : catULift.{1}.obj ((degreeStableMapCoherentAction Y T hT n β).action.obj a) =
      catULift.{1}.obj ((degreeStableMapProperty Y n β).fullsubcategory.obj ⟨a.as.base⟩) :=
    congrArg catULift.{1}.obj
      (coherentGroupPresheafAction_obj_eq (degreeStableMapCoherentAction Y T hT n β) a)
  have happ := stableMapLabelledCurveForgetting_choose_app_heq Y T hT n β a
  have hL : inv.obj ((c.app a).toFunctor.obj ((t.app a).toFunctor.obj x)) =
      ((degreeForgetfulMorphism Y n β).app ⟨a.as.base⟩).toFunctor.obj
        (ULiftHom.objUp.{1, 1} ((t.app a).toFunctor.obj x)) :=
    obj_eq_of_heq hC happ HEq.rfl
  have hR0 : inv.obj ((c.app a).toFunctor.obj x) =
      ((degreeForgetfulMorphism Y n β).app ⟨a.as.base⟩).toFunctor.obj (ULiftHom.objUp.{1, 1} x) :=
    obj_eq_of_heq hC happ HEq.rfl
  have hR1 : inv.obj (((markedCurveStackReindex.{0} n σ).app Tbase).toFunctor.obj
        ((c.app a).toFunctor.obj x)) =
      ((markedCurveFamiliesReindex.{0} n σ).app Tbase).toFunctor.obj
        (inv.obj ((c.app a).toFunctor.obj x)) :=
    congrArg inv.obj (markedCurveStackReindex_app_obj n σ Tbase ((c.app a).toFunctor.obj x))
  have hMid : ((degreeForgetfulMorphism Y n β).app ⟨a.as.base⟩).toFunctor.obj
        (ULiftHom.objUp.{1, 1} ((t.app a).toFunctor.obj x)) =
      ((markedCurveFamiliesReindex.{0} n σ).app Tbase).toFunctor.obj
        (((degreeForgetfulMorphism Y n β).app ⟨a.as.base⟩).toFunctor.obj
          (ULiftHom.objUp.{1, 1} x)) := by
    rw [markedCurveFamiliesReindex_app]
    apply hObj_eq
    rw [ht]
    simp only [Functor.toCatHom_toFunctor, MarkedCurveSections.reindexFibreFunctor_obj]
    rfl
  have hInvEq : inv.obj (((t ≫ c).app a).toFunctor.obj x) =
      inv.obj (((c ≫ π.whiskerLeft (p.whiskerLeft (markedCurveStackReindex.{0} n σ))).app a).toFunctor.obj x) :=
    hL.trans (hMid.trans ((congrArg ((markedCurveFamiliesReindex.{0} n σ).app Tbase).toFunctor.obj hR0).symm.trans hR1.symm))
  exact (ShrinkHoms.from_to _).symm.trans ((congrArg ShrinkHoms.toShrinkHoms hInvEq).trans
    (ShrinkHoms.from_to _))

set_option backward.isDefEq.respectTransparency false in
/-- On each fibre morphism, the object identifications `curveForgetting_reindex_obj` are natural. -/
private theorem curveForgetting_reindex_map
    (a : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T))))
    (t : (degreeStableMapCoherentAction Y T hT n β).action ⟶
      (degreeStableMapCoherentAction Y T hT n β).action)
    (σ : Equiv.Perm (Fin n)) :
    letI := degreeStableMapProperty_isClosed Y n β
    ∀ (ht : t.app a = (markedMapReindexSliceApp Y.structureMap n
        (degreeStableMapProperty Y n β) σ
        (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h)
        ⟨a.as.base⟩).toCatHom)
      {x y : (degreeStableMapCoherentAction Y T hT n β).action.obj a} (φ : x ⟶ y),
    ((t ≫ (stableMapLabelledCurveForgetting Y T hT n β).choose).app a).toFunctor.map φ ≫
        eqToHom (curveForgetting_reindex_obj Y T hT n β a t σ ht y) =
      eqToHom (curveForgetting_reindex_obj Y T hT n β a t σ ht x) ≫
        (((stableMapLabelledCurveForgetting Y T hT n β).choose ≫
          (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor.whiskerLeft
            ((Over.forget Base).op.toPseudofunctor.whiskerLeft
              (markedCurveStackReindex.{0} n σ))).app a).toFunctor.map φ := by
  let := degreeStableMapProperty_isClosed Y n β
  intro ht x y φ
  let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
  let p := (Over.forget Base).op.toPseudofunctor
  let c := (stableMapLabelledCurveForgetting Y T hT n β).choose
  let Tbase := p.obj (π.obj a)
  let inv := ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj Tbase)
  have shrink_square {X Y' X' Y'' : ShrinkHoms ((markedCurveFamilies.{0} n).obj Tbase)}
      (hX : X = X') (hY : Y' = Y'') {f : X ⟶ Y'} {g : X' ⟶ Y''}
      (h : HEq (inv.map f).hom.iso.hom.1.left.hom (inv.map g).hom.iso.hom.1.left.hom) :
      f ≫ eqToHom hY = eqToHom hX ≫ g := by
    subst hX hY
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
    exact inv.map_injective (markedCurveFamilies_hom_ext (eq_of_heq h))
  have left_hom_heq_of_functor_heq {C₁ C₂ : Cat.{1, 1}}
      {F₁ : C₁ ⥤ (markedCurveFamilies.{0} n).obj Tbase}
      {F₂ : C₂ ⥤ (markedCurveFamilies.{0} n).obj Tbase}
      (hC : C₁ = C₂) (hF : HEq F₁ F₂)
      {u₁ v₁ : C₁} {u₂ v₂ : C₂} (hu : HEq u₁ u₂) (hv : HEq v₁ v₂)
      {ψ₁ : u₁ ⟶ v₁} {ψ₂ : u₂ ⟶ v₂} (hψ : HEq ψ₁ ψ₂) :
      HEq (F₁.map ψ₁).hom.iso.hom.1.left.hom (F₂.map ψ₂).hom.iso.hom.1.left.hom := by
    subst hC
    cases eq_of_heq hF
    cases eq_of_heq hu
    cases eq_of_heq hv
    cases eq_of_heq hψ
    exact HEq.rfl
  have reindex_left_hom_heq {X Y' : (markedCurveFamilies.{0} n).obj Tbase} (ψ : X ⟶ Y') :
      HEq ((MarkedCurveSections.reindexFibreFunctor σ Tbase.as.unop).map ψ).hom.iso.hom.1.left.hom
        ψ.hom.iso.hom.1.left.hom := by
    rw [MarkedCurveSections.reindexFibreFunctor_map_left_hom]
    exact (CategoryTheory.eqToHom_comp_heq _ _).trans (CategoryTheory.comp_eqToHom_heq _ _)
  refine shrink_square (curveForgetting_reindex_obj Y T hT n β a t σ ht x)
    (curveForgetting_reindex_obj Y T hT n β a t σ ht y) ?_
  have hC : catULift.{1}.obj ((degreeStableMapCoherentAction Y T hT n β).action.obj a) =
      catULift.{1}.obj ((degreeStableMapProperty Y n β).fullsubcategory.obj ⟨a.as.base⟩) :=
    congrArg catULift.{1}.obj
      (coherentGroupPresheafAction_obj_eq (degreeStableMapCoherentAction Y T hT n β) a)
  have happ := stableMapLabelledCurveForgetting_choose_app_heq Y T hT n β a
  have hL1 : HEq (inv.map ((c.app a).toFunctor.map ((t.app a).toFunctor.map φ))).hom.iso.hom.1.left.hom
      (((degreeForgetfulMorphism Y n β).app ⟨a.as.base⟩).toFunctor.map
        ((ULiftHom.up : _ ⥤ ULiftHom.{1} _).map ((t.app a).toFunctor.map φ))).hom.iso.hom.1.left.hom :=
    left_hom_heq_of_functor_heq hC happ HEq.rfl HEq.rfl HEq.rfl
  have hL2 : (((degreeForgetfulMorphism Y n β).app ⟨a.as.base⟩).toFunctor.map
        ((ULiftHom.up : _ ⥤ ULiftHom.{1} _).map ((t.app a).toFunctor.map φ))).hom.iso.hom.1.left.hom ≍
      yoneda.map φ.hom.iso.hom.hom.curve.hom := by
    have hcurve : ((t.app a).toFunctor.map φ).hom.iso.hom.hom.curve.hom ≍
        φ.hom.iso.hom.hom.curve.hom := by
      rw [ht]
      exact heq_of_eq (markedMapReindexSliceApp_toCatHom_map_curve_hom n
        (degreeStableMapProperty Y n β) σ
        (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h) ⟨a.as.base⟩ φ)
    have hdom : (((t.app a).toFunctor.obj x).obj.of.obj.curve.total) =
        x.obj.of.obj.curve.total := by rw [ht]; rfl
    have hcod : (((t.app a).toFunctor.obj y).obj.of.obj.curve.total) =
        y.obj.of.obj.curve.total := by rw [ht]; rfl
    have hyon : ∀ {U V U' V' : Scheme.{0}} (hU : U = U') (hV : V = V')
        {u : U ⟶ V} {v : U' ⟶ V'}, HEq u v → HEq (yoneda.map u) (yoneda.map v) := by
      intro U V U' V' hU hV u v huv
      subst hU hV
      cases eq_of_heq huv
      exact HEq.rfl
    exact hyon hdom hcod hcurve
  have hR1a : HEq (inv.map (((markedCurveStackReindex.{0} n σ).app Tbase).toFunctor.map
        ((c.app a).toFunctor.map φ))).hom.iso.hom.1.left.hom
      (((markedCurveFamiliesReindex.{0} n σ).app Tbase).toFunctor.map
        (inv.map ((c.app a).toFunctor.map φ))).hom.iso.hom.1.left.hom := by
    rw [markedCurveStackReindex_app_map, shrinkHoms_inverse_map_functor_map]
  have hR1b : HEq (((markedCurveFamiliesReindex.{0} n σ).app Tbase).toFunctor.map
        (inv.map ((c.app a).toFunctor.map φ))).hom.iso.hom.1.left.hom
      ((MarkedCurveSections.reindexFibreFunctor σ Tbase.as.unop).map
        (inv.map ((c.app a).toFunctor.map φ))).hom.iso.hom.1.left.hom :=
    left_hom_heq_of_functor_heq rfl
      (heq_of_eq (congrArg Cat.Hom.toFunctor (markedCurveFamiliesReindex_app n σ Tbase)))
      HEq.rfl HEq.rfl HEq.rfl
  have hR1 : HEq (inv.map (((markedCurveStackReindex.{0} n σ).app Tbase).toFunctor.map
        ((c.app a).toFunctor.map φ))).hom.iso.hom.1.left.hom
      (inv.map ((c.app a).toFunctor.map φ)).hom.iso.hom.1.left.hom :=
    hR1a.trans (hR1b.trans (reindex_left_hom_heq (inv.map ((c.app a).toFunctor.map φ))))
  have hR2 : HEq (inv.map ((c.app a).toFunctor.map φ)).hom.iso.hom.1.left.hom
      (((degreeForgetfulMorphism Y n β).app ⟨a.as.base⟩).toFunctor.map
        ((ULiftHom.up : _ ⥤ ULiftHom.{1} _).map φ)).hom.iso.hom.1.left.hom :=
    left_hom_heq_of_functor_heq hC happ HEq.rfl HEq.rfl HEq.rfl
  exact hL1.trans (hL2.trans (hR2.symm.trans hR1.symm))

set_option backward.isDefEq.respectTransparency false in
/-- On each Grothendieck arrow, the object identifications `curveForgetting_reindex_obj` satisfy
the modification coherence square of `Pseudofunctor.StrongTrans.isoMk`. -/
private theorem curveForgetting_reindex_naturality
    (t : (degreeStableMapCoherentAction Y T hT n β).action ⟶
      (degreeStableMapCoherentAction Y T hT n β).action)
    (σ : Equiv.Perm (Fin n)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let A := (degreeStableMapCoherentAction Y T hT n β).action
    let P := degreeStableMapProperty Y n β
    ∀ (ht : ∀ i, t.app i = (markedMapReindexSliceApp Y.structureMap n P σ
        (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h) ⟨i.as.base⟩).toCatHom),
      (∀ {i j} (f : i ⟶ j) (x : A.obj i),
        HEq ((t.naturality f).hom.toNatTrans.app x)
          (𝟙 ((markedMapReindexSliceApp Y.structureMap n P σ
            (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h) ⟨j.as.base⟩).toCatHom.toFunctor.obj
            ((A.map f).toFunctor.obj x)))) →
      ∀ {a b : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T)))} (f : a ⟶ b)
      (x : A.obj a),
    let c := (stableMapLabelledCurveForgetting Y T hT n β).choose
    let rStk := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor.whiskerLeft
      ((Over.forget Base).op.toPseudofunctor.whiskerLeft (markedCurveStackReindex.{0} n σ))
    eqToHom (curveForgetting_reindex_obj Y T hT n β b t σ (ht b) ((A.map f).toFunctor.obj x)) ≫
        ((c ≫ rStk).naturality f).hom.toNatTrans.app x =
      ((t ≫ c).naturality f).hom.toNatTrans.app x ≫
        ((trivialCoherentAction (yonedaGrp.obj T) (prestableCurveStack n Base)).action.map f).toFunctor.map
          (eqToHom (curveForgetting_reindex_obj Y T hT n β a t σ (ht a) x)) := by
  let := degreeStableMapProperty_isClosed Y n β
  intro A P ht hnat a b f x c rStk
  let hP : ∀ (U : LocallyDiscrete (Over Base)ᵒᵖ)
      (ξ : (markedMapSlicePseudofunctor Y.structureMap n).obj U),
      P.prop U ξ → P.prop U ⟨⟨ξ.of.obj.reindex σ.toEmbedding, ξ.of.property⟩⟩ :=
    fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h
  let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
  let p := (Over.forget Base).op.toPseudofunctor
  let F := forgetfulMorphismOn P
  let rSlice := markedMapReindexSlice Y.structureMap n P σ hP
  let tFam := markedCurveFamiliesReindex.{0} n σ
  let TbaseA := p.obj (π.obj a)
  let Tbase := p.obj (π.obj b)
  let invA := ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj TbaseA)
  let inv := ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj Tbase)
  have obj_eq_of_heq {C₁ C₂ D : Cat.{1, 1}} {F₁ : C₁ ⥤ D} {F₂ : C₂ ⥤ D}
      (hC : C₁ = C₂) (hF : HEq F₁ F₂) {x₁ : C₁} {x₂ : C₂} (hx : HEq x₁ x₂) :
      F₁.obj x₁ = F₂.obj x₂ := by
    subst hC
    cases eq_of_heq hF
    cases eq_of_heq hx
    rfl
  have choose_obj_eq_at (i : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T))))
      (z : A.obj i) :
      (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj (p.obj (π.obj i)))).obj
        ((c.app i).toFunctor.obj z) =
      (F.app (π.obj i)).toFunctor.obj (ULiftHom.objUp.{1, 1} z) :=
    obj_eq_of_heq
      (congrArg catULift.{1}.obj
        (coherentGroupPresheafAction_obj_eq (degreeStableMapCoherentAction Y T hT n β) i))
      (stableMapLabelledCurveForgetting_choose_app_heq Y T hT n β i) HEq.rfl
  have shrink_nat_square {C : Type 1} [Category.{0} C]
      (V : C ⥤ ShrinkHoms ((markedCurveFamilies.{0} n).obj Tbase))
      {X Y' : ShrinkHoms ((markedCurveFamilies.{0} n).obj Tbase)} {Z W : C}
      (hXY : X = Y') (hZW : Z = W) (g : Y' ⟶ V.obj W) (k : X ⟶ V.obj Z)
      (h : HEq (inv.map g).hom.iso.hom.1.left.hom (inv.map k).hom.iso.hom.1.left.hom) :
      eqToHom hXY ≫ g = k ≫ V.map (eqToHom hZW) := by
    subst hXY hZW
    rw [eqToHom_refl, eqToHom_refl, V.map_id, Category.id_comp, Category.comp_id]
    exact inv.map_injective (markedCurveFamilies_hom_ext (eq_of_heq h))
  have left_hom_heq {X Y' X' Y'' : (markedCurveFamilies.{0} n).obj Tbase}
      (hX : X = X') (hY : Y' = Y'') {u : X ⟶ Y'} {v : X' ⟶ Y''} (h : HEq u v) :
      HEq u.hom.iso.hom.1.left.hom v.hom.iso.hom.1.left.hom := by
    subst hX hY
    cases eq_of_heq h
    exact HEq.rfl
  have obj_eq_of_of {X Z : (markedCurveFamilies.{0} n).obj Tbase}
      (h : X.obj.of = Z.obj.of) : X = Z := by
    apply ObjectProperty.FullSubcategory.ext
    cases hx : X.obj with
    | mk xof =>
      cases hz : Z.obj with
      | mk zof =>
        simp only [hx, hz] at h
        simp only [h]
  have choose_nat_left_hom (y : A.obj a) :
      HEq (inv.map ((c.naturality f).hom.toNatTrans.app y)).hom.iso.hom.1.left.hom
        (((F.naturality (π.map f)).hom.toNatTrans.app (ULiftHom.objUp.{1, 1} y)).hom.iso.hom.1.left.hom) := by
    have hnat_c := stableMapLabelledCurveForgetting_choose_naturality_heq Y T hT n β f y
    have hX : inv.obj ((c.app b).toFunctor.obj ((A.map f).toFunctor.obj y)) =
        (F.app (π.obj b)).toFunctor.obj
          (((P.fullsubcategory.comp catULift.{1}).map (π.map f)).toFunctor.obj
            (ULiftHom.objUp.{1, 1} y)) :=
      (choose_obj_eq_at b ((A.map f).toFunctor.obj y)).trans (obj_eq_of_of rfl)
    have hY : inv.obj (((trivialCoherentAction (yonedaGrp.obj T)
          (prestableCurveStack n Base)).action.map f).toFunctor.obj ((c.app a).toFunctor.obj y)) =
        ((p.comp (markedCurveFamilies.{0} n)).map (π.map f)).toFunctor.obj
          ((F.app (π.obj a)).toFunctor.obj (ULiftHom.objUp.{1, 1} y)) :=
      (markedCurveStackLiftToFamilies_codomain_eq n Base (π.map f)
        ((c.app a).toFunctor.obj y)).symm.trans
        (congrArg ((p.comp (markedCurveFamilies.{0} n)).map (π.map f)).toFunctor.obj
          (choose_obj_eq_at a y))
    exact left_hom_heq hX hY hnat_c
  refine shrink_nat_square
    ((trivialCoherentAction (yonedaGrp.obj T) (prestableCurveStack n Base)).action.map f).toFunctor
    (curveForgetting_reindex_obj Y T hT n β b t σ (ht b) ((A.map f).toFunctor.obj x))
    (curveForgetting_reindex_obj Y T hT n β a t σ (ht a) x)
    (((c ≫ rStk).naturality f).hom.toNatTrans.app x)
    (((t ≫ c).naturality f).hom.toNatTrans.app x) ?_
  -- Link 1: LHS ≍ ((F ≫ p.whiskerLeft tFam).naturality (π.map f)).hom.toNatTrans.app x
  have hLink1 : HEq
      (inv.map (((c ≫ rStk).naturality f).hom.toNatTrans.app x)).hom.iso.hom.1.left.hom
      ((((F ≫ p.whiskerLeft tFam).naturality (π.map f)).hom.toNatTrans.app
        (ULiftHom.objUp.{1, 1} x)).hom.iso.hom.1.left.hom) := by
    have comp_heq {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : (markedCurveFamilies.{0} n).obj Tbase}
        (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
        {u₁ : X₁ ⟶ Y₁} {v₁ : Y₁ ⟶ Z₁} {u₂ : X₂ ⟶ Y₂} {v₂ : Y₂ ⟶ Z₂}
        (hu : HEq u₁ u₂) (hv : HEq v₁ v₂) :
        HEq (u₁ ≫ v₁).hom.iso.hom.1.left.hom (u₂ ≫ v₂).hom.iso.hom.1.left.hom := by
      subst hX hY hZ
      cases eq_of_heq hu
      cases eq_of_heq hv
      exact HEq.rfl
    have hnat_c := stableMapLabelledCurveForgetting_choose_naturality_heq Y T hT n β f x
    have ha : invA.obj ((c.app a).toFunctor.obj x) =
        (F.app (π.obj a)).toFunctor.obj (ULiftHom.objUp.{1, 1} x) :=
      choose_obj_eq_at a x
    have hX0 : inv.obj ((c.app b).toFunctor.obj ((A.map f).toFunctor.obj x)) =
        (F.app (π.obj b)).toFunctor.obj
          (((P.fullsubcategory.comp catULift.{1}).map (π.map f)).toFunctor.obj
            (ULiftHom.objUp.{1, 1} x)) :=
      (choose_obj_eq_at b ((A.map f).toFunctor.obj x)).trans (obj_eq_of_of rfl)
    have hY0 : inv.obj (((trivialCoherentAction (yonedaGrp.obj T)
          (prestableCurveStack n Base)).action.map f).toFunctor.obj ((c.app a).toFunctor.obj x)) =
        ((p.comp (markedCurveFamilies.{0} n)).map (π.map f)).toFunctor.obj
          ((F.app (π.obj a)).toFunctor.obj (ULiftHom.objUp.{1, 1} x)) :=
      (markedCurveStackLiftToFamilies_codomain_eq n Base (π.map f)
        ((c.app a).toFunctor.obj x)).symm.trans
        (congrArg ((p.comp (markedCurveFamilies.{0} n)).map (π.map f)).toFunctor.obj ha)
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app, Functor.map_comp,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    have h1 : inv.map ((rStk.app b).toFunctor.map ((c.naturality f).hom.toNatTrans.app x)) =
        (tFam.app Tbase).toFunctor.map (inv.map ((c.naturality f).hom.toNatTrans.app x)) := by
      change inv.map (((markedCurveStackReindex.{0} n σ).app Tbase).toFunctor.map
        ((c.naturality f).hom.toNatTrans.app x)) = _
      rw [markedCurveStackReindex_app_map, shrinkHoms_inverse_map_functor_map]
    have h2 : inv.map ((rStk.naturality f).hom.toNatTrans.app ((c.app a).toFunctor.obj x)) =
        (tFam.naturality (p.map (π.map f))).hom.toNatTrans.app
          (invA.obj ((c.app a).toFunctor.obj x)) := by
      change inv.map (((markedCurveStackReindex.{0} n σ).naturality (p.map (π.map f))).hom.toNatTrans.app
        ((c.app a).toFunctor.obj x)) = _
      rw [markedCurveStackReindex_naturality_hom_app, shrinkHoms_inverse_map_functor_map]
      rfl
    rw [h1, h2]
    have hu : HEq ((tFam.app Tbase).toFunctor.map (inv.map ((c.naturality f).hom.toNatTrans.app x)))
        ((tFam.app Tbase).toFunctor.map ((F.naturality (π.map f)).hom.toNatTrans.app
          (ULiftHom.objUp.{1, 1} x))) :=
      CategoryTheory.Functor.map_heq (tFam.app Tbase).toFunctor hX0 hY0 hnat_c
    have hv : HEq ((tFam.naturality (p.map (π.map f))).hom.toNatTrans.app
          (invA.obj ((c.app a).toFunctor.obj x)))
        ((tFam.naturality (p.map (π.map f))).hom.toNatTrans.app
          ((F.app (π.obj a)).toFunctor.obj (ULiftHom.objUp.{1, 1} x))) := by
      rw [ha]
    have hZ0 : ((markedCurveFamilies.{0} n).map (p.map (π.map f))).toFunctor.obj
          ((tFam.app TbaseA).toFunctor.obj (invA.obj ((c.app a).toFunctor.obj x))) =
        ((markedCurveFamilies.{0} n).map (p.map (π.map f))).toFunctor.obj
          ((tFam.app TbaseA).toFunctor.obj
            ((F.app (π.obj a)).toFunctor.obj (ULiftHom.objUp.{1, 1} x))) :=
      congrArg (fun z => ((markedCurveFamilies.{0} n).map (p.map (π.map f))).toFunctor.obj
        ((tFam.app TbaseA).toFunctor.obj z)) ha
    exact comp_heq (congrArg (tFam.app Tbase).toFunctor.obj hX0)
      (congrArg (tFam.app Tbase).toFunctor.obj hY0) hZ0 hu hv
  -- Link 2: forgetfulMorphismOn_reindex_naturality on main
  have hLink2 := forgetfulMorphismOn_reindex_naturality Y.structureMap n P σ hP (π.map f) x
  -- Link 3: ((liftStrongTrans rSlice ≫ F).naturality (π.map f)).hom ≍ (F.naturality (π.map f)).hom at t.app a x
  have hLink3 : HEq
      ((((liftStrongTrans.{1} rSlice ≫ F).naturality (π.map f)).hom.toNatTrans.app
        (ULiftHom.objUp.{1, 1} x)).hom.iso.hom.1.left.hom)
      (((F.naturality (π.map f)).hom.toNatTrans.app
        (ULiftHom.objUp.{1, 1} ((t.app a).toFunctor.obj x))).hom.iso.hom.1.left.hom) := by
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app, markedCurveFamilies_comp_left_hom]
    have hslice_curve :
        (((liftStrongTrans.{1} rSlice).naturality (π.map f)).hom.toNatTrans.app
          (ULiftHom.objUp.{1, 1} x)).down.hom.iso.hom.hom.curve.hom ≍
        𝟙 ((P.fullsubcategory.map (π.map f)).toFunctor.obj
          ((markedMapReindexSliceApp Y.structureMap n P σ hP (π.obj a)).obj x)).obj.of.obj.curve.total := by
      have hdown := liftStrongTrans_naturality_hom_down rSlice (π.map f) x
      have hnat_r := markedMapReindexSlice_naturality_hom_app Y.structureMap n P σ hP (π.map f) x
      have hconj : ∀ {u₁ u₂ v₁ v₂ : P.fullsubcategory.obj (π.obj b)}
          (h₁ : u₁ = u₂) (h₂ : v₁ = v₂) (ψ : u₂ ⟶ v₁),
          HEq (eqToHom h₁ ≫ ψ ≫ eqToHom h₂).hom.iso.hom.hom.curve.hom
            ψ.hom.iso.hom.hom.curve.hom := by
        intro u₁ u₂ v₁ v₂ h₁ h₂ ψ
        subst h₁ h₂
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact HEq.rfl
      change (((liftStrongTrans.{1} rSlice).naturality (π.map f)).hom.toNatTrans.app
        x).down.hom.iso.hom.hom.curve.hom ≍ _
      rw [hdown, hnat_r]
      exact (hconj _ _ _).trans (heq_of_eq
        (markedMapReindexSliceNatObj_hom_curve_hom Y.structureMap n P σ hP (π.map f) x))
    have hdom_eq : (((rSlice.app (π.obj b)).toFunctor.obj
          ((P.fullsubcategory.map (π.map f)).toFunctor.obj x)).obj.of.obj.curve.total) =
        (((P.fullsubcategory.map (π.map f)).toFunctor.obj
          ((rSlice.app (π.obj a)).toFunctor.obj x)).obj.of.obj.curve.total) := by
      have hb := congrArg (fun G : P.fullsubcategory.obj (π.obj b) ⥤ P.fullsubcategory.obj (π.obj b) =>
        (G.obj ((P.fullsubcategory.map (π.map f)).toFunctor.obj x)).obj.of.obj.curve.total)
        (markedMapReindexSlice_app Y.structureMap n P σ hP (π.obj b))
      have ha := congrArg (fun G : P.fullsubcategory.obj (π.obj a) ⥤ P.fullsubcategory.obj (π.obj a) =>
        ((P.fullsubcategory.map (π.map f)).toFunctor.obj (G.obj x)).obj.of.obj.curve.total)
        (markedMapReindexSlice_app Y.structureMap n P σ hP (π.obj a))
      exact hb.trans ha.symm
    have hleft_id :
        (((F.app (π.obj b)).toFunctor.map
          (((liftStrongTrans.{1} rSlice).naturality (π.map f)).hom.toNatTrans.app
            (ULiftHom.objUp.{1, 1} x))).hom.iso.hom.1.left.hom) =
        eqToHom (congrArg yoneda.obj hdom_eq) := by
      have hyon_id : ∀ {U V W : Scheme.{0}} (hUV : U = V) (hVW : V = W) (u : U ⟶ V),
          HEq u (𝟙 W) → yoneda.map u = eqToHom (congrArg yoneda.obj hUV) := by
        intro U V W hUV hVW u hu
        subst hUV hVW
        rw [eq_of_heq hu, yoneda.map_id, eqToHom_refl]
      have hVW : (((P.fullsubcategory.map (π.map f)).toFunctor.obj
            ((rSlice.app (π.obj a)).toFunctor.obj x)).obj.of.obj.curve.total) =
          (((P.fullsubcategory.map (π.map f)).toFunctor.obj
            ((markedMapReindexSliceApp Y.structureMap n P σ hP (π.obj a)).obj x)).obj.of.obj.curve.total) :=
        congrArg (fun G : P.fullsubcategory.obj (π.obj a) ⥤ P.fullsubcategory.obj (π.obj a) =>
          ((P.fullsubcategory.map (π.map f)).toFunctor.obj (G.obj x)).obj.of.obj.curve.total)
          (markedMapReindexSlice_app Y.structureMap n P σ hP (π.obj a))
      exact hyon_id hdom_eq hVW _ hslice_curve
    rw [hleft_id]
    have hstep1 : HEq
        (eqToHom (congrArg yoneda.obj hdom_eq) ≫
          ((F.naturality (π.map f)).hom.toNatTrans.app
            (ULiftHom.objUp.{1, 1} ((rSlice.app (π.obj a)).toFunctor.obj x))).hom.iso.hom.1.left.hom)
        (((F.naturality (π.map f)).hom.toNatTrans.app
          (ULiftHom.objUp.{1, 1} ((rSlice.app (π.obj a)).toFunctor.obj x))).hom.iso.hom.1.left.hom) :=
      CategoryTheory.eqToHom_comp_heq _ _
    have hrt : (rSlice.app (π.obj a)).toFunctor.obj x = (t.app a).toFunctor.obj x := by
      rw [ht a]
      exact Functor.congr_obj (markedMapReindexSlice_app Y.structureMap n P σ hP (π.obj a)) x
    have hstep2 : ∀ {y₁ y₂ : P.fullsubcategory.obj (π.obj a)}, y₁ = y₂ →
        HEq (((F.naturality (π.map f)).hom.toNatTrans.app (ULiftHom.objUp.{1, 1} y₁)).hom.iso.hom.1.left.hom)
            (((F.naturality (π.map f)).hom.toNatTrans.app (ULiftHom.objUp.{1, 1} y₂)).hom.iso.hom.1.left.hom) := by
      intro y₁ y₂ hy
      subst hy
      exact HEq.rfl
    exact hstep1.trans (hstep2 hrt)
  -- Link 4: RHS ≍ (F.naturality (π.map f)).hom at t.app a x
  have hLink4 : HEq
      (inv.map (((t ≫ c).naturality f).hom.toNatTrans.app x)).hom.iso.hom.1.left.hom
      (((F.naturality (π.map f)).hom.toNatTrans.app
        (ULiftHom.objUp.{1, 1} ((t.app a).toFunctor.obj x))).hom.iso.hom.1.left.hom) := by
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app, Functor.map_comp,
      markedCurveFamilies_comp_left_hom]
    have hdom_t : (t.app b).toFunctor.obj ((A.map f).toFunctor.obj x) =
        (A.map f).toFunctor.obj ((t.app a).toFunctor.obj x) := by
      rw [ht a, ht b]
      exact (markedMapCoherentAction_obj_map_reindex (TargetPresheafAction.ofModObj T Y.over) n P
        (fun U g ξ hξ =>
          degreeStableMapProperty_intro (Y := Y) (n := n) (β := β)
            (torus_postcomp_preserves_degree Y T hT n β U g ξ
              (degreeStableMapProperty_degree (Y := Y) (n := n) (β := β) hξ))
            ((isStableMap_postcomp_iff ξ.of.obj
              ((TargetPresheafAction.ofModObj T Y.over).act U g).hom
              ((TargetPresheafAction.ofModObj T Y.over).act_snd U g)).2
              (degreeStableMapProperty_stable (Y := Y) (n := n) (β := β) hξ)))
        σ hP f x).symm
    have hcod_t : (A.map f).toFunctor.obj ((t.app a).toFunctor.obj x) =
        (markedMapReindexSliceApp Y.structureMap n P σ hP ⟨b.as.base⟩).toCatHom.toFunctor.obj
          ((A.map f).toFunctor.obj x) := by
      rw [← hdom_t, ht b]
    have htnat_eq : (t.naturality f).hom.toNatTrans.app x = eqToHom hdom_t := by
      have aux : ∀ {u v w : A.obj b} (huv : u = v) (hvw : v = w) (m : u ⟶ v),
          HEq m (𝟙 w) → m = eqToHom huv := by
        intro u v w huv hvw m hm
        subst huv hvw
        exact eq_of_heq hm
      exact aux hdom_t hcod_t _ (hnat f x)
    rw [htnat_eq, eqToHom_map, eqToHom_map, markedCurveFamilies_eqToHom_left_hom]
    exact (CategoryTheory.eqToHom_comp_heq _ _).trans
      (choose_nat_left_hom ((t.app a).toFunctor.obj x))
  exact hLink1.trans (hLink2.trans (hLink3.trans hLink4.symm))

variable {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)

/-- Relabelling stable maps by `σ` permutes the evaluation maps, and forgetting the map turns it into
the renumbering of the markings of the curve. -/
theorem exists_degreeStableMapCoherentAction_reindex_curve (σ : Equiv.Perm (Fin n)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let A := degreeStableMapCoherentAction Y T hT n β
    let c := (stableMapLabelledCurveForgetting Y T hT n β).choose
    ∃ t : A.action ⟶ A.action,
      (∀ i, t.app i = (markedMapReindexSliceApp Y.structureMap n (degreeStableMapProperty Y n β) σ
        (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h) ⟨i.as.base⟩).toCatHom) ∧
      (∀ {i j} (f : i ⟶ j) (x : A.action.obj i),
        HEq ((t.naturality f).hom.toNatTrans.app x)
          (𝟙 ((markedMapReindexSliceApp Y.structureMap n (degreeStableMapProperty Y n β) σ
            (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h) ⟨j.as.base⟩).toCatHom.toFunctor.obj
            ((A.action.map f).toFunctor.obj x)))) ∧
      (∀ i, t ≫ (stableMapLabelledEvaluation Y T hT n β i).choose =
        (stableMapLabelledEvaluation Y T hT n β (σ i)).choose) ∧
      Nonempty (t ≫ c ≅ c ≫ (CategoryTheory.Grothendieck.forget
        (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor.whiskerLeft
          ((Over.forget Base).op.toPseudofunctor.whiskerLeft
            (markedCurveStackReindex.{0} n σ))) := by
  let := degreeStableMapProperty_isClosed Y n β
  intro A c
  let P := degreeStableMapProperty Y n β
  let A₀ := TargetPresheafAction.ofModObj T Y.over
  obtain ⟨t, ht, hnat⟩ := exists_markedMapCoherentAction_reindex A₀ n P σ
    (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h)
    (fun U g ξ hξ =>
      degreeStableMapProperty_intro (Y := Y) (n := n) (β := β)
        (torus_postcomp_preserves_degree Y T hT n β U g ξ
          (degreeStableMapProperty_degree (Y := Y) (n := n) (β := β) hξ))
        ((isStableMap_postcomp_iff ξ.of.obj (A₀.act U g).hom (A₀.act_snd U g)).2
          (degreeStableMapProperty_stable (Y := Y) (n := n) (β := β) hξ)))
  refine ⟨t, ht, hnat, fun i => ?_, ?_⟩
  · refine (stableMapLabelledEvaluation Y T hT n β (σ i)).choose_spec.2 _ ?_
    intro U x
    let u : LocallyDiscrete (Over Base)ᵒᵖ := ⟨op U⟩
    let J := (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor
    let R := markedMapReindexSliceApp Y.structureMap n P σ
      (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ h) u
    let ev := (stableMapLabelledEvaluation Y T hT n β i).choose
    change ((ev.app (J.obj u)).toFunctor.obj ((t.app (J.obj u)).toFunctor.obj x)).down.as = _
    rw [ht]
    exact ((stableMapLabelledEvaluation Y T hT n β i).choose_spec.1 U (R.obj x)).trans
      (degreeEvaluationOver_reindex Y n β σ U i x)
  · refine ⟨Pseudofunctor.StrongTrans.isoMk
      (fun a => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x => eqToIso (curveForgetting_reindex_obj Y T hT n β a t σ (ht a) x))
        (fun {_ _} φ => curveForgetting_reindex_map Y T hT n β a t σ (ht a) φ)))
      (fun {a b} f => by
        apply Cat.Hom₂.ext
        ext x
        exact curveForgetting_reindex_naturality Y T hT n β t σ ht hnat f x)⟩

end HodgeAtoms.Stack

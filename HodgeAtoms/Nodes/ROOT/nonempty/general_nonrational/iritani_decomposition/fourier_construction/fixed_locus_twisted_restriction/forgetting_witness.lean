module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.output_curve
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.ha
public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial

public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.witness
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.ingredients
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.exists_unique_generic
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
/-- Compare a proposed labelled lift against a realization with a single
existential witness for its fibre functors. -/
private theorem bigJFixed_forget_unique
    {K K' : Type 1} [Bicategory.{0, 0} K] [Bicategory.{0, 0} K']
    (π : K' ⥤ᵖ K)
    (A : K' ⥤ᵖ Cat.{0, 1}) (A' : K ⥤ᵖ Cat.{0, 1}) (B : K ⥤ᵖ Cat.{0, 1})
    (F : K ⥤ᵖ Cat.{1, 1}) (W : B.comp catULift.{1} ⟶ F)
    (ord : (A'.comp catULift.{1}) ⟶ F)
    (ha : (π.comp B).comp catULift.{1} = π.comp (B.comp catULift.{1}))
    (d₀ : A ⟶ π.comp B)
    (baseObj : K' → K) (hbaseObj : ∀ a, baseObj a = π.obj a)
    (tr : ∀ a : K', (A.comp catULift.{1}).obj a → (A'.comp catULift.{1}).obj (π.obj a))
    (ingredients : ∃ R : ∀ T : K, B.obj T ⥤ F.obj T,
      (∀ T : K, ∀ {X Y : B.obj T}, (R T).obj X = (R T).obj Y → X = Y) ∧
      (∀ T : K, ∀ {X Y : B.obj T} (f g : X ⟶ Y),
      (R T).map f = (R T).map g → f = g) ∧
      (∀ T : K, (W.app T).toFunctor =
      (ULiftHom.down : ULiftHom.{1} (B.obj T) ⥤ B.obj T) ⋙ R T) ∧
      (∀ {T₁ T₂ : K} (g : T₁ ⟶ T₂) (z : B.obj T₁),
      (F.map g).toFunctor.obj ((R T₁).obj z) =
        (R T₂).obj ((B.map g).toFunctor.obj z)) ∧
      (∀ {T₁ T₂ : K} (g : T₁ ⟶ T₂) (z : B.obj T₁),
      (W.naturality g).hom.toNatTrans.app (ULiftHom.objUp.{1, 1} z) ≍
        𝟙 ((R T₂).obj ((B.map g).toFunctor.obj z))) ∧
      (∀ a : K',
      ((ULiftHom.down : ULiftHom.{1} (A.obj a) ⥤ A.obj a) ⋙ (d₀.app a).toFunctor ⋙
        (ULiftHom.up : B.obj (π.obj a) ⥤ ULiftHom.{1} (B.obj (π.obj a))) ⋙
        (W.app (π.obj a)).toFunctor) ≍ (ord.app (π.obj a)).toFunctor) ∧
      (∀ {a b : K'} (f : a ⟶ b) (ξ : (A.comp catULift.{1}).obj a),
      (R (π.obj b)).map ((d₀.naturality f).hom.toNatTrans.app
          (ULiftHom.objDown.{1, 1} ξ)) ≍
        (ord.naturality (π.map f)).hom.toNatTrans.app (tr a ξ))) :
    ∀ L : (π.comp B).comp catULift.{1} ⟶ π.comp F,
    L = eqToHom ha ≫ π.whiskerLeft W →
    let lifted := liftStrongTrans.{1} d₀ ≫ L
    (∀ a : K',
      (lifted.app a).toFunctor ≍
        (ord.app (baseObj a)).toFunctor) ∧
    (∀ {a b : K'} (f : a ⟶ b) (ξ : (A.comp catULift.{1}).obj a),
      (lifted.naturality f).hom.toNatTrans.app ξ ≍
        (ord.naturality (π.map f)).hom.toNatTrans.app (tr a ξ)) := by
  rintro _ rfl
  obtain ⟨R,ho,hm,hw,hc,hn,happ,hf⟩ := ingredients
  have h := exists_unique_of_lift_eq π A A' B F W ord ha d₀ baseObj hbaseObj tr R ho hm hw hc hn happ hf
  exact ⟨h.1, h.2.1⟩

local notation "S" => Spec (CommRingCat.of ℂ)
variable (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))

set_option backward.isDefEq.respectTransparency false in
private theorem curveComparison
    :
    letI := degreeStableMapProperty_isClosed Y n β
    let A := degreeStableMapCoherentAction Y T hT n β
    ∀ (P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}),
    let B := trivialCoherentAction (yonedaGrp.obj T) P
    let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
    ∀ (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1})
      (W : P.comp catULift.{1} ⟶ F)
      (ordinary : (degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1} ⟶ F)
      (d₀ : A.action ⟶ B.action),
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
          (W.app (π.obj a)).toFunctor) ≍ (ordinary.app (π.obj a)).toFunctor) ∧
      (∀ {a b : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T)))} (f : a ⟶ b)
          (ξ : (A.action.comp catULift.{1}).obj a),
        (R (π.obj b)).map
            ((d₀.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{1, 1} ξ)) ≍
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

  exact bigJFixed_forget_unique
    (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
    (degreeStableMapCoherentAction Y T hT n β).action
    (degreeStableMapProperty Y n β).fullsubcategory P F W ordinary ha d₀
    (fun a => ⟨a.as.base⟩) (fun _ => rfl) (fun _ ξ => ξ) ingredients L hL

set_option backward.isDefEq.respectTransparency false in
/-- Identify the chosen labelled transformation, including its naturality
arrows, with pointed pullback followed by shrinking hom sets. -/
theorem bigJFixed_forgetting_witness :
    letI := degreeStableMapProperty_isClosed Y n β
    (stableMapLabelledCurveForgetting Y T hT n β).choose =
      stableMapLabelledCurveForgettingWitness Y T hT n β := by
  let := degreeStableMapProperty_isClosed Y n β
  refine ((stableMapLabelledCurveForgetting Y T hT n β).choose_spec.2
    (stableMapLabelledCurveForgettingWitness Y T hT n β) ?_).symm
  extract_lets +onlyGivenNames ha reassoc
  generalize hL : (CategoryStruct.comp
      (X := (trivialCoherentAction (yonedaGrp.obj T)
        (prestableCurveStack n S)).action.comp catULift.{1})
      (Y := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor.comp
        ((prestableCurveStack n S).comp catULift.{1}))
      (Z := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor.comp
        ((Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)))
      reassoc ((Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor.whiskerLeft
        (markedCurveStackLiftToFamilies n S))) = L
  exact curveComparison Y T hT n β (prestableCurveStack n S)
    ((Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n))
    (markedCurveStackLiftToFamilies n S) (degreeForgetfulMorphism Y n β)
    (stableMapLabelledCurveForgettingWitness Y T hT n β)
    (stableMapLabelledCurveForgetting_ingredients Y T hT n β) L hL.symm
end HodgeAtoms

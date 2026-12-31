module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_restrict_group
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.api
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.heq
import HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence.section_lift
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The evaluation predicate with an arbitrary label-forgetting functor. -/
private def restrictGroupEvalBody {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Z : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Z.val)
    (K : B.action.Grothendieck ⥤ Z.val.Grothendieck)
    (c : A.action ⟶ B.action)
    (d : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val) : Prop := by
  let P := stackActionQuotientSlicePresentation G X A
  let post := P.2.val.functor ⋙ stackActionQuotientTotalMap G c
  let image := Pseudofunctor.CoGrothendieck.map d
  let z (t : P.1.CoGrothendieck) : Z.val.Grothendieck :=
    ⟨op (image.obj t).base, (image.obj t).fiber⟩
  let points (t : P.1.CoGrothendieck) :=
    SchemeActionLabels G ((torsorTotalSpace G).obj (post.obj t).base)
  let eval (t : P.1.CoGrothendieck) (l : points t) :=
    K.obj ((post.obj t).fiber.val.obj l)
  letI (U : (Over S)ᵒᵖ) : IsGroupoid (Z.val.obj ⟨U⟩) := Z.property.1 U
  let reverse {t t' : P.1.CoGrothendieck} (m : t ⟶ t') : z t' ⟶ z t :=
    ⟨(image.map m).base.op, inv (image.map m).fiber⟩
  exact ∃ χ : ∀ (t : P.1.CoGrothendieck) (l : points t), z t ⟶ eval t l,
    (∀ (t : P.1.CoGrothendieck) (l : points t), let y := post.obj t
      let b : y.base.base = t.base := CategoryTheory.Functor.congr_obj P.2.property t
      let s : l.base.base.unop ⟶ ((torsorTotalSpace G).obj y.base).X := l.fiber.down.as
      HEq (χ t l).base (s ≫ y.base.fiber.π ≫ eqToHom b).op) ∧
    (∀ t {l l' : points t} (a : l ⟶ l'),
      χ t l ≫ K.map ((post.obj t).fiber.val.map a) = χ t l') ∧
    ∀ {t t' : P.1.CoGrothendieck} (m : t ⟶ t') (l : points t),
      let f := (post.map m).base
      let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map f)).obj l
      let v := ((CategoryTheory.Functor.Fiber.fiberInclusion.map (post.map m).fiber).app l)
      reverse m ≫ χ t l ≫ K.map v = χ t' l'

/-- The label-forgetting functor for the restriction of the trivial action along `ρ`. -/
private noncomputable def forgetRestrictedLabels {S : Scheme.{u}} {G H : Grp (Over S)}
    (ρ : H ⟶ G) (Z : FppfSliceStack S) :
    (((trivialCoherentAction (yonedaGrp.obj G) Z.val).restrictGroup
      (yonedaGrp.map ρ)).action.Grothendieck) ⥤ Z.val.Grothendieck where
  obj x := ⟨x.base.base, x.fiber⟩
  map f := ⟨f.base.base, f.fiber⟩
  map_id x :=
    (grothendieckPrecomp (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
        (forget₂ GrpCat MonCat ⋙ MonCat.toCat)))
        (trivialCoherentAction (yonedaGrp.obj G) Z.val).action ⋙
      grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z.val).map_id x
  map_comp f g :=
    (grothendieckPrecomp (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
        (forget₂ GrpCat MonCat ⋙ MonCat.toCat)))
        (trivialCoherentAction (yonedaGrp.obj G) Z.val).action ⋙
      grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z.val).map_comp f g

set_option backward.isDefEq.respectTransparency false in
/-- The label-forgetting functor for the restricted trivial action is heterogeneously equal to
the trivial-action label-forgetting functor after transporting the target action. -/
private theorem forgetRestrictedLabels_heq {S : Scheme.{u}} {G H : Grp (Over S)}
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (Z : FppfSliceStack S)
    (hB' : (trivialCoherentAction (yonedaGrp.obj G) Z.val).restrictGroup
      (yonedaGrp.map ρ) = trivialCoherentAction (yonedaGrp.obj H) Z.val) :
    HEq (forgetRestrictedLabels ρ Z)
      (grothendieckPrecomp (CategoryTheory.Grothendieck.forget
        (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj H))) Z.val) := by
  let BaseC := CategoryTheory.Grothendieck (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj H))
  have hstep :
      ∀ {F1 F2 : LocallyDiscrete BaseC ⥤ᵖ Cat.{u, u + 1}} (h : F1 = F2)
        (K0 : F1.Grothendieck ⥤ Z.val.Grothendieck)
        (K1 : F2.Grothendieck ⥤ Z.val.Grothendieck),
        (∀ x, (K0.obj x).base = x.base.base ∧ HEq (K0.obj x).fiber x.fiber) →
        (∀ x, (K1.obj x).base = x.base.base ∧ HEq (K1.obj x).fiber x.fiber) →
        (∀ {x y} (f : x ⟶ y), HEq (K0.map f).base f.base.base ∧ HEq (K0.map f).fiber f.fiber) →
        (∀ {x y} (f : x ⟶ y), HEq (K1.map f).base f.base.base ∧ HEq (K1.map f).fiber f.fiber) →
        HEq K0 K1 := by
    rintro F1 _ rfl K0 K1 ho0 ho1 hm0 hm1
    apply heq_of_eq
    apply CategoryTheory.Functor.hext
    · intro x
      exact Pseudofunctor.Grothendieck.ext
        ((ho0 x).1.trans (ho1 x).1.symm) ((ho0 x).2.trans (ho1 x).2.symm)
    · intro x y f
      have hx : K0.obj x = K1.obj x := Pseudofunctor.Grothendieck.ext
        ((ho0 x).1.trans (ho1 x).1.symm) ((ho0 x).2.trans (ho1 x).2.symm)
      have hy : K0.obj y = K1.obj y := Pseudofunctor.Grothendieck.ext
        ((ho0 y).1.trans (ho1 y).1.symm) ((ho0 y).2.trans (ho1 y).2.symm)
      have hhom : ∀ {X1 X2 Y1 Y2 : Z.val.Grothendieck} (hX : X1 = X2) (hY : Y1 = Y2)
          {f1 : X1 ⟶ Y1} {f2 : X2 ⟶ Y2},
          HEq f1.base f2.base → HEq f1.fiber f2.fiber → HEq f1 f2 := by
        rintro X1 _ Y1 _ rfl rfl ⟨b1, y1⟩ ⟨b2, y2⟩ hb hf
        apply heq_of_eq
        dsimp only at hb hf
        cases eq_of_heq hb
        cases eq_of_heq hf
        rfl
      exact hhom hx hy ((hm0 f).1.trans (hm1 f).1.symm) ((hm0 f).2.trans (hm1 f).2.symm)
  exact hstep (congrArg CoherentGroupPresheafAction.action hB')
    (forgetRestrictedLabels ρ Z)
    (grothendieckPrecomp (CategoryTheory.Grothendieck.forget
      (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj H))) Z.val)
    (fun _ => ⟨rfl, HEq.rfl⟩) (fun _ => ⟨rfl, HEq.rfl⟩)
    (fun _ => ⟨HEq.rfl, HEq.rfl⟩) (fun _ => ⟨HEq.rfl, HEq.rfl⟩)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating a cocone after restriction of the group along `ρ` is evaluating the restricted
cocone. -/
theorem restrictGroupEvalBody_iff_restrictGroup {S : Scheme.{u}}
    {G H : Grp (Over S)}
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (X Z : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1 ⟶ Z.val) :
    IsTorsorQuotientCoconeEvaluation ρ X Z A c d ↔
      IsTorsorQuotientCoconeEvaluationId H X Z (A.restrictGroup (yonedaGrp.map ρ))
        (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A)
            (A' := trivialCoherentAction (yonedaGrp.obj G) Z.val) c ≫
          eqToHom (congrArg CoherentGroupPresheafAction.action
            (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) Z.val))) d := by
  have hCongr :
      ∀ {A0 A1 : CoherentGroupPresheafAction (yonedaGrp.obj H) X.val}
        {B0 B1 : CoherentGroupPresheafAction (yonedaGrp.obj H) Z.val}
        (_ : A0 = A1) (_ : B0 = B1)
        {K0 : B0.action.Grothendieck ⥤ Z.val.Grothendieck}
        {K1 : B1.action.Grothendieck ⥤ Z.val.Grothendieck}
        (_ : HEq K0 K1)
        {c0 : A0.action ⟶ B0.action} {c1 : A1.action ⟶ B1.action}
        (_ : HEq c0 c1)
        {d0 : (stackActionQuotientSlicePresentation H X A0).1 ⟶ Z.val}
        {d1 : (stackActionQuotientSlicePresentation H X A1).1 ⟶ Z.val}
        (_ : HEq d0 d1),
        restrictGroupEvalBody H X Z A0 B0 K0 c0 d0 =
          restrictGroupEvalBody H X Z A1 B1 K1 c1 d1 := by
    rintro A0 _ B0 _ rfl rfl K0 K1 hK c0 c1 hc d0 d1 hd
    cases eq_of_heq hc
    cases eq_of_heq hd
    cases eq_of_heq hK
    rfl
  have hBodyEq :
      ∀ {G' : Grp (Over S)} (σ : H ⟶ G')
        (A0 : CoherentGroupPresheafAction (yonedaGrp.obj G') X.val)
        (c0 : A0.action ⟶ (trivialCoherentAction (yonedaGrp.obj G') Z.val).action)
        (d0 : (stackActionQuotientSlicePresentation H X
          (A0.restrictGroup (yonedaGrp.map σ))).1 ⟶ Z.val),
        IsTorsorQuotientCoconeEvaluation σ X Z A0 c0 d0 =
          restrictGroupEvalBody H X Z
            (A0.restrictGroup (yonedaGrp.map σ))
            ((trivialCoherentAction (yonedaGrp.obj G') Z.val).restrictGroup
              (yonedaGrp.map σ))
            (forgetRestrictedLabels σ Z)
            (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map σ)
              (A := A0) (A' := trivialCoherentAction (yonedaGrp.obj G') Z.val) c0)
            d0 := by
    intro G' σ A0 c0 d0
    unfold IsTorsorQuotientCoconeEvaluation restrictGroupEvalBody forgetRestrictedLabels
    dsimp only
  let BaseH := CategoryTheory.Grothendieck (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj H))
  have hCompEqToHom :
      ∀ {P Q R : LocallyDiscrete BaseH ⥤ᵖ Cat.{u, u + 1}}
        (h : Q = R) (f : P ⟶ Q), HEq (f ≫ eqToHom h) f := by
    rintro P Q _ rfl f
    apply heq_of_eq
    rw [eqToHom_refl]
    refine strongTrans_ext_heq (fun _ => rfl)
      (fun {a b} m => heq_of_eq (Iso.ext (Cat.Hom₂.ext ?_)))
    ext x
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Pseudofunctor.StrongTrans.id_naturality_hom_app]
    exact Category.comp_id ((f.naturality m).hom.toNatTrans.app x)
  let labels := yonedaGrp.map ρ
  let labelsId := yonedaGrp.map (𝟙 H)
  let A' : CoherentGroupPresheafAction (yonedaGrp.obj H) X.val := A.restrictGroup labels
  let trivialG := trivialCoherentAction (yonedaGrp.obj G) Z.val
  let Bρ : CoherentGroupPresheafAction (yonedaGrp.obj H) Z.val := trivialG.restrictGroup labels
  let B' := trivialCoherentAction (yonedaGrp.obj H) Z.val
  have hB : Bρ = B' := trivialCoherentAction_restrictGroup labels Z.val
  let cρ : A'.action ⟶ Bρ.action :=
    CoherentGroupPresheafAction.restrictGroupHom labels (A := A) (A' := trivialG) c
  let κ : Bρ.action ⟶ B'.action :=
    eqToHom (congrArg CoherentGroupPresheafAction.action hB)
  let c' : A'.action ⟶ B'.action := cρ ≫ κ
  let K' : B'.action.Grothendieck ⥤ Z.val.Grothendieck :=
    grothendieckPrecomp (CategoryTheory.Grothendieck.forget
      (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj H))) Z.val
  have hLeft := hBodyEq ρ A c d
  have hLeftCommon :
      restrictGroupEvalBody H X Z A' Bρ (forgetRestrictedLabels ρ Z) cρ d =
      restrictGroupEvalBody H X Z A' B' K' c' d :=
    hCongr rfl hB (forgetRestrictedLabels_heq ρ Z hB)
      (hCompEqToHom (congrArg CoherentGroupPresheafAction.action hB) cρ).symm HEq.rfl
  have hA : A'.restrictGroup labelsId = A' :=
    CoherentGroupPresheafAction.restrictGroup_yonedaGrp_id H (F := X.val) A'
  let d0 : (stackActionQuotientSlicePresentation H X (A'.restrictGroup labelsId)).1 ⟶ Z.val :=
    cast (congrArg (fun B => (stackActionQuotientSlicePresentation H X B).1 ⟶ Z.val) hA).symm d
  have hd : HEq d0 d := by
    dsimp only [d0]
    exact heq_cast
      (congrArg (fun B => (stackActionQuotientSlicePresentation H X B).1 ⟶ Z.val) hA).symm d
  have hRight := hBodyEq (G' := H) (𝟙 H) A' c' d0
  have hBId : ((trivialCoherentAction (yonedaGrp.obj H) Z.val).restrictGroup labelsId) = B' :=
    trivialCoherentAction_restrictGroup labelsId Z.val
  have hRightCommon :
      restrictGroupEvalBody H X Z (A'.restrictGroup labelsId)
        ((trivialCoherentAction (yonedaGrp.obj H) Z.val).restrictGroup labelsId)
        (forgetRestrictedLabels (𝟙 H) Z)
        (CoherentGroupPresheafAction.restrictGroupHom labelsId (A := A')
          (A' := trivialCoherentAction (yonedaGrp.obj H) Z.val) c') d0 =
      restrictGroupEvalBody H X Z A' B' K' c' d :=
    hCongr hA hBId (forgetRestrictedLabels_heq (𝟙 H) Z hBId)
      (restrictGroupHom_yonedaGrp_id_heq H (A := A') (A' := B') c') hd
  have hId := IsTorsorQuotientCoconeEvaluationId.iff_evaluation (G := H) (X := X) (Z := Z)
    (A := A') (c := c') (d0 := d0) (d1 := d) hd
  have hLE : IsTorsorQuotientCoconeEvaluation ρ X Z A c d ↔
      restrictGroupEvalBody H X Z A' B' K' c' d :=
    Iff.of_eq (hLeft.trans hLeftCommon)
  have hRightEq : IsTorsorQuotientCoconeEvaluation (𝟙 H) X Z A' c' d0 =
      restrictGroupEvalBody H X Z A' B' K' c' d :=
    hRight.trans hRightCommon
  have hRE : restrictGroupEvalBody H X Z A' B' K' c' d ↔
      IsTorsorQuotientCoconeEvaluation (𝟙 H) X Z A' c' d0 :=
    Iff.of_eq hRightEq.symm
  exact hLE.trans (hRE.trans hId.symm)

end HodgeAtoms.Stack

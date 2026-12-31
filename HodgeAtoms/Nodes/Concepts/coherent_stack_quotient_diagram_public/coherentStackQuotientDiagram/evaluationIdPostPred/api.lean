module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostPred
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostPred
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.commonChart
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.verticalRecovery
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.markedRecovery
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.markedChartEvaluation
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor

public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
  [LocallyOfFinitePresentation G.X.hom]
  {X Z : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
/-- A marked section remains over an isomorphism after transport to a presentation. -/
theorem markedSection_baseIso
    {x y : StackActionQuotientTotal G A} (e : x ⟶ y) [IsIso e]
    (l : SchemeActionLabels G ((torsorTotalSpace G).obj x.base))
    (s : Over S) (hs : x.base.base = s) (hl : l.base.base.unop = s)
    (hsec : HEq (l.fiber.down.as ≫ x.base.fiber.π) (𝟙 s))
    {b : Over S} (hy : y.base.base = b)
    {v : (Over S)ᵒᵖ} (f : op b ⟶ v)
    (hv : v = l.base.base)
    (hf : HEq f ((((schemeActionLabelsMap G ((torsorTotalSpace G).map e.base)).obj l).fiber.down.as ≫
      y.base.fiber.π ≫ eqToHom hy).op)) : IsIso f := by
  have transport {C : Type (u+1)} [Category.{u} C] {a a' b b' : C} (p : a = a') (q : b = b')
      {m : a ⟶ b} {n : a' ⟶ b'} (h : HEq m n) (hn : IsIso n) : IsIso m := by
    cases p
    cases q
    cases eq_of_heq h
    exact hn
  have hi : IsIso (l.fiber.down.as ≫ x.base.fiber.π) :=
    transport (n := 𝟙 s) hl hs hsec (inferInstance : IsIso (𝟙 s))
  have he : IsIso e.base.base := (stackActionQuotientProjection G A).map_isIso e
  apply transport rfl hv hf
  change IsIso (((l.fiber.down.as ≫ ((torsorTotalSpace G).map e.base).hom) ≫
    y.base.fiber.π ≫ eqToHom hy).op)
  rw [Category.assoc, ← Category.assoc _ y.base.fiber.π, torsorTotalSpace_map_π,
    Category.assoc x.base.fiber.π, ← Category.assoc]
  infer_instance

/-- The induced total functor determines the evaluation condition. -/
theorem evalPostPred_map_congr
    {P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {L : P.CoGrothendieck ⥤ StackActionQuotientTotal G A}
    {h : ∀ t, (L.obj t).base.base = t.base}
    {c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action}
    {d d' : P ⟶ Z.val} (he : Pseudofunctor.CoGrothendieck.map d =
      Pseudofunctor.CoGrothendieck.map d') (hd : evalPostPred G P L h c d) :
    evalPostPred G P L h c d' := by
  let cond (M : P.CoGrothendieck ⥤ Z.val.CoGrothendieck) : Prop :=
    let K := CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G))
    let z (t : P.CoGrothendieck) : Z.val.Grothendieck :=
      ⟨op (M.obj t).base,
        (M.obj t).fiber⟩
    let points (t : P.CoGrothendieck) :=
      SchemeActionLabels G ((torsorTotalSpace G).obj (L.obj t).base)
    ∃ χ : ∀ (t : P.CoGrothendieck) (l : points t),
        z t ⟶ (grothendieckPrecomp K Z.val).obj
          ((Pseudofunctor.Grothendieck.map c).obj ((L.obj t).fiber.val.obj l)),
      (∀ (t : P.CoGrothendieck) (l : points t),
        let y := L.obj t
        let s : l.base.base.unop ⟶ ((torsorTotalSpace G).obj y.base).X := l.fiber.down.as
        HEq (χ t l).base (s ≫ y.base.fiber.π ≫ eqToHom (h t)).op) ∧
      (∀ (t : P.CoGrothendieck) {l l' : points t} (a : l ⟶ l'),
        χ t l ≫ (grothendieckPrecomp K Z.val).map
          ((Pseudofunctor.Grothendieck.map c).map ((L.obj t).fiber.val.map a)) = χ t l') ∧
      (∀ {t t' : P.CoGrothendieck} (m : t ⟶ t') (l : points t),
        let l' := (schemeActionLabelsMap G ((torsorTotalSpace G).map (L.map m).base)).obj l
        let g := (Functor.Fiber.fiberInclusion.map (L.map m).fiber).app l
        ({ base := (M.map m).base.op,
           fiber := groupoidInv (Z.property.1 (op (M.obj t).base)) (M.map m).fiber } :
          z t' ⟶ z t) ≫
          χ t l ≫ (grothendieckPrecomp K Z.val).map ((Pseudofunctor.Grothendieck.map c).map g) =
          χ t' l')
  change cond (Pseudofunctor.CoGrothendieck.map d')
  rw [← he]
  exact hd

/-- An evaluation functor on a torsor presentation determines its cocone up to isomorphism. -/
theorem evalPostPred_unique
    {P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (L : P.CoGrothendieck ≌ StackActionQuotientTotal G A)
    (h : ∀ t, (L.functor.obj t).base.base = t.base)
    {a b : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action}
    {d : P ⟶ Z.val} (ha : evalPostPred G P L.functor h a d)
    (hb : evalPostPred G P L.functor h b d) : Nonempty (a ≅ b) := by
  obtain ⟨Φ, l, i, base, _, proj, _, _, sec, _, lift, _⟩ :=
    exists_stackActionQuotient_markedChart_eval G A X.property.1
  let T := Φ ⋙ L.inverse
  let e : Φ ≅ T ⋙ L.functor := Φ.rightUnitor.symm ≪≫
    Functor.isoWhiskerLeft Φ L.counitIso.symm ≪≫ (Functor.associator _ _ _).symm
  let K := Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))
  let F (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action) :=
    Pseudofunctor.Grothendieck.map c ⋙ grothendieckPrecomp K Z.val
  let D := Pseudofunctor.CoGrothendieck.map d
  let z (t : P.CoGrothendieck) : Z.val.Grothendieck :=
    ⟨op (D.obj t).base, (D.obj t).fiber⟩
  let r {t t' : P.CoGrothendieck} (m : t ⟶ t') : z t' ⟶ z t :=
    ⟨(D.map m).base.op, groupoidInv (Z.property.1 _) (D.map m).fiber⟩
  have lifted : ∀ {x y : A.action.Grothendieck} (f : x ⟶ y),
      ∃ a : l x ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (Φ.map f.op).base)).obj (l y),
        ((i x).hom ≫ f ≫ (i y).inv) ≫ totalFiberApp G (Φ.map f.op) (l y) =
          (Φ.obj (op x)).fiber.val.map a := by
    intro x y f
    obtain ⟨v, _, hv⟩ := lift f
    exact ⟨v, by rw [totalFiberApp_def]; exact hv⟩
  have invert (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
      {x y : StackActionQuotientTotal G A} (u : x ⟶ y) k :
      IsIso ((F c).map (totalFiberApp G u k)) := by
    apply grothendieckIsoOfBaseIso Z.property.1
    change IsIso (K.map (totalFiberApp G u k).base)
    obtain ⟨_, hv⟩ := totalFiberApp_base_eq G u k
    rw [hv]
    infer_instance
  obtain ⟨α, hα, ha₁, ha₂⟩ := ha
  obtain ⟨β, hβ, hb₁, hb₂⟩ := hb
  have na {x y : A.action.Grothendieck} (f : x ⟶ y) := markedEvaluation_naturality G L.functor T Φ e l i lifted (F a) (invert a) z
    r α ha₁ (fun m k => by rw [totalFiberApp_def]; exact ha₂ m k) f
  have nb {x y : A.action.Grothendieck} (f : x ⟶ y) := markedEvaluation_naturality G L.functor T Φ e l i lifted (F b) (invert b) z
    r β hb₁ (fun m k => by rw [totalFiberApp_def]; exact hb₂ m k) f
  let u (x : A.action.Grothendieck) := e.hom.app (op x)
  let k (x : A.action.Grothendieck) :=
    (schemeActionLabelsMap G ((torsorTotalSpace G).map (u x).base)).obj (l x)
  have iu (x : A.action.Grothendieck) : IsIso (u x) := by unfold u; infer_instance
  have ig (x : A.action.Grothendieck) := totalFiberApp_isIso G (u x) (l x)
  let σ (x : A.action.Grothendieck) := (α (T.obj (op x)) (k x) ≫
    (F a).map (inv (totalFiberApp G (u x) (l x)))) ≫ (F a).map (i x).hom
  let τ (x : A.action.Grothendieck) := (β (T.obj (op x)) (k x) ≫
    (F b).map (inv (totalFiberApp G (u x) (l x)))) ≫ (F b).map (i x).hom
  have hi (x : A.action.Grothendieck) : IsIso (σ x).base := by
    have hχ : IsIso (α (T.obj (op x)) (k x)).base :=
      markedSection_baseIso G (u x) (l x) x.base.base.unop (Functor.congr_obj proj (op x))
        (congrArg (fun p => (K.obj p).unop) (base x)) (sec x) (h (T.obj (op x))) _
        (congrArg K.obj (Functor.congr_obj (L.functor.obj (T.obj (op x))).fiber.property (k x)))
        (hα _ _)
    let B := F a ⋙ Pseudofunctor.Grothendieck.forget Z.val
    change IsIso (((α (T.obj (op x)) (k x)).base ≫
      B.map (inv (totalFiberApp G (u x) (l x)))) ≫ B.map (i x).hom)
    infer_instance
  have hv (x : A.action.Grothendieck) : (τ x).base = (σ x).base ≫ eqToHom (rfl :
      ((F a).obj x).base = ((F b).obj x).base) := by
    have hh : (β (T.obj (op x)) (k x)).base = (α (T.obj (op x)) (k x)).base :=
      eq_of_heq ((hβ _ _).trans (hα _ _).symm)
    unfold τ σ
    rw [eqToHom_refl, Category.comp_id, Pseudofunctor.Grothendieck.categoryStruct_comp_base,
      Pseudofunctor.Grothendieck.categoryStruct_comp_base, hh]
    rfl
  obtain ⟨η, hη⟩ := verticalOfCommonChart Z.property.1 (F := F a) (H := F b)
    (fun x => z (T.obj (op x))) (fun f => r (T.map f.op)) σ τ na nb (fun _ => rfl) hi hv
  exact coconeIso_of_vertical K Z.property.1 a b η hη

end HodgeAtoms.Stack

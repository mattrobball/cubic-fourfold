module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.exists_unique
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.witness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.forgetting_witness
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Restricting an action comparison to the identity section commutes with realizing
the comparison in a larger hom universe. -/
theorem bigJFixed_survivor_identity (T : Grp (Over S))
    {F M : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {N : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1,1}}
    (A : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T))) ⥤ᵖ Cat.{0,1})
    (l : F ⟶ M) (W : M.comp catULift.{1} ⟶ N) (o : F.comp catULift.{1} ⟶ N) :
    let J := (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor
    let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
    ∀ (d : A ⟶ π.comp M) (R : ∀ a, M.obj a ⥤ N.obj a),
    (∀ a, (W.app a).toFunctor = (ULiftHom.down : ULiftHom.{1} (M.obj a) ⥤ M.obj a) ⋙ R a) →
    (∀ {a b} (f : a ⟶ b) (z : M.obj a),
      (N.map f).toFunctor.obj ((W.app a).toFunctor.obj (ULiftHom.objUp.{1,1} z)) =
        (R b).obj ((M.map f).toFunctor.obj z)) →
    (∀ {a b} (f : a ⟶ b) (z : M.obj a),
      (W.naturality f).hom.toNatTrans.app (ULiftHom.objUp.{1,1} z) ≍
        𝟙 ((R b).obj ((M.map f).toFunctor.obj z))) →
    J.comp A = F → J.comp (π.comp M) = M → l ≍ J.whiskerLeft d →
    ∀ (inj : ∀ a, (A.comp catULift.{1}).obj a → (F.comp catULift.{1}).obj (π.obj a)),
    (∀ a (x : (A.comp catULift.{1}).obj (J.obj a)), inj (J.obj a) x ≍ x) →
    (∀ a, ((ULiftHom.down : ULiftHom.{1} (A.obj a) ⥤ A.obj a) ⋙ (d.app a).toFunctor ⋙
      (ULiftHom.up : M.obj (π.obj a) ⥤ ULiftHom.{1} (M.obj (π.obj a))) ⋙
      (W.app (π.obj a)).toFunctor) ≍ (o.app ⟨a.as.base⟩).toFunctor) →
    (∀ {a b} (f : a ⟶ b) (x : (A.comp catULift.{1}).obj a),
      (R (π.obj b)).map ((d.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{1,1} x)) ≍
        (o.naturality (π.map f)).hom.toNatTrans.app (inj a x)) →
    Nonempty (liftStrongTrans.{1} l ≫ W ≅ o) := by
  intro J π d R hw hc ht hf hg hl inj hi h₁ h₂
  subst F
  have aux {F G F' G' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
      (hf : F' = F) (hg : G' = G) (p : F ⟶ G) (q : F' ⟶ G') (h : p ≍ q) :
      (∀ a, (p.app a).toFunctor ≍ (q.app a).toFunctor) ∧
      ∀ {a b} (f : a ⟶ b) (x : F.obj a) (y : F'.obj a), x ≍ y →
        (p.app b).toFunctor.obj ((F.map f).toFunctor.obj x) ≍
          (q.app b).toFunctor.obj ((F'.map f).toFunctor.obj y) ∧
        (p.naturality f).hom.toNatTrans.app x ≍ (q.naturality f).hom.toNatTrans.app y := by
    subst hf hg
    cases h
    refine ⟨fun _ => HEq.rfl, ?_⟩
    intro a b f x y h
    cases h
    exact ⟨HEq.rfl, HEq.rfl⟩
  obtain ⟨ha,hn⟩ := aux rfl hg l (J.whiskerLeft d) hl
  have ext {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1,1}} {p q : F ⟶ G}
      (h : ∀ a, (p.app a).toFunctor ≍ (q.app a).toFunctor)
      (k : ∀ {a b} (f : a ⟶ b) (x : F.obj a), (p.naturality f).hom.toNatTrans.app x ≍
        (q.naturality f).hom.toNatTrans.app x) : p = q := by
    cases p with | mk p n _ _ _ =>
    cases q with | mk q m _ _ _ =>
    have e : p = q := funext fun a => Cat.Hom.ext (eq_of_heq (h a))
    subst q
    congr 1
    funext a b f
    apply Iso.ext
    apply Cat.Hom₂.ext
    ext x
    exact eq_of_heq (k f x)
  refine ⟨eqToIso (ext ?_ ?_)⟩
  · intro a
    refine HEq.trans ?_ (h₁ (J.obj a))
    have h : (l.app a).toFunctor = (d.app (J.obj a)).toFunctor := eq_of_heq (ha a)
    apply heq_of_eq
    rw [← h]
    rfl
  · intro a b f x
    have hy' := h₂ (J.map f) x
    have hy : inj (J.obj a) x = x := eq_of_heq (hi a x)
    rw [hy] at hy'
    refine HEq.trans ?_ hy'
    refine HEq.trans (heq_of_eq (Pseudofunctor.StrongTrans.comp_naturality_hom_app
      (liftStrongTrans.{1} l) W f x)) ?_
    have h : (l.app a).toFunctor = (d.app (J.obj a)).toFunctor := eq_of_heq (ha a)
    obtain ⟨hu,hm⟩ := hn f x x HEq.rfl
    have r : ((liftStrongTrans.{1} l).naturality f).hom.toNatTrans.app x =
        (ULiftHom.up : M.obj b ⥤ ULiftHom.{1} (M.obj b)).map
          ((l.naturality f).hom.toNatTrans.app x) :=
      congrArg ULift.up (liftStrongTrans_naturality_hom_down l f x)
    rw [r]
    have cmp {u u' : M.obj b} {v v' : M.obj a}
        (hu : u = u') (hv : v = v')
        (p : u ⟶ (M.map f).toFunctor.obj v) (q : u' ⟶ (M.map f).toFunctor.obj v')
        (hp : p ≍ q) :
        (W.app b).toFunctor.map ((ULiftHom.up : M.obj b ⥤ ULiftHom.{1} (M.obj b)).map p) ≫
          (W.naturality f).hom.toNatTrans.app (ULiftHom.objUp.{1,1} v) ≍
        (W.app b).toFunctor.map ((ULiftHom.up : M.obj b ⥤ ULiftHom.{1} (M.obj b)).map q) ≫
          (W.naturality f).hom.toNatTrans.app (ULiftHom.objUp.{1,1} v') := by
      subst hu hv
      cases hp
      exact HEq.rfl
    have finish {u : M.obj b} (v : M.obj a) (p : u ⟶ (M.map f).toFunctor.obj v) :
        (W.app b).toFunctor.map ((ULiftHom.up : M.obj b ⥤ ULiftHom.{1} (M.obj b)).map p) ≫
          (W.naturality f).hom.toNatTrans.app (ULiftHom.objUp.{1,1} v) ≍ (R b).map p := by
      have key (g : ULiftHom.{1} (M.obj b) ⥤ N.obj b)
          (hg : g = ULiftHom.down ⋙ R b) {z : N.obj b}
          (hz : z = (R b).obj ((M.map f).toFunctor.obj v))
          (t : g.obj (ULiftHom.objUp.{1,1} ((M.map f).toFunctor.obj v)) ⟶ z)
          (he : t ≍ 𝟙 ((R b).obj ((M.map f).toFunctor.obj v))) :
          g.map ((ULiftHom.up : M.obj b ⥤ ULiftHom.{1} (M.obj b)).map p) ≫ t ≍ (R b).map p := by
        subst hg hz
        obtain rfl : t = 𝟙 _ := eq_of_heq he
        exact heq_of_eq (Category.comp_id _)
      exact key _ (hw b) (hc f v) _ (ht f v)
    exact (cmp (eq_of_heq hu) (congrArg (fun c => c.obj (ULiftHom.objDown.{1,1} x)) h)
      _ _ hm).trans (finish _ _)

/-- The restriction of the labelled classifier to the identity labels forgets the target. -/
theorem bigJFixed_survivor_forget (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    ∀ (l : (degreeStableMapProperty Y n β).fullsubcategory ⟶ prestableCurveStack n S),
    l ≍ (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft
        (stableMapLabelledCurveForgetting Y T hT n β).choose →
    Nonempty (liftStrongTrans.{1} l ≫ markedCurveStackLiftToFamilies n S ≅
      degreeForgetfulMorphism Y n β) := by
  let := degreeStableMapProperty_isClosed Y n β
  intro l hl
  let A := degreeStableMapCoherentAction Y T hT n β
  let B := trivialCoherentAction (yonedaGrp.obj T) (prestableCurveStack n S)
  rw [bigJFixed_forgetting_witness Y T hT n β] at hl
  let R : ∀ a, (prestableCurveStack n S).obj a ⥤
      ((Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)).obj a :=
    fun a => ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj ⟨(Over.forget S).op.obj a.as⟩)
  exact bigJFixed_survivor_identity T A.action l (markedCurveStackLiftToFamilies n S)
    (degreeForgetfulMorphism Y n β) (stableMapLabelledCurveForgettingWitness Y T hT n β) R
    (markedCurveStackLiftToFamilies_app_eq n S) (markedCurveStackLiftToFamilies_codomain_eq n S)
    (markedCurveStackLiftToFamilies_naturality_app_heq n S)
    A.restrict B.restrict hl (fun _ x => x) (fun _ _ => HEq.rfl)
    (stableMapLabelledCurveForgettingWitness_app_toFunctor Y T hT n β)
    (stableMapLabelledCurveForgettingWitness_naturality_app Y T hT n β)


end HodgeAtoms.Stack

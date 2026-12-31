module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.tautological_point.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_nonempty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism_public.universalTargetMorphism
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section
open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

private theorem flowCurveRelabel_iso {S : Scheme.{0}}
    {A B : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}} (u v : A ⟶ B)
    (ho : ∀ a x, (u.app a).toFunctor.obj x = (v.app a).toFunctor.obj x)
    (hm : ∀ a {x y} (f : x ⟶ y), HEq ((u.app a).toFunctor.map f) ((v.app a).toFunctor.map f))
    (hn : ∀ {a b} (f : a ⟶ b) (x : A.obj a),
      HEq ((u.naturality f).hom.toNatTrans.app x) ((v.naturality f).hom.toNatTrans.app x)) :
    u = v := by
  have happ : ∀ a, u.app a = v.app a := by
    intro a
    apply Cat.Hom.ext
    exact CategoryTheory.Functor.ext (ho a) (fun x y f => (conj_eqToHom_iff_heq _ _ (ho a x) (ho a y)).mpr (hm a f))
  cases u with | mk app₁ nat₁ nn₁ ni₁ nc₁ =>
  cases v with | mk app₂ nat₂ nn₂ ni₂ nc₂ =>
  have happ' : app₁ = app₂ := funext happ
  subst happ'
  congr 1
  funext a b f
  apply Iso.ext
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  exact eq_of_heq (hn f x)

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The extra point of the universal curve stays fixed when the markings are relabeled. -/
private theorem flowCurveRelabel_target (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let q := markedMapReindexSlice Y.structureMap n (degreeStableMapProperty Y n β) σ
      (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η σ hη)
    let Q := liftStrongTrans.{1} q
    ∀ a (x y : (tautologicalCurve Y n β).1.obj a),
      y.fst = (Q.app a).toFunctor.obj x.fst →
      HEq (yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom))
        (yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)) →
      ((universalTargetMorphism Y n β).app a).toFunctor.obj y =
      ((universalTargetMorphism Y n β).app a).toFunctor.obj x := by
    let _ := degreeStableMapProperty_isClosed Y n β
    intro q Q a x y e p
    apply ULift.ext
    apply Discrete.ext
    change yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom) ≫
        y.fst.obj.of.obj.map ≫ CategoryTheory.Limits.pullback.fst Y.structureMap a.as.unop.hom =
      yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
        x.fst.obj.of.obj.map ≫ CategoryTheory.Limits.pullback.fst Y.structureMap a.as.unop.hom
    have aux (z : ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}).obj a)
        (t : a.as.unop.left ⟶ z.obj.of.obj.curve.total)
        (hz : z = (Q.app a).toFunctor.obj x.fst)
        (ht : HEq t (yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom))) :
        t ≫ z.obj.of.obj.map ≫ CategoryTheory.Limits.pullback.fst Y.structureMap a.as.unop.hom =
          yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
            x.fst.obj.of.obj.map ≫ CategoryTheory.Limits.pullback.fst Y.structureMap a.as.unop.hom := by
      subst z
      have h : t = yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) :=
        eq_of_heq ht
      rw [h]
      rfl
    exact aux y.fst _ e p

/-- The extra point of the universal curve stays fixed when the markings are relabeled. -/
private theorem flowCurveRelabel_slice (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let q := markedMapReindexSlice Y.structureMap n (degreeStableMapProperty Y n β) σ
      (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η σ hη)
    let Q := liftStrongTrans.{1} q
    let π := (tautologicalCurve Y n β).2
    ∃ r : (tautologicalCurve Y n β).1 ⟶ (tautologicalCurve Y n β).1,
      (∀ a, (r.app a).toFunctor.IsEquivalence) ∧ r ≫ π = π ≫ Q ∧
      ∀ T, Nonempty ((r ≫ universalTargetMorphism Y n β).app T ≅
        (universalTargetMorphism Y n β).app T) := by
  let _ := degreeStableMapProperty_isClosed Y n β
  intro q Q π
  obtain ⟨r, hr, ho, hm, hn⟩ := exists_tautologicalCurve_relabel_components Y n β σ
  have hp : r ≫ π = π ≫ Q := by
    refine flowCurveRelabel_iso _ _ (fun a x => (ho a x).1) hm ?_
    intro a b f x
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    change HEq (((r.naturality f).hom.toNatTrans.app x).fst ≫ 𝟙 _)
      ((Q.app b).toFunctor.map (𝟙 (((tautologicalCurve Y n β).1.map f).toFunctor.obj x).fst) ≫ (Q.naturality f).hom.toNatTrans.app x.fst)
    rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact hn f x
  have ht : ∀ T, Nonempty ((r ≫ universalTargetMorphism Y n β).app T ≅
      (universalTargetMorphism Y n β).app T) := by
    intro a
    refine ⟨Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso ?_) (by intros; apply ULift.ext; exact Discrete.hom_eq))⟩
    exact flowCurveRelabel_target Y n β σ a x _ (ho a x).1 (ho a x).2
  exact ⟨r, hr, hp, ht⟩

private noncomputable def flowCurveRelabel_base {S : Scheme.{0}}
    {A : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {B : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (iM : A ⟶ (Over.forget S).op.toPseudofunctor.comp B) :
    let P := (Over.forget S).op.toPseudofunctor
    A.comp catULift.{1} ⟶ P.comp (B.comp catULift.{1}) := by
  intro P
  let k : A.comp catULift.{1} ⟶
      P.comp (B.comp catULift.{1}) :=
    { app := (liftStrongTrans.{1} iM).app
      naturality := (liftStrongTrans.{1} iM).naturality
      naturality_naturality := (liftStrongTrans.{1} iM).naturality_naturality
      naturality_id := fun t => by
        have hId : ((P.comp (B.comp catULift.{1})).mapId t).hom =
            (((P.comp B).comp catULift.{1}).mapId t).hom := by
          simp [Pseudofunctor.comp, PrelaxFunctor.map₂Iso]
          rfl
        rw [hId]
        exact (liftStrongTrans.{1} iM).naturality_id t
      naturality_comp := fun f g => by
        have hComp : ((P.comp (B.comp catULift.{1})).mapComp f g).hom =
            (((P.comp B).comp catULift.{1}).mapComp f g).hom := by
          simp [Pseudofunctor.comp, PrelaxFunctor.map₂Iso]
          rfl
        rw [hComp]
        exact (liftStrongTrans.{1} iM).naturality_comp f g }
  exact k

private theorem flowCurveRelabel_base_action {S : Scheme.{0}}
    {A : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {iM : A ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension A)}
    (hiM : IsSliceInclusion.{1, 0, 0, 1} A iM) (q : A ⟶ A) :
    let P := (Over.forget S).op.toPseudofunctor
    let k := flowCurveRelabel_base iM
    Nonempty (k ≫ P.whiskerLeft (liftStrongTrans.{1} (sliceExtensionMap q)) ≅
      liftStrongTrans.{1} q ≫ k) := by
  intro P k
  refine sliceAction_liftedComparison hiM q k (fun _ => Iso.refl _) ?_
  intro a b f
  simp
  rfl

private theorem flowCurveRelabel_projection {S : Scheme.{0}}
    {A : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {B : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {X M : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (i : A ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension A))
    (e : sliceExtension A ⟶ X.comp catULift.{1})
    (iM : B ⟶ (Over.forget S).op.toPseudofunctor.comp M)
    (π : A ⟶ B.comp catULift.{1}) (u : X ⟶ M) :
    let P := (Over.forget S).op.toPseudofunctor
    let l := i ≫ P.whiskerLeft (e ≫ liftStrongTrans.{1} u)
    let t := π ≫ liftStrongTrans.{1} iM
    ∀ (α : ∀ a, l.app a ≅ t.app a)
      (_ : ∀ {a b} (f : a ⟶ b),
        A.map f ◁ (α b).hom ≫ (t.naturality f).hom =
          (l.naturality f).hom ≫ (α a).hom ▷ (P.comp (M.comp catULift.{1})).map f),
      Nonempty ((i ≫ P.whiskerLeft e) ≫ P.whiskerLeft (liftStrongTrans.{1} u) ≅
        π ≫ flowCurveRelabel_base iM) := by
  intro P l t α hα
  have v : l ≅ π ≫ flowCurveRelabel_base iM := by
    refine Pseudofunctor.StrongTrans.isoMk (fun a => α a) ?_
    exact hα
  exact ⟨(α_ i (P.whiskerLeft e) (P.whiskerLeft (liftStrongTrans.{1} u))) ≪≫
    whiskerLeftIso i (P.whiskerLeftComp e (liftStrongTrans.{1} u)).symm ≪≫ v⟩

/-- The extra point of the universal curve stays fixed when the markings are relabeled. -/
theorem flowCurveRelabel_lift (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n)) :
    let M := (stableMapDMRealization Y n β).X
    let R := stableMapRelabelingMorphism Y n β σ
    ∃ (U : StableMapUniversalCurve Y n β) (g : StackInGroupoids.Hom U.curve U.curve),
      g.IsFiberwiseEquiv ∧ Nonempty (Cell(U.curve,M; g.vcomp U.proj, U.proj.vcomp R.left)) ∧
      Nonempty (Cell(U.curve,schemeStack Y.scheme; g.vcomp U.f, U.f)) := by
  intro M R
  let _ := degreeStableMapProperty_isClosed Y n β
  let P := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
  let q := markedMapReindexSlice Y.structureMap n (degreeStableMapProperty Y n β) σ
    (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η σ hη)
  let Q := liftStrongTrans.{1} q
  let π := (tautologicalCurve Y n β).2
  obtain ⟨r, hr, hp, ht⟩ := flowCurveRelabel_slice Y n β σ
  obtain ⟨U⟩ := stableMapUniversalCurve_nonempty Y n β
  obtain ⟨_, iM, _, i, e, _, hiM, _, hi, he, hπ, _, htarget⟩ := U.isLift
  obtain ⟨g, hg, ⟨hx⟩⟩ := exists_absoluteCurveAction (U := U.curve) hi e he r hr
  refine ⟨U, g, hg, ?_, U.relabel_target r g ht i e htarget hx⟩
  obtain ⟨X', hX', hX⟩ := strongTrans_of_eqRec_iso_aux_public hπ
  obtain ⟨α, hα⟩ := strongTrans_of_heq_iso_public (M := M.toSchPseudofunctor)
    (U₀ := (tautologicalCurve Y n β).1) hX' hX
  let k := flowCurveRelabel_base iM
  have hy : Nonempty (k ≫ P.whiskerLeft (liftStrongTrans.{1} R.left) ≅ Q ≫ k) := by
    dsimp only [R]
    rw [stableMapRelabelingMorphism_left_eq_sliceExtensionMap]
    exact flowCurveRelabel_base_action hiM q
  let j := i ≫ P.whiskerLeft e
  obtain ⟨hf⟩ := flowCurveRelabel_projection i e iM π U.proj α hα
  exact absoluteCurveAction_square (X := U.curve.toSchPseudofunctor) (Y := M.toSchPseudofunctor) r Q π π g R.left U.proj U.proj (eqToIso hp) j k
    (sliceCurve_detects_iso hi e he) hx hy.some hf hf

end HodgeAtoms.Stack

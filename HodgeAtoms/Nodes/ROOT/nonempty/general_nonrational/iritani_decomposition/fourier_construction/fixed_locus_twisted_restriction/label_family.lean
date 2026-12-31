module

public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapCoherentAction
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_symmetry

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "v[" T ", " U "]" => (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op U)

/-- Let `l` be the ordinary map underlying a transformation `α` from a trivial torus action to the
action on stable maps, and `d` an endomorphism of the torus. The labels `(g ≫ d)⁻¹` give pointed
automorphisms of the curves of `l` over the translations by `g ≫ d`. They are the identity for the
unit, and commute with the maps of total curves of `l`. -/
theorem bigJFixed_label_family (Y : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := (degreeStableMapCoherentAction Y T hT n β).action
    ∀ {X : FppfSliceStack S} (α : (trivialCoherentAction (yonedaGrp.obj T) X.val).action ⟶ B)
      (l : X.val ⟶ (degreeStableMapProperty Y n β).fullsubcategory)
      (_ : l ≍ (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)
      (d : T ⟶ T),
    let y := fun (U : Over S) (x : X.val.obj ⟨op U⟩) => (α.app ⟨v[T, U]⟩).toFunctor.obj x
    let φ := fun (U : Over S) (x : X.val.obj ⟨op U⟩) (g : U ⟶ T.X) =>
      let b : v[T, U] ⟶ v[T, U] := ⟨𝟙 _, g⟩
      let a : y U x ⟶ (B.map b.toLoc).toFunctor.obj (y U x) :=
        (α.app ⟨v[T, U]⟩).toFunctor.map ((X.val.mapId ⟨op U⟩).inv.toNatTrans.app x) ≫
          (α.naturality b.toLoc).hom.toNatTrans.app x
      a.hom.iso.hom.hom.curve.hom ≫ pullback.fst (y U x).obj.of.obj.curve.toBase (𝟙 U.left)
    let L := Pseudofunctor.CoGrothendieck.map l
    let F := fun x : X.val.CoGrothendieck => (L.obj x).fiber.obj.of.obj
    ∃ E : ∀ x : X.val.CoGrothendieck, (x.base ⟶ T.X) → ((F x).curve ≅ (F x).curve),
      (∀ x g, (E x g).hom.hom ≫ (F x).map = (F x).map ≫
        ((TargetPresheafAction.ofModObj T Y.over).act x.base (g ≫ d.hom.hom)).hom) ∧
      (∀ x, (E x 1).hom.hom = 𝟙 _) ∧
      (∀ {x z : X.val.CoGrothendieck} (h : x ⟶ z) (g : z.base ⟶ T.X),
        (E x (h.base ≫ g)).hom.hom ≫
            markedMapTotalCurveMap (degreeStableMapProperty Y n β) (L.map h) =
          markedMapTotalCurveMap (degreeStableMapProperty Y n β) (L.map h) ≫ (E z g).hom.hom) ∧
      ∀ x g, (E x g).hom.hom ≍ φ x.base x.fiber ((g ≫ d.hom.hom)⁻¹) := by
  let := degreeStableMapProperty_isClosed Y n β
  intro B X α l hl d y φ L F
  let act := TargetPresheafAction.ofModObj T Y.over
  let G := yonedaGrp.obj T
  obtain ⟨unit, nat⟩ := bigJFixed_label_pull Y T hT n β α
  -- the symmetry of the labelled object
  have one : ∀ (U : Over S) (x : X.val.obj ⟨op U⟩) (k : U ⟶ T.X),
      ∃ σ : (y U x).obj.of.obj.curve ≅ (y U x).obj.of.obj.curve,
        σ.hom.hom ≫ (y U x).obj.of.obj.map = (y U x).obj.of.obj.map ≫ (act.act U k).hom ∧
          σ.hom.hom = φ U x k⁻¹ := by
    intro U x k
    let b : v[T, U] ⟶ v[T, U] := ⟨𝟙 _, (k⁻¹ : U ⟶ T.X)⟩
    let a : y U x ⟶ (B.map b.toLoc).toFunctor.obj (y U x) :=
      (α.app ⟨v[T, U]⟩).toFunctor.map ((X.val.mapId ⟨op U⟩).inv.toNatTrans.app x) ≫
        (α.naturality b.toLoc).hom.toNatTrans.app x
    obtain ⟨σ, hσ, hc⟩ := bigJFixed_label_symmetry act U (G.singleObjFiber b) (y U x).obj a.hom
    have hb : (G.singleObjFiber b)⁻¹ = (show G.obj (op U) from k) := by
      rw [show G.singleObjFiber b = (show G.obj (op U) from k)⁻¹ from
        G.singleObjFiber_mk (a := v[T, U]) (b := v[T, U]) _ _, inv_inv]
    rw [hb] at hσ
    exact ⟨σ, hσ, hc⟩
  -- the ordinary object is the labelled one
  have obj : ∀ x : X.val.CoGrothendieck, (L.obj x).fiber = y x.base x.fiber := fun x =>
    eq_of_heq (bigJFixed_arrow_congr (trivialCoherentAction (yonedaGrp.obj T) X.val).restrict
      (degreeStableMapCoherentAction Y T hT n β).restrict l
      (G.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α) hl (𝟙 x : x ⟶ x).base.op.toLoc
      (x := x.fiber) (z := x.fiber) (x' := x.fiber) (z' := x.fiber) HEq.rfl HEq.rfl
      (𝟙 x : x ⟶ x).fiber (𝟙 x : x ⟶ x).fiber HEq.rfl).2.1
  have move : ∀ {U : Over S} {v w : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op U⟩}
      (_ : v = w) (k : U ⟶ T.X) (σ : w.obj.of.obj.curve ≅ w.obj.of.obj.curve)
      (_ : σ.hom.hom ≫ w.obj.of.obj.map = w.obj.of.obj.map ≫ (act.act U k).hom),
      ∃ τ : v.obj.of.obj.curve ≅ v.obj.of.obj.curve,
        τ.hom.hom ≫ v.obj.of.obj.map = v.obj.of.obj.map ≫ (act.act U k).hom ∧
          τ.hom.hom ≍ σ.hom.hom := by
    intro U v w e k σ hσ
    subst e
    exact ⟨σ, hσ, HEq.rfl⟩
  have ex : ∀ (x : X.val.CoGrothendieck) (g : x.base ⟶ T.X),
      ∃ τ : (F x).curve ≅ (F x).curve,
        τ.hom.hom ≫ (F x).map = (F x).map ≫ (act.act x.base (g ≫ d.hom.hom)).hom ∧
          τ.hom.hom ≍ φ x.base x.fiber ((g ≫ d.hom.hom)⁻¹) := by
    intro x g
    obtain ⟨σ, hσ, hc⟩ := one x.base x.fiber (g ≫ d.hom.hom)
    obtain ⟨τ, hτ, ht⟩ := move (obj x) _ σ hσ
    exact ⟨τ, hτ, ht.trans (heq_of_eq hc)⟩
  choose E hE hφ using ex
  have tot : ∀ x, (F x).curve.total = (y x.base x.fiber).obj.of.obj.curve.total := fun x =>
    congrArg (fun v : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op x.base⟩ =>
      v.obj.of.obj.curve.total) (obj x)
  have idc : ∀ {C C' : Scheme.{0}} (_ : C = C') (e : C ⟶ C) (_ : e ≍ 𝟙 C'), e = 𝟙 C := by
    intro C C' h e he
    subst h
    exact eq_of_heq he
  have sq : ∀ {C C' D D' : Scheme.{0}} (_ : C = C') (_ : D = D') {e : C ⟶ C} {e' : C' ⟶ C'}
      {m : C ⟶ D} {m' : C' ⟶ D'} {f : D ⟶ D} {f' : D' ⟶ D'} (_ : e ≍ e') (_ : m ≍ m') (_ : f ≍ f')
      (_ : e' ≫ m' = m' ≫ f'), e ≫ m = m ≫ f := by
    intro C C' D D' hC hD e e' m m' f f' he hm hf h
    subst hC hD
    cases he
    cases hm
    cases hf
    exact h
  refine ⟨E, hE, fun x => ?_, fun {x z} h g => ?_, hφ⟩
  · have h₁ : ((1 : x.base ⟶ T.X) ≫ d.hom.hom)⁻¹ = 1 := by
      rw [show (1 : x.base ⟶ T.X) ≫ d.hom.hom = 1 from
        map_one ((yonedaGrp.map d).app (op x.base)).hom, inv_one]
    refine idc (tot x) _ ((hφ x 1).trans (heq_of_eq ?_))
    rw [h₁]
    exact unit x.base x.fiber
  · have h₂ : ((h.base ≫ g) ≫ d.hom.hom)⁻¹ = h.base ≫ (g ≫ d.hom.hom)⁻¹ := by
      rw [Category.assoc]
      exact (map_inv ((yonedaGrp.obj T).map h.base.op).hom (g ≫ d.hom.hom)).symm
    refine sq (tot x) (tot z) ((hφ x (h.base ≫ g)).trans (heq_of_eq (congrArg _ h₂)))
      (bigJFixed_label_restrict act n (degreeStableMapProperty Y n β)
        (bigJFixed_label_property Y T hT n β) α l hl h) (hφ z g) ?_
    exact nat h (g ≫ d.hom.hom)⁻¹

end HodgeAtoms

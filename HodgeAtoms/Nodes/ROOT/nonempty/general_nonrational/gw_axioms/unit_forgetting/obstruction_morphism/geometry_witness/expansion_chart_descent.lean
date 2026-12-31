module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_overlap_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_chart_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_family_descent
public import Mathlib.CategoryTheory.Sites.Descent.IsStack

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

open MarkedCurveSections

universe u v

/-- Chartwise expansions descend when the contracted curves have common
marked models over each refinement respecting the extra section. The
descent isomorphisms intertwine the contractions on all overlaps. -/
@[blueprint "HodgeAtoms.Stack.expansion_chart_descent"]
theorem expansion_chart_descent {S : Scheme.{u}} {n : ℕ} {ι : Type v} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ S) (hf : Sieve.ofArrows U f ∈ Scheme.fppfTopology S)
    {W : Scheme.{u}ᵒᵖ ⥤ Type u} (w : W ⟶ yoneda.obj S)
    (Q : ∀ i, PointedPrestableFamily (U i) n)
    (p : ∀ i, yoneda.obj (Q i).total ⟶ W)
    (δ : ∀ i, U i ⟶ (Q i).total) (hδ : ∀ i, δ i ≫ (Q i).toBase = 𝟙 _)
    (F : ∀ i, PrestableMap (Q i).toBase (n + 1))
    (hF : ∀ i, GenusZero (F i).curve.toBase) (sF : ∀ i, (F i).IsStableMap)
    (h0 : ∀ i, (F i).curve.marking 0 ≫ (F i).map = δ i)
    (hs : ∀ i (j : Fin n), (F i).curve.marking j.succ ≫ (F i).map = (Q i).marking j)
    (hc : ∀ i, IsForgottenMarkFiberContraction (F i)
      (⟨Q i, 𝟙 _, Category.id_comp _⟩ : PrestableMap (Q i).toBase n) 0 (F i).map (F i).w)
    (hover : ∀ (T : Scheme.{u}) (t : T ⟶ S) (i j : ι) (g : T ⟶ U i) (k : T ⟶ U j),
      g ≫ f i = t → k ≫ f j = t →
      ∃ (R : PointedPrestableFamily T n) (z : yoneda.obj R.total ⟶ W)
        (b : pullback (Q i).toBase g ≅ R.total) (d : pullback (Q j).toBase k ≅ R.total),
        GenusZero R.toBase ∧ IsPullback z (yoneda.map R.toBase) w (yoneda.map t) ∧
        b.hom ≫ R.toBase = pullback.snd (Q i).toBase g ∧
        (∀ l, ((Q i).pullback g).marking l ≫ b.hom = R.marking l) ∧
        d.hom ≫ R.toBase = pullback.snd (Q j).toBase k ∧
        (∀ l, ((Q j).pullback k).marking l ≫ d.hom = R.marking l) ∧
        yoneda.map b.hom ≫ z = yoneda.map (pullback.fst (Q i).toBase g) ≫ p i ∧
        yoneda.map d.hom ≫ z = yoneda.map (pullback.fst (Q j).toBase k) ≫ p j ∧
        pullback.lift (g ≫ δ i) (𝟙 T)
          (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp]) ≫ b.hom =
        pullback.lift (k ≫ δ j) (𝟙 T)
          (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp]) ≫ d.hom) :
    let A := markedCurveStack.{u} (n + 1)
    ∃ (M : Family (n + 1) S) (X : ∀ i, Family (n + 1) (U i))
      (a : ∀ i, familyOf (X i) ≅ MarkedCurveFamily.ofPointed (F i).curve)
      (e : ∀ i, (A.map (f i).op.toLoc).toFunctor.obj M ≅ X i),
      let r := fun i => (a i).hom.1.left.hom ≫ yoneda.map (F i).map ≫ p i
      ∀ (T : Scheme.{u}) (t : T ⟶ S) (i j : ι) (g : T ⟶ U i) (k : T ⟶ U j)
        (hg : g ≫ f i = t) (hk : k ≫ f j = t),
      ∃ m : (A.map g.op.toLoc).toFunctor.obj (X i) ⟶ (A.map k.op.toLoc).toFunctor.obj (X j),
        ((familyHom m).left.hom ≫ pullback.fst (familyOf (X j)).space.hom.hom (yoneda.map k) ≫ r j =
          pullback.fst (familyOf (X i)).space.hom.hom (yoneda.map g) ≫ r i) ∧
        (A.map g.op.toLoc).toFunctor.map (e i).hom ≫ m =
          ((A.toDescentData f).obj M).hom t g k hg hk ≫
            (A.map k.op.toLoc).toFunctor.map (e j).hom := by
  intro A
  choose X r a hr ha using fun i => expansion_chart_family_exists (F i) (hF i) (p i)
  suffices h : ∀ (T : Scheme.{u}) (t : T ⟶ S) (i j : ι) (g : T ⟶ U i) (k : T ⟶ U j),
      g ≫ f i = t → k ≫ f j = t →
      ∃! m : (A.map g.op.toLoc).toFunctor.obj (X i) ⟶ (A.map k.op.toLoc).toFunctor.obj (X j),
        (familyHom m).left.hom ≫ pullback.fst (familyOf (X j)).space.hom.hom (yoneda.map k) ≫ r j =
          pullback.fst (familyOf (X i)).space.hom.hom (yoneda.map g) ≫ r i by
    obtain ⟨M, e, he⟩ := expansionFamily_descent f hf X r h
    refine ⟨M, X, a, e, ?_⟩
    have eq : (fun i => (a i).hom.1.left.hom ≫ yoneda.map (F i).map ≫ p i) = r := funext hr
    rw [eq]
    exact he
  intro T t i j g k hg hk
  obtain ⟨R, z, b, d, hR, hz, hb, hm, hd, hn, hbp, hdp, hδ'⟩ := hover T t i j g k hg hk
  obtain ⟨B, hB⟩ := ha i T g
  obtain ⟨D, hD⟩ := ha j T k
  refine expansion_overlap_family (Q i) (δ i) (hδ i) (F i) (hF i) (sF i) (h0 i) (hs i) (hc i)
    (Q j) (δ j) (hδ j) (F j) (hF j) (sF j) (h0 j) (hs j) (hc j) g k R hR b hb hm d hd hn
    hδ' z w (yoneda.map t) hz B D _ _ ?_ ?_
  · erw [yoneda.map_comp_assoc, hbp]
    exact hB
  · erw [yoneda.map_comp_assoc, hdp]
    exact hD

end HodgeAtoms.Stack

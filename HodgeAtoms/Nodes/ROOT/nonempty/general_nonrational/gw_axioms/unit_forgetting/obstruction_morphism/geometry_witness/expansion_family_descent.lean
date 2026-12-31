module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import TauCeti.CategoryTheory.Sites.Descent.DescentData
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack_is_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_pull_hom

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

open MarkedCurveSections

universe u v

theorem stack_glue_descentData {C : Type*} [Category C] {J : GrothendieckTopology C}
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) [F.IsStack J] {S : C} {ι : Type*}
    {U : ι → C} (f : ∀ i, U i ⟶ S) (hf : Sieve.ofArrows U f ∈ J S) (D : F.DescentData f) :
    ∃ (M : F.obj ⟨op S⟩) (e : ∀ i, (F.map (f i).op.toLoc).toFunctor.obj M ≅ D.obj i),
      ∀ (T : C) (q : T ⟶ S) (i j : ι) (g : T ⟶ U i) (k : T ⟶ U j)
        (hg : g ≫ f i = q) (hk : k ≫ f j = q),
        (F.map g.op.toLoc).toFunctor.map (e i).hom ≫ D.hom q g k hg hk =
          ((F.toDescentData f).obj M).hom q g k hg hk ≫
            (F.map k.op.toLoc).toFunctor.map (e j).hom := by
  letI := F.isEquivalence_toDescentData f hf
  let E := (F.toDescentData f).objObjPreimageIso D
  exact ⟨(F.toDescentData f).objPreimage D, Pseudofunctor.DescentData.isoApp E,
    fun _ q _ _ g k hg hk => Pseudofunctor.DescentData.isoApp_hom_comm E q g k hg hk⟩

section Descent

variable {n : ℕ} {S : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}}
  {f : ∀ i, U i ⟶ S} {X : ∀ i, Family n (U i)} {Z : Scheme.{u}ᵒᵖ ⥤ Type u}
  {r : ∀ i, (familyOf (X i)).space.left.obj ⟶ Z}
  (h : ∀ (T : Scheme.{u}) (q : T ⟶ S) (i j : ι) (g : T ⟶ U i) (k : T ⟶ U j),
    g ≫ f i = q → k ≫ f j = q →
    ∃! a : ((markedCurveStack n).map g.op.toLoc).toFunctor.obj (X i) ⟶
      ((markedCurveStack n).map k.op.toLoc).toFunctor.obj (X j),
      (familyHom a).left.hom ≫ pullback.fst (familyOf (X j)).space.hom.hom (yoneda.map k) ≫ r j =
        pullback.fst (familyOf (X i)).space.hom.hom (yoneda.map g) ≫ r i)
  (a : ∀ (T : Scheme.{u}) (q : T ⟶ S) (i j : ι) (g : T ⟶ U i) (k : T ⟶ U j),
    g ≫ f i = q → k ≫ f j = q →
    (((markedCurveStack n).map g.op.toLoc).toFunctor.obj (X i) ⟶
      ((markedCurveStack n).map k.op.toLoc).toFunctor.obj (X j)))
  (ha : ∀ (T : Scheme.{u}) (q : T ⟶ S) (i j : ι) (g : T ⟶ U i) (k : T ⟶ U j)
    (hg : g ≫ f i = q) (hk : k ≫ f j = q),
    (familyHom (a T q i j g k hg hk)).left.hom ≫
        pullback.fst (familyOf (X j)).space.hom.hom (yoneda.map k) ≫ r j =
      pullback.fst (familyOf (X i)).space.hom.hom (yoneda.map g) ≫ r i)

include h ha

theorem expansionDescent_pullHom {V T : Scheme.{u}} (l : V ⟶ T) (q : T ⟶ S)
    (q' : V ⟶ S) (_hq : l ≫ q = q') (i j : ι) (g : T ⟶ U i) (k : T ⟶ U j)
    (hg : g ≫ f i = q) (hk : k ≫ f j = q) (lg : V ⟶ U i) (lk : V ⟶ U j)
    (hlg : l ≫ g = lg) (hlk : l ≫ k = lk)
    (p : lg ≫ f i = q') (t : lk ≫ f j = q') :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := markedCurveStack n)
      (a T q i j g k hg hk) l lg lk hlg hlk = a V q' i j lg lk p t := by
  refine (h V q' i j lg lk p t).unique ?_ (ha V q' i j lg lk p t)
  exact expansionPullHom_over (X := X i) (Y := X j) (r i) (r j) g k l lg lk hlg hlk
    (a T q i j g k hg hk) (ha T q i j g k hg hk)

theorem expansionDescent_self (T : Scheme.{u}) (q : T ⟶ S) (i : ι) (g : T ⟶ U i)
    (hg : g ≫ f i = q) : a T q i i g g hg hg = 𝟙 _ := by
  apply (h T q i i g g hg hg).unique (ha T q i i g g hg hg)
  rw [familyHom_id_left_hom_aux, Category.id_comp]
  rfl

theorem expansionDescent_comp (T : Scheme.{u}) (q : T ⟶ S) (i j m : ι) (g : T ⟶ U i)
    (k : T ⟶ U j) (l : T ⟶ U m) (hg : g ≫ f i = q) (hk : k ≫ f j = q) (hl : l ≫ f m = q) :
    a T q i j g k hg hk ≫ a T q j m k l hk hl = a T q i m g l hg hl := by
  refine (h T q i m g l hg hl).unique ?_ (ha T q i m g l hg hl)
  change (familyHom (a T q i j g k hg hk ≫ a T q j m k l hk hl)).left.hom ≫ _ = _
  rw [familyHom_comp_left_hom_aux, Category.assoc]
  exact (congrArg ((familyHom (a T q i j g k hg hk)).left.hom ≫ ·)
    (ha T q j m k l hk hl)).trans (ha T q i j g k hg hk)

end Descent

/-- Unique comparisons of marked families over given contractions supply effective
descent data, including compatibility of the chart isomorphisms on all refinements. -/
theorem expansionFamily_descent {n : ℕ} {S : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ S) (hf : Sieve.ofArrows U f ∈ Scheme.fppfTopology S)
    (X : ∀ i, Family n (U i)) {Z : Scheme.{u}ᵒᵖ ⥤ Type u}
    (r : ∀ i, (familyOf (X i)).space.left.obj ⟶ Z)
    (h : ∀ (T : Scheme.{u}) (q : T ⟶ S) (i j : ι) (g : T ⟶ U i) (k : T ⟶ U j),
      g ≫ f i = q → k ≫ f j = q →
      ∃! a : ((markedCurveStack n).map g.op.toLoc).toFunctor.obj (X i) ⟶
        ((markedCurveStack n).map k.op.toLoc).toFunctor.obj (X j),
        (familyHom a).left.hom ≫ pullback.fst (familyOf (X j)).space.hom.hom (yoneda.map k) ≫ r j =
          pullback.fst (familyOf (X i)).space.hom.hom (yoneda.map g) ≫ r i) :
    let F := markedCurveStack.{u} n
    ∃ (M : Family n S) (e : ∀ i, (F.map (f i).op.toLoc).toFunctor.obj M ≅ X i),
      ∀ (T : Scheme.{u}) (q : T ⟶ S) (i j : ι) (g : T ⟶ U i) (k : T ⟶ U j)
        (hg : g ≫ f i = q) (hk : k ≫ f j = q),
      ∃ a : (F.map g.op.toLoc).toFunctor.obj (X i) ⟶ (F.map k.op.toLoc).toFunctor.obj (X j),
        ((familyHom a).left.hom ≫ pullback.fst (familyOf (X j)).space.hom.hom (yoneda.map k) ≫ r j =
          pullback.fst (familyOf (X i)).space.hom.hom (yoneda.map g) ≫ r i) ∧
        (F.map g.op.toLoc).toFunctor.map (e i).hom ≫ a =
          ((F.toDescentData f).obj M).hom q g k hg hk ≫
            (F.map k.op.toLoc).toFunctor.map (e j).hom := by
  intro F
  choose a ha using fun T q i j g k hg hk => (h T q i j g k hg hk).exists
  let D : F.DescentData f := {
    obj := X
    hom := fun T q i j g k hg hk => a T q i j g k hg hk
    pullHom_hom := by
      intro V T l q q' hq i j g k hg hk lg lk hlg hlk
      have p : lg ≫ f i = q' := by rw [← hlg, Category.assoc, hg, hq]
      have t : lk ≫ f j = q' := by rw [← hlk, Category.assoc, hk, hq]
      exact expansionDescent_pullHom h a ha l q q' hq i j g k hg hk lg lk hlg hlk p t
    hom_self := fun T q i g hg => expansionDescent_self h a ha T q i g hg
    hom_comp := fun T q i j m g k l hg hk hl =>
      expansionDescent_comp h a ha T q i j m g k l hg hk hl
  }
  haveI : F.IsStack Scheme.fppfTopology := markedCurveStack_isStack n
  obtain ⟨M, e, he⟩ := stack_glue_descentData F f hf D
  refine ⟨M, e, fun T q i j g k hg hk => ?_⟩
  exact ⟨a T q i j g k hg hk, ha T q i j g k hg hk, he T q i j g k hg hk⟩

end HodgeAtoms.Stack

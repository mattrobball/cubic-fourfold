module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_marked_chart_data
import TauCeti.AlgebraicGeometry.Sites.Fpqc

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_comparison_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_chart_pullback_presheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.prestable_extra_mark_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.family_hom_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_curves
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.prestable_extra_mark_morphism
import TauCeti.CategoryTheory.Category.Cat

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_atlas
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_restrict_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_restrict_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_marked_stable_charts
import Mathlib.CategoryTheory.Sites.SheafOfTypes

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack
open MarkedCurveSections

universe u

set_option backward.isDefEq.respectTransparency false in
private theorem expansionAtlas_unique {S T : Scheme.{u}} {n : ℕ}
    {A : MarkedCurveFamily S n} {d : yoneda.obj S ⟶ A.space.left.obj} {t : T ⟶ S}
    {X Y : Family (n+1) T}
    {r : (familyOf X).space.left.obj ⟶ A.space.left.obj}
    {c : (familyOf Y).space.left.obj ⟶ A.space.left.obj}
    (hx : expansionAtlas A d t (familyOf X) r)
    (hy : expansionAtlas A d t (familyOf Y) c) :
    ∃! a : X ⟶ Y, (familyHom a).left.hom ≫ c = r := by
  obtain ⟨R,hR,hr⟩ := hx
  obtain ⟨R',hR',hc⟩ := hy
  have hsh : Presieve.IsSheaf Scheme.fppfTopology A.space.left.obj :=
    (isSheaf_iff_isSheaf_of_type _ _).mp A.space.left.property.isSheaf
  refine expansionComparison_glue hsh.isSeparated r c
    (GrothendieckTopology.intersection_covering (J := Scheme.fppfTopology) hR hR') ?_
  intro V f hf
  obtain ⟨i,j⟩ := (Sieve.inter_apply f).mp hf
  obtain ⟨U,Q,δ,F,g,p,a,hδ,hQ,hF,hs,h₀,hj,hc₁,hp,hk,he,ha⟩ := hr V f i
  obtain ⟨U',Q',δ',F',g',p',a',hδ',_,hF',hs',h₀',hj',hc₂,hp',hk',he',ha'⟩ := hc V f j
  exact expansion_refinement
    (X := ((markedCurveStack (n+1)).map f.op.toLoc).toFunctor.obj X)
    (Y := ((markedCurveStack (n+1)).map f.op.toLoc).toFunctor.obj Y)
    Q δ hδ F hF hs h₀ hj hc₁ Q' δ' hδ' F' hF' hs' h₀' hj' hc₂
    g g' hQ A.space.hom.hom (f ≫ t) p p' hp hp'
    (fun k => (hk' k).trans (hk k).symm) (he'.trans he.symm) a a' _ _ ha ha'

set_option backward.isDefEq.respectTransparency false in
private theorem expansionAtlas_exists {S : Scheme.{u}} {n : ℕ}
    (A : MarkedCurveFamily S n) (h : A.GenusZero) (d : SplitEpi A.space.hom) :
    ∃ (M : Family (n + 1) S) (r : (familyOf M).space ⟶ A.space),
      expansionAtlas A d.section_.hom (𝟙 S) (familyOf M) r.left.hom ∧
      (familyOf M).marking 0 ≫ r.left = d.section_ ∧
      (∀ k, (familyOf M).marking k.succ ≫ r.left = A.marking k) ∧
      ∃ cover : Scheme.Cover.{u} Scheme.etalePrecoverage S, ∀ j : cover.I₀,
        let U := cover.X j
        let f := cover.f j
        ∃ (P : PointedPrestableFamily U (n + 1)) (Q : PointedPrestableFamily U n)
          (a : (familyOf M).pullback f ≅ MarkedCurveFamily.ofPointed P)
          (b : A.pullback f ≅ MarkedCurveFamily.ofPointed Q)
          (c : P.total ⟶ Q.total) (hc : c ≫ Q.toBase = P.toBase)
          (δ : U ⟶ Q.total) (hδ : δ ≫ Q.toBase = 𝟙 U),
          (InducedCategory.Hom.mk
              (SplitEpi.pullback (f := A.space.hom.hom)
                ⟨d.section_.hom, congrArg (·.hom) d.id⟩
                (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f))).section_ :
              AlgSpace.ofScheme.obj U ⟶ (A.pullback f).space.left) ≫ b.hom.1.left =
            AlgSpace.ofScheme.map δ ∧
          a.hom.1.left.hom ≫ yoneda.map c ≫ b.inv.1.left.hom ≫
              pullback.fst A.space.hom.hom (yoneda.map f) =
            pullback.fst (familyOf M).space.hom.hom (yoneda.map f) ≫ r.left.hom ∧
          extraMarkFiberDescription (Nat.succ_pos n)
            (PrestableMap.const (q := 𝟙 U) P (𝟙 U) (by simp))
            (PrestableMap.const (q := 𝟙 U) Q (𝟙 U) (by simp)) (Iso.refl U) c hc δ hδ := by
  obtain ⟨M,r,h₀,hs,C,hC⟩ := expansion_marked_stable_charts A h d
  refine ⟨M,r,?_,h₀,hs,C,?_⟩
  · refine ⟨Sieve.ofArrows C.X C.f,
      Scheme.etaleTopology_le_fppfTopology S C.mem_grothendieckTopology, ?_⟩
    intro V t ht
    rw [Category.comp_id]
    obtain ⟨i,g,hg⟩ := Sieve.ofArrows.exists ht
    obtain ⟨Q,b,δ,hδ,F,a,hQ,hF,sF,hz,hm,hc,hd,_,ha,_⟩ := hC i
    let p := b.inv.1.left.hom ≫ pullback.fst A.space.hom.hom (yoneda.map (C.f i))
    obtain ⟨hp,hj⟩ := expansion_marked_chart_data A (C.f i) Q b
    obtain ⟨e,he⟩ := expansion_restrict_chart (familyOf M) (C.f i) F.curve a g t hg.symm
    refine ⟨C.X i,Q,δ,F,g,p,e,hδ,hQ,hF,sF,hz,hm,hc,?_,?_,?_,?_⟩
    · exact expansion_chart_pullback_presheaf Q.toBase (C.f i) g t hg.symm _ p _ hp
    · intro j
      dsimp only [p]
      rw [yoneda.map_comp_assoc, hj j, ← yoneda.map_comp_assoc, hg.symm]
    · dsimp only [p]
      rw [yoneda.map_comp_assoc, hd, ← yoneda.map_comp_assoc, hg.symm]
    · exact expansion_restrict_contraction (familyOf M) (C.f i) Q.toBase F a p r.left.hom
        ha g t e he
  · intro i
    obtain ⟨Q,b,δ,hδ,F,a,_,_,_,_,_,_,_,hb,ha,he⟩ := hC i
    exact ⟨F.curve,Q,a,b,F.map,F.w,δ,hδ,hb,ha,he⟩

set_option backward.isDefEq.respectTransparency false in
private theorem expansionAtlas_vertical {S : Scheme.{0}} {n : ℕ} (T : Over S) :
    let C := (universalPrestableCurve.{0} n).over S
    ∀ (x y : C.obj ⟨op T⟩) (a : x ⟶ y)
      {X Y : Family (n+1) T.left}
      (r : (familyOf X).space ⟶ (familyOf x.obj).space)
      (c : (familyOf Y).space ⟶ (familyOf y.obj).space),
      expansionAtlas (familyOf x.obj) x.val.section_.hom (𝟙 T.left) (familyOf X) r.left.hom →
      expansionAtlas (familyOf y.obj) y.val.section_.hom (𝟙 T.left) (familyOf Y) c.left.hom →
      ∃! m : X ⟶ Y, (familyHom m).left.hom ≫ c.left.hom =
        r.left.hom ≫ (familyHom a.hom).left.hom := by
  refine fun x y a X Y r c hx hy => ?_
  let e : familyOf x.obj ≅ familyOf y.obj :=
    ((ShrinkHoms.inverse _).map a.hom).hom.iso
  have hi : IsIso (familyHom a.hom).left.hom :=
    ⟨e.inv.1.left.hom, congrArg (fun k => k.1.left.hom) e.hom_inv_id,
      congrArg (fun k => k.1.left.hom) e.inv_hom_id⟩
  have hp : IsPullback (familyHom a.hom).left.hom (familyOf x.obj).space.hom.hom
      (familyOf y.obj).space.hom.hom (yoneda.map (𝟙 T.left)) := by
    erw [yoneda.map_id T.left]
    have hi₀ : IsIso (𝟙 (yoneda.obj T.left)) := ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩
    apply IsPullback.of_horiz_isIso
    constructor
    exact (congrArg (·.hom) (Over.w (familyHom a.hom))).trans (Category.comp_id _).symm
  have hx' := expansionAtlas_postcomp hx (𝟙 T.left) (familyOf y.obj) y.val.section_.hom
    (familyHom a.hom).left.hom hp (by
      intro j
      erw [yoneda.map_id T.left, Category.id_comp]
      exact congrArg (·.hom) (e.hom.2 j)) (by
      erw [yoneda.map_id T.left, Category.id_comp]
      exact congrArg (fun s : SplitEpi (familyOf y.obj).space.hom => s.section_.hom) a.2)
  rw [Category.id_comp] at hx'
  exact expansionAtlas_unique (X := X) (Y := Y) hx' hy

set_option backward.isDefEq.respectTransparency false in
private theorem expansionAtlas_restrict {S : Scheme.{0}} {n : ℕ} (T U : Over S) (f : U ⟶ T) :
    let C := (universalPrestableCurve.{0} n).over S
    ∀ (x : C.obj ⟨op T⟩),
      let y := (C.map f.op.toLoc).toFunctor.obj x
      ∀ {X : Family (n+1) T.left} {Y : Family (n+1) U.left}
        (r : (familyOf X).space ⟶ (familyOf x.obj).space)
        (c : (familyOf Y).space ⟶ (familyOf y.obj).space),
        expansionAtlas (familyOf x.obj) x.val.section_.hom (𝟙 T.left) (familyOf X) r.left.hom →
        expansionAtlas (familyOf y.obj) y.val.section_.hom (𝟙 U.left) (familyOf Y) c.left.hom →
        ∃! m : ((markedCurveStack (n+1)).map f.left.op.toLoc).toFunctor.obj X ⟶ Y,
          (familyHom m).left.hom ≫ c.left.hom ≫
            pullback.fst (familyOf x.obj).space.hom.hom (yoneda.map f.left) =
          pullback.fst (familyOf X).space.hom.hom (yoneda.map f.left) ≫ r.left.hom := by
  refine fun x X Y r c hx hy => ?_
  let p := (familyOf x.obj).space.hom.hom
  have hx' := expansionAtlas_pullback hx f.left
  have hy' := expansionAtlas_postcomp hy f.left (familyOf x.obj) x.val.section_.hom
    (pullback.fst p (yoneda.map f.left)) (IsPullback.of_hasPullback p (yoneda.map f.left))
    (fun j => pullback.lift_fst _ _ _) (SplitEpi.pullback_section_fst
      (f := p) ⟨x.val.section_.hom, congrArg (·.hom) x.val.id⟩ (yoneda.map f.left))
  rw [Category.comp_id] at hx'
  rw [Category.id_comp] at hy'
  exact expansionAtlas_unique (X := ((markedCurveStack (n+1)).map f.left.op.toLoc).toFunctor.obj X)
    (Y := Y) hx' hy'


set_option backward.isDefEq.respectTransparency false in
private theorem expansionFunctor {S : Scheme.{0}} (n : ℕ) (T : Over S) :
    let C := (universalPrestableCurve.{0} n).over S
    ∃ (I : C.obj ⟨op T⟩ ⥤ Family (n+1) T.left)
      (r : ∀ x, (familyOf (I.obj x)).space ⟶ (familyOf x.obj).space),
      (∀ (x y : C.obj ⟨op T⟩) (a : x ⟶ y), familyHom (I.map a) ≫ r y =
        r x ≫ familyHom a.hom) ∧
      ∀ (x : C.obj ⟨op T⟩),
      expansionAtlas (familyOf x.obj) x.val.section_.hom (𝟙 T.left) (familyOf (I.obj x)) (r x).left.hom ∧
      (familyOf (I.obj x)).marking 0 ≫ (r x).left = x.val.section_ ∧
      (∀ k, (familyOf (I.obj x)).marking k.succ ≫ (r x).left = (familyOf x.obj).marking k) ∧
      ∃ cover : Scheme.Cover.{0} Scheme.etalePrecoverage T.left, ∀ j : cover.I₀,
        let U := cover.X j
        let f := cover.f j
        ∃ (P : PointedPrestableFamily U (n + 1)) (Q : PointedPrestableFamily U n)
          (a : (familyOf (I.obj x)).pullback f ≅ MarkedCurveFamily.ofPointed P)
          (b : (familyOf x.obj).pullback f ≅ MarkedCurveFamily.ofPointed Q)
          (c : P.total ⟶ Q.total) (hc : c ≫ Q.toBase = P.toBase)
          (δ : U ⟶ Q.total) (hδ : δ ≫ Q.toBase = 𝟙 U),
          (InducedCategory.Hom.mk
              (SplitEpi.pullback (f := (familyOf x.obj).space.hom.hom)
                ⟨x.val.section_.hom, congrArg (·.hom) x.val.id⟩
                (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f))).section_ :
              AlgSpace.ofScheme.obj U ⟶ ((familyOf x.obj).pullback f).space.left) ≫ b.hom.1.left =
            AlgSpace.ofScheme.map δ ∧
          a.hom.1.left.hom ≫ yoneda.map c ≫ b.inv.1.left.hom ≫
              pullback.fst (familyOf x.obj).space.hom.hom (yoneda.map f) =
            pullback.fst (familyOf (I.obj x)).space.hom.hom (yoneda.map f) ≫ (r x).left.hom ∧
          extraMarkFiberDescription (Nat.succ_pos n)
            (PrestableMap.const (q := 𝟙 U) P (𝟙 U) (by simp))
            (PrestableMap.const (q := 𝟙 U) Q (𝟙 U) (by simp)) (Iso.refl U) c hc δ hδ := by
  classical
  let C := (universalPrestableCurve.{0} n).over S
  have ex (x : C.obj ⟨op T⟩) := expansionAtlas_exists (familyOf x.obj)
    ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T.left⟩)).obj x.obj).property x.val
  choose M r h using ex
  have hv {x y : C.obj ⟨op T⟩} (a : x ⟶ y) :=
    expansionAtlas_vertical T x y a (X := M x) (Y := M y) (r x) (r y) (h x).1 (h y).1
  let m {x y : C.obj ⟨op T⟩} (a : x ⟶ y) := (hv a).exists.choose
  have hm {x y : C.obj ⟨op T⟩} (a : x ⟶ y) :
      (familyHom (m a)).left.hom ≫ (r y).left.hom =
        (r x).left.hom ≫ (familyHom a.hom).left.hom := (hv a).exists.choose_spec
  have hid {k : ℕ} (A : Family k T.left) :
      (familyHom (𝟙 A)).left.hom = 𝟙 (familyOf A).space.left.obj :=
    congrArg (fun φ => φ.hom.iso.hom.1.left.hom)
      ((ShrinkHoms.inverse ((markedCurveFamilies k).obj ⟨op T.left⟩)).map_id A)
  let I : C.obj ⟨op T⟩ ⥤ Family (n+1) T.left :=
    { obj := M
      map := m
      map_id := by
        intro x
        apply (hv (𝟙 x)).unique (hm (𝟙 x))
        change (familyHom (𝟙 (M x))).left.hom ≫ _ =
          _ ≫ (familyHom (𝟙 x.obj)).left.hom
        rw [hid, hid]
        exact (Category.id_comp (r x).left.hom).trans (Category.comp_id _).symm
      map_comp := by
        intro x y z a b
        apply (hv (a ≫ b)).unique (hm (a ≫ b))
        change (familyHom (m a ≫ m b)).left.hom ≫ _ =
          _ ≫ (familyHom (a.hom ≫ b.hom)).left.hom
        rw [familyHom_comp_left_hom, Category.assoc, hm b, ← Category.assoc, hm a,
          Category.assoc, familyHom_comp_left_hom] }
  refine ⟨I,r,?_,h⟩
  intro x y a
  apply Over.OverMorphism.ext
  apply InducedCategory.hom_ext
  exact hm a


set_option backward.isDefEq.respectTransparency false in
private theorem expansionAtlas_cancel {S T : Scheme.{0}} {n : ℕ}
    {A : MarkedCurveFamily S n} {d : yoneda.obj S ⟶ A.space.left.obj} {t : T ⟶ S}
    {X Y : Family (n+1) T}
    {r : (familyOf Y).space.left.obj ⟶ A.space.left.obj}
    (hy : expansionAtlas A d t (familyOf Y) r)
    (u v : X ⟶ Y) [IsIso u]
    (h : (familyHom u).left.hom ≫ r = (familyHom v).left.hom ≫ r) :
    u = v := by
  have hid : (familyHom (𝟙 Y)).left.hom = 𝟙 (familyOf Y).space.left.obj :=
    congrArg (fun φ => φ.hom.iso.hom.1.left.hom)
      ((ShrinkHoms.inverse ((markedCurveFamilies (n+1)).obj ⟨op T⟩)).map_id Y)
  have e : (familyHom (𝟙 Y)).left.hom ≫ r = r := by
    rw [hid]
    exact Category.id_comp r
  apply (cancel_epi (inv u)).mp
  rw [IsIso.inv_hom_id]
  refine (expansionAtlas_unique (X := Y) (Y := Y) hy hy).unique e ?_
  rw [familyHom_comp_left_hom, Category.assoc, ← h, ← Category.assoc,
    ← familyHom_comp_left_hom, IsIso.inv_hom_id]
  exact e


private theorem expansion_naturality_diagram {D : Type*} [Category D]
    {A B C E H I J K L M : D}
    {a : A ⟶ B} {b : B ⟶ C} {F : C ⟶ E} {r : E ⟶ H}
    {s : B ⟶ I} {k : I ⟶ H} {p : A ⟶ J} {d : J ⟶ I}
    {l : J ⟶ K} {m : K ⟶ H} {e : A ⟶ L} {f : L ⟶ C}
    {g : L ⟶ M} {h : M ⟶ E} {i : M ⟶ K}
    {x y : A ⟶ C}
    (hx : x = a ≫ b) (hy : y = e ≫ f)
    (hb : b ≫ F ≫ r = s ≫ k) (ha : a ≫ s = p ≫ d)
    (hd : d ≫ k = l ≫ m) (hf : f ≫ F = g ≫ h)
    (hh : h ≫ r = i ≫ m) (he : e ≫ g ≫ i = p ≫ l) :
    x ≫ F ≫ r = y ≫ F ≫ r := by
  rw [hx, hy, Category.assoc, hb, ← Category.assoc, ha, Category.assoc, hd,
    Category.assoc e, ← Category.assoc f, hf, Category.assoc g, hh,
    ← Category.assoc g, ← Category.assoc e, he, Category.assoc]

private theorem expansion_composition_diagram {D : Type*} [Category D]
    {A B C E H I J K L M N O : D}
    {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ E} {d : E ⟶ H} {r : H ⟶ I}
    {q : B ⟶ H} {t : A ⟶ J} {u : J ⟶ I}
    {e : A ⟶ K} {f : K ⟶ L} {g : L ⟶ C}
    {v : L ⟶ M} {w : M ⟶ E} {i : M ⟶ N} {l : N ⟶ I}
    {j : K ⟶ O} {k : O ⟶ N} {m : J ⟶ O}
    {x y : A ⟶ C} {z : K ⟶ C}
    (hx : x = a ≫ b) (hy : y = e ≫ z) (hz : z = f ≫ g)
    (hb : b ≫ c ≫ d = q) (ha : a ≫ q ≫ r = t ≫ u)
    (hg : g ≫ c = v ≫ w) (hw : w ≫ d ≫ r = i ≫ l)
    (hf : f ≫ v ≫ i = j ≫ k) (he : e ≫ j = t ≫ m)
    (hm : m ≫ k ≫ l = u) :
    x ≫ c ≫ d ≫ r = y ≫ c ≫ d ≫ r := by
  rw [hx, hy, hz, Category.assoc, ← Category.assoc c, ← Category.assoc b, hb, ha,
    Category.assoc e, Category.assoc f, Category.assoc c, ← Category.assoc g, hg,
    Category.assoc v, hw, ← Category.assoc v, ← Category.assoc f, hf,
    Category.assoc j, ← Category.assoc e, he, Category.assoc, hm]

private theorem expansion_identity_diagram {D : Type*} [Category D]
    {A B C E H : D} {a : A ⟶ B} {b p : B ⟶ C} {r : C ⟶ E}
    {x y : A ⟶ C} {q : A ⟶ H} {s t : H ⟶ E}
    (hx : x = a ≫ b) (hb : b = p) (ha : a ≫ p ≫ r = q ≫ s)
    (hy : y ≫ r = q ≫ t) (ht : t = s) :
    x ≫ r = y ≫ r := by
  rw [hx, hb, Category.assoc, ha, hy, ht]

open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Insert a first marking at any section, expanding the curve at a node
or collision. Uniqueness over the contraction forces the coherence laws. -/
@[blueprint "HodgeAtoms.Stack.existsPrestableInsertion"]
theorem existsPrestableInsertion (S : Scheme.{0}) (n : ℕ)
    (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid ((prestableCurveStack (n+1) S).obj ⟨T⟩)) :
    ∃ a : (universalPrestableCurve.{0} n).over S ⟶ prestableCurveStack (n+1) S,
      IsPrestableExtraMarkMorphism a := by
  classical
  let C := (universalPrestableCurve.{0} n).over S
  let B := prestableCurveStack (n+1) S
  have hgrp (T : Over S) : IsGroupoid (Family (n+1) T.left) := hG (op T)
  choose I r h using expansionFunctor (S := S) n
  have hr (T : Over S) {x y : C.obj ⟨op T⟩} (a : x ⟶ y) :
      (familyHom ((I T).map a)).left.hom ≫ (r T y).left.hom =
        (r T x).left.hom ≫ (familyHom a.hom).left.hom :=
    congrArg (fun u => u.left.hom) ((h T).1 x y a)
  have ex {T U : Over S} (f : U ⟶ T) (x : C.obj ⟨op T⟩) :=
    expansionAtlas_restrict T U f x (X := (I T).obj x)
      (Y := (I U).obj ((C.map f.op.toLoc).toFunctor.obj x))
      (r T x) (r U _) ((h T).2 x).1 ((h U).2 _).1
  let m {T U : Over S} (f : U ⟶ T) (x : C.obj ⟨op T⟩) :=
    (ex f x).exists.choose
  let e {T U : Over S} (f : U ⟶ T) (x : C.obj ⟨op T⟩) :
      (I U).obj ((C.map f.op.toLoc).toFunctor.obj x) ≅
        (B.map f.op.toLoc).toFunctor.obj ((I T).obj x) := by
    have := hgrp U
    exact (asIso (m f x)).symm
  have he {T U : Over S} (f : U ⟶ T) (x : C.obj ⟨op T⟩) :
      (familyHom (e f x).hom).left.hom ≫
        pullback.fst (familyOf ((I T).obj x)).space.hom.hom (yoneda.map f.left) ≫ (r T x).left.hom =
      (r U ((C.map f.op.toLoc).toFunctor.obj x)).left.hom ≫
        pullback.fst (familyOf x.obj).space.hom.hom (yoneda.map f.left) := by
    have hm := (ex f x).exists.choose_spec
    change (familyHom (e f x).inv).left.hom ≫ _ ≫ _ = _ at hm
    rw [← hm, ← Category.assoc, ← familyHom_comp_left_hom, Iso.hom_inv_id]
    let Y := (I U).obj ((C.map f.op.toLoc).toFunctor.obj x)
    have hid : (familyHom (𝟙 Y)).left.hom = 𝟙 (familyOf Y).space.left.obj :=
      congrArg (fun φ => φ.hom.iso.hom.1.left.hom)
        ((ShrinkHoms.inverse ((markedCurveFamilies (n+1)).obj ⟨op U.left⟩)).map_id Y)
    rw [hid]
    exact Category.id_comp _
  let app : ∀ a : LocallyDiscrete (Over S)ᵒᵖ, C.obj a ⟶ B.obj a :=
    fun a => (I a.as.unop).toCatHom
  let nat : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      C.map f ≫ app b ≅ app a ≫ B.map f := by
    rintro ⟨⟨T⟩⟩ ⟨⟨U⟩⟩ f
    let u : U ⟶ T := f.as.unop
    refine Cat.Hom.isoMk (NatIso.ofComponents (fun x => e u x) ?_)
    intro x y a
    have := hgrp U
    change (I U).map ((C.map u.op.toLoc).toFunctor.map a) ≫ (e u y).hom =
      (e u x).hom ≫ ((markedCurveStack (n+1)).map u.left.op.toLoc).toFunctor.map ((I T).map a)
    refine expansionAtlas_cancel (X := (I U).obj ((C.map u.op.toLoc).toFunctor.obj x))
      (Y := ((markedCurveStack (n+1)).map u.left.op.toLoc).toFunctor.obj ((I T).obj y))
      (expansionAtlas_pullback ((h T).2 y).1 u.left) _ _ ?_
    exact expansion_naturality_diagram
      (familyHom_comp_left_hom _ _) (familyHom_comp_left_hom _ _)
      (he u y) (hr U ((C.map u.op.toLoc).toFunctor.map a))
      (familyHom_restrict_fst n u.left a.hom) (familyHom_restrict_fst (n+1) u.left ((I T).map a))
      (hr T a) (he u x)
  let a : C ⟶ B :=
    { app := app
      naturality := fun f => nat f
      naturality_naturality := by
        intro a b f g η
        have q := LocallyDiscrete.eq_of_hom η
        subst g
        have hη : η = 𝟙 f := Subsingleton.elim _ _
        subst η
        simp
      naturality_id := by
        intro a
        refine Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv
          (P := app a) (T := C.map (𝟙 a)) (U := B.map (𝟙 a))
          (nat (𝟙 a)).hom (C.mapId a).hom (B.mapId a).hom ?_
        let T := a.as.unop
        intro x
        have := hgrp T
        change (e (𝟙 T) x).hom ≫ (B.mapId ⟨op T⟩).hom.toNatTrans.app ((I T).obj x) =
          (I T).map ((C.mapId ⟨op T⟩).hom.toNatTrans.app x)
        refine expansionAtlas_cancel (X := (I T).obj _) (Y := (I T).obj x)
          ((h T).2 x).1 _ _ ?_
        have ho := expansion_mapId_fst n T x.obj
        erw [← expansion_curve_mapId n T x] at ho
        exact expansion_identity_diagram (familyHom_comp_left_hom _ _)
          (expansion_mapId_fst (n+1) T ((I T).obj x)) (he (𝟙 T) x)
          (hr T ((C.mapId ⟨op T⟩).hom.toNatTrans.app x)) ho
      naturality_comp := by
        intro a b c f g
        let T := a.as.unop
        let U := b.as.unop
        let V := c.as.unop
        let u : U ⟶ T := f.as.unop
        let v : V ⟶ U := g.as.unop
        refine Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators
          (P₁ := app a) (P₂ := app b) (P₃ := app c)
          (T₁₂ := C.map f) (T₂₃ := C.map g) (T₁₃ := C.map (f ≫ g))
          (U₁₂ := B.map f) (U₂₃ := B.map g) (U₁₃ := B.map (f ≫ g))
          (nat f).hom (nat g).hom (nat (f ≫ g)).hom (C.mapComp f g).hom (B.mapComp f g).hom ?_
        intro x
        have := hgrp V
        change (e (v ≫ u) x).hom ≫ (B.mapComp f g).hom.toNatTrans.app ((I T).obj x) =
          (I V).map ((C.mapComp f g).hom.toNatTrans.app x) ≫
            (e v ((C.map f).toFunctor.obj x)).hom ≫
              ((markedCurveStack (n+1)).map v.left.op.toLoc).toFunctor.map (e u x).hom
        refine expansionAtlas_cancel
          (X := (I V).obj ((C.map (f ≫ g)).toFunctor.obj x))
          (Y := (B.map g).toFunctor.obj ((B.map f).toFunctor.obj ((I T).obj x)))
          (expansionAtlas_pullback (expansionAtlas_pullback ((h T).2 x).1 u.left) v.left)
          _ _ ?_
        have hc := expansion_mapComp_fst n u v x.obj
        erw [← expansion_curve_mapComp n u v x] at hc
        exact expansion_composition_diagram (familyHom_comp_left_hom _ _)
          (familyHom_comp_left_hom _ _) (familyHom_comp_left_hom _ _)
          (expansion_mapComp_fst (n+1) u v ((I T).obj x)) (he (v ≫ u) x)
          (familyHom_restrict_fst (n+1) v.left (e u x).hom) (he u x)
          (he v ((C.map f).toFunctor.obj x)) (hr V ((C.mapComp f g).hom.toNatTrans.app x)) hc }
  exact ⟨a, r, fun T => (h T).1, fun T U f x => (ex f x).exists.choose_spec,
    fun T x => ((h T).2 x).2⟩

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
import TauCeti.CategoryTheory.Sites.Descent.DescentData
import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.family_hom_restriction

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u v

set_option backward.isDefEq.respectTransparency false in
/-- Cancellation for total-space maps of marked curve families: if the total-space
map of `a` followed by `fi` and the total-space map of `b` followed by `fj` are the
same morphism `fq`, then the comparison through their common source followed by `fj` is `fi`. -/
private lemma familyHom_fst_of_inv_comp (n : ℕ) {T : Scheme.{u}}
    {A B D : MarkedCurveSections.Family n T} {Y : TauCeti.AlgebraicGeometry.SchemePresheaf.{u}}
    {fi : (MarkedCurveSections.familyOf B).space.left.obj ⟶ Y}
    {fj : (MarkedCurveSections.familyOf D).space.left.obj ⟶ Y}
    {fq : (MarkedCurveSections.familyOf A).space.left.obj ⟶ Y}
    (a : A ≅ B) (b : A ≅ D) (φ : B ⟶ D)
    (hφ : φ = a.inv ≫ b.hom)
    (hi : (MarkedCurveSections.familyHom a.hom).left.hom ≫ fi = fq)
    (hj : (MarkedCurveSections.familyHom b.hom).left.hom ≫ fj = fq) :
    (MarkedCurveSections.familyHom φ).left.hom ≫ fj = fi := by
  have hcomp : ∀ {W : Scheme.{u}} {A B Cobj : MarkedCurveSections.Family n W}
      (a : A ⟶ B) (b : B ⟶ Cobj),
      (MarkedCurveSections.familyHom (a ≫ b)).left.hom =
        (MarkedCurveSections.familyHom a).left.hom ≫
          (MarkedCurveSections.familyHom b).left.hom := by
    intro W A B Cobj a b
    have h : ((ShrinkHoms.inverse _).map (a ≫ b)).hom.iso.hom.1 =
        ((ShrinkHoms.inverse _).map a).hom.iso.hom.1 ≫
          ((ShrinkHoms.inverse _).map b).hom.iso.hom.1 := by
      erw [CategoryTheory.Functor.map_comp]
      rfl
    exact congrArg (fun k => k.left.hom) h
  have hidFam : ∀ {W : Scheme.{u}} (A : MarkedCurveSections.Family n W),
      (MarkedCurveSections.familyHom (𝟙 A)).left.hom = 𝟙 _ := by
    intro W A
    have h : ((ShrinkHoms.inverse _).map (𝟙 A)).hom.iso.hom.1 = 𝟙 _ := by
      erw [CategoryTheory.Functor.map_id]
      rfl
    exact congrArg (fun k => k.left.hom) h
  rw [hφ, hcomp a.inv b.hom, Category.assoc, hj, ← hi, ← Category.assoc,
    ← hcomp a.inv a.hom, a.inv_hom_id, hidFam, Category.id_comp]

/-- Projection of the restricted marked family to the original total space. -/
private noncomputable def markedFamilyPullbackFst {n : ℕ} {U S : Scheme.{u}}
    (p : U ⟶ S) (X : MarkedCurveSections.Family n S) :
    (MarkedCurveSections.familyOf
      (((markedCurveStack n).map p.op.toLoc).toFunctor.obj X)).space.left.obj ⟶
    (MarkedCurveSections.familyOf X).space.left.obj :=
  Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom (yoneda.map p)

set_option backward.isDefEq.respectTransparency false in
/-- The total-space map of the canonical descent comparison for a marked curve family,
followed by the two first projections on the `j` side, equals the two first projections
on the `i` side. -/
private lemma familyHom_descent_fst (n : ℕ) {S : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (p : ∀ i, U i ⟶ S) (X : MarkedCurveSections.Family n S)
    {T : Scheme.{u}} {i j : ι} (f : T ⟶ U i) (g : T ⟶ U j) (q : T ⟶ S)
    (hf : f ≫ p i = q) (hg : g ≫ p j = q) :
    (MarkedCurveSections.familyHom
        ((((markedCurveStack.{u} n).toDescentData p).obj X).hom q f g hf hg)).left.hom ≫
      markedFamilyPullbackFst g (((markedCurveStack n).map (p j).op.toLoc).toFunctor.obj X) ≫
      markedFamilyPullbackFst (p j) X =
    markedFamilyPullbackFst f (((markedCurveStack n).map (p i).op.toLoc).toFunctor.obj X) ≫
      markedFamilyPullbackFst (p i) X := by
  have leg : ∀ (q : T ⟶ S) {V : Scheme.{u}} (u : V ⟶ S) (v : T ⟶ V) (h : v ≫ u = q),
      (MarkedCurveSections.familyHom
        ((markedCurveStack n).compIso u.op v.op q.op (by rw [← op_comp, h]) X).hom).left.hom ≫
        markedFamilyPullbackFst v (((markedCurveStack n).map u.op.toLoc).toFunctor.obj X) ≫
          markedFamilyPullbackFst u X = markedFamilyPullbackFst q X :=
    fun q {_} u v h => by
      subst q
      exact familyHom_mapCompHom_fst n u v _ rfl rfl X
  exact familyHom_fst_of_inv_comp n
    ((markedCurveStack.{u} n).compIso (p i).op f.op q.op (by rw [← op_comp, hf]) X)
    ((markedCurveStack.{u} n).compIso (p j).op g.op q.op (by rw [← op_comp, hg]) X)
    _ (Pseudofunctor.DescentData.toDescentData_obj_hom q f g hf hg)
    (leg q (p i) f hf) (leg q (p j) g hg)

set_option backward.isDefEq.respectTransparency false in
/-- Under compatible identifications of marked families, the transported extra sections
project to lifts over the base which agree on every overlap. -/
@[blueprint "section_descent_sections_overlap"]
theorem sectionDescentSections_overlap (n : ℕ) {S : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (p : ∀ i, U i ⟶ S)
    (D : (markedCurveSectionData.{u} n).curve.DescentData p)
    (X : MarkedCurveSections.Family n S)
    (φ : ∀ i, (D.obj i).obj ≅ ((markedCurveStack n).map (p i).op.toLoc).toFunctor.obj X)
    (hφ : ∀ ⦃T : Scheme.{u}⦄ (q : T ⟶ S) ⦃i j : ι⦄
      (f : T ⟶ U i) (g : T ⟶ U j) (hf : f ≫ p i = q) (hg : g ≫ p j = q),
      ((markedCurveStack n).map f.op.toLoc).toFunctor.map (φ i).hom ≫
          (((markedCurveStack n).toDescentData p).obj X).hom q f g hf hg =
        ((markedCurveSectionData n).projection.app ⟨op T⟩).toFunctor.map (D.hom q f g hf hg) ≫
          ((markedCurveStack n).map g.op.toLoc).toFunctor.map (φ j).hom) :
    ∃ a : ∀ i, yoneda.obj (U i) ⟶ (MarkedCurveSections.familyOf X).space.left.obj,
      (∀ i, a i =
        ((MarkedCurveSections.sections n (U i)).map (φ i).hom (D.obj i).val).section_.hom ≫
          Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom (yoneda.map (p i))) ∧
      (∀ i, a i ≫ (MarkedCurveSections.familyOf X).space.hom.hom = yoneda.map (p i)) ∧
      ∀ {T : Scheme.{u}} (i j : ι) (f : T ⟶ U i) (g : T ⟶ U j), f ≫ p i = g ≫ p j →
        yoneda.map f ≫ a i = yoneda.map g ≫ a j := by
  refine ⟨fun i => ((MarkedCurveSections.sections n (U i)).map (φ i).hom (D.obj i).val).section_.hom ≫
      Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom (yoneda.map (p i)),
    fun i => rfl, ?_, ?_⟩
  · intro i
    have hid : ((MarkedCurveSections.sections n (U i)).map (φ i).hom (D.obj i).val).section_.hom ≫
        Limits.pullback.snd (MarkedCurveSections.familyOf X).space.hom.hom
          (yoneda.map (p i)) = 𝟙 _ :=
      congrArg InducedCategory.Hom.hom
        ((MarkedCurveSections.sections n (U i)).map (φ i).hom (D.obj i).val).id
    have key : ∀ s : yoneda.obj (U i) ⟶
        Limits.pullback (MarkedCurveSections.familyOf X).space.hom.hom (yoneda.map (p i)),
        s ≫ Limits.pullback.snd (MarkedCurveSections.familyOf X).space.hom.hom
            (yoneda.map (p i)) = 𝟙 _ →
        (s ≫ Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom
            (yoneda.map (p i))) ≫ (MarkedCurveSections.familyOf X).space.hom.hom =
          yoneda.map (p i) := by
      intro s hs
      erw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hs, Category.id_comp]
    exact key _ hid
  · intro T i j f g hfg
    set ti : SplitEpi (MarkedCurveSections.familyOf
        (((markedCurveStack.{u} n).map (p i).op.toLoc).toFunctor.obj X)).space.hom :=
      (MarkedCurveSections.sections n (U i)).map (φ i).hom (D.obj i).val with hti
    set tj : SplitEpi (MarkedCurveSections.familyOf
        (((markedCurveStack.{u} n).map (p j).op.toLoc).toFunctor.obj X)).space.hom :=
      (MarkedCurveSections.sections n (U j)).map (φ j).hom (D.obj j).val with htj
    set lift_i : (D.obj i) ⟶ (⟨ti⟩ : MarkedCurveSections.Curve n (U i)) :=
      ⟨(φ i).hom, rfl⟩ with hlift_i
    set lift_j : (D.obj j) ⟶ (⟨tj⟩ : MarkedCurveSections.Curve n (U j)) :=
      ⟨(φ j).hom, rfl⟩ with hlift_j
    set Di := (MarkedCurveSections.restrictCurve f.op n).obj (D.obj i) with hDi
    set Dj := (MarkedCurveSections.restrictCurve g.op n).obj (D.obj j) with hDj
    set Xi := (MarkedCurveSections.restrictCurve f.op n).obj
      (⟨ti⟩ : MarkedCurveSections.Curve n (U i)) with hXi
    set Xj := (MarkedCurveSections.restrictCurve g.op n).obj
      (⟨tj⟩ : MarkedCurveSections.Curve n (U j)) with hXj
    set Fi := (MarkedCurveSections.restrictCurve f.op n).map lift_i with hFi_def
    set Fj := (MarkedCurveSections.restrictCurve g.op n).map lift_j with hFj_def
    have hFi_val : (MarkedCurveSections.sections n T).map Fi.hom Di.val = Xi.val := Fi.map_val
    have hFj_val : (MarkedCurveSections.sections n T).map Fj.hom Dj.val = Xj.val := Fj.map_val
    have hD : (MarkedCurveSections.sections n T).map
        (D.hom (f ≫ p i) f g rfl hfg.symm).hom Di.val = Dj.val :=
      (D.hom (f ≫ p i) f g rfl hfg.symm).map_val
    have hφ' : Fi.hom ≫ ((((markedCurveStack.{u} n).toDescentData p).obj X).hom
          (f ≫ p i) f g rfl hfg.symm) =
        (D.hom (f ≫ p i) f g rfl hfg.symm).hom ≫ Fj.hom :=
      hφ (f ≫ p i) f g rfl hfg.symm
    have htrans : (MarkedCurveSections.sections n T).map
        ((((markedCurveStack.{u} n).toDescentData p).obj X).hom (f ≫ p i) f g rfl hfg.symm)
        Xi.val = Xj.val := by
      calc (MarkedCurveSections.sections n T).map
            ((((markedCurveStack.{u} n).toDescentData p).obj X).hom (f ≫ p i) f g rfl hfg.symm)
            Xi.val
          = (MarkedCurveSections.sections n T).map
            ((((markedCurveStack.{u} n).toDescentData p).obj X).hom (f ≫ p i) f g rfl hfg.symm)
            ((MarkedCurveSections.sections n T).map Fi.hom Di.val) := by rw [hFi_val]
        _ = (MarkedCurveSections.sections n T).map (Fi.hom ≫
            ((((markedCurveStack.{u} n).toDescentData p).obj X).hom
              (f ≫ p i) f g rfl hfg.symm)) Di.val :=
            by simp only [CategoryTheory.Functor.map_comp, CategoryTheory.types_comp_apply]; exact rfl
        _ = (MarkedCurveSections.sections n T).map
            ((D.hom (f ≫ p i) f g rfl hfg.symm).hom ≫ Fj.hom) Di.val := by rw [hφ']; exact rfl
        _ = (MarkedCurveSections.sections n T).map Fj.hom
            ((MarkedCurveSections.sections n T).map
              (D.hom (f ≫ p i) f g rfl hfg.symm).hom Di.val) :=
            by simp only [CategoryTheory.Functor.map_comp, CategoryTheory.types_comp_apply]; exact rfl
        _ = (MarkedCurveSections.sections n T).map Fj.hom Dj.val := by rw [hD]
        _ = Xj.val := hFj_val
    have hsec : Xi.val.section_.hom ≫ (MarkedCurveSections.familyHom
        ((((markedCurveStack.{u} n).toDescentData p).obj X).hom
          (f ≫ p i) f g rfl hfg.symm)).left.hom = Xj.val.section_.hom :=
      congrArg (fun s => s.section_.hom) htrans
    have hkey := familyHom_descent_fst n p X f g (f ≫ p i) rfl hfg.symm
    have hfst_i : Xi.val.section_.hom ≫
        (Limits.pullback.fst (MarkedCurveSections.familyOf
            (((markedCurveStack.{u} n).map (p i).op.toLoc).toFunctor.obj X)).space.hom.hom
          (yoneda.map f) ≫
        Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom (yoneda.map (p i))) =
        yoneda.map f ≫ (ti.section_.hom ≫
          Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom
            (yoneda.map (p i))) := by
      have h1 : Xi.val.section_.hom ≫ Limits.pullback.fst (MarkedCurveSections.familyOf
            (((markedCurveStack.{u} n).map (p i).op.toLoc).toFunctor.obj X)).space.hom.hom
          (yoneda.map f) = yoneda.map f ≫ ti.section_.hom :=
        SplitEpi.pullback_section_fst _ _
      erw [← Category.assoc, h1, Category.assoc]
    have hfst_j : Xj.val.section_.hom ≫
        (Limits.pullback.fst (MarkedCurveSections.familyOf
            (((markedCurveStack.{u} n).map (p j).op.toLoc).toFunctor.obj X)).space.hom.hom
          (yoneda.map g) ≫
        Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom (yoneda.map (p j))) =
        yoneda.map g ≫ (tj.section_.hom ≫
          Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom
            (yoneda.map (p j))) := by
      have h1 : Xj.val.section_.hom ≫ Limits.pullback.fst (MarkedCurveSections.familyOf
            (((markedCurveStack.{u} n).map (p j).op.toLoc).toFunctor.obj X)).space.hom.hom
          (yoneda.map g) = yoneda.map g ≫ tj.section_.hom :=
        SplitEpi.pullback_section_fst _ _
      erw [← Category.assoc, h1, Category.assoc]
    show yoneda.map f ≫ (ti.section_.hom ≫
        Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom (yoneda.map (p i))) =
      yoneda.map g ≫ (tj.section_.hom ≫
        Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom (yoneda.map (p j)))
    calc yoneda.map f ≫ (ti.section_.hom ≫
          Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom (yoneda.map (p i)))
        = Xi.val.section_.hom ≫ (Limits.pullback.fst (MarkedCurveSections.familyOf
            (((markedCurveStack.{u} n).map (p i).op.toLoc).toFunctor.obj X)).space.hom.hom
          (yoneda.map f) ≫
          Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom
            (yoneda.map (p i))) := hfst_i.symm
      _ = Xi.val.section_.hom ≫ ((MarkedCurveSections.familyHom
            ((((markedCurveStack.{u} n).toDescentData p).obj X).hom
              (f ≫ p i) f g rfl hfg.symm)).left.hom ≫
          (Limits.pullback.fst (MarkedCurveSections.familyOf
              (((markedCurveStack.{u} n).map (p j).op.toLoc).toFunctor.obj X)).space.hom.hom
            (yoneda.map g) ≫
          Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom
            (yoneda.map (p j)))) := by
          exact congrArg (fun k => Xi.val.section_.hom ≫ k) hkey.symm
      _ = Xj.val.section_.hom ≫ (Limits.pullback.fst (MarkedCurveSections.familyOf
            (((markedCurveStack.{u} n).map (p j).op.toLoc).toFunctor.obj X)).space.hom.hom
          (yoneda.map g) ≫
          Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom
            (yoneda.map (p j))) := by
          erw [← Category.assoc, hsec]
      _ = yoneda.map g ≫ (tj.section_.hom ≫
          Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom
            (yoneda.map (p j))) := hfst_j

end HodgeAtoms.Stack

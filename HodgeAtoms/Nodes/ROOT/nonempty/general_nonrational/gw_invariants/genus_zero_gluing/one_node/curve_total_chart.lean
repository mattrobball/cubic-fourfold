module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_test

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

set_option quotPrecheck false in
/-- The restriction of the total space of a family of curves to a chart of its base. -/
local notation "Chart(" A "," f ")" =>
  pullback (Over.hom (MarkedCurveFamily.space A)).hom (yoneda.map f)

/-- A condition on the restriction of a map to one piece is kept by base change to a finer chart. -/
theorem curveTotal_restrict {T U V : Scheme.{u}} {f : U ⟶ T} {g : V ⟶ U} {q : V ⟶ T} (hg : g ≫ f = q)
    {A B X Y : SchemePresheaf.{u}} {πA : A ⟶ yoneda.obj T} {πB : B ⟶ yoneda.obj T} {l : B ⟶ A}
    (hl : l ≫ πA = πB) {Φ : pullback πA (yoneda.map f) ⟶ X} {v : X ⟶ Y} {m : B ⟶ Y}
    (h : ∀ p : pullback πB (yoneda.map f) ⟶ pullback πA (yoneda.map f),
      p ≫ pullback.fst _ _ = pullback.fst _ _ ≫ l → p ≫ pullback.snd _ _ = pullback.snd _ _ →
      p ≫ Φ ≫ v = pullback.fst _ _ ≫ m)
    (r : pullback πA (yoneda.map q) ⟶ pullback πA (yoneda.map f))
    (hr₁ : r ≫ pullback.fst _ _ = pullback.fst _ _) (hr₂ : r ≫ pullback.snd _ _ = pullback.snd _ _ ≫ yoneda.map g)
    (p : pullback πB (yoneda.map q) ⟶ pullback πA (yoneda.map q))
    (hp₁ : p ≫ pullback.fst _ _ = pullback.fst _ _ ≫ l) (hp₂ : p ≫ pullback.snd _ _ = pullback.snd _ _) :
    p ≫ (r ≫ Φ) ≫ v = pullback.fst _ _ ≫ m := by
  have c : pullback.fst πB (yoneda.map q) ≫ πB = (pullback.snd πB (yoneda.map q) ≫ yoneda.map g) ≫ yoneda.map f := by
    rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg]
  have c' : (pullback.fst πB (yoneda.map f) ≫ l) ≫ πA = pullback.snd πB (yoneda.map f) ≫ yoneda.map f := by
    rw [Category.assoc, hl, pullback.condition]
  have e : p ≫ r = pullback.lift _ _ c ≫ pullback.lift _ _ c' := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hr₁, hp₁, pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
    · rw [Category.assoc, Category.assoc, hr₂, ← Category.assoc, hp₂, pullback.lift_snd, pullback.lift_snd]
  rw [Category.assoc, ← Category.assoc p r, e, Category.assoc,
    h _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _), ← Category.assoc, pullback.lift_fst]

/-- Over a scheme that maps to a chart of each of two glued families, maps of the two pieces over a map of bases and
compatible with the glued marks come from exactly one map of the glued families. -/
theorem curveTotal_existsUnique_chart {T T' U U' W : Scheme.{u}} (t : T ⟶ T') {n₁ n₂ k : ℕ} {i₁ : Fin n₁}
    {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k} {A₁ : MarkedCurveFamily T n₁}
    {A₂ : MarkedCurveFamily T n₂} {A : MarkedCurveFamily T k} {A₁' : MarkedCurveFamily T' n₁}
    {A₂' : MarkedCurveFamily T' n₂} {A' : MarkedCurveFamily T' k}
    (G : OneNodeCurveGlued i₁ i₂ e A₁ A₂ A) (G' : OneNodeCurveGlued i₁ i₂ e A₁' A₂' A')
    (θ₁ : A₁.space.left.obj ⟶ A₁'.space.left.obj) (θ₂ : A₂.space.left.obj ⟶ A₂'.space.left.obj)
    (h₁ : θ₁ ≫ A₁'.space.hom.hom = A₁.space.hom.hom ≫ yoneda.map t)
    (h₂ : θ₂ ≫ A₂'.space.hom.hom = A₂.space.hom.hom ≫ yoneda.map t)
    (m₁ : (A₁.marking i₁).hom ≫ θ₁ = yoneda.map t ≫ (A₁'.marking i₁).hom)
    (m₂ : (A₂.marking i₂).hom ≫ θ₂ = yoneda.map t ≫ (A₂'.marking i₂).hom)
    {f : U ⟶ T} {f' : U' ⟶ T'}
    (D : ∃ (P₁ : PointedPrestableFamily U n₁) (P₂ : PointedPrestableFamily U n₂) (P : PointedPrestableFamily U k)
      (c₁ : Chart(A₁,f) ≅ yoneda.obj P₁.total) (c₂ : Chart(A₂,f) ≅ yoneda.obj P₂.total)
      (c : Chart(A,f) ≅ yoneda.obj P.total) (a : P₁.total ⟶ P.total) (b : P₂.total ⟶ P.total),
      (IsCurveChart A₁ f P₁ c₁ ∧ IsCurveChart A₂ f P₂ c₂ ∧ IsCurveChart A f P c) ∧
      IsPushout (P₁.marking i₁) (P₂.marking i₂) a b ∧
      yoneda.map a ≫ c.inv ≫ pullback.fst _ _ = c₁.inv ≫ pullback.fst _ _ ≫ G.left.left.hom ∧
      yoneda.map b ≫ c.inv ≫ pullback.fst _ _ = c₂.inv ≫ pullback.fst _ _ ≫ G.right.left.hom ∧
      yoneda.map a ≫ c.inv ≫ pullback.snd _ _ = c₁.inv ≫ pullback.snd _ _ ∧
      yoneda.map b ≫ c.inv ≫ pullback.snd _ _ = c₂.inv ≫ pullback.snd _ _)
    (D' : ∃ (P₁ : PointedPrestableFamily U' n₁) (P₂ : PointedPrestableFamily U' n₂) (P : PointedPrestableFamily U' k)
      (c₁ : Chart(A₁',f') ≅ yoneda.obj P₁.total) (c₂ : Chart(A₂',f') ≅ yoneda.obj P₂.total)
      (c : Chart(A',f') ≅ yoneda.obj P.total) (a : P₁.total ⟶ P.total) (b : P₂.total ⟶ P.total),
      (IsCurveChart A₁' f' P₁ c₁ ∧ IsCurveChart A₂' f' P₂ c₂ ∧ IsCurveChart A' f' P c) ∧
      IsPushout (P₁.marking i₁) (P₂.marking i₂) a b ∧
      yoneda.map a ≫ c.inv ≫ pullback.fst _ _ = c₁.inv ≫ pullback.fst _ _ ≫ G'.left.left.hom ∧
      yoneda.map b ≫ c.inv ≫ pullback.fst _ _ = c₂.inv ≫ pullback.fst _ _ ≫ G'.right.left.hom ∧
      yoneda.map a ≫ c.inv ≫ pullback.snd _ _ = c₁.inv ≫ pullback.snd _ _ ∧
      yoneda.map b ≫ c.inv ≫ pullback.snd _ _ = c₂.inv ≫ pullback.snd _ _)
    (g : W ⟶ U) (g' : W ⟶ U') {w : W ⟶ T} (hw : g ≫ f = w) (hw' : w ≫ t = g' ≫ f') :
    ∃! Φ : Chart(A,w) ⟶ pullback A'.space.hom.hom (yoneda.map t),
      Φ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ yoneda.map w ∧
      (∀ p : Chart(A₁,w) ⟶ Chart(A,w), p ≫ pullback.fst _ _ = pullback.fst _ _ ≫ G.left.left.hom →
        p ≫ pullback.snd _ _ = pullback.snd _ _ →
        p ≫ Φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ θ₁ ≫ G'.left.left.hom) ∧
      ∀ p : Chart(A₂,w) ⟶ Chart(A,w), p ≫ pullback.fst _ _ = pullback.fst _ _ ≫ G.right.left.hom →
        p ≫ pullback.snd _ _ = pullback.snd _ _ →
        p ≫ Φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ θ₂ ≫ G'.right.left.hom := by
  subst hw
  obtain ⟨P₁₀, P₂₀, P₀, c₁₀, c₂₀, c₀, a₀, b₀, hch, hpo₀, ha₀, hb₀, hsnda₀, hsndb₀⟩ := D
  obtain ⟨P₁₀', P₂₀', P₀', c₁₀', c₂₀', c₀', a₀', b₀', hch', hpo₀', ha₀', hb₀', hsnda₀', hsndb₀'⟩ := D'
  have hinv₀ : c₀.inv ≫ pullback.snd _ _ = yoneda.map P₀.toBase := by
    rw [← hch.2.2.1, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hinv₁₀ : c₁₀.inv ≫ pullback.snd _ _ = yoneda.map P₁₀.toBase := by
    rw [← hch.1.toBase, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hinv₂₀ : c₂₀.inv ≫ pullback.snd _ _ = yoneda.map P₂₀.toBase := by
    rw [← hch.2.1.toBase, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hinv₀' : c₀'.inv ≫ pullback.snd _ _ = yoneda.map P₀'.toBase := by
    rw [← hch'.2.2.1, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hinv₁₀' : c₁₀'.inv ≫ pullback.snd _ _ = yoneda.map P₁₀'.toBase := by
    rw [← hch'.1.toBase, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hinv₂₀' : c₂₀'.inv ≫ pullback.snd _ _ = yoneda.map P₂₀'.toBase := by
    rw [← hch'.2.1.toBase, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have haπ₀ : a₀ ≫ P₀.toBase = P₁₀.toBase := by
    have h : yoneda.map (a₀ ≫ P₀.toBase) = yoneda.map P₁₀.toBase := by
      rw [yoneda.map_comp, ← hinv₀, hsnda₀, hinv₁₀]
    exact (yonedaEquiv (X := P₁₀.total) (F := yoneda.obj U)).symm.injective h
  have hbπ₀ : b₀ ≫ P₀.toBase = P₂₀.toBase := by
    have h : yoneda.map (b₀ ≫ P₀.toBase) = yoneda.map P₂₀.toBase := by
      rw [yoneda.map_comp, ← hinv₀, hsndb₀, hinv₂₀]
    exact (yonedaEquiv (X := P₂₀.total) (F := yoneda.obj U)).symm.injective h
  have haπ₀' : a₀' ≫ P₀'.toBase = P₁₀'.toBase := by
    have h : yoneda.map (a₀' ≫ P₀'.toBase) = yoneda.map P₁₀'.toBase := by
      rw [yoneda.map_comp, ← hinv₀', hsnda₀', hinv₁₀']
    exact (yonedaEquiv (X := P₁₀'.total) (F := yoneda.obj U')).symm.injective h
  have hbπ₀' : b₀' ≫ P₀'.toBase = P₂₀'.toBase := by
    have h : yoneda.map (b₀' ≫ P₀'.toBase) = yoneda.map P₂₀'.toBase := by
      rw [yoneda.map_comp, ← hinv₀', hsndb₀', hinv₂₀']
    exact (yonedaEquiv (X := P₂₀'.total) (F := yoneda.obj U')).symm.injective h
  obtain ⟨c₁, hc₁, hm₁, hinv₁⟩ := chart_pullback A₁ f P₁₀ c₁₀ hch.1.toBase
    hch.1.marking g
  obtain ⟨c₂, hc₂, hm₂, hinv₂⟩ := chart_pullback A₂ f P₂₀ c₂₀ hch.2.1.toBase
    hch.2.1.marking g
  obtain ⟨c, hc, hm, hinv⟩ := chart_pullback A f P₀ c₀ hch.2.2.toBase
    hch.2.2.marking g
  obtain ⟨c₁', hc₁', hm₁', hinv₁'⟩ := chart_pullback A₁' f' P₁₀' c₁₀' hch'.1.toBase
    hch'.1.marking g'
  obtain ⟨c₂', hc₂', hm₂', hinv₂'⟩ := chart_pullback A₂' f' P₂₀' c₂₀' hch'.2.1.toBase
    hch'.2.1.marking g'
  obtain ⟨c', hc', hm', hinv'⟩ := chart_pullback A' f' P₀' c₀' hch'.2.2.toBase
    hch'.2.2.marking g'
  obtain ⟨aT, bT, hpo, haf, has, hbf, hbs⟩ := curveTotal_isPushout_pullback i₁ i₂ hpo₀ haπ₀ hbπ₀
    g
  obtain ⟨aT', bT', hpo', haf', has', hbf', hbs'⟩ :=
    curveTotal_isPushout_pullback i₁ i₂ hpo₀' haπ₀' hbπ₀'
      g'
  have ha : yoneda.map aT ≫ c.inv ≫ pullback.fst _ _ =
      c₁.inv ≫ pullback.fst _ _ ≫ G.left.left.hom :=
    curveTotal_pulled_incl ha₀ hinv hinv₁ haf
  have hb : yoneda.map bT ≫ c.inv ≫ pullback.fst _ _ =
      c₂.inv ≫ pullback.fst _ _ ≫ G.right.left.hom :=
    curveTotal_pulled_incl hb₀ hinv hinv₂ hbf
  have ha' : yoneda.map aT' ≫ c'.inv ≫ pullback.fst _ _ =
      c₁'.inv ≫ pullback.fst _ _ ≫ G'.left.left.hom :=
    curveTotal_pulled_incl ha₀' hinv' hinv₁' haf'
  have hb' : yoneda.map bT' ≫ c'.inv ≫ pullback.fst _ _ =
      c₂'.inv ≫ pullback.fst _ _ ≫ G'.right.left.hom :=
    curveTotal_pulled_incl hb₀' hinv' hinv₂' hbf'
  obtain ⟨θloc, hover, hincl₁, hincl₂⟩ := curveTotal_exists_local t
    (g ≫ f)
    (g' ≫ f') hw'
    G G' θ₁ θ₂ h₁ h₂ m₁ m₂ hc₁ hc₂ hc hc₁' hc₂' hc' hm₁ hm₂ hm₁' hm₂' hpo hpo'
    has hbs has' hbs' ha hb ha' hb'
  obtain ⟨l₁, l₂⟩ := curveTotal_incl_fst_snd hc₁ hc ha has
  obtain ⟨r₁, r₂⟩ := curveTotal_incl_fst_snd hc₂ hc hb hbs
  refine ⟨θloc, ⟨hover, fun p hp₁ hp₂ => ?_, fun p hp₁ hp₂ => ?_⟩, fun Φ hΦ => ?_⟩
  · rw [show p = _ from pullback.hom_ext (hp₁.trans l₁.symm) (hp₂.trans l₂.symm), hincl₁]
  · rw [show p = _ from pullback.hom_ext (hp₁.trans r₁.symm) (hp₂.trans r₂.symm), hincl₂]
  · exact curveTotal_eq_of_incl (P' := P₀'.pullback g') (c' := c') t _ _ hw' θ₁ θ₂
      G'.left.left.hom G'.right.left.hom hc hpo hΦ.1 hover (hΦ.2.1 _ l₁ l₂) (hΦ.2.2 _ r₁ r₂) hincl₁ hincl₂

end HodgeAtoms

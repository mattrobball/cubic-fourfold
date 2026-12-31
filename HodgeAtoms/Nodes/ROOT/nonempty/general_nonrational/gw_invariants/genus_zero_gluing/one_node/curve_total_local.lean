module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_base_change.pushout_of_sections
import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersions

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

set_option quotPrecheck false in
/-- The restriction of the total space of a family of curves to a chart of its base. -/
local notation "Chart(" A "," f ")" =>
  pullback (Over.hom (MarkedCurveFamily.space A)).hom (yoneda.map f)

/-- A pushout of pointed prestable families along two markings pulls back to a pushout of the
pulled-back families, with the pulled-back inclusions. -/
theorem curveTotal_isPushout_pullback {S T : Scheme.{u}} {n₁ n₂ k : ℕ} (i₁ : Fin n₁) (i₂ : Fin n₂)
    {P : PointedPrestableFamily S n₁} {Q : PointedPrestableFamily S n₂}
    {R : PointedPrestableFamily S k} {a : P.total ⟶ R.total} {b : Q.total ⟶ R.total}
    (hpo : IsPushout (P.marking i₁) (Q.marking i₂) a b)
    (haπ : a ≫ R.toBase = P.toBase) (hbπ : b ≫ R.toBase = Q.toBase) (g : T ⟶ S) :
    ∃ (aT : (P.pullback g).total ⟶ (R.pullback g).total)
      (bT : (Q.pullback g).total ⟶ (R.pullback g).total),
      IsPushout ((P.pullback g).marking i₁) ((Q.pullback g).marking i₂) aT bT ∧
      aT ≫ pullback.fst R.toBase g = pullback.fst P.toBase g ≫ a ∧
      aT ≫ pullback.snd R.toBase g = pullback.snd P.toBase g ∧
      bT ≫ pullback.fst R.toBase g = pullback.fst Q.toBase g ≫ b ∧
      bT ≫ pullback.snd R.toBase g = pullback.snd Q.toBase g := by
  haveI : IsClosedImmersion a := by
    have := hasPushout_of_isClosedImmersion (P.marking i₁) (Q.marking i₂)
    have hpo0 := IsPushout.of_hasPushout (P.marking i₁) (Q.marking i₂)
    rw [← IsPushout.inl_isoIsPushout_hom _ _ hpo0 hpo]
    infer_instance
  haveI : IsClosedImmersion b := by
    have := hasPushout_of_isClosedImmersion (P.marking i₁) (Q.marking i₂)
    have hpo0 := IsPushout.of_hasPushout (P.marking i₁) (Q.marking i₂)
    rw [← IsPushout.inr_isoIsPushout_hom _ _ hpo0 hpo]
    infer_instance
  let aT : (P.pullback g).total ⟶ (R.pullback g).total :=
    pullback.lift (pullback.fst P.toBase g ≫ a) (pullback.snd P.toBase g)
      (by rw [Category.assoc, haπ, pullback.condition])
  let bT : (Q.pullback g).total ⟶ (R.pullback g).total :=
    pullback.lift (pullback.fst Q.toBase g ≫ b) (pullback.snd Q.toBase g)
      (by rw [Category.assoc, hbπ, pullback.condition])
  refine ⟨aT, bT, ?_, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _,
    pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  refine isPushout_sections_baseChange hpo R.toBase g ?_
    (xf := pullback.fst P.toBase g) (xs := pullback.snd P.toBase g) ?_
    (yf := pullback.fst Q.toBase g) (ys := pullback.snd Q.toBase g) ?_
    (IsPullback.of_hasPullback R.toBase g)
    (P.pullback_marking_fst g i₁) (P.pullback_marking_snd g i₁)
    (Q.pullback_marking_fst g i₂) (Q.pullback_marking_snd g i₂)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  · rw [haπ]
    exact P.marking_comp_toBase _
  · rw [haπ]
    exact IsPullback.of_hasPullback _ _
  · rw [hbπ]
    exact IsPullback.of_hasPullback _ _

/-- Pulling a chart compatibility back along a base change: the pulled inclusion of a chart
followed by the pulled chart map to the total space is the chart map followed by the inclusion
of the pieces. -/
theorem curveTotal_pulled_incl {S V W : Scheme.{u}} {n₁ k : ℕ} {f : V ⟶ S} {g : W ⟶ V}
    {A₁ : MarkedCurveFamily S n₁} {A : MarkedCurveFamily S k}
    {P₁ : PointedPrestableFamily V n₁} {P : PointedPrestableFamily V k}
    {c₁ : Chart(A₁, f) ≅ yoneda.obj P₁.total} {c : Chart(A, f) ≅ yoneda.obj P.total}
    {a : P₁.total ⟶ P.total} {l : A₁.space.left.obj ⟶ A.space.left.obj}
    (ha : yoneda.map a ≫ c.inv ≫ pullback.fst _ _ = c₁.inv ≫ pullback.fst _ _ ≫ l)
    {c₁' : Chart(A₁, g ≫ f) ≅ yoneda.obj (P₁.pullback g).total}
    {c' : Chart(A, g ≫ f) ≅ yoneda.obj (P.pullback g).total}
    (hinv : c'.inv ≫ pullback.fst _ _ =
      yoneda.map (pullback.fst P.toBase g) ≫ c.inv ≫ pullback.fst _ _)
    (hinv₁ : c₁'.inv ≫ pullback.fst _ _ =
      yoneda.map (pullback.fst P₁.toBase g) ≫ c₁.inv ≫ pullback.fst _ _)
    {aT : (P₁.pullback g).total ⟶ (P.pullback g).total}
    (haf : aT ≫ pullback.fst P.toBase g = pullback.fst P₁.toBase g ≫ a) :
    yoneda.map aT ≫ c'.inv ≫ pullback.fst _ _ = c₁'.inv ≫ pullback.fst _ _ ≫ l := by
  calc yoneda.map aT ≫ c'.inv ≫ pullback.fst _ _
      = yoneda.map aT ≫ yoneda.map (pullback.fst P.toBase g) ≫ c.inv ≫ pullback.fst _ _ := by
        rw [hinv]
    _ = yoneda.map (pullback.fst P₁.toBase g) ≫ yoneda.map a ≫ c.inv ≫ pullback.fst _ _ := by
        simp only [← Category.assoc, ← yoneda.map_comp, haf]
    _ = yoneda.map (pullback.fst P₁.toBase g) ≫ c₁.inv ≫ pullback.fst _ _ ≫ l := by
        simp only [Category.assoc, ha]
    _ = c₁'.inv ≫ pullback.fst _ _ ≫ l := by
        simp only [← Category.assoc, hinv₁]

/-- The inclusion of a chart of one piece into the pulled-back total space, followed by the
projections to the total space and to the base, is the chart map followed by the piece
inclusion, respectively the second projection of the chart. -/
theorem curveTotal_incl_fst_snd {S V : Scheme.{u}} {n₁ k : ℕ} {f : V ⟶ S}
    {A₁ : MarkedCurveFamily S n₁} {A : MarkedCurveFamily S k}
    {P₁ : PointedPrestableFamily V n₁} {P : PointedPrestableFamily V k}
    {c₁ : Chart(A₁, f) ≅ yoneda.obj P₁.total} {c : Chart(A, f) ≅ yoneda.obj P.total}
    (hc₁ : c₁.hom ≫ yoneda.map P₁.toBase = pullback.snd _ _)
    (hc : c.hom ≫ yoneda.map P.toBase = pullback.snd _ _)
    {a : P₁.total ⟶ P.total} {l : A₁.space.left.obj ⟶ A.space.left.obj}
    (ha : yoneda.map a ≫ c.inv ≫ pullback.fst _ _ = c₁.inv ≫ pullback.fst _ _ ≫ l)
    (haπ : a ≫ P.toBase = P₁.toBase) :
    (c₁.hom ≫ yoneda.map a ≫ c.inv) ≫ pullback.fst _ _ = pullback.fst _ _ ≫ l ∧
    (c₁.hom ≫ yoneda.map a ≫ c.inv) ≫ pullback.snd _ _ = pullback.snd _ _ := by
  have hinvsnd : c.inv ≫ pullback.snd _ _ = yoneda.map P.toBase := by
    rw [← hc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  constructor
  · calc (c₁.hom ≫ yoneda.map a ≫ c.inv) ≫ pullback.fst _ _
        = c₁.hom ≫ c₁.inv ≫ pullback.fst _ _ ≫ l := by
          rw [Category.assoc, Category.assoc, ha]
      _ = pullback.fst _ _ ≫ l := by
          simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  · calc (c₁.hom ≫ yoneda.map a ≫ c.inv) ≫ pullback.snd _ _
        = c₁.hom ≫ yoneda.map P₁.toBase := by
          rw [Category.assoc, Category.assoc, hinvsnd, ← yoneda.map_comp, haπ]
      _ = pullback.snd _ _ := hc₁

/-- Over a chart where both glued families and the primed families are schemes, the maps of
the two pieces over `t` agreeing on the glued marks come from exactly the descended map of
the pushout curves. -/
theorem curveTotal_exists_local {T T' V : Scheme.{u}} (t : T ⟶ T') (f : V ⟶ T) (f' : V ⟶ T')
    (hf : f ≫ t = f') {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {A₁ : MarkedCurveFamily T n₁} {A₂ : MarkedCurveFamily T n₂} {A : MarkedCurveFamily T k}
    {A₁' : MarkedCurveFamily T' n₁} {A₂' : MarkedCurveFamily T' n₂} {A' : MarkedCurveFamily T' k}
    (G : OneNodeCurveGlued i₁ i₂ e A₁ A₂ A) (G' : OneNodeCurveGlued i₁ i₂ e A₁' A₂' A')
    (θ₁ : A₁.space.left.obj ⟶ A₁'.space.left.obj) (θ₂ : A₂.space.left.obj ⟶ A₂'.space.left.obj)
    (h₁ : θ₁ ≫ A₁'.space.hom.hom = A₁.space.hom.hom ≫ yoneda.map t)
    (h₂ : θ₂ ≫ A₂'.space.hom.hom = A₂.space.hom.hom ≫ yoneda.map t)
    (m₁ : (A₁.marking i₁).hom ≫ θ₁ = yoneda.map t ≫ (A₁'.marking i₁).hom)
    (m₂ : (A₂.marking i₂).hom ≫ θ₂ = yoneda.map t ≫ (A₂'.marking i₂).hom)
    {P₁ : PointedPrestableFamily V n₁} {P₂ : PointedPrestableFamily V n₂}
    {P : PointedPrestableFamily V k}
    {P₁' : PointedPrestableFamily V n₁} {P₂' : PointedPrestableFamily V n₂}
    {P' : PointedPrestableFamily V k}
    {c₁ : Chart(A₁, f) ≅ yoneda.obj P₁.total} {c₂ : Chart(A₂, f) ≅ yoneda.obj P₂.total}
    {c : Chart(A, f) ≅ yoneda.obj P.total}
    {c₁' : Chart(A₁', f') ≅ yoneda.obj P₁'.total} {c₂' : Chart(A₂', f') ≅ yoneda.obj P₂'.total}
    {c' : Chart(A', f') ≅ yoneda.obj P'.total}
    (hc₁ : c₁.hom ≫ yoneda.map P₁.toBase = pullback.snd _ _)
    (hc₂ : c₂.hom ≫ yoneda.map P₂.toBase = pullback.snd _ _)
    (hc : c.hom ≫ yoneda.map P.toBase = pullback.snd _ _)
    (hc₁' : c₁'.hom ≫ yoneda.map P₁'.toBase = pullback.snd _ _)
    (hc₂' : c₂'.hom ≫ yoneda.map P₂'.toBase = pullback.snd _ _)
    (hc' : c'.hom ≫ yoneda.map P'.toBase = pullback.snd _ _)
    (hm₁ : ∀ j, yoneda.map (P₁.marking j) ≫ c₁.inv ≫ pullback.fst _ _ =
      yoneda.map f ≫ (A₁.marking j).hom)
    (hm₂ : ∀ j, yoneda.map (P₂.marking j) ≫ c₂.inv ≫ pullback.fst _ _ =
      yoneda.map f ≫ (A₂.marking j).hom)
    (hm₁' : ∀ j, yoneda.map (P₁'.marking j) ≫ c₁'.inv ≫ pullback.fst _ _ =
      yoneda.map f' ≫ (A₁'.marking j).hom)
    (hm₂' : ∀ j, yoneda.map (P₂'.marking j) ≫ c₂'.inv ≫ pullback.fst _ _ =
      yoneda.map f' ≫ (A₂'.marking j).hom)
    {a : P₁.total ⟶ P.total} {b : P₂.total ⟶ P.total}
    {a' : P₁'.total ⟶ P'.total} {b' : P₂'.total ⟶ P'.total}
    (hpo : IsPushout (P₁.marking i₁) (P₂.marking i₂) a b)
    (hpo' : IsPushout (P₁'.marking i₁) (P₂'.marking i₂) a' b')
    (haπ : a ≫ P.toBase = P₁.toBase) (hbπ : b ≫ P.toBase = P₂.toBase)
    (ha'π : a' ≫ P'.toBase = P₁'.toBase) (hb'π : b' ≫ P'.toBase = P₂'.toBase)
    (ha : yoneda.map a ≫ c.inv ≫ pullback.fst _ _ = c₁.inv ≫ pullback.fst _ _ ≫ G.left.left.hom)
    (hb : yoneda.map b ≫ c.inv ≫ pullback.fst _ _ = c₂.inv ≫ pullback.fst _ _ ≫ G.right.left.hom)
    (ha' : yoneda.map a' ≫ c'.inv ≫ pullback.fst _ _ =
      c₁'.inv ≫ pullback.fst _ _ ≫ G'.left.left.hom)
    (hb' : yoneda.map b' ≫ c'.inv ≫ pullback.fst _ _ =
      c₂'.inv ≫ pullback.fst _ _ ≫ G'.right.left.hom) :
    ∃ θ : pullback A.space.hom.hom (yoneda.map f) ⟶ pullback A'.space.hom.hom (yoneda.map t),
      θ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ yoneda.map f ∧
      (c₁.hom ≫ yoneda.map a ≫ c.inv) ≫ θ ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ θ₁ ≫ G'.left.left.hom ∧
      (c₂.hom ≫ yoneda.map b ≫ c.inv) ≫ θ ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ θ₂ ≫ G'.right.left.hom := by
  let ψ₁ : Chart(A₁, f) ⟶ Chart(A₁', f') :=
    pullback.lift (pullback.fst _ _ ≫ θ₁) (pullback.snd _ _) (by
      rw [Category.assoc, h₁, ← Category.assoc, pullback.condition, Category.assoc,
        ← yoneda.map_comp, hf])
  let ψ₂ : Chart(A₂, f) ⟶ Chart(A₂', f') :=
    pullback.lift (pullback.fst _ _ ≫ θ₂) (pullback.snd _ _) (by
      rw [Category.assoc, h₂, ← Category.assoc, pullback.condition, Category.assoc,
        ← yoneda.map_comp, hf])
  have hψ₁fst : ψ₁ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ θ₁ := pullback.lift_fst _ _ _
  have hψ₁snd : ψ₁ ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hψ₂fst : ψ₂ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ θ₂ := pullback.lift_fst _ _ _
  have hψ₂snd : ψ₂ ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  let σ₁ : P₁.total ⟶ P₁'.total := yonedaEquiv (c₁.inv ≫ ψ₁ ≫ c₁'.hom)
  let σ₂ : P₂.total ⟶ P₂'.total := yonedaEquiv (c₂.inv ≫ ψ₂ ≫ c₂'.hom)
  have hσ₁ : yoneda.map σ₁ = c₁.inv ≫ ψ₁ ≫ c₁'.hom := by
    have h : yonedaEquiv.symm σ₁ = c₁.inv ≫ ψ₁ ≫ c₁'.hom :=
      Equiv.symm_apply_apply _ _
    exact h
  have hσ₂ : yoneda.map σ₂ = c₂.inv ≫ ψ₂ ≫ c₂'.hom := by
    have h : yonedaEquiv.symm σ₂ = c₂.inv ≫ ψ₂ ≫ c₂'.hom :=
      Equiv.symm_apply_apply _ _
    exact h
  have hinv₁ : c₁.inv ≫ pullback.snd _ _ = yoneda.map P₁.toBase := by
    rw [← hc₁, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hinv₂ : c₂.inv ≫ pullback.snd _ _ = yoneda.map P₂.toBase := by
    rw [← hc₂, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hinv' : c'.inv ≫ pullback.snd _ _ = yoneda.map P'.toBase := by
    rw [← hc', ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hσ₁π : σ₁ ≫ P₁'.toBase = P₁.toBase := by
    have h : yoneda.map (σ₁ ≫ P₁'.toBase) = yoneda.map P₁.toBase := by
      rw [yoneda.map_comp, hσ₁]
      simp only [Category.assoc, hc₁', hψ₁snd, hinv₁]
    exact (yonedaEquiv (X := P₁.total) (F := yoneda.obj V)).symm.injective h
  have hcancel1 : c₁'.hom ≫ yoneda.map a' ≫ c'.inv ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ G'.left.left.hom :=
    (congrArg (c₁'.hom ≫ ·) ha').trans (by
      simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp])
  have hcancel2 : c₂'.hom ≫ yoneda.map b' ≫ c'.inv ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ G'.right.left.hom :=
    (congrArg (c₂'.hom ≫ ·) hb').trans (by
      simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp])
  have hm1 : yoneda.map f' ≫ (A₁'.marking i₁).hom ≫ G'.left.left.hom =
      yoneda.map (P₁'.marking i₁) ≫ yoneda.map a' ≫ c'.inv ≫ pullback.fst _ _ := by
    calc yoneda.map f' ≫ (A₁'.marking i₁).hom ≫ G'.left.left.hom
        = (yoneda.map (P₁'.marking i₁) ≫ c₁'.inv ≫ pullback.fst _ _) ≫ G'.left.left.hom := by
          rw [← Category.assoc (yoneda.map f') ((A₁'.marking i₁).hom) G'.left.left.hom,
            ← hm₁' i₁]
      _ = yoneda.map (P₁'.marking i₁) ≫ c₁'.inv ≫ pullback.fst _ _ ≫ G'.left.left.hom := by
          simp only [Category.assoc]
      _ = yoneda.map (P₁'.marking i₁) ≫ yoneda.map a' ≫ c'.inv ≫ pullback.fst _ _ := by
          rw [← ha']
  have hm2 : yoneda.map f' ≫ (A₂'.marking i₂).hom ≫ G'.right.left.hom =
      yoneda.map (P₂'.marking i₂) ≫ yoneda.map b' ≫ c'.inv ≫ pullback.fst _ _ := by
    calc yoneda.map f' ≫ (A₂'.marking i₂).hom ≫ G'.right.left.hom
        = (yoneda.map (P₂'.marking i₂) ≫ c₂'.inv ≫ pullback.fst _ _) ≫ G'.right.left.hom := by
          rw [← Category.assoc (yoneda.map f') ((A₂'.marking i₂).hom) G'.right.left.hom,
            ← hm₂' i₂]
      _ = yoneda.map (P₂'.marking i₂) ≫ c₂'.inv ≫ pullback.fst _ _ ≫ G'.right.left.hom := by
          simp only [Category.assoc]
      _ = yoneda.map (P₂'.marking i₂) ≫ yoneda.map b' ≫ c'.inv ≫ pullback.fst _ _ := by
          rw [← hb']
  have hm₁'' : (yoneda.map (P₁.marking i₁) ≫ c₁.inv) ≫ pullback.fst _ _ =
      yoneda.map f ≫ (A₁.marking i₁).hom :=
    (Category.assoc _ _ _).trans (hm₁ i₁)
  have hm₂'' : (yoneda.map (P₂.marking i₂) ≫ c₂.inv) ≫ pullback.fst _ _ =
      yoneda.map f ≫ (A₂.marking i₂).hom :=
    (Category.assoc _ _ _).trans (hm₂ i₂)
  have hσ1 : yoneda.map ((P₁.marking i₁) ≫ (σ₁ ≫ a')) ≫ c'.inv ≫ pullback.fst _ _ =
      yoneda.map f' ≫ (A₁'.marking i₁).hom ≫ G'.left.left.hom := by
    calc yoneda.map ((P₁.marking i₁) ≫ (σ₁ ≫ a')) ≫ c'.inv ≫ pullback.fst _ _
        = yoneda.map (P₁.marking i₁) ≫ c₁.inv ≫ ψ₁ ≫ c₁'.hom ≫ yoneda.map a' ≫ c'.inv ≫
            pullback.fst _ _ := by
          simp only [Category.assoc, yoneda.map_comp, hσ₁]
      _ = yoneda.map (P₁.marking i₁) ≫ c₁.inv ≫ pullback.fst _ _ ≫ θ₁ ≫ G'.left.left.hom := by
          simp only [Category.assoc, hcancel1]
          rw [← Category.assoc ψ₁ (pullback.fst _ _) G'.left.left.hom, hψ₁fst,
            Category.assoc (pullback.fst _ _) θ₁ G'.left.left.hom]
      _ = yoneda.map f ≫ (A₁.marking i₁).hom ≫ θ₁ ≫ G'.left.left.hom := by
          simp only [← Category.assoc, hm₁'']
      _ = yoneda.map f' ≫ (A₁'.marking i₁).hom ≫ G'.left.left.hom := by
          rw [← Category.assoc ((A₁.marking i₁).hom) θ₁ G'.left.left.hom, m₁,
            Category.assoc (yoneda.map t) ((A₁'.marking i₁).hom) G'.left.left.hom,
            ← Category.assoc (yoneda.map f) (yoneda.map t)
              ((A₁'.marking i₁).hom ≫ G'.left.left.hom),
            ← yoneda.map_comp, hf]
  have hσ2 : yoneda.map ((P₂.marking i₂) ≫ (σ₂ ≫ b')) ≫ c'.inv ≫ pullback.fst _ _ =
      yoneda.map f' ≫ (A₂'.marking i₂).hom ≫ G'.right.left.hom := by
    calc yoneda.map ((P₂.marking i₂) ≫ (σ₂ ≫ b')) ≫ c'.inv ≫ pullback.fst _ _
        = yoneda.map (P₂.marking i₂) ≫ c₂.inv ≫ ψ₂ ≫ c₂'.hom ≫ yoneda.map b' ≫ c'.inv ≫
            pullback.fst _ _ := by
          simp only [Category.assoc, yoneda.map_comp, hσ₂]
      _ = yoneda.map (P₂.marking i₂) ≫ c₂.inv ≫ pullback.fst _ _ ≫ θ₂ ≫ G'.right.left.hom := by
          simp only [Category.assoc, hcancel2]
          rw [← Category.assoc ψ₂ (pullback.fst _ _) G'.right.left.hom, hψ₂fst,
            Category.assoc (pullback.fst _ _) θ₂ G'.right.left.hom]
      _ = yoneda.map f ≫ (A₂.marking i₂).hom ≫ θ₂ ≫ G'.right.left.hom := by
          simp only [← Category.assoc, hm₂'']
      _ = yoneda.map f' ≫ (A₂'.marking i₂).hom ≫ G'.right.left.hom := by
          rw [← Category.assoc ((A₂.marking i₂).hom) θ₂ G'.right.left.hom, m₂,
            Category.assoc (yoneda.map t) ((A₂'.marking i₂).hom) G'.right.left.hom,
            ← Category.assoc (yoneda.map f) (yoneda.map t)
              ((A₂'.marking i₂).hom ≫ G'.right.left.hom),
            ← yoneda.map_comp, hf]
  have hσ₂π : σ₂ ≫ P₂'.toBase = P₂.toBase := by
    have h : yoneda.map (σ₂ ≫ P₂'.toBase) = yoneda.map P₂.toBase := by
      rw [yoneda.map_comp, hσ₂]
      simp only [Category.assoc, hc₂', hψ₂snd, hinv₂]
    exact (yonedaEquiv (X := P₂.total) (F := yoneda.obj V)).symm.injective h
  have hagree : (P₁.marking i₁) ≫ (σ₁ ≫ a') = (P₂.marking i₂) ≫ (σ₂ ≫ b') := by
    have hfst : yoneda.map ((P₁.marking i₁) ≫ (σ₁ ≫ a')) ≫ c'.inv ≫ pullback.fst _ _ =
        yoneda.map ((P₂.marking i₂) ≫ (σ₂ ≫ b')) ≫ c'.inv ≫ pullback.fst _ _ := by
      calc yoneda.map ((P₁.marking i₁) ≫ (σ₁ ≫ a')) ≫ c'.inv ≫ pullback.fst _ _
          = yoneda.map f' ≫ (A₁'.marking i₁).hom ≫ G'.left.left.hom := hσ1
        _ = yoneda.map (P₁'.marking i₁) ≫ yoneda.map a' ≫ c'.inv ≫ pullback.fst _ _ := hm1
        _ = yoneda.map (P₂'.marking i₂) ≫ yoneda.map b' ≫ c'.inv ≫ pullback.fst _ _ := by
            rw [← Category.assoc (yoneda.map (P₁'.marking i₁)) (yoneda.map a')
                (c'.inv ≫ pullback.fst _ _),
              ← Category.assoc (yoneda.map (P₂'.marking i₂)) (yoneda.map b')
                (c'.inv ≫ pullback.fst _ _),
              ← yoneda.map_comp, ← yoneda.map_comp, hpo'.w]
        _ = yoneda.map f' ≫ (A₂'.marking i₂).hom ≫ G'.right.left.hom := hm2.symm
        _ = yoneda.map ((P₂.marking i₂) ≫ (σ₂ ≫ b')) ≫ c'.inv ≫ pullback.fst _ _ := hσ2.symm
    have hsnd1 : yoneda.map ((P₁.marking i₁) ≫ (σ₁ ≫ a')) ≫ c'.inv ≫ pullback.snd _ _ =
        yoneda.map (𝟙 V) := by
      calc yoneda.map ((P₁.marking i₁) ≫ (σ₁ ≫ a')) ≫ c'.inv ≫ pullback.snd _ _
          = yoneda.map ((P₁.marking i₁) ≫ σ₁ ≫ a' ≫ P'.toBase) := by
            rw [hinv', ← yoneda.map_comp]
            congr 1
        _ = yoneda.map (𝟙 V) := by
            congr 1
            rw [ha'π, hσ₁π]
            exact P₁.marking_comp_toBase _
    have hsnd2 : yoneda.map ((P₂.marking i₂) ≫ (σ₂ ≫ b')) ≫ c'.inv ≫ pullback.snd _ _ =
        yoneda.map (𝟙 V) := by
      calc yoneda.map ((P₂.marking i₂) ≫ (σ₂ ≫ b')) ≫ c'.inv ≫ pullback.snd _ _
          = yoneda.map ((P₂.marking i₂) ≫ σ₂ ≫ b' ≫ P'.toBase) := by
            rw [hinv', ← yoneda.map_comp]
            congr 1
        _ = yoneda.map (𝟙 V) := by
            congr 1
            rw [hb'π, hσ₂π]
            exact P₂.marking_comp_toBase _
    have hsnd : yoneda.map ((P₁.marking i₁) ≫ (σ₁ ≫ a')) ≫ c'.inv ≫ pullback.snd _ _ =
        yoneda.map ((P₂.marking i₂) ≫ (σ₂ ≫ b')) ≫ c'.inv ≫ pullback.snd _ _ :=
      hsnd1.trans hsnd2.symm
    have hfst' : (yoneda.map ((P₁.marking i₁) ≫ (σ₁ ≫ a')) ≫ c'.inv) ≫ pullback.fst _ _ =
        (yoneda.map ((P₂.marking i₂) ≫ (σ₂ ≫ b')) ≫ c'.inv) ≫ pullback.fst _ _ :=
      (Category.assoc _ _ _).trans (hfst.trans (Category.assoc _ _ _).symm)
    have hsnd' : (yoneda.map ((P₁.marking i₁) ≫ (σ₁ ≫ a')) ≫ c'.inv) ≫ pullback.snd _ _ =
        (yoneda.map ((P₂.marking i₂) ≫ (σ₂ ≫ b')) ≫ c'.inv) ≫ pullback.snd _ _ :=
      (Category.assoc _ _ _).trans (hsnd.trans (Category.assoc _ _ _).symm)
    have hcancel1' : (yoneda.map ((P₁.marking i₁) ≫ (σ₁ ≫ a')) ≫ c'.inv) ≫ c'.hom =
        yoneda.map ((P₁.marking i₁) ≫ (σ₁ ≫ a')) := by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hcancel2' : (yoneda.map ((P₂.marking i₂) ≫ (σ₂ ≫ b')) ≫ c'.inv) ≫ c'.hom =
        yoneda.map ((P₂.marking i₂) ≫ (σ₂ ≫ b')) := by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have key2 : yoneda.map ((P₁.marking i₁) ≫ (σ₁ ≫ a')) =
        yoneda.map ((P₂.marking i₂) ≫ (σ₂ ≫ b')) :=
      hcancel1'.symm.trans
        ((congrArg (· ≫ c'.hom) (pullback.hom_ext hfst' hsnd')).trans hcancel2')
    exact (yonedaEquiv (X := V) (F := yoneda.obj P'.total)).symm.injective key2
  let desc : P.total ⟶ P'.total := hpo.desc (σ₁ ≫ a') (σ₂ ≫ b') hagree
  have hdesc1 : a ≫ desc = σ₁ ≫ a' := hpo.inl_desc _ _ _
  have hdesc2 : b ≫ desc = σ₂ ≫ b' := hpo.inr_desc _ _ _
  have hdescπ : desc ≫ P'.toBase = P.toBase := by
    apply hpo.hom_ext
    · calc a ≫ (desc ≫ P'.toBase) = (a ≫ desc) ≫ P'.toBase := (Category.assoc _ _ _).symm
        _ = (σ₁ ≫ a') ≫ P'.toBase := by rw [hdesc1]
        _ = σ₁ ≫ P₁'.toBase := by rw [Category.assoc, ha'π]
        _ = P₁.toBase := hσ₁π
        _ = a ≫ P.toBase := haπ.symm
    · calc b ≫ (desc ≫ P'.toBase) = (b ≫ desc) ≫ P'.toBase := (Category.assoc _ _ _).symm
        _ = (σ₂ ≫ b') ≫ P'.toBase := by rw [hdesc2]
        _ = σ₂ ≫ P₂'.toBase := by rw [Category.assoc, hb'π]
        _ = P₂.toBase := hσ₂π
        _ = b ≫ P.toBase := hbπ.symm
  let θV : pullback A.space.hom.hom (yoneda.map f) ⟶
      pullback A'.space.hom.hom (yoneda.map t) :=
    c.hom ≫ yoneda.map desc ≫ c'.inv ≫
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ yoneda.map f) (by
        rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hf])
  have hθfst : θV ≫ pullback.fst _ _ = c.hom ≫ yoneda.map desc ≫ c'.inv ≫ pullback.fst _ _ := by
    show (c.hom ≫ yoneda.map desc ≫ c'.inv ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ = _
    rw [Category.assoc, Category.assoc, Category.assoc, pullback.lift_fst]
  have hθsnd : θV ≫ pullback.snd _ _ =
      c.hom ≫ yoneda.map desc ≫ c'.inv ≫ pullback.snd _ _ ≫ yoneda.map f := by
    show (c.hom ≫ yoneda.map desc ≫ c'.inv ≫ pullback.lift _ _ _) ≫ pullback.snd _ _ = _
    rw [Category.assoc, Category.assoc, Category.assoc, pullback.lift_snd]
  have hover : θV ≫ pullback.snd _ _ = pullback.snd _ _ ≫ yoneda.map f := by
    rw [hθsnd, ← Category.assoc c'.inv (pullback.snd _ _) (yoneda.map f), hinv',
      ← Category.assoc (yoneda.map desc) (yoneda.map P'.toBase) (yoneda.map f),
      ← yoneda.map_comp, hdescπ,
      ← Category.assoc c.hom (yoneda.map P.toBase) (yoneda.map f), hc]
  have hincl1 : (c₁.hom ≫ yoneda.map a ≫ c.inv) ≫ θV ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ θ₁ ≫ G'.left.left.hom := by
    calc (c₁.hom ≫ yoneda.map a ≫ c.inv) ≫ θV ≫ pullback.fst _ _
        = c₁.hom ≫ yoneda.map a ≫ c.inv ≫ c.hom ≫ yoneda.map desc ≫ c'.inv ≫
            pullback.fst _ _ := by
          rw [hθfst]
          simp only [Category.assoc]
      _ = c₁.hom ≫ yoneda.map a ≫ yoneda.map desc ≫ c'.inv ≫ pullback.fst _ _ := by
          rw [← Category.assoc c.inv c.hom (yoneda.map desc ≫ c'.inv ≫ pullback.fst _ _),
            Iso.inv_hom_id, Category.id_comp]
      _ = c₁.hom ≫ yoneda.map (σ₁ ≫ a') ≫ c'.inv ≫ pullback.fst _ _ := by
          rw [← Category.assoc (yoneda.map a) (yoneda.map desc) (c'.inv ≫ pullback.fst _ _),
            ← yoneda.map_comp, hdesc1]
      _ = pullback.fst _ _ ≫ θ₁ ≫ G'.left.left.hom := by
          simp only [Category.assoc, yoneda.map_comp, hσ₁, hcancel1]
          rw [← Category.assoc ψ₁ (pullback.fst _ _) G'.left.left.hom, hψ₁fst,
            ← Category.assoc c₁.hom c₁.inv ((pullback.fst _ _ ≫ θ₁) ≫ G'.left.left.hom),
            Iso.hom_inv_id, Category.id_comp, Category.assoc]
  have hincl2 : (c₂.hom ≫ yoneda.map b ≫ c.inv) ≫ θV ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ θ₂ ≫ G'.right.left.hom := by
    calc (c₂.hom ≫ yoneda.map b ≫ c.inv) ≫ θV ≫ pullback.fst _ _
        = c₂.hom ≫ yoneda.map b ≫ c.inv ≫ c.hom ≫ yoneda.map desc ≫ c'.inv ≫
            pullback.fst _ _ := by
          rw [hθfst]
          simp only [Category.assoc]
      _ = c₂.hom ≫ yoneda.map b ≫ yoneda.map desc ≫ c'.inv ≫ pullback.fst _ _ := by
          rw [← Category.assoc c.inv c.hom (yoneda.map desc ≫ c'.inv ≫ pullback.fst _ _),
            Iso.inv_hom_id, Category.id_comp]
      _ = c₂.hom ≫ yoneda.map (σ₂ ≫ b') ≫ c'.inv ≫ pullback.fst _ _ := by
          rw [← Category.assoc (yoneda.map b) (yoneda.map desc) (c'.inv ≫ pullback.fst _ _),
            ← yoneda.map_comp, hdesc2]
      _ = pullback.fst _ _ ≫ θ₂ ≫ G'.right.left.hom := by
          simp only [Category.assoc, yoneda.map_comp, hσ₂, hcancel2]
          rw [← Category.assoc ψ₂ (pullback.fst _ _) G'.right.left.hom, hψ₂fst,
            ← Category.assoc c₂.hom c₂.inv ((pullback.fst _ _ ≫ θ₂) ≫ G'.right.left.hom),
            Iso.hom_inv_id, Category.id_comp, Category.assoc]
  exact ⟨θV, hover, hincl1, hincl2⟩

end HodgeAtoms



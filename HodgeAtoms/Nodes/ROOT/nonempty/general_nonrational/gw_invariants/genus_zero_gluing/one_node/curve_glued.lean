module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family

public noncomputable section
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

/-- A marked family of schemes is the restriction of a family of curves to a chart of its base. -/
structure IsCurveChart {T V : Scheme.{u}} {n : ℕ} (A : MarkedCurveFamily T n) (f : V ⟶ T)
    (P : PointedPrestableFamily V n) (c : Chart(A,f) ≅ yoneda.obj P.total) : Prop where
  toBase : c.hom ≫ yoneda.map P.toBase = pullback.snd _ _
  marking (j : Fin n) :
    yoneda.map (P.marking j) ≫ c.inv ≫ pullback.fst _ _ = yoneda.map f ≫ (A.marking j).hom

/-- A map between the total spaces of two charts over one base lies over this base in the families. -/
theorem IsCurveChart.map_inv_snd {T V : Scheme.{u}} {n m : ℕ} {A : MarkedCurveFamily T n}
    {B : MarkedCurveFamily T m} {f : V ⟶ T} {P : PointedPrestableFamily V n} {Q : PointedPrestableFamily V m}
    {c : Chart(A,f) ≅ yoneda.obj P.total} {d : Chart(B,f) ≅ yoneda.obj Q.total} (hc : IsCurveChart A f P c)
    (hd : IsCurveChart B f Q d) (a : P.total ⟶ Q.total) (ha : a ≫ Q.toBase = P.toBase) :
    yoneda.map a ≫ d.inv ≫ pullback.snd _ _ = c.inv ≫ pullback.snd _ _ := by
  have h₁ : c.inv ≫ pullback.snd _ _ = yoneda.map P.toBase := by
    rw [← hc.toBase, Iso.inv_hom_id_assoc]
  have h₂ : d.inv ≫ pullback.snd _ _ = yoneda.map Q.toBase := by
    rw [← hd.toBase, Iso.inv_hom_id_assoc]
  rw [h₁, h₂, ← yoneda.map_comp, ha]

/-- A map between the total spaces of two charts that lies over the base in the families lies over the base. -/
theorem IsCurveChart.map_toBase {T V : Scheme.{u}} {n m : ℕ} {A : MarkedCurveFamily T n}
    {B : MarkedCurveFamily T m} {f : V ⟶ T} {P : PointedPrestableFamily V n} {Q : PointedPrestableFamily V m}
    {c : Chart(A,f) ≅ yoneda.obj P.total} {d : Chart(B,f) ≅ yoneda.obj Q.total} (hc : IsCurveChart A f P c)
    (hd : IsCurveChart B f Q d) (a : P.total ⟶ Q.total)
    (ha : yoneda.map a ≫ d.inv ≫ pullback.snd _ _ = c.inv ≫ pullback.snd _ _) : a ≫ Q.toBase = P.toBase := by
  have h₁ : c.inv ≫ pullback.snd _ _ = yoneda.map P.toBase := by
    rw [← hc.toBase, Iso.inv_hom_id_assoc]
  have h₂ : d.inv ≫ pullback.snd _ _ = yoneda.map Q.toBase := by
    rw [← hd.toBase, Iso.inv_hom_id_assoc]
  rw [h₁, h₂, ← yoneda.map_comp] at ha
  exact yoneda.map_injective ha

/-- The family of marked curves `A` is glued from the families `A₁` and `A₂` along their marks `i₁`
and `i₂`: over the charts of an étale cover of the base the three families are schemes, and the curve
of `A` is the pushout of the other two along the two marks. The marks of `A` are the remaining marks
of the two pieces, numbered by `e`. -/
structure OneNodeCurveGlued {T : Scheme.{u}} {n₁ n₂ k : ℕ} (i₁ : Fin n₁) (i₂ : Fin n₂)
    (e : OneNodeMarks i₁ i₂ ≃ Fin k) (A₁ : MarkedCurveFamily T n₁) (A₂ : MarkedCurveFamily T n₂)
    (A : MarkedCurveFamily T k) where
  /-- The first piece in the glued curve. -/
  left : A₁.space ⟶ A.space
  /-- The second piece in the glued curve. -/
  right : A₂.space ⟶ A.space
  left_mark (t : {t // t ≠ i₁}) : A₁.marking t.1 ≫ left.left = A.marking (e (.inl t))
  right_mark (t : {t // t ≠ i₂}) : A₂.marking t.1 ≫ right.left = A.marking (e (.inr t))
  etaleLocally : ∃ 𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage T, ∀ i : 𝒰.I₀,
    ∃ (P₁ : PointedPrestableFamily (𝒰.X i) n₁) (P₂ : PointedPrestableFamily (𝒰.X i) n₂)
      (P : PointedPrestableFamily (𝒰.X i) k)
      (c₁ : Chart(A₁,(𝒰.f i)) ≅ yoneda.obj P₁.total) (c₂ : Chart(A₂,(𝒰.f i)) ≅ yoneda.obj P₂.total)
      (c : Chart(A,(𝒰.f i)) ≅ yoneda.obj P.total) (a : P₁.total ⟶ P.total) (b : P₂.total ⟶ P.total),
      (IsCurveChart A₁ (𝒰.f i) P₁ c₁ ∧ IsCurveChart A₂ (𝒰.f i) P₂ c₂ ∧
        IsCurveChart A (𝒰.f i) P c) ∧
      IsPushout (P₁.marking i₁) (P₂.marking i₂) a b ∧
      yoneda.map a ≫ c.inv ≫ pullback.fst _ _ = c₁.inv ≫ pullback.fst _ _ ≫ left.left.hom ∧
      yoneda.map b ≫ c.inv ≫ pullback.fst _ _ = c₂.inv ≫ pullback.fst _ _ ≫ right.left.hom ∧
      yoneda.map a ≫ c.inv ≫ pullback.snd _ _ = c₁.inv ≫ pullback.snd _ _ ∧
      yoneda.map b ≫ c.inv ≫ pullback.snd _ _ = c₂.inv ≫ pullback.snd _ _

/-- The map of total spaces of an arrow between families of marked curves over different bases. -/
abbrev markedCurveTotalMap {n : ℕ} {a b : Pseudofunctor.CoGrothendieck (markedCurveStack.{u} n)}
    (f : a ⟶ b) : (familyOf a.fiber).space.left.obj ⟶ (familyOf b.fiber).space.left.obj :=
  (familyHom f.fiber).left.hom ≫
    pullback.fst (familyOf b.fiber).space.hom.hom
      (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.base))

/-- The curves that `g` attaches to the objects of `F` are glued at one node from those that `x` and
`y` attach to them, and the gluing maps commute with all arrows of `F`. -/
structure OneNodeCurveCutGluing {n₁ n₂ k : ℕ} (i₁ : Fin n₁) (i₂ : Fin n₂)
    (e : OneNodeMarks i₁ i₂ ≃ Fin k) {F : SchPseudofunctor.{u}} (x : F ⟶ markedCurveStack.{u} n₁)
    (y : F ⟶ markedCurveStack.{u} n₂) (g : F ⟶ markedCurveStack.{u} k) where
  /-- The gluing data over each object of `F`. -/
  glue : ∀ z : Pseudofunctor.CoGrothendieck F, OneNodeCurveGlued i₁ i₂ e
    (familyOf ((Pseudofunctor.CoGrothendieck.map x).obj z).fiber)
    (familyOf ((Pseudofunctor.CoGrothendieck.map y).obj z).fiber)
    (familyOf ((Pseudofunctor.CoGrothendieck.map g).obj z).fiber)
  left_comm : ∀ {z w : Pseudofunctor.CoGrothendieck F} (f : z ⟶ w),
    (glue z).left.left.hom ≫ markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map g).map f) =
      markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map x).map f) ≫ (glue w).left.left.hom
  right_comm : ∀ {z w : Pseudofunctor.CoGrothendieck F} (f : z ⟶ w),
    (glue z).right.left.hom ≫ markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map g).map f) =
      markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map y).map f) ≫ (glue w).right.left.hom

end HodgeAtoms

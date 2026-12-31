module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardZeroFibre.api
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack.CotangentLocal

universe schemeLevel sheafLevel
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "Q(" J ", " d ")" => abelianQuotientStack J _ _ d
local notation "sec(" a ", " W ")" => (a).toIso.hom.hom.hom.app (op W)
variable {U : Scheme.{schemeLevel}} {A C : Over U}
    [GrpObj A] [ModObj A C]
    {δ : A ⟶ C} {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {B₀ B₁ : Sheaf J AddCommGrpCat.{max schemeLevel sheafLevel}} {d : B₀ ⟶ B₁}
    {K : Type*} [Category* K] {tests : D ⥤ Over U}
    {geom : K ⥤ (quotientSlice A C).CoGrothendieck}
    {picard : K ⥤ (abelianQuotientStack J B₀ B₁ d).CoGrothendieck}
    (P : NormalQuotientPointModel δ d tests geom picard)

variable (B : ∀ i : D, (Q(J, d)).obj ⟨op i⟩)
    (mark : ∀ i (W : Over i), (B i).torsor.sheaf.obj.obj (op W))

variable [∀ V : D, HasWeakSheafify (J.over V) (Type (max schemeLevel sheafLevel))]
    [∀ V : D, (J.over V).WEqualsLocallyBijective (Type (max schemeLevel sheafLevel))]

theorem chartZeroMarkedInverse {E F : Type*} [Category* E] [Category* F]
    (R : E ⥤ F) {x y : E} {a b b' : F} (β : x ≅ y) (j : a ≅ b) (c : a ≅ R.obj y)
    (r : b' ⟶ b) (hx : R.obj x = b) (hy : R.obj y = b')
    (h : HEq j.hom (c.hom ≫ R.map β.inv)) (hr : HEq (R.map β.inv) r) :
    HEq c.inv (r ≫ j.inv) := by
  subst b b'
  rw [← eq_of_heq hr]
  apply heq_of_eq
  apply (cancel_mono j.hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, eq_of_heq h, Iso.inv_hom_id_assoc]

theorem chartZeroFibreCriterion {I : Type*} (p : K → I) (s : I → K) (L : I → D)
    (R : D ⥤ (Q(J, d)).CoGrothendieck)
    (r : ∀ {i j : D} (f : i ⟶ j), B i ⟶ ((Q(J, d)).map f.op.toLoc).toFunctor.obj (B j))
    (hr : ∀ {i j : D} (f : i ⟶ j) W, sec(r f, W) (mark i W) = mark j ((Over.map f).obj W))
    (hR : ∀ i, R.obj i = ⟨i, B i⟩)
    (hr' : ∀ {i j : D} (f : i ⟶ j), HEq (R.map f)
      (⟨f, r f⟩ : (⟨i, B i⟩ : (Q(J, d)).CoGrothendieck) ⟶ ⟨j, B j⟩))
    (β : ∀ x, (picard.obj x).base ≅ L (p x))
    (b : ∀ x, picard.obj (s (p x)) ≅
      (⟨(picard.obj x).base, B (picard.obj x).base⟩ : (Q(J, d)).CoGrothendieck))
    (c : ∀ x, picard.obj (s (p x)) ≅ R.obj (L (p x)))
    (hc : ∀ x, HEq (b x).hom ((c x).hom ≫ R.map (β x).inv))
    (a : ∀ x, (geom.obj x).base ⟶ (geom.obj (s (p x))).base)
    (t : ∀ i, (geom.obj (s i)).base ⟶ (geom.obj (s i)).fiber.E)
    (hm : ∀ x, normalQuotientUnitOnSections P x (s (p x))
      ((geom.obj x).fiber.π ≫ a x ≫ t (p x)) (b x).inv (fun W _ => mark _ W))
    (hb : ∀ x y, p x = p y → HEq ((b x).hom.base ≫ (β x).hom) ((b y).hom.base ≫ (β y).hom))
    (ha : ∀ x y, p x = p y → HEq (tests.map (β x).inv ≫ P.base.inv.app x ≫ a x)
      (tests.map (β y).inv ≫ P.base.inv.app y ≫ a y)) :
    ∀ x y, p x = p y → HEq (c x) (c y) := by
  let j (x : K) := (⟨(β x).inv, r (β x).inv⟩ :
    (⟨L (p x), B (L (p x))⟩ : (Q(J, d)).CoGrothendieck) ⟶
      ⟨(picard.obj x).base, B (picard.obj x).base⟩) ≫ (b x).inv
  have hj (x : K) : HEq (c x).inv (j x) :=
    chartZeroMarkedInverse R (β x) (b x) (c x) _ (hR _) (hR _) (hc x) (hr' _)
  have hmark (x : K) := chartZeroMarkedCell P B mark (L (p x)) (s (p x)) x
    (β x).inv (r _) (hr _) (b x).inv (a x) (t (p x)) (hm x)
  let g (x : K) := (Pseudofunctor.CoGrothendieck.forget (Q(J, d))).mapIso (b x) ≪≫ β x
  have hinv {i i' : I} (e : i = i') (u : (picard.obj (s i)).base ≅ L i)
      (u' : (picard.obj (s i')).base ≅ L i') (h : HEq u.hom u'.hom) : HEq u.inv u'.inv := by
    subst i'
    rw [Iso.ext (eq_of_heq h)]
  have hpost {i i' : I} (e : i = i') (u : tests.obj (L i) ⟶ (geom.obj (s i)).base)
      (u' : tests.obj (L i') ⟶ (geom.obj (s i')).base) (h : HEq u u') :
      HEq (u ≫ t i) (u' ≫ t i') := by
    subst i'
    rw [eq_of_heq h]
  have hext {i i' : I} (e : i = i') (u : picard.obj (s i) ≅ R.obj (L i))
      (u' : picard.obj (s i') ≅ R.obj (L i')) (h : HEq u.inv u'.inv) : HEq u u' := by
    subst i'
    exact heq_of_eq (congrArg Iso.symm (Iso.ext (eq_of_heq h) : u.symm = u'.symm))
  intro x y e
  have hb' : HEq (j x).base (j y).base := hinv e (g x) (g y) (hb x y e)
  have hk := hpost e _ _ (ha x y e)
  simp only [Category.assoc] at hk
  apply hext e
  exact (hj x).trans ((chartZeroMarkExt P B mark (β x).inv (β y).inv (j x) (j y)
    _ _ (congrArg L e) (congrArg s e) hb' hk (hmark x) (hmark y)).trans (hj y).symm)

end HodgeAtoms.Stack.CotangentLocal

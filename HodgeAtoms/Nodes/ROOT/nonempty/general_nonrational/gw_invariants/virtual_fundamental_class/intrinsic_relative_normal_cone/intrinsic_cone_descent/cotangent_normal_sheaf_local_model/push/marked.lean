module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.NormalQuotientPushforward

public section
open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The maps of the underlying torsors respect composition over changing tests. -/
theorem normalQuotientCarrierMap_comp {U : Scheme.{0}} {A C : Over U}
    [GrpObj A] [ModObj A C] {x y z : (quotientSlice A C).CoGrothendieck}
    (f : x ⟶ y) (g : y ⟶ z) :
    normalQuotientCarrierMap (f ≫ g) =
      normalQuotientCarrierMap f ≫ normalQuotientCarrierMap g := by
  let q : QuotientStackObj A C x.base := x.fiber
  let r : QuotientStackObj A C y.base := y.fiber
  let s : QuotientStackObj A C z.base := z.fiber
  let a : q ⟶ QuotientStack.pullbackObj f.base r := f.fiber
  let b : r ⟶ QuotientStack.pullbackObj g.base s := g.fiber
  change (a.u ≫ (QuotientStack.pullbackHom f.base b).u ≫
    (pullbackLeftPullbackSndIso s.π g.base f.base).hom) ≫
      pullback.fst s.π (f.base ≫ g.base) =
    (a.u ≫ pullback.fst r.π f.base) ≫ b.u ≫ pullback.fst s.π g.base
  have h : (QuotientStack.pullbackHom f.base b).u ≫
      pullback.fst (QuotientStack.pullbackObj g.base s).π f.base =
      pullback.fst r.π f.base ≫ b.u := pullback.lift_fst _ _ _
  erw [Category.assoc, Category.assoc, pullbackLeftPullbackSndIso_hom_fst,
    reassoc_of% h, Category.assoc]

/-- An arrow carries its torsor over the base arrow and preserves the cone point. -/
theorem normalQuotientCarrierMap_laws {U : Scheme.{0}} {A C : Over U}
    [GrpObj A] [ModObj A C] {x y : (quotientSlice A C).CoGrothendieck} (f : x ⟶ y) :
    normalQuotientCarrierMap f ≫ y.fiber.π = x.fiber.π ≫ f.base ∧
    normalQuotientCarrierMap f ≫ y.fiber.eps = x.fiber.eps := by
  constructor
  · change (f.fiber.u ≫ pullback.fst y.fiber.π f.base) ≫ y.fiber.π = _
    erw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ f.base) f.fiber.overT
  · change (f.fiber.u ≫ pullback.fst y.fiber.π f.base) ≫ y.fiber.eps = _
    erw [Category.assoc]
    exact f.fiber.commutes

private theorem normalQuotientCarrierMap_map_comp_left
    {U : Scheme.{0}} {A C : Over U} [GrpObj A] [ModObj A C] {D : Type*} [Category* D]
    (Q : D ⥤ (quotientSlice A C).CoGrothendieck) {x y z : D} (f : x ⟶ y) (g : y ⟶ z) :
    (normalQuotientCarrierMap (Q.map (f ≫ g))).left =
      (normalQuotientCarrierMap (Q.map f)).left ≫ (normalQuotientCarrierMap (Q.map g)).left := by
  have w : normalQuotientCarrierMap (Q.map (f ≫ g)) =
      normalQuotientCarrierMap (Q.map f) ≫ normalQuotientCarrierMap (Q.map g) := by
    rw [Q.map_comp, normalQuotientCarrierMap_comp]
  exact congrArg CommaMorphism.left w

private theorem splitProjectionSquare {V : Type*} [Category* V]
    {E W F F' E' X Y X' Y' : V} (i : E ⟶ W) (s : W ⟶ F) (t : W ⟶ F')
    (u : F ⟶ E) (v : F' ⟶ E') (p : E ⟶ X) (q : E' ⟶ X')
    (r : F ⟶ Y) (d : F' ⟶ Y') (a : Y ⟶ X) (b : Y' ⟶ X')
    (e : Y ⟶ Y') (l : X ⟶ X')
    (hs : i ≫ s ≫ u = 𝟙 _) (hp : u ≫ p = r ≫ a) (hq : v ≫ q = d ≫ b)
    (ht : t ≫ d = s ≫ r ≫ e) (hm : e ≫ b = a ≫ l) :
    (i ≫ t ≫ v) ≫ q = p ≫ l := by
  rw [Category.assoc, Category.assoc, hq, ← Category.assoc t, ht,
    Category.assoc s, Category.assoc r, hm, ← Category.assoc r, ← hp,
    Category.assoc u, ← Category.assoc s, ← Category.assoc, hs, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Construct extension of structure group from paired marked sections.
The source sections generate each torsor after changes of test. The target
sections must respect all equalities and translations between these images.
It suffices to check these relations on the marked sections. -/
theorem normalQuotientPushforward_of_marked
    {U' U : Scheme.{0}} {A' C' : Over U'} {A C : Over U}
    [GrpObj A'] [ModObj A' C'] [GrpObj A] [ModObj A C]
    {D : Type*} [Category* D] (h : U' ⟶ U) (a : A'.left ⟶ A.left) (c : C'.left ⟶ C.left)
    (P : D ⥤ (quotientSlice A' C').CoGrothendieck)
    (Q : D ⥤ (quotientSlice A C).CoGrothendieck)
    (base : ∀ x, (Q.obj x).base.left = (P.obj x).base.left)
    (chart : ∀ x, (Q.obj x).base.hom = eqToHom (base x) ≫ (P.obj x).base.hom ≫ h)
    (maps : ∀ {x y} (f : x ⟶ y), eqToHom (base x).symm ≫ (Q.map f).base.left =
      (P.map f).base.left ≫ eqToHom (base y).symm)
    {J : Type*} (z : J → D) (W : J → Over U')
    (s : ∀ j, W j ⟶ (P.obj (z j)).fiber.E)
    (t : ∀ j, (W j).left ⟶ (Q.obj (z j)).fiber.E.left)
    (proj : ∀ j, t j ≫ (Q.obj (z j)).fiber.π.left =
      (s j).left ≫ (P.obj (z j)).fiber.π.left ≫ eqToHom (base (z j)).symm)
    (cone : ∀ j, t j ≫ (Q.obj (z j)).fiber.eps.left =
      (s j).left ≫ (P.obj (z j)).fiber.eps.left ≫ c) :
    let src {x : D} (j : J) (f : z j ⟶ x) := s j ≫ normalQuotientCarrierMap (P.map f)
    let dst {x : D} (j : J) (f : z j ⟶ x) := t j ≫ (normalQuotientCarrierMap (Q.map f)).left
    (∀ x, ∃ (j : J) (f : z j ⟶ x) (i : (P.obj x).fiber.E ⟶ W j),
      i ≫ src j f = 𝟙 _) →
    (∀ x j k (f : z j ⟶ x) (g : z k ⟶ x) (T : Over U') (i : T ⟶ W j) (l : T ⟶ W k),
      i ≫ src j f = l ≫ src k g → i.left ≫ dst j f = l.left ≫ dst k g) →
    (∀ x j k (f : z j ⟶ x) (g : z k ⟶ x) (T : Over U') (i : T ⟶ W j) (l : T ⟶ W k)
      (v : T ⟶ A'),
      letI := (P.obj x).fiber.act
      letI := (Q.obj x).fiber.act
      CartesianMonoidalCategory.lift v (i ≫ src j f) ≫ γ[A', (P.obj x).fiber.E] =
        l ≫ src k g →
      let B := Over.mk (T.hom ≫ h)
      ∃ (v₀ : B ⟶ A) (e₀ : B ⟶ (Q.obj x).fiber.E),
        v₀.left = v.left ≫ a ∧ e₀.left = i.left ≫ dst j f ∧
        l.left ≫ dst k g =
          (CartesianMonoidalCategory.lift v₀ e₀ ≫ γ[A, (Q.obj x).fiber.E]).left) →
    Nonempty (NormalQuotientPushforward h a c P Q) := by
  intro src dst cover agree translate
  choose j f i split using cover
  let unit (x : D) := (i x).left ≫ dst (j x) (f x)
  have usection (x : D) (k : J) (g : z k ⟶ x) (T : Over U') (l : T ⟶ W k) :
      (l ≫ src k g).left ≫ unit x = l.left ≫ dst k g := by
    have u := agree x (j x) k (f x) g T ((l ≫ src k g) ≫ i x) l
      (by rw [Category.assoc, split, Category.comp_id])
    exact (Category.assoc _ _ _).symm.trans u
  refine ⟨⟨unit, base, chart, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    have hp : (normalQuotientCarrierMap (P.map (f x))).left ≫ (P.obj x).fiber.π.left =
        (P.obj (z (j x))).fiber.π.left ≫ (P.map (f x)).base.left :=
      congrArg CommaMorphism.left (normalQuotientCarrierMap_laws (P.map (f x))).1
    have hq : (normalQuotientCarrierMap (Q.map (f x))).left ≫ (Q.obj x).fiber.π.left =
        (Q.obj (z (j x))).fiber.π.left ≫ (Q.map (f x)).base.left :=
      congrArg CommaMorphism.left (normalQuotientCarrierMap_laws (Q.map (f x))).1
    have hs : (i x).left ≫ (s (j x)).left ≫ (normalQuotientCarrierMap (P.map (f x))).left =
        𝟙 _ := congrArg CommaMorphism.left (split x)
    exact splitProjectionSquare _ _ _ _ _ _ _ _ _ _ _ _ _ hs hp hq (proj (j x)) (maps (f x))
  · intro x
    have hp : (normalQuotientCarrierMap (P.map (f x))).left ≫ (P.obj x).fiber.eps.left =
        (P.obj (z (j x))).fiber.eps.left :=
      congrArg CommaMorphism.left (normalQuotientCarrierMap_laws (P.map (f x))).2
    have hq : (normalQuotientCarrierMap (Q.map (f x))).left ≫ (Q.obj x).fiber.eps.left =
        (Q.obj (z (j x))).fiber.eps.left :=
      congrArg CommaMorphism.left (normalQuotientCarrierMap_laws (Q.map (f x))).2
    have hs : (i x).left ≫ (s (j x)).left ≫ (normalQuotientCarrierMap (P.map (f x))).left =
        𝟙 _ := congrArg CommaMorphism.left (split x)
    dsimp only [unit, dst]
    erw [Category.assoc, Category.assoc, hq, cone, ← hp]
    erw [Category.assoc (normalQuotientCarrierMap (P.map (f x))).left,
      ← Category.assoc (s (j x)).left, ← Category.assoc, hs, Category.id_comp]
  · intro x T v e
    let _ := (P.obj x).fiber.act
    let r := CartesianMonoidalCategory.lift v e ≫ γ[A', (P.obj x).fiber.E]
    have he : (e ≫ i x) ≫ src (j x) (f x) = e := by rw [Category.assoc, split, Category.comp_id]
    have hr : (r ≫ i x) ≫ src (j x) (f x) = r := by rw [Category.assoc, split, Category.comp_id]
    have ht := translate x (j x) (j x) (f x) (f x) T (e ≫ i x) (r ≫ i x) v
      (by rw [he, hr])
    simpa only [Over.comp_left, Category.assoc, unit, r] using ht
  · intro x y g
    have u := usection y (j x) (f x ≫ g) _ (i x)
    have he : i x ≫ src (j x) (f x ≫ g) = normalQuotientCarrierMap (P.map g) := by
      dsimp only [src]
      rw [P.map_comp, normalQuotientCarrierMap_comp, ← Category.assoc (s _),
        ← Category.assoc, show i x ≫ s (j x) ≫ _ = 𝟙 _ from split x, Category.id_comp]
    rw [he] at u
    dsimp only [dst] at u
    exact u.trans (by
      dsimp only [unit, dst]
      rw [normalQuotientCarrierMap_map_comp_left Q, Category.assoc, Category.assoc])

end HodgeAtoms.Stack

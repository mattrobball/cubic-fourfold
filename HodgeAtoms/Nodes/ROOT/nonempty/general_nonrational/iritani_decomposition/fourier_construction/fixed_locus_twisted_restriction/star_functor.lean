module
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_cartesian

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Cartesian arrows on ordered pieces give functorial arrows on the
glued marked maps, over the prescribed arrows of test schemes. -/
theorem bigJFixed_star_functor {S Y : Scheme.{0}} {q : Y ⟶ S} {n k : ℕ}
    {C : Type*} [Category* C]
    (P : (markedMapSlicePseudofunctor q k).ObjectProperty) [P.IsClosedUnderMapObj]
    (G : C → P.fullsubcategory.CoGrothendieck)
    (g : ∀ {x y : C}, (x ⟶ y) → ((G x).base ⟶ (G y).base))
    (gid : ∀ x, g (𝟙 x) = 𝟙 _) (gcomp : ∀ {x y z} (h : x ⟶ y) (l : y ⟶ z),
      g (h ≫ l) = g h ≫ g l)
    {m : Fin (n+1) → ℕ} (u : Fin n → Fin (m 0)) (v : ∀ w : Fin n, Fin (m w.succ))
    (c : Fin k → Fin (n+1)) (a : ∀ l, Fin (m (c l)))
    (A : ∀ x i, PointedPrestableFamily (G x).base.left (m i))
    (r : ∀ {x y : C}, (x ⟶ y) → ∀ i, (A x i).total ⟶ (A y i).total)
    (rid : ∀ x i, r (𝟙 x) i = 𝟙 _)
    (rcomp : ∀ {x y z} (h : x ⟶ y) (l : y ⟶ z) i, r (h ≫ l) i = r h i ≫ r l i)
    (hr : ∀ {x y} (h : x ⟶ y) i, IsPullback (r h i) (A x i).toBase (A y i).toBase (g h).left)
    (hm : ∀ {x y} (h : x ⟶ y) i t, (A x i).marking t ≫ r h i =
      (g h).left ≫ (A y i).marking t) :
    let D := fun x => (G x).fiber.obj.of.obj.curve
    let F := fun x => (G x).fiber.obj.of.obj.map ≫ pullback.fst _ _
    ∀ (b : ∀ x i, (A x i).total ⟶ (D x).total),
    (∀ x i, b x i ≫ (D x).toBase = (A x i).toBase) →
    (∀ x w, (A x 0).marking (u w) ≫ b x 0 = (A x w.succ).marking (v w) ≫ b x w.succ) →
    (∀ x l, (A x (c l)).marking (a l) ≫ b x (c l) = (D x).marking l) →
    (∀ {x y} (h : x ⟶ y) i, r h i ≫ b y i ≫ F y = b x i ≫ F x) →
    (∀ x (Z : Scheme.{0}) (f : ∀ i, (A x i).total ⟶ Z),
      (∀ w, (A x 0).marking (u w) ≫ f 0 = (A x w.succ).marking (v w) ≫ f w.succ) →
      ∃! d : (D x).total ⟶ Z, ∀ i, b x i ≫ d = f i) →
    (∀ y (T : Scheme.{0}) (p : T ⟶ (G y).base.left)
      (j : ∀ i, pullback (A y i).toBase p ⟶ pullback (D y).toBase p),
      (∀ i, j i ≫ pullback.fst _ _ = pullback.fst _ _ ≫ b y i) →
      (∀ i, j i ≫ pullback.snd _ _ = pullback.snd _ _) →
      ∀ (Z : Scheme.{0}) (f : ∀ i, pullback (A y i).toBase p ⟶ Z),
      (∀ w, ((A y 0).pullback p).marking (u w) ≫ f 0 =
        ((A y w.succ).pullback p).marking (v w) ≫ f w.succ) →
      ∃! d : pullback (D y).toBase p ⟶ Z, ∀ i, j i ≫ d = f i) →
    ∃ t : ∀ {x y : C}, (x ⟶ y) → (G x ⟶ G y),
      (∀ x, t (𝟙 x) = 𝟙 _) ∧
      (∀ {x y z} (h : x ⟶ y) (l : y ⟶ z), t (h ≫ l) = t h ≫ t l) ∧
      ∀ {x y} (h : x ⟶ y), (t h).base = g h ∧
        ∀ i, b x i ≫ markedMapTotalCurveMap P (t h) = r h i ≫ b y i := by
  intro D F b hb node mark target glue bc
  have ext (x : C) {Z : Scheme.{0}} (f l : (D x).total ⟶ Z)
      (e : ∀ i, b x i ≫ f = b x i ≫ l) : f = l := by
    refine (glue x Z (fun i => b x i ≫ l) ?_).unique e (fun _ => rfl)
    intro w
    rw [← Category.assoc,node,Category.assoc]
  have lift (x y : C) (h : x ⟶ y) : ∃ t : G x ⟶ G y, t.base = g h ∧
      ∀ i, b x i ≫ markedMapTotalCurveMap P t = r h i ≫ b y i := by
    obtain ⟨d,⟨hd,hp⟩,_⟩ := bigJFixed_star_cartesian (A x) (A y) u v
      (D x).toBase (D y).toBase (b x) (b y) (hb x) (hb y) (node x) (node y)
      (glue x) (g h).left (bc y _ _) (r h) (hr h) (hm h)
    have ht : d ≫ F y = F x := by
      apply ext
      intro i
      rw [← Category.assoc,hd,Category.assoc,target]
    have hs (l) : (D x).marking l ≫ d = (g h).left ≫ (D y).marking l := by
      rw [← mark,Category.assoc,hd,← Category.assoc,hm,Category.assoc,mark]
    obtain ⟨t,e,et⟩ := (exists_markedMapTotalCurveMap_iff P (x := G x) (y := G y)
      (g h) d).mpr ⟨hp,hs,ht⟩
    exact ⟨t,e,fun i => by rw [et,hd]⟩
  choose t ht he using lift
  refine ⟨fun {x y} => t x y,?_,?_,fun {x y} h => ⟨ht x y h,he x y h⟩⟩
  · intro x
    apply markedMapTotalCurveMap_ext P
    · rw [ht,gid]; rfl
    rw [markedMapTotalCurveMap_id]
    apply ext
    intro i
    rw [he,rid,Category.id_comp,Category.comp_id]
  · intro x y z h l
    apply markedMapTotalCurveMap_ext P
    · change _ = ((t x y h).base ≫ (t y z l).base).left
      rw [ht,ht,ht,gcomp]
    rw [markedMapTotalCurveMap_comp]
    apply ext
    intro i
    rw [he,rcomp,Category.assoc,← Category.assoc (b x i),he,Category.assoc,he]
end HodgeAtoms

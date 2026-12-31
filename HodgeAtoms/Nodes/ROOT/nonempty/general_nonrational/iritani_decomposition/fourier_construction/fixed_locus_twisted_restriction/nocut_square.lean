module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.vertical_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_family
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_square.base_change_left
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_square.cartesian_of_equivalences

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option quotPrecheck false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
attribute [local irreducible] TauCeti.Stack.twoFiberProduct.fst TauCeti.Stack.twoFiberProduct.snd

open Pseudofunctor (CoGrothendieck)
open MarkedCurveSections TauCeti.AlgebraicGeometry.Spaces
local notation "atPt(" e "," T "," x ")" => ((e).as.app ⟨op T⟩).toNatTrans.app x
local notation "snd(" g "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} g q
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "fst(" g "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} g q

/-- From the pointwise comparison of families of stable maps, obtain a cartesian
comparison of the universal curves and the specified postcomposition of targets. -/
theorem bigJFixed_nocut_square {n : ℕ} {B C B₂ C₂ : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    {q₂ : StackInGroupoids.Hom C₂ B₂} {s₂ : StackInGroupoids.Hom B₂ (schemeStack (Spec (.of ℂ)))}
    (m₂ : CurveStackModel n q₂ s₂) (m : CurveStackModel n q s) (σ : Equiv.Perm (Fin n))
    (a : (St B₂) ⟶ (St B)) (t : (St C₂) ⟶ (St C))
      (ab : a ≫ m.b ≅ m₂.b ≫ markedCurveStackReindex n σ)
      (e : t ≫ (show (St C) ⟶ (St B) from q) ≅ (show (St C₂) ⟶ (St B₂) from q₂) ≫ a)
      (point : ∀ (T : Scheme.{0}) (v : C₂.toSchPseudofunctor.obj ⟨op T⟩),
      let y := fib[t,⟨op T⟩].obj v
      let z := fib[q₂,⟨op T⟩].obj v
      (fib[m.c,⟨op T⟩].obj y).val.section_.hom ≫
        (familyHom atPt(m.comm.inv,T,y)).left.hom ≫
        (m.familyMap atPt(e.hom,T,v)).hom ≫
        (familyHom atPt(ab.hom,T,z)).left.hom ≫
        eqToHom (congrArg (fun O => O.left.obj)
          (familyOf_markedCurveStackReindex_space σ (fib[m₂.b,⟨op T⟩].obj z))) =
      (fib[m₂.c,⟨op T⟩].obj v).val.section_.hom ≫
        (familyHom atPt(m₂.comm.inv,T,v)).left.hom)
    {M W : StackInGroupoids.{0}} (g : StackInGroupoids.Hom M B) (p₂ : StackInGroupoids.Hom W B₂)
    (τ : StackInGroupoids.Hom W M)
    (ha : StackInGroupoids.Hom.IsFiberwiseEquiv (X := B₂) (Y := B) a)
    (ht : StackInGroupoids.Hom.IsFiberwiseEquiv (X := C₂) (Y := C) t)
    (hs : Nonempty (Cell(W,schemeStack S;(τ ≫ g) ≫ s,(p₂ ≫ a) ≫ s)))
    {Y F : Scheme.{0}} (i : F ⟶ Y)
    (F₁ : StackInGroupoids.Hom (twoFibreProductStack g q) (schemeStack Y))
    (F₂ : StackInGroupoids.Hom (twoFibreProductStack p₂ q₂) (schemeStack F))
    (K : CoGrothendieck (St M) ⥤ Scheme.{0}) (H : CoGrothendieck (St W) ⥤ Scheme.{0})
    (j : ∀ z : CoGrothendieck (St M), K.obj z ⟶ z.base) (k : ∀ z : CoGrothendieck (St W), H.obj z ⟶ z.base)
    (d : ∀ z : CoGrothendieck (St M), Fin n → (z.base ⟶ K.obj z))
    (r : ∀ z : CoGrothendieck (St W), Fin n → (z.base ⟶ H.obj z))
    (r₁ : ∀ z : CoGrothendieck (St M),
      (m.family (fib[g,⟨op z.base⟩].obj z.fiber)).space.left.obj ≅ yoneda.obj (K.obj z))
    (r₂ : ∀ z : CoGrothendieck (St W),
      (m₂.family (fib[p₂,⟨op z.base⟩].obj z.fiber)).space.left.obj ≅ yoneda.obj (H.obj z))
    (tb : ∀ z, (r₁ z).hom ≫ yoneda.map (j z) =
      (m.family (fib[g,⟨op z.base⟩].obj z.fiber)).space.hom.hom)
    (vb : ∀ z, (r₂ z).hom ≫ yoneda.map (k z) =
      (m₂.family (fib[p₂,⟨op z.base⟩].obj z.fiber)).space.hom.hom)
    (tm : ∀ z i, ((m.family (fib[g,⟨op z.base⟩].obj z.fiber)).marking i).hom ≫ (r₁ z).hom =
      yoneda.map (d z i))
    (vm : ∀ z i, ((m₂.family (fib[p₂,⟨op z.base⟩].obj z.fiber)).marking i).hom ≫ (r₂ z).hom =
      yoneda.map (r z i))
    (tn : ∀ {z w} (f : z ⟶ w),
      HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (g.vcomp m.b)).map f) ≫ (r₁ w).hom =
        (r₁ z).hom ≫ yoneda.map (K.map f))
    (vn : ∀ {z w} (f : z ⟶ w),
      HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (p₂.vcomp m₂.b)).map f) ≫ (r₂ w).hom =
        (r₂ z).hom ≫ yoneda.map (H.map f))
    (rY : ∀ z, K.obj z ⟶ Y) (D : CoGrothendieck (St W) → Scheme.{0})
    (vF : ∀ z, H.obj z ⟶ D z) (wF : ∀ z, D z ⟶ F)
    (hr : ∀ {z w} (f : z ⟶ w), K.map f ≫ rY w = rY z)
    (hF₁ : ∀ (T : Scheme.{0}) (w : (twoFibreProductStack g q).toSchPseudofunctor.obj ⟨op T⟩),
      let z : CoGrothendieck (St M) :=
        CoGrothendieck.mk T (fib[fst(g,q),⟨op T⟩].obj w)
      yoneda.map (fib[F₁,⟨op T⟩].obj w).down.as =
        (m.point g T w).hom ≫ (r₁ z).hom ≫ yoneda.map (rY z))
    (hF₂ : ∀ (T : Scheme.{0}) (w : (twoFibreProductStack p₂ q₂).toSchPseudofunctor.obj ⟨op T⟩),
      let z : CoGrothendieck (St W) :=
        CoGrothendieck.mk T (fib[fst(p₂,q₂),⟨op T⟩].obj w)
      yoneda.map (fib[F₂,⟨op T⟩].obj w).down.as =
        (m₂.point p₂ T w).hom ≫ (r₂ z).hom ≫ yoneda.map (vF z ≫ wF z))
    (cmp : BigJFixedCurveComparison σ i τ K H j k d r rY D vF wF) :
    ∃ (c : Cell(W,B; τ ≫ g,p₂ ≫ a))
      (θ : StackInGroupoids.Hom (twoFibreProductStack p₂ q₂) (twoFibreProductStack g q))
      (sq : TwoCartesianSquareAt (Y := St (twoFibreProductStack p₂ q₂))
        fst(g,q) τ θ fst(p₂,q₂))
      (eρ : Cell(twoFibreProductStack p₂ q₂,C; θ ≫ snd(g,q),snd(p₂,q₂) ≫ t)),
    (∀ T x,
      (g.app T).toFunctor.map (((cartesianSquareCell sq).hom.as.app T).toNatTrans.app x) ≫
          (c.hom.as.app T).toNatTrans.app ((fst(p₂,q₂).app T).toFunctor.obj x) ≫
          (a.app T).toFunctor.map (((twoFibreProductComm p₂ q₂).hom.as.app T).toNatTrans.app x) =
        ((twoFibreProductComm g q).hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
          (q.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
          (e.hom.as.app T).toNatTrans.app ((snd(p₂,q₂).app T).toFunctor.obj x)) ∧
    Nonempty (Cell(twoFibreProductStack p₂ q₂,schemeStack Y;θ.vcomp F₁,F₂.vcomp (schemeStackMap i))) := by
  obtain ⟨u,hn,hb,hm,hv⟩ := (bigJFixedCurveComparison_iff ..).mp cmp
  obtain ⟨c,hc⟩ := bigJFixed_marked_family m m₂ τ g p₂ a σ ab hs
    K H j k d r r₁ r₂ tb vb tm vm tn vn u hn hb hm
  obtain ⟨θ,sq,eρ,hpt⟩ := exists_twoFibreProduct_baseChange_left g q p₂ q₂ τ t a c e
    (fun Z => by
      have := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp ht Z
      have := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp ha Z
      exact squareComparison_isEquivalence_of_equivalences _ _ _ _ _)
  refine ⟨c, θ, sq, eρ, hpt, ?_⟩
  refine bigJFixed_nocut_target m₂ m σ a t ab e point g p₂ τ c θ (cartesianSquareCell sq)
    eρ hpt i F₁ F₂ K H r₁ r₂ rY (fun z => vF z ≫ wF z)
    tn hr hF₁ hF₂ u hc ?_
  intro z
  rw [Category.assoc]
  exact hv z
end HodgeAtoms.Stack

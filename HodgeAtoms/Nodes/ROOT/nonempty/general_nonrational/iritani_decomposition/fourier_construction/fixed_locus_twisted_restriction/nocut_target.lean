module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_step_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "pf(" X ")" => StackInGroupoids.toSchPseudofunctor X
set_option quotPrecheck false
local notation "atPt(" e "," T "," x ")" => ((e).as.app ⟨op T⟩).toNatTrans.app x
local notation "fst(" g "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} g q
local notation "snd(" g "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} g q

open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
attribute [local irreducible] TauCeti.Stack.twoFiberProduct.fst TauCeti.Stack.twoFiberProduct.snd

/-- For a relabeling of domains, a comparison of maps on the two total schemes
induces the target cell on the pulled-back universal curve. -/
theorem bigJFixed_nocut_target {n : ℕ} {B C B₂ C₂ : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    {q₂ : StackInGroupoids.Hom C₂ B₂} {s₂ : StackInGroupoids.Hom B₂ (schemeStack (Spec (.of ℂ)))}
    (m₂ : CurveStackModel n q₂ s₂) (m : CurveStackModel n q s) (σ : Equiv.Perm (Fin n))
    (a : pf(B₂) ⟶ pf(B)) (t : pf(C₂) ⟶ pf(C))
      (ab : a ≫ m.b ≅ m₂.b ≫ markedCurveStackReindex n σ)
      (e : t ≫ (show pf(C) ⟶ pf(B) from q) ≅ (show pf(C₂) ⟶ pf(B₂) from q₂) ≫ a)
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
    (c : Cell(W, B; τ ≫ g, p₂ ≫ a))
    (θ : StackInGroupoids.Hom (twoFibreProductStack p₂ q₂) (twoFibreProductStack g q))
    (eτ : Cell(twoFibreProductStack p₂ q₂,M; θ ≫ fst(g,q),fst(p₂,q₂) ≫ τ))
    (eρ : Cell(twoFibreProductStack p₂ q₂,C; θ ≫ snd(g,q),snd(p₂,q₂) ≫ t))
    (hpt : ∀ T x,
      (g.app T).toFunctor.map ((eτ.hom.as.app T).toNatTrans.app x) ≫
          (c.hom.as.app T).toNatTrans.app ((fst(p₂,q₂).app T).toFunctor.obj x) ≫
          (a.app T).toFunctor.map (((twoFibreProductComm p₂ q₂).hom.as.app T).toNatTrans.app x) =
        ((twoFibreProductComm g q).hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
          (q.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
          (e.hom.as.app T).toNatTrans.app ((snd(p₂,q₂).app T).toFunctor.obj x))
    {Y F : Scheme.{0}} (i : F ⟶ Y)
    (F₁ : StackInGroupoids.Hom (twoFibreProductStack g q) (schemeStack Y))
    (F₂ : StackInGroupoids.Hom (twoFibreProductStack p₂ q₂) (schemeStack F))
    (K : CoGrothendieck pf(M) ⥤ Scheme.{0}) (H : CoGrothendieck pf(W) ⥤ Scheme.{0})
    (T₁ : ∀ z : CoGrothendieck pf(M),
      (m.family (fib[g,⟨op z.base⟩].obj z.fiber)).space.left.obj ≅ yoneda.obj (K.obj z))
    (V : ∀ z : CoGrothendieck pf(W),
      (m₂.family (fib[p₂,⟨op z.base⟩].obj z.fiber)).space.left.obj ≅ yoneda.obj (H.obj z))
    (r : ∀ z, K.obj z ⟶ Y) (h : ∀ z, H.obj z ⟶ F)
    (tn : ∀ {z w} (f : z ⟶ w),
      HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (g.vcomp m.b)).map f) ≫ (T₁ w).hom =
        (T₁ z).hom ≫ yoneda.map (K.map f))
    (hr : ∀ {z w} (f : z ⟶ w), K.map f ≫ r w = r z)
    (hF₁ : ∀ (S : Scheme.{0}) (w : (twoFibreProductStack g q).toSchPseudofunctor.obj ⟨op S⟩),
      let z : CoGrothendieck pf(M) := CoGrothendieck.mk S (fib[fst(g,q),⟨op S⟩].obj w)
      yoneda.map (fib[F₁,⟨op S⟩].obj w).down.as =
        (m.point g S w).hom ≫ (T₁ z).hom ≫ yoneda.map (r z))
    (hF₂ : ∀ (S : Scheme.{0}) (w : (twoFibreProductStack p₂ q₂).toSchPseudofunctor.obj ⟨op S⟩),
      let z : CoGrothendieck pf(W) := CoGrothendieck.mk S (fib[fst(p₂,q₂),⟨op S⟩].obj w)
      yoneda.map (fib[F₂,⟨op S⟩].obj w).down.as =
        (m₂.point p₂ S w).hom ≫ (V z).hom ≫ yoneda.map (h z)) :
    let L := CoGrothendieck.map τ
    ∀ (u : ∀ z, K.obj (L.obj z) ≅ H.obj z),
    (∀ z : CoGrothendieck pf(W),
      let y := fib[p₂,⟨op z.base⟩].obj z.fiber
      (m.familyMap atPt(c.hom,z.base,z.fiber)).hom ≫
        (familyHom atPt(ab.hom,z.base,y)).left.hom ≫
          eqToHom (congrArg (fun O => O.left.obj) (familyOf_markedCurveStackReindex_space σ
            (fib[m₂.b,⟨op z.base⟩].obj y))) ≫
          (V z).hom = (T₁ (L.obj z)).hom ≫ yoneda.map ((u z).hom)) →
    (∀ z, (u z).hom ≫ h z ≫ i = r (L.obj z)) →
    Nonempty (Cell(twoFibreProductStack p₂ q₂,schemeStack Y;θ.vcomp F₁,F₂.vcomp (schemeStackMap i))) := by
  intro L u hc hpost
  apply bigJFixed_cell_of_values
  intro S y
  let w := fib[θ,⟨op S⟩].obj y
  let z : CoGrothendieck pf(W) := CoGrothendieck.mk S (fib[fst(p₂,q₂),⟨op S⟩].obj y)
  let x : CoGrothendieck pf(M) := CoGrothendieck.mk S (fib[fst(g,q),⟨op S⟩].obj w)
  let f := atPt(eτ.hom,S,y)
  let d := fib[g,⟨op S⟩].map f
  let h₀ := atPt(c.hom,S,z.fiber)
  have hz := bigJFixed_nocut_point m₂ m σ a t ab e point g p₂ S w y (d ≫ h₀)
    atPt(eρ.hom,S,y) ((Category.assoc _ _ _).trans (hpt ⟨op S⟩ y))
  have hf : (m.familyMap d).hom ≫ (T₁ (L.obj z)).hom ≫ yoneda.map (r (L.obj z)) =
      (T₁ x).hom ≫ yoneda.map (r x) := by
    have ht := tn ((CoGrothendieck.ι _ S).map f)
    erw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
      HodgeAtoms.markedCurveTotalMap_ι] at ht
    have ht' : (m.familyMap d).hom ≫ (T₁ (L.obj z)).hom =
        (T₁ x).hom ≫ yoneda.map (K.map ((CoGrothendieck.ι _ S).map f)) := ht
    erw [← Category.assoc, ht', Category.assoc, ← Functor.map_comp, hr]
    rfl
  refine Eq.trans ?_ (pt_schemeStackMap_apply i (fib[F₂,⟨op S⟩].obj y)).symm
  apply yoneda.map_injective
  change yoneda.map (fib[F₁,⟨op S⟩].obj w).down.as =
    yoneda.map ((fib[F₂,⟨op S⟩].obj y).down.as ≫ i)
  rw [hF₁, Functor.map_comp, hF₂]
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
  exact bigJFixed_nocut_value m d h₀ (m.point g S w).hom (m₂.point p₂ S y).hom _ _
    (T₁ x).hom (T₁ (L.obj z)).hom (V z).hom i (r x) (r (L.obj z)) (u z).hom (h z)
    hz hf (hc z) (hpost z)
end HodgeAtoms.Stack

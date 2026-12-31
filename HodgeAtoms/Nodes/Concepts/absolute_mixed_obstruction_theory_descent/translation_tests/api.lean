module
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_test
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.transport
import all HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.transport
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_tail

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local irreducible] sliceExtension sliceExtensionTotalComparison

/-- Marked sections and compatible group labels give the translation comparison on an overlap. -/
theorem mixedAtlasTranslation {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] :
    let F := quotientSlice G.X (Over.mk (𝟙 S))
    let J := sliceExtensionTotalComparison F
    let L := trivialTorsorFunctor G
    let R := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    let d := eqToIso (trivialTorsorFunctor_forget G)
    ∀ (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (E : map n ⋙ J ≅ schemeStackTotalFunctor S ⋙ L)
      (B : Over S) (U : F.obj ⟨op B⟩)
      (ε : L.obj U.E ⟶ (⟨B,U⟩ : F.CoGrothendieck))
      (_ : (trivialTorsorPointedFamily G).sec U.E ≫ R.map ε = d.hom.app U.E)
      (hf : ∀ V, IsGroupoid (F.obj ⟨V⟩)) (hs : F.IsStack (Scheme.fppfTopology.over S))
      (c : (schemeStack B.left).toSchPseudofunctor ⟶ sliceExtension F)
      (H : MarkedSectionSquare F hf hs L n E U.E B U.π U ε c)
      {P Z Q X : StackInGroupoids.{0}} {K Y : SchPseudofunctor.{0}}
      (v : P.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (f : Z.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
      (A : X.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
      (q : Q.toSchPseudofunctor ⟶ sliceExtension F)
      (l : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
      (z : Z.toSchPseudofunctor ⟶ (schemeStack B.left).toSchPseudofunctor)
      (u : P.toSchPseudofunctor ⟶ (schemeStack U.E.left).toSchPseudofunctor)
      (sq : v ≫ f ≅ p ≫ A) (β : A ≫ q ≅ l ≫ n) (α : f ≫ q ≅ z ≫ c)
      (e : p ≫ l ≅ u ≫ schemeStackMap U.E.hom)
      (ρ : v ≫ z ≅ u ≫ schemeStackMap U.π.left)
      (first second : K ⟶ P.toSchPseudofunctor) (δ : first ≫ v ≅ second ≫ v)
      (τ : K ⟶ Y) (s r : Y ⟶ X.toSchPseudofunctor) (gamma : s ≫ A ≅ r ≫ A)
      (h : τ ≫ r = first ≫ p) (_base : (second ≫ p) ≫ l = (τ ≫ s) ≫ l)
      (coord : ∀ W, Y.obj W → (W.as.unop ⟶ G.X.left)),
    (∀ W x, (q.app W).toFunctor.map (cellAt sq.hom W x) ≫
      cellAt β.hom W ((p.app W).toFunctor.obj x) ≫
      (n.app W).toFunctor.map (cellAt e.hom W x) ≫
      cellAt H.cell.hom W ((u.app W).toFunctor.obj x) ≫
      (c.app W).toFunctor.map (cellAt ρ.inv W x) =
      cellAt α.hom W ((v.app W).toFunctor.obj x)) →
    (∀ (V : Scheme.{0}) (y : Y.obj ⟨op V⟩),
      let W := LocallyDiscrete.mk (op V)
      let a := (s.app W).toFunctor.obj y
      let b := (r.app W).toFunctor.obj y
      let i : (schemeStack S).toSchPseudofunctor.CoGrothendieck := ⟨V,(l.app W).toFunctor.obj a⟩
      let j : (schemeStack S).toSchPseudofunctor.CoGrothendieck := ⟨V,(l.app W).toFunctor.obj b⟩
      let T := schemeStackTotalFunctor S
      let m := cellAt β.inv W a ≫ (q.app W).toFunctor.map (cellAt gamma.hom W y) ≫ cellAt β.hom W b
      ∃ (p : (T.obj i).left = V) (e : T.obj i = T.obj j) (g : T.obj i ⟶ G.X),
        g.left = eqToHom p ≫ coord W y ∧ E.inv.app i ≫
          J.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F) V).map m) ≫ E.hom.app j =
          trivialTorsorRightTranslation G g ≫ L.map (eqToHom e)) →
    (letI := U.act
     ∀ W (x : K.obj W) (Z : Over S) (d : Z.left = W.as.unop) (g : Z ⟶ G.X) (a b : Z ⟶ U.E),
      g.left = eqToHom d ≫ coord W ((τ.app W).toFunctor.obj x) →
      a.left = eqToHom d ≫ ((u.app W).toFunctor.obj ((first.app W).toFunctor.obj x)).down.as →
      b.left = eqToHom d ≫ ((u.app W).toFunctor.obj ((second.app W).toFunctor.obj x)).down.as →
      g • a = b) →
    IsAtlasTranslationComparison (P := P) (Z := Z) (Q := Q) (X := X)
      (S := schemeStack S) (D := (StackOver.ofSlice F hf hs).X)
      (v := v) (p := p) (f := f) (i := A) (q := q) (l := l) (n := n) (R := z ≫ c)
      sq β α first second δ (τ ≫ s) ((α_ τ s A) ≪≫ Bicategory.whiskerLeftIso τ gamma ≪≫
        (α_ τ r A).symm ≪≫ eqToIso (congrArg (· ≫ A) h)) := by
  intro F J L R d n E B U ε hε hf hs c H P Z Q X K Y v p f A q l z u sq β α e ρ
    first second δ τ s r gamma h base coord mark label act
  let κ := fun W (x : P.toSchPseudofunctor.obj W) =>
    (n.app W).toFunctor.map (cellAt e.hom W x) ≫ cellAt H.cell.hom W ((u.app W).toFunctor.obj x) ≫
      (c.app W).toFunctor.map (cellAt ρ.inv W x)
  refine ⟨eqToHom base, κ, mark, ?_⟩
  intro W x
  let y := (τ.app W).toFunctor.obj x
  let a := (first.app W).toFunctor.obj x
  let b := (second.app W).toFunctor.obj x
  let D := (l.app W).toFunctor
  let p' := (p.app W).toFunctor
  let z' := (z.app W).toFunctor
  let v' := (v.app W).toFunctor
  exact mixedMarkedTest G n E B U ε hε hf hs c H W.as.unop
    (A.app W).toFunctor (q.app W).toFunctor D (fun a => cellAt β.hom W a)
    ((s.app W).toFunctor.obj y) ((r.app W).toFunctor.obj y) (p'.obj a)
    (congrArg (fun m => (m.app W).toFunctor.obj x) h) (D.obj (p'.obj b))
    ((u.app W).toFunctor.obj a) ((u.app W).toFunctor.obj b)
    (z'.obj (v'.obj a)) (z'.obj (v'.obj b))
    (cellAt β.inv W _) (cellAt gamma.hom W y) _ (mixedAtlasTail τ s r A gamma _ h W x)
    (cellAt e.hom W a) (cellAt e.hom W b) (cellAt (eqToHom base) W x)
    (cellAt ρ.inv W a) (cellAt ρ.inv W b) (z'.map (cellAt δ.inv W x))
    (coord W y) (label W.as.unop y) (act W x)

end HodgeAtoms

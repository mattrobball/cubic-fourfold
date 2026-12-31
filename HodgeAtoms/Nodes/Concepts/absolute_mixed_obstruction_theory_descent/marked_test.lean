module
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.section_tests
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_overlap

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local irreducible] sliceExtension sliceExtensionTotalComparison

/-- An action label transporting the sections identifies the marked routes,
including the endpoint changes of the two atlas arrows. -/
theorem mixedMarkedTest {S : Scheme.{0}} (G : Grp (Over S))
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
      (V : Scheme.{0}),
    let W := LocallyDiscrete.mk (op V)
    let i := Pseudofunctor.CoGrothendieck.ι (sliceExtension F) V
    let s := ((schemeStackMap U.E.hom).app W).toFunctor
    let r := ((schemeStackMap U.π.left).app W).toFunctor
    let N := (n.app W).toFunctor
    let C := (c.app W).toFunctor
    let T := fun x : (schemeStack S).toSchPseudofunctor.obj W =>
      (schemeStackTotalFunctor S).obj ⟨V,x⟩
    letI := U.act
    ∀ {I Q : Type*} [Category* I] [Category* Q]
      (A : I ⥤ Q) (q : Q ⥤ (sliceExtension F).obj W)
      (D : I ⥤ (schemeStack S).toSchPseudofunctor.obj W)
      (β : ∀ a, q.obj (A.obj a) ⟶ N.obj (D.obj a))
      (a b b' : I) (h : b = b') (a' : (schemeStack S).toSchPseudofunctor.obj W)
      (x y : (schemeStack U.E.left).toSchPseudofunctor.obj W)
      (z z' : (schemeStack B.left).toSchPseudofunctor.obj W)
      (α : N.obj (D.obj a) ⟶ q.obj (A.obj a)) (f : A.obj a ⟶ A.obj b)
      (f' : A.obj a ⟶ A.obj b') (_ : f' = f ≫ A.map (eqToHom h))
      (l : D.obj b' ⟶ s.obj x) (m : a' ⟶ s.obj y)
      (w : a' ⟶ D.obj a)
      (j : r.obj x ⟶ z) (k : r.obj y ⟶ z') (δ : z' ⟶ z) (g₀ : V ⟶ G.X.left),
    (∃ (p : (T (D.obj a)).left = V) (e : T (D.obj a) = T (D.obj b)) (g : T (D.obj a) ⟶ G.X),
      g.left = eqToHom p ≫ g₀ ∧
      E.inv.app ⟨V,D.obj a⟩ ≫ J.map (i.map (α ≫ q.map f ≫ β b)) ≫ E.hom.app ⟨V,D.obj b⟩ =
        trivialTorsorRightTranslation G g ≫ L.map (eqToHom e)) →
    (∀ (Z : Over S) (p : Z.left = V) (g : Z ⟶ G.X) (u t : Z ⟶ U.E),
      g.left = eqToHom p ≫ g₀ → u.left = eqToHom p ≫ x.down.as →
      t.left = eqToHom p ≫ y.down.as → g • u = t) →
    N.map w ≫ α ≫ q.map f' ≫ β b' ≫ N.map l ≫ cellAt H.cell.hom W x ≫ C.map j =
      (N.map m ≫ cellAt H.cell.hom W y ≫ C.map k) ≫ C.map δ := by
  intro F J L R d n E B U ε hε hf hs c H V W i s r N C T I Q _ _ A q D β a b b' h a'
    x y z z' α f f' he l m w j k δ g₀ lab act
  let v : D.obj a ⟶ a' := eqToHom (ULift.ext (Discrete.ext (Discrete.eq_of_hom w).symm))
  subst f'
  obtain ⟨p,e,g,hg,hl⟩ := lab
  exact mixedMarkedOverlap A q D N C β (a := a) (b := b) (b' := b') h α f l m w (v ≫ m)
    Discrete.hom_eq (cellAt H.cell.hom W x) (cellAt H.cell.hom W y) j k δ
    (mixedSectionOnTests G n E B U ε hε hf hs c H V (D.obj a) (D.obj b) x y z
      (α ≫ q.map f ≫ β b) (D.map (eqToHom h) ≫ l) (v ≫ m) j (k ≫ δ) p e g hl
      (fun u t => act _ p g u t hg))

end HodgeAtoms

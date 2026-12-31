module
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.lift_projection.api
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

set_option cleanup.letToHave false
section
open Opposite
open Pseudofunctor.CoGrothendieck (map)

/-- Lift an action comparison, keeping its image between any pair of
markings compatible with the given square. -/
theorem mixedLiftWithMarking {D B Q H Y : SchPseudofunctor.{0}}
    {C X Z : Type*} [Category* C] [Category* X] [Category* Z]
    (a b : D ⟶ B) (A : B ⟶ Q) (q : Q ⟶ H) (p : B ⟶ Y) (n : Y ⟶ H)
    (β : A ≫ q ≅ p ≫ n) (I : B.CoGrothendieck ⥤ X) (N : X ⥤ C)
    (W : Q.CoGrothendieck ⥤ C) (hw : W.IsEquivalence)
    (R : C ⥤ Z) (J : H.CoGrothendieck ⥤ Z) (L : Y.CoGrothendieck ⥤ Z)
    (eK : map A ⋙ W ≅ I ⋙ N) (eQ : map q ⋙ J ≅ W ⋙ R) (E : map n ⋙ J ≅ L)
    (α : (map a ⋙ I) ⋙ N ≅ (map b ⋙ I) ⋙ N) :
    let mark := fun (x : B.CoGrothendieck)
        (k : R.obj (N.obj (I.obj x)) ⟶ L.obj ((map p).obj x)) =>
      eQ.inv.app ((map A).obj x) ≫ J.map (totalModificationComponent β x).hom ≫
        E.hom.app ((map p).obj x) = R.map (eK.hom.app x) ≫ k
    ∃ c : a ≫ A ≅ b ≫ A, ∀ z : D.CoGrothendieck,
      let U := LocallyDiscrete.mk (op z.base)
      let f := (β.inv.as.app U).toNatTrans.app ((a.app U).toFunctor.obj z.fiber) ≫
        (q.app U).toFunctor.map ((c.hom.as.app U).toNatTrans.app z.fiber) ≫
        (β.hom.as.app U).toNatTrans.app ((b.app U).toFunctor.obj z.fiber)
      let x := (map a).obj z
      let y := (map b).obj z
      ∀ k k', mark x k → mark y k' →
        ∀ g : L.obj ((map p).obj x) ⟶ L.obj ((map p).obj y), R.map (α.hom.app z) ≫ k' = k ≫ g →
        E.inv.app ((map p).obj x) ≫ J.map ((Pseudofunctor.CoGrothendieck.ι H z.base).map f) ≫
          E.hom.app ((map p).obj y) = g := by
  intro mark
  obtain ⟨c, hc⟩ := mixedAtlasLiftMarked W a b A I N eK α
  refine ⟨c, ?_⟩
  intro z U f x y k k' hx hy g hg
  rw [mixedLiftFibre a b A q p n β c z]
  exact mixedLiftConjugate W R (map q) J eQ (eK.app x) (eK.app y)
    (totalModificationComponent c z).hom (α.hom.app z) (hc z)
    (totalModificationComponent β x) (totalModificationComponent β y)
    (E.app ((map p).obj x)) (E.app ((map p).obj y)) k k' hx hy g hg
end
end HodgeAtoms

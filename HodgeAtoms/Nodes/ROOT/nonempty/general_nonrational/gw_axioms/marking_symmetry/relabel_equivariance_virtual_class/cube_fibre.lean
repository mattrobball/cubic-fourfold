module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.cube_equivalence

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- A coherent lift of equivalences of a cospan acts by equivalences on the fibre product. -/
theorem isFiberwiseEquiv_of_relabelCube
    {M B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M B) (q : StackInGroupoids.Hom C B)
    (u : StackInGroupoids.Hom (twoFibreProductStack p q) (twoFibreProductStack p q))
    (r : StackInGroupoids.Hom M M) (b : StackInGroupoids.Hom B B) (c : StackInGroupoids.Hom C C)
    (hr : r.IsFiberwiseEquiv) (hb : b.IsFiberwiseEquiv) (hc : c.IsFiberwiseEquiv)
    (s : Cell(twoFibreProductStack p q, M; u ≫ TauCeti.Stack.twoFiberProduct.fst p q,
      TauCeti.Stack.twoFiberProduct.fst p q ≫ r))
    (t : Cell(twoFibreProductStack p q, C; u ≫ TauCeti.Stack.twoFiberProduct.snd p q,
      TauCeti.Stack.twoFiberProduct.snd p q ≫ c))
    (e : Cell(M, B; r ≫ p, p ≫ b)) (d : Cell(C, B; c ≫ q, q ≫ b))
    (h : ∀ T x, (p.app T).toFunctor.map ((s.hom.as.app T).toNatTrans.app x) ≫
        (e.hom.as.app T).toNatTrans.app (((TauCeti.Stack.twoFiberProduct.fst p q).app T).toFunctor.obj x) ≫
        (b.app T).toFunctor.map (((twoFibreProductComm p q).hom.as.app T).toNatTrans.app x) =
      ((twoFibreProductComm p q).hom.as.app T).toNatTrans.app ((u.app T).toFunctor.obj x) ≫
        (q.app T).toFunctor.map ((t.hom.as.app T).toNatTrans.app x) ≫
        (d.hom.as.app T).toNatTrans.app (((TauCeti.Stack.twoFiberProduct.snd p q).app T).toFunctor.obj x)) :
    u.IsFiberwiseEquiv := by
  refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff u).mpr fun T => ?_
  have := (StackInGroupoids.Hom.isFiberwiseEquiv_iff r).mp hr T
  have := (StackInGroupoids.Hom.isFiberwiseEquiv_iff b).mp hb T
  have := (StackInGroupoids.Hom.isFiberwiseEquiv_iff c).mp hc T
  let a : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op T⟩
  let S : CategoricalPullback.CatCommSqOver (p.app a).toFunctor (q.app a).toFunctor
      ((twoFibreProductStack p q).toSchPseudofunctor.obj a) :=
    { fst := ((TauCeti.Stack.twoFiberProduct.fst p q).app a).toFunctor
      snd := ((TauCeti.Stack.twoFiberProduct.snd p q).app a).toFunctor
      iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (twoFibreProductComm p q) a) }
  refine isEquivalence_of_relabelCube S (u.app a).toFunctor (r.app a).toFunctor
    (b.app a).toFunctor (c.app a).toFunctor
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp s a))
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp t a))
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e a))
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp d a)) ?_ ?_
  · dsimp only [S]
    erw [Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_hom,
      Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
      Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_hom,
      Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    exact h a
  · have he := (stackTwoFibreProductCartesianCell p q).2.2.2.2.2 (op T)
    exact he.symm ▸ inferInstanceAs (𝟭 (CategoricalPullback (p.app a).toFunctor
      (q.app a).toFunctor)).IsEquivalence

end HodgeAtoms.Stack

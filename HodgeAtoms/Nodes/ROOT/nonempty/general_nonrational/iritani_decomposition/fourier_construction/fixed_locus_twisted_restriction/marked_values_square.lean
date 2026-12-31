module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_values_lift
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] stackActionQuotientSlicePresentation

theorem markedValuesCast {U : Scheme.{0}} (W D : StackOver U)
    (e : W = D) (r : D = W)
    (x : W.X.toSchPseudofunctor.obj ⟨op U⟩) :
    ((eqToHom (congrArg StackOver.toOver r)).left.app ⟨op U⟩).toFunctor.obj
      (((eqToHom (congrArg StackOver.toOver e)).left.app ⟨op U⟩).toFunctor.obj x) = x := by
  subst D
  rfl

theorem markedValuesSquare {U : Scheme.{0}} {F M W P Q Z : StackOver U}
    (f : StackOver.Hom F M) (q : StackOver.Hom M W)
    (a : StackOver.Hom F P) (b : StackOver.Hom M Q) (c : StackOver.Hom W Z)
    (g : StackOver.Hom P Q) (δ : StackOver.Hom Q Z)
    (h : IsTwoCartesian f.left a.left b.left g.left)
    (e : Nonempty ((q.left ≫ c.left :
        M.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) ≅ b.left ≫ δ.left))
    (x : F.X.toSchPseudofunctor.obj ⟨op U⟩)
    (z : W.X.toSchPseudofunctor.obj ⟨op U⟩)
    (hz : z = (q.left.app ⟨op U⟩).toFunctor.obj ((f.left.app ⟨op U⟩).toFunctor.obj x)) :
    Nonempty ((δ.left.app ⟨op U⟩).toFunctor.obj
      ((g.left.app ⟨op U⟩).toFunctor.obj ((a.left.app ⟨op U⟩).toFunctor.obj x)) ⟶
        (c.left.app ⟨op U⟩).toFunctor.obj z) := by
  subst z
  obtain ⟨i⟩ := h.twoCell
  obtain ⟨j⟩ := e
  exact ⟨(δ.left.app ⟨op U⟩).toFunctor.map
    ((i.inv.as.app ⟨op U⟩).toNatTrans.app x) ≫
    (j.inv.as.app ⟨op U⟩).toNatTrans.app ((f.left.app ⟨op U⟩).toFunctor.obj x)⟩

theorem markedValuesMixedImage {U : Scheme.{0}} (G : Grp (Over U))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (L X : FppfSliceStack U)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) L.val)
    (R A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (α : B.action ⟶ R.action) (ρ : G ⟶ G)
    (hR : R = A.restrictGroup (yonedaGrp.map ρ))
    {F M W : StackOver U} (f : StackOver.Hom F M) (q : StackOver.Hom M W)
    (a : StackOver.Hom F (stackActionQuotient G L B))
    (b : StackOver.Hom M (stackActionQuotient G X R))
    (c : StackOver.Hom W (stackActionQuotient G X A))
    (h : IsTwoCartesian f.left a.left b.left (stackActionQuotientMap G L X B R α).left)
    (e : ∃ (k : A.action ⟶
        (trivialCoherentAction (yonedaGrp.obj G) (stackActionQuotientSliceStack G X A).val).action)
      (δ : StackOver.Hom (stackActionQuotient G X R) (stackActionQuotient G X A)),
      IsTorsorQuotientCoconeEvaluationId G X (stackActionQuotientSliceStack G X A) A k (𝟙 _) ∧
      HEq (stackActionQuotientChangeGroupMap G ρ X A k) δ ∧
      Nonempty ((q.left ≫ c.left : M.X.toSchPseudofunctor ⟶
        (stackActionQuotient G X A).X.toSchPseudofunctor) ≅ b.left ≫ δ.left))
    (x : F.X.toSchPseudofunctor.obj ⟨op U⟩)
    (z : W.X.toSchPseudofunctor.obj ⟨op U⟩)
    (hz : z = (q.left.app ⟨op U⟩).toFunctor.obj ((f.left.app ⟨op U⟩).toFunctor.obj x))
    (y : L.val.obj ⟨op (Over.mk (𝟙 U))⟩)
    (y' : B.action.obj ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op (Over.mk (𝟙 U)))⟩)
    (hy : HEq y y') (t : X.val.obj ⟨op (Over.mk (𝟙 U))⟩)
    (ht : HEq t ((α.app ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj
      (op (Over.mk (𝟙 U)))⟩).toFunctor.obj y'))
    (hx : markedValuesLift G L B ((a.left.app ⟨op U⟩).toFunctor.obj x) y) :
    markedValuesLift G X A ((c.left.app ⟨op U⟩).toFunctor.obj z) t := by
  let g := stackActionQuotientMap G L X B R α
  refine e.elim fun k he => he.elim fun δ hk => ?_
  have j := markedValuesSquare (F := F) (M := M) (W := W)
    (P := stackActionQuotient G L B) (Q := stackActionQuotient G X R)
    (Z := stackActionQuotient G X A) f q a b c g δ h hk.2.2 x z hz
  have h₁ := markedValuesLiftMap G L B X R α _ y y' hy t ht hx
  have h₂ := markedValuesLiftChange G X A ρ k hk.1 R hR δ hk.2.1.symm _ t h₁
  exact markedValuesLiftIso G X A _ _ j.some t h₂

end HodgeAtoms

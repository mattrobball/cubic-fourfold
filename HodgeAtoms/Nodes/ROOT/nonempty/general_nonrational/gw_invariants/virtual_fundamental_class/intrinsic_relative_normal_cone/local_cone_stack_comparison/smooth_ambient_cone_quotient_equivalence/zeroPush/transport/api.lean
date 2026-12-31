module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.zeroPush
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.zeroPush.restrict.api

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

namespace ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

attribute [local instance] instSheafifyCmp instLocallyBijectiveCmp instSheafifyCmpAll instLocallyBijectiveCmpAll

/-- The zero-object comparison intertwines the pullback constraints. -/
lemma zeroPushIso_restrict {T U : Over X} (f : U ⟶ T) :
    (D.zeroPushIso U).hom ≫ (S.zeroQuotObjPullIso f).inv =
      (D.F.app ⟨op U⟩).toFunctor.map (S'.zeroQuotObjPullIso f).inv ≫
        (D.F.naturality f.op.toLoc).hom.toNatTrans.app (S'.zeroQuotObj T) ≫
        (S.Q.map f.op.toLoc).toFunctor.map (D.zeroPushIso T).hom := by
  have reduce {A B A' B' : Cat.{1, 1}} (R : A ⟶ A') (L : B ⟶ B')
      (P Q : A ⟶ B) (P' Q' : A' ⟶ B') (e : P = Q) (e' : P' = Q')
      (n : R ≫ P' ≅ P ≫ L) (m : R ≫ Q' ≅ Q ≫ L)
      (hn : n = eqToIso (congrArg (fun F => R ≫ F) e') ≪≫ m ≪≫
        eqToIso (congrArg (fun F => F ≫ L) e.symm))
      (x : A) (x' : A') (y : B) (y' : B')
      (i : x' ⟶ R.toFunctor.obj x) (j : L.toFunctor.obj y ⟶ y')
      (a : P.toFunctor.obj x ⟶ y) (b : P'.toFunctor.obj x' ⟶ y')
      (hb : eqToHom (congrArg (fun F => F.toFunctor.obj x') e'.symm) ≫ b =
        Q'.toFunctor.map i ≫ m.hom.toNatTrans.app x ≫
          L.toFunctor.map (eqToHom (congrArg (fun F => F.toFunctor.obj x) e.symm) ≫ a) ≫ j) :
      b = (P'.toFunctor.map i ≫ n.hom.toNatTrans.app x ≫ L.toFunctor.map a) ≫ j := by
    subst Q
    subst Q'
    subst n
    simpa [Category.assoc] using hb
  rw [Iso.comp_inv_eq]
  apply ((normalConeObjectProperty (Scheme.fppfTopology.over X) S.A S.B S.δ
    (yoneda.obj S.H) S.jB).prop ⟨op U⟩).fullyFaithfulι.map_injective
  have h := D.zeroPushIso_restrict_raw f
  dsimp only at h
  erw [← QuotientObject.restrictionPullbackComparison_hom_app D.φ₀ D.φ₁ D.comm f
    (S'.zeroQuotObj T).obj] at h
  exact reduce _ _ _ _ _ _
    (D.monoidalG.trans_app D.φ₀ D.φ₁ D.comm T)
    (D.monoidalG.trans_app D.φ₀ D.φ₁ D.comm U)
    _ _ (D.monoidalG.trans_naturality D.φ₀ D.φ₁ D.comm f)
    (S'.zeroQuotObj T).obj (S'.zeroQuotObj U).obj (S.zeroQuotObj T).obj (S.zeroQuotObj U).obj
    (S'.zeroQuotObjPullIso f).inv.hom (S.zeroQuotObjPullIso f).hom.hom
    (D.zeroPushIso T).hom.hom (D.zeroPushIso U).hom.hom h

end ConeQuotientComparison
end HodgeAtoms.Stack.SmoothAmbientConeQuotient

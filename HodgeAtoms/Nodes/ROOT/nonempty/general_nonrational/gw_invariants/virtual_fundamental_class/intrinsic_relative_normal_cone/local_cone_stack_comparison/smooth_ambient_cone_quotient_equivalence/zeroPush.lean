module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

namespace ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

attribute [local instance] instSheafifyCmp instLocallyBijectiveCmp instSheafifyCmpAll instLocallyBijectiveCmpAll

/-- Comparison between the pushforward of the zero object and the zero object. -/
def zeroPushIso (T : Over X) :
    (D.F.app ⟨op T⟩).toFunctor.obj (S'.zeroQuotObj T) ≅ S.zeroQuotObj T :=
  D.trivialQuotObjPushIso T ((Over.mkIdTerminal (X := X)).from T ≫ S'.zero) ≪≫
    eqToIso (by dsimp only [ConeQuotientSetup.zeroQuotObj]; rw [Category.assoc, D.zero_comp_α])

/-- Pullback identifies the two canonical trivializations of the zero object. -/
lemma zeroQuotObjPullIso_hom_gen (R : ConeQuotientSetup X) {T T' : Over X} (f : T' ⟶ T)
    (W : Over T') (m : Multiplicative (R.A.obj.obj (op W.left))) :
    (R.zeroQuotObjPullIso f).hom.hom.toIso.hom.hom.hom.app (op W)
        ((R.zeroQuotObjTriv T).iso.hom.hom.hom.app (op ((Over.map f).obj W))
          (abelianSheafToGrpSheafObjEquiv (R.A.over T) (op ((Over.map f).obj W)) m)) =
      (R.zeroQuotObjTriv T').iso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (R.A.over T') (op W) m) := by
  let c := (Over.mkIdTerminal (X := X)).from T ≫ R.zero
  have e : f ≫ c = (Over.mkIdTerminal (X := X)).from T' ≫ R.zero := by
    dsimp only [c]
    rw [← Category.assoc]
    exact congrArg (· ≫ R.zero) ((Over.mkIdTerminal (X := X)).hom_ext _ _)
  have cast_triv {a b : T' ⟶ R.H} (h : a = b) (q : _) :
      (eqToHom (congrArg (R.trivialQuotObj T') h)).hom.toIso.hom.hom.hom.app (op W)
        ((R.trivialQuotObjTriv T' a).iso.hom.hom.hom.app (op W) q) =
      (R.trivialQuotObjTriv T' b).iso.hom.hom.hom.app (op W) q := by
    subst b
    rfl
  exact (congrArg ((eqToHom (congrArg (R.trivialQuotObj T') e)).hom.toIso.hom.hom.hom.app (op W))
    (R.trivialQuotObjPullIso_hom_apply f c W m)).trans (cast_triv e _)

end ConeQuotientComparison
end HodgeAtoms.Stack.SmoothAmbientConeQuotient

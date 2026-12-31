module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardPointComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardPointRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.NormalQuotientScalarPushforward

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack.CotangentLocal

universe schemeLevel sheafLevel u

universe v

set_option backward.isDefEq.respectTransparency false in
theorem normalScalarUnitComparison {S U : Scheme.{schemeLevel}} {A C : Over U}
    [GrpObj A] [ModObj A C] [IsAffineHom A.hom]
    {p : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {B : HodgeAtoms.Cones.PointedContractingA1Action (schemeStack U) (quotientStackOver A C).X
      (quotientStackOver A C).toBase p}
    {Q : (quotientStackOver A C).X.toSchPseudofunctor.CoGrothendieck ⥤
      (quotientSlice A C).CoGrothendieck}
    {scaleA : ∀ W : Over U, Γ(W.left, ⊤) → (W ⟶ A) → (W ⟶ A)}
    {scaleC : ∀ W : Over U, Γ(W.left, ⊤) → (W ⟶ C) → (W ⟶ C)}
    {δ : A ⟶ C} {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {B₀ B₁ : Sheaf J AddCommGrpCat.{max schemeLevel sheafLevel}} {d : B₀ ⟶ B₁}
    {tests : D ⥤ Over U} [tests.Full] [tests.Faithful]
    {picard : (quotientStackOver A C).X.toSchPseudofunctor.CoGrothendieck ⥤
      (abelianQuotientStack J B₀ B₁ d).CoGrothendieck}
    (P : NormalQuotientPointModel δ d tests Q picard)
    (sm : NormalQuotientScalarPushforward B Q scaleA scaleC)
    (z : (quotientStackOver A C).X.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤))
    [HasWeakSheafify (J.over (picard.obj z).base) (Type (max schemeLevel sheafLevel))]
    [(J.over (picard.obj z).base).WEqualsLocallyBijective (Type (max schemeLevel sheafLevel))]
    (a : B₀.over (picard.obj z).base ⟶ B₀.over (picard.obj z).base)
    (b : B₁.over (picard.obj z).base ⟶ B₁.over (picard.obj z).base)
    (comm : (J.overPullback AddCommGrpCat (picard.obj z).base).map d ≫ b =
      a ≫ (J.overPullback AddCommGrpCat (picard.obj z).base).map d)
    (hA : ∀ (W : Over (picard.obj z).base) (v : tests.obj W.left ⟶ A)
      (s : Γ((tests.obj W.left).left, ⊤)),
      (tests.map W.hom).left.appTop (((P.base.inv.app z).left ≫ eqToHom (sm.testScheme z)).appTop r) = s →
      P.groupPoints.hom.app (op W.left) (ULift.up (scaleA _ s v)) =
        a.hom.app (op W) (P.groupPoints.hom.app (op W.left) (ULift.up v)))
    (hC : ∀ (W : Over (picard.obj z).base) (v : tests.obj W.left ⟶ C)
      (s : Γ((tests.obj W.left).left, ⊤)),
      (tests.map W.hom).left.appTop (((P.base.inv.app z).left ≫ eqToHom (sm.testScheme z)).appTop r) = s →
      P.conePoints.hom.app (op W.left) (ULift.up (scaleC _ s v)) =
        b.hom.app (op W) (P.conePoints.hom.app (op W.left) (ULift.up v)))
    (y : sliceQuotientObjects J B₀ B₁ d (picard.obj z).base)
    (χ : y ≅ (QuotientObject.pushforward a b comm).obj (picard.obj z).fiber) :
    let w : (quotientStackOver A C).X.toSchPseudofunctor.CoGrothendieck :=
      ⟨z.base, (B.m z.base r).obj z.fiber⟩
    ∃ c : picard.obj w ≅
        (⟨(picard.obj z).base, y⟩ : (abelianQuotientStack J B₀ B₁ d).CoGrothendieck),
      tests.map c.hom.base ≫ P.base.inv.app z = P.base.inv.app w ≫ eqToHom (sm.overTest z r) ∧
      normalQuotientUnitOnSections P z w (sm.unit z r) c.inv (fun W p =>
        χ.inv.toIso.hom.hom.hom.app (op W)
          (((picard.obj z).fiber.torsor.toMap ((abelianSheafToGrpSheaf _).map a)).hom.app (op W) p)) := by
  intro w
  refine normalPointScalarComparison P z w (sm.unit z r) (sm.overTest z r)
    (sm.overProjection z r) a b comm ?_ ?_ y χ
  · intro W e
    have he := (sm.equivariance z r (tests.obj W.left) (SemiCartesianMonoidalCategory.toUnit _ ≫ η[A]) e.left).1
    refine Eq.trans ?_ (hC W (e.left ≫ (Q.obj z).fiber.eps) _
      (normalPointScalarRestriction P z (sm.testScheme z) r W e))
    exact congrArg (fun v => P.conePoints.hom.app (op W.left) (ULift.up v))
      ((Category.assoc _ _ _).trans he)
  · intro W v e
    exact ⟨_, hA W v _ (normalPointScalarRestriction P z (sm.testScheme z) r W e),
      (sm.equivariance z r (tests.obj W.left) v e.left).2⟩

end HodgeAtoms.Stack.CotangentLocal

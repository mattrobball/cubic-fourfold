module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.vertical_total

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Cones
open Pseudofunctor.CoGrothendieck (map forget ι)
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack
variable {S : Scheme.{0}} {X Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z π pX}
    {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete F.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology F.CoGrothendieck}
    {h : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget F).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf S)).obj)}
    {L : StructureSheafLinearPicardStack J ⟨_, h⟩ P}
    {E : X.toSchPseudofunctor.CoGrothendieck ⥤ F.CoGrothendieck}
    {M : Z.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck}
    (ca : IntrinsicConeActionComparisonMaps A L E M)
set_option quotPrecheck false in
local notation "RR" => (commRingSheafUniverseLift.{1,0,0,1} (Scheme.bigStructureSheaf S)).obj

set_option backward.isDefEq.respectTransparency false in
/-- The scalar component of the intrinsic cone action comparison point at a
test point is the scalar section itself. -/
theorem chartNativePointValue (z : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)) :
    let a := intrinsicConeActionCompareAt ca z.base s z.fiber
    HEq a.point.fiber.fst.1.as.down s := by
  intro a
  let d : (actionDomain X Z π pX).CoGrothendieck :=
    (ι (actionDomain X Z π pX) z.base).obj ((scalarSectionOnTest π pX z.base s).obj z.fiber)
  let fstA := TauCeti.Stack.twoFiberProduct.fst.{1, 0}
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) pX) π
  let fstN := TauCeti.Stack.twoFiberProduct.fst.{2, 1, 0, 1}
    (scalarProdSnd RR F) (totalStackProj P)
  let qS := (map fstA).obj d
  let X1 := ca.scalars.functor.obj qS
  let X2 := (map fstN).obj (ca.domain.functor.obj d)
  let H := forget (scalarProdPseudofunctor RR F) ⋙ Over.forget S
  let φ := ca.scalarProjection.hom.app d
  have hφ : φ = ca.scalarProjection.hom.app d := rfl
  -- functor equalities over the test schemes
  have hmap1 : (map fstA ⋙ forget (a1OfX X pX)) = forget (actionDomain X Z π pX) := rfl
  have hmap2 : (map fstN ⋙ forget (scalarProdPseudofunctor RR F) ⋙ Over.forget S) =
      forget (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1} (scalarProdSnd RR F)
        (totalStackProj P)) ⋙ Over.forget S := rfl
  have eL : (map fstA ⋙ ca.scalars.functor ⋙ H) =
      forget (actionDomain X Z π pX) :=
    (congrArg (fun K => map fstA ⋙ K) ca.scalarsOverTests).trans hmap1
  have eR : (ca.domain.functor ⋙ map fstN ⋙ H) =
      forget (actionDomain X Z π pX) :=
    (congrArg (fun K => ca.domain.functor ⋙ K) hmap2).trans ca.domainOverTests
  let hw := Functor.isoWhiskerRight ca.scalarProjection H
  have hwapp : hw.hom.app d = H.map φ := rfl
  let auto : forget (actionDomain X Z π pX) ≅ forget (actionDomain X Z π pX) :=
    (eqToIso eL).symm ≪≫ hw ≪≫ eqToIso eR
  have hauto := forget_auto_trivial (actionDomain X Z π pX) auto d
  have hauto' : (eqToHom (congrArg (fun K => K.obj d) eL.symm) ≫ H.map φ ≫
      eqToHom (congrArg (fun K => K.obj d) eR)) = 𝟙 d.base := by
    simpa [auto, hwapp] using hauto
  have hHmap : H.map φ = φ.base.left := rfl
  have hdisc := Discrete.eq_of_hom φ.fiber.fst
  have hdisc2 : X1.fiber.1.as = (RR).map φ.base.op X2.fiber.1.as := hdisc
  have hpull : ((RR).map φ.base.op X2.fiber.1.as).down =
      φ.base.left.appTop X2.fiber.1.as.down := rfl
  have hcoord := ca.coordinate qS
  have hpt : qS.fiber.fst.down.as.appTop (AffineSpace.coord S PUnit.unit) = s :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  have happTop : ∀ {T T' : Scheme.{0}} (hTT : T = T') (t : Γ(T', ⊤)),
      (eqToHom hTT).appTop t = hTT.symm ▸ t := by
    intro T T' hTT t
    subst hTT
    simp
  have hφb : φ.base.left = eqToHom ((congrArg (fun K => K.obj d) eL).trans
      (congrArg (fun K => K.obj d) eR).symm) := by
    have h1 : eqToHom (congrArg (fun K => K.obj d) eL.symm) ≫ φ.base.left =
        eqToHom (congrArg (fun K => K.obj d) eR).symm := by
      apply (cancel_mono (eqToHom (congrArg (fun K => K.obj d) eR))).mp
      rw [eqToHom_trans, Category.assoc, ← hHmap]
      exact hauto'
    apply (cancel_epi (eqToHom (congrArg (fun K => K.obj d) eL.symm))).mp
    rw [eqToHom_trans]
    have hproof : (congrArg (fun K => K.obj d) eL.symm).trans
        ((congrArg (fun K => K.obj d) eL).trans
          (congrArg (fun K => K.obj d) eR).symm) =
        (congrArg (fun K => K.obj d) eR).symm := rfl
    rw [hproof]
    exact h1
  have htrans : ∀ {T T' : Scheme.{0}} (hTT : T = T') (t : Γ(T, ⊤)),
      HEq (hTT ▸ t) t := by
    intro T T' hTT t
    subst hTT
    exact HEq.rfl
  have hdiscdown : X1.fiber.1.as.down =
      φ.base.left.appTop X2.fiber.1.as.down := by
    rw [← hpull]
    exact congrArg ULift.down hdisc2
  have hdiscdown2 : X1.fiber.1.as.down =
      (eqToHom ((congrArg (fun K => K.obj d) eL).trans
        (congrArg (fun K => K.obj d) eR).symm) :
        X1.base.left ⟶ X2.base.left).appTop X2.fiber.1.as.down := by
    rw [← hφb]
    exact hdiscdown
  have hpoint : a.point = ca.domain.functor.obj d :=
    intrinsicConeActionCompareAt_point ca z.base s z.fiber
  rw [hpoint]
  exact (htrans _ X2.fiber.1.as.down).symm.trans
    ((heq_of_eq ((happTop _ X2.fiber.1.as.down).symm.trans
        hdiscdown2.symm)).trans
      ((htrans _ X1.fiber.1.as.down).symm.trans
        (heq_of_eq (hcoord.trans hpt))))

end HodgeAtoms.Stack

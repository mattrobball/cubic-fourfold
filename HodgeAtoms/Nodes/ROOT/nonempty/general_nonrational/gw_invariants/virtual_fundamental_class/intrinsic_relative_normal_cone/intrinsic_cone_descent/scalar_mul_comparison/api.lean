module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison

public section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι)

namespace HodgeAtoms.Stack

/-- The point of the intrinsic cone action comparison at a test point. -/
theorem intrinsicConeActionCompareAt_point {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    {baseMap : StackInGroupoids.Hom X (schemeStack Base)}
    {πN : StackInGroupoids.Hom N X}
    {actN : HodgeAtoms.Cones.PointedContractingA1Action X N πN baseMap}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {Jbig : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf Jbig ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj)}
    {L : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic}
    {baseComparison : X.toSchPseudofunctor.CoGrothendieck ⥤ Fbig.CoGrothendieck}
    {model : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Pic).CoGrothendieck}
    (compare : IntrinsicConeActionComparisonMaps actN L baseComparison model)
    (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : N.toSchPseudofunctor.obj ⟨op T⟩) :
    (intrinsicConeActionCompareAt compare T s z).point =
      compare.domain.functor.obj ((ι (HodgeAtoms.Cones.actionDomain X N πN baseMap) T).obj
        ((HodgeAtoms.Cones.scalarSectionOnTest πN baseMap T s).obj z)) := by
  rfl

set_option hygiene false in
set_option quotPrecheck false in
local notation "RR" => (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj

set_option hygiene false in
set_option quotPrecheck false in
local notation "SND" => Pseudofunctor.CoGrothendieck.map
  (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd RR Fbig) (totalStackProj Pic))

set_option hygiene false in
set_option quotPrecheck false in
local notation "ACT" => Pseudofunctor.CoGrothendieck.map (nativeScalarAction L)

/-- Unfolding of `intrinsicConeActionCompareAt` to its point, projection, and action components. -/
theorem intrinsicConeActionCompareAt_eq {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    {baseMap : StackInGroupoids.Hom X (schemeStack Base)}
    {πN : StackInGroupoids.Hom N X}
    {actN : HodgeAtoms.Cones.PointedContractingA1Action X N πN baseMap}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {Jbig : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf Jbig ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙ RR)}
    {L : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic}
    {baseComparison : X.toSchPseudofunctor.CoGrothendieck ⥤ Fbig.CoGrothendieck}
    {model : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Pic).CoGrothendieck}
    (compare : IntrinsicConeActionComparisonMaps actN L baseComparison model)
    (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : N.toSchPseudofunctor.obj ⟨op T⟩) :
    intrinsicConeActionCompareAt compare T s z =
      ⟨compare.domain.functor.obj ((ι (HodgeAtoms.Cones.actionDomain X N πN baseMap) T).obj
          ((HodgeAtoms.Cones.scalarSectionOnTest πN baseMap T s).obj z)),
        compare.actedOn.app ((ι (HodgeAtoms.Cones.actionDomain X N πN baseMap) T).obj
          ((HodgeAtoms.Cones.scalarSectionOnTest πN baseMap T s).obj z)),
        compare.action.app ((ι (HodgeAtoms.Cones.actionDomain X N πN baseMap) T).obj
          ((HodgeAtoms.Cones.scalarSectionOnTest πN baseMap T s).obj z))⟩ := by
  rfl

set_option cleanup.letToHave false in
/-- Unfolding of `intrinsicConeScalarMulComparison` to its pointwise clause. -/
theorem intrinsicConeScalarMulComparison_iff {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    {baseMap : StackInGroupoids.Hom X (schemeStack Base)}
    {πN : StackInGroupoids.Hom N X}
    {actN : HodgeAtoms.Cones.PointedContractingA1Action X N πN baseMap}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {Jbig : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf Jbig ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙ RR)}
    {L : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic}
    {baseComparison : X.toSchPseudofunctor.CoGrothendieck ⥤ Fbig.CoGrothendieck}
    {model : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Pic).CoGrothendieck}
    (compare : IntrinsicConeActionComparisonMaps actN L baseComparison model) :
    intrinsicConeScalarMulComparison compare ↔
  ∀ (T : Scheme.{0}) (z : N.toSchPseudofunctor.obj ⟨op T⟩) (s t : Γ(T, ⊤)),
    let inner := intrinsicConeActionCompareAt compare T t z
    let d := (ι (HodgeAtoms.Cones.actionDomain X N πN baseMap) T).obj
      ((HodgeAtoms.Cones.scalarSectionOnTest πN baseMap T t).obj z)
    let sameTest : inner.point.base.left = T := by
      exact congrArg (fun H => H.obj d) compare.domainOverTests
    ∃ r : (RR).obj (op inner.point.base),
    (sameTest ▸ r.down) = s ∧
    scalarMultiplicationComparisonPasting inner
      (intrinsicConeActionCompareAt compare T (s * t) z)
      (intrinsicConeActionCompareAt compare T s ((actN.m T t).obj z))
      (model.functor.map ((ι N.toSchPseudofunctor T).map ((actN.assocIso T s t).hom.app z)))
      (nativeScalarMultiplicationAt L inner.point r) := by
  exact Iff.rfl

/-- The multiplication clause at three comparison points, with the points kept unexpanded. -/
structure MulClauseAt {Base : Scheme.{0}}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {Jbig : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf Jbig ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙ RR)}
    (L : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic)
    {i n p t : (totalStack Pic).CoGrothendieck}
    (a : ScalarActionComparisonAt (SND) (ACT) i n) (b : ScalarActionComparisonAt (SND) (ACT) i p)
    (c : ScalarActionComparisonAt (SND) (ACT) n t) (cell : p ⟶ t) (T : Scheme.{0})
    (s : Γ(T, ⊤)) : Prop where
  out : ∀ hT : a.point.base.left = T, ∃ r : (RR).obj (op a.point.base),
    (hT ▸ r.down) = s ∧
      scalarMultiplicationComparisonPasting a b c cell (nativeScalarMultiplicationAt L a.point r)

set_option cleanup.letToHave false in
/-- The multiplication comparison gives the clause at the three comparison points of every test. -/
theorem intrinsicConeScalarMul_clauseAt {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    {baseMap : StackInGroupoids.Hom X (schemeStack Base)}
    {πN : StackInGroupoids.Hom N X}
    {actN : HodgeAtoms.Cones.PointedContractingA1Action X N πN baseMap}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {Jbig : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf Jbig ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj)}
    {L : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic}
    {baseComparison : X.toSchPseudofunctor.CoGrothendieck ⥤ Fbig.CoGrothendieck}
    {model : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Pic).CoGrothendieck}
    (compare : IntrinsicConeActionComparisonMaps actN L baseComparison model)
    (h : intrinsicConeScalarMulComparison compare) :
    ∀ (T : Scheme.{0}) (z : N.toSchPseudofunctor.obj ⟨op T⟩) (s t : Γ(T, ⊤)),
      MulClauseAt L (intrinsicConeActionCompareAt compare T t z)
        (intrinsicConeActionCompareAt compare T (s * t) z)
        (intrinsicConeActionCompareAt compare T s ((actN.m T t).obj z))
        (model.functor.map ((ι N.toSchPseudofunctor T).map ((actN.assocIso T s t).hom.app z))) T s :=
  fun T z s t => ⟨fun _ => (intrinsicConeScalarMulComparison_iff compare).1 h T z s t⟩

set_option cleanup.letToHave false in
/-- The multiplication comparison follows from the clause at the three comparison points of every
test. -/
theorem intrinsicConeScalarMul_of_clauseAt {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    {baseMap : StackInGroupoids.Hom X (schemeStack Base)}
    {πN : StackInGroupoids.Hom N X}
    {actN : HodgeAtoms.Cones.PointedContractingA1Action X N πN baseMap}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {Pic : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {Jbig : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf Jbig ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj)}
    {L : StructureSheafLinearPicardStack Jbig ⟨_, hR⟩ Pic}
    {baseComparison : X.toSchPseudofunctor.CoGrothendieck ⥤ Fbig.CoGrothendieck}
    {model : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Pic).CoGrothendieck}
    (compare : IntrinsicConeActionComparisonMaps actN L baseComparison model)
    (h : ∀ (T : Scheme.{0}) (z : N.toSchPseudofunctor.obj ⟨op T⟩) (s t : Γ(T, ⊤)),
      MulClauseAt L (intrinsicConeActionCompareAt compare T t z)
        (intrinsicConeActionCompareAt compare T (s * t) z)
        (intrinsicConeActionCompareAt compare T s ((actN.m T t).obj z))
        (model.functor.map ((ι N.toSchPseudofunctor T).map ((actN.assocIso T s t).hom.app z))) T s) :
    intrinsicConeScalarMulComparison compare :=
  (intrinsicConeScalarMulComparison_iff compare).2 fun T z s t => (h T z s t).out
    (congrArg (fun H => H.obj ((ι (HodgeAtoms.Cones.actionDomain X N πN baseMap) T).obj
      ((HodgeAtoms.Cones.scalarSectionOnTest πN baseMap T t).obj z))) compare.domainOverTests)

end HodgeAtoms.Stack

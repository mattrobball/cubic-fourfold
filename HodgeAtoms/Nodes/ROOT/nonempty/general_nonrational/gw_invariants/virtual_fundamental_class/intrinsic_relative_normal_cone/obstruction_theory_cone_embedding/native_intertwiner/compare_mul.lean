module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwines
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.intertwiner_inner_scalar_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack Limits TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


open Pseudofunctor.CoGrothendieck (map mapCompIso)
open HodgeAtoms.Cones
set_option quotPrecheck false

local notation "fibre(" Z ", " T ")" => (Z).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "pullScalar(" A ", " q ", " p ", " f ", " c ", " x ")" =>
  scalarActionPullbackAt q p (A).action f c ((A).restrictSection f c) x

/-- The comparison point of a scalar on a test scheme lies over that test scheme. -/
theorem compareAt_base_left {Base : Scheme.{0}}
    {Y : StackInGroupoids.{0}} {p : StackInGroupoids.Hom Y (schemeStack Base)}
    {X : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    {bc : Y.toSchPseudofunctor.CoGrothendieck ⥤ X.CoGrothendieck}
    {N : StackInGroupoids.{0}} {πN : StackInGroupoids.Hom N Y}
    {A : Cones.PointedContractingA1Action Y N πN p}
    {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {a : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck}
    {L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P}
    (ca : IntrinsicConeActionComparisonMaps A L bc a) (T : Scheme.{0}) (t : Γ(T, ⊤))
    (z : fibre(N, T)) : (intrinsicConeActionCompareAt ca T t z).point.base.left = T := by
  rw [intrinsicConeActionCompareAt_eq]
  exact congrArg (fun H => H.obj ((Pseudofunctor.CoGrothendieck.ι
    (Cones.actionDomain Y N πN p) T).obj ((Cones.scalarSectionOnTest πN p T t).obj z)))
    ca.domainOverTests

/-- The multiplication clauses on both sides at one test, with outer scalars which correspond under
every isomorphism of the inner comparison points over the given comparison of inputs. -/
theorem compareAt_mul {Base : Scheme.{0}}
    {Y : StackInGroupoids.{0}} {p : StackInGroupoids.Hom Y (schemeStack Base)}
    {X : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (bc : Y.toSchPseudofunctor.CoGrothendieck ⥤ X.CoGrothendieck)
    {N V : StackInGroupoids.{0}}
    {πN : StackInGroupoids.Hom N Y}
    {πV : StackInGroupoids.Hom V Y}
    (A : Cones.PointedContractingA1Action Y N πN p)
    (B : Cones.PointedContractingA1Action Y V πV p)
    {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    (a : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck)
    (b : V.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Q).CoGrothendieck)
    (LP : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (LQ : StructureSheafLinearPicardStack J ⟨_, hR⟩ Q)
    (ca : IntrinsicConeActionComparisonMaps A LP bc a)
    (cb : IntrinsicConeActionComparisonMaps B LQ bc b)
    (ma : intrinsicConeScalarMulComparison ca) (mb : intrinsicConeScalarMulComparison cb)
    (M : PicardStackMorphism P Q
      (fun z => LP.monoidal z.as.unop) (fun z => LQ.monoidal z.as.unop)
      (fun z => LP.symmetric z.as.unop) (fun z => LQ.symmetric z.as.unop)
      (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
    (φ : N.toSchPseudofunctor ⟶ V.toSchPseudofunctor)
    (τ : map φ ⋙ b.functor ≅ a.functor ⋙ map (totalStackMorphism M.toStrongTrans))
    (T : Scheme.{0}) (s t : Γ(T, ⊤)) (z : fibre(N, T))
    :
    ∃ (r : ((commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj).obj
        (op (intrinsicConeActionCompareAt ca T t z).point.base))
      (r' : ((commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj).obj
        (op (intrinsicConeActionCompareAt cb T t (atTest(φ, T).obj z)).point.base)),
      (∀ e : (map (scalarDomainMorphism (R := (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj) M.toStrongTrans)).obj
            (intrinsicConeActionCompareAt ca T t z).point ≅
          (intrinsicConeActionCompareAt cb T t (atTest(φ, T).obj z)).point,
        (map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd
            (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj X) (totalStackProj Q))).map e.hom =
          (map (totalStackMorphism M.toStrongTrans)).map
            (intrinsicConeActionCompareAt ca T t z).projection.inv ≫
          τ.inv.app ((Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor T).obj z) ≫
          (intrinsicConeActionCompareAt cb T t (atTest(φ, T).obj z)).projection.hom →
        ((commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj).map e.hom.base.op r' = r) ∧
      scalarMultiplicationComparisonPasting (intrinsicConeActionCompareAt ca T t z)
        (intrinsicConeActionCompareAt ca T (s * t) z)
        (intrinsicConeActionCompareAt ca T s ((A.m T t).obj z))
        (a.functor.map ((Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor T).map
          ((A.assocIso T s t).hom.app z)))
        (nativeScalarMultiplicationAt LP (intrinsicConeActionCompareAt ca T t z).point r) ∧
      scalarMultiplicationComparisonPasting
        (intrinsicConeActionCompareAt cb T t (atTest(φ, T).obj z))
        (intrinsicConeActionCompareAt cb T (s * t) (atTest(φ, T).obj z))
        (intrinsicConeActionCompareAt cb T s ((B.m T t).obj (atTest(φ, T).obj z)))
        (b.functor.map ((Pseudofunctor.CoGrothendieck.ι V.toSchPseudofunctor T).map
          ((B.assocIso T s t).hom.app (atTest(φ, T).obj z))))
        (nativeScalarMultiplicationAt LQ
          (intrinsicConeActionCompareAt cb T t (atTest(φ, T).obj z)).point r') := by
  obtain ⟨r, hr, hp⟩ := (intrinsicConeScalarMul_clauseAt ca ma T z s t).out
    (compareAt_base_left ca T t z)
  obtain ⟨r', hr', hp'⟩ := (intrinsicConeScalarMul_clauseAt cb mb T (atTest(φ, T).obj z) s t).out
    (compareAt_base_left cb T t (atTest(φ, T).obj z))
  exact ⟨r, r', fun e he => intertwiner_inner_scalar_eq bc A B a b LP LQ ca cb M φ τ T s t z e he
    (compareAt_base_left ca T t z) (compareAt_base_left cb T t (atTest(φ, T).obj z)) r r' hr hr',
    hp, hp'⟩

end HodgeAtoms.Stack

module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwines
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.fiber_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.record_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.compare_mul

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

set_option cleanup.letToHave false in
theorem nativeLift_intertwiner_mul {Base : Scheme.{0}}
    {Y : StackInGroupoids.{0}} {p : StackInGroupoids.Hom Y (schemeStack Base)}
    {X : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (bc : Y.toSchPseudofunctor.CoGrothendieck ⥤ X.CoGrothendieck) [bc.IsEquivalence]
    {N V : StackInGroupoids.{0}}
    {πN : StackInGroupoids.Hom N Y}
    {πV : StackInGroupoids.Hom V Y}
    (A : Cones.PointedContractingA1Action Y N πN p)
    (B : Cones.PointedContractingA1Action Y V πV p) :
    let R : Sheaf J CommRingCat.{1} := ⟨_, hR⟩
    ∀ {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{1,2}}
      (a : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck)
      (b : V.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Q).CoGrothendieck)
      (LP : StructureSheafLinearPicardStack J R P)
      (LQ : StructureSheafLinearPicardStack J R Q),
      ∀ (ca : IntrinsicConeActionComparisonMaps A LP bc a),
      intrinsicConeScalarMulComparison ca →
      ∀ (cb : IntrinsicConeActionComparisonMaps B LQ bc b),
      intrinsicConeScalarMulComparison cb →
      ∀ (M : PicardStackMorphism P Q
        (fun z => LP.monoidal z.as.unop) (fun z => LQ.monoidal z.as.unop)
        (fun z => LP.symmetric z.as.unop) (fun z => LQ.symmetric z.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f)),
      ∀ K : PicardStackScalarCompatibility LP LQ M,
      ∀ φ : N.toSchPseudofunctor ⟶ V.toSchPseudofunctor,
      ∀ τ : Pseudofunctor.CoGrothendieck.map φ ⋙ b.functor ≅
        a.functor ⋙ Pseudofunctor.CoGrothendieck.map (totalStackMorphism M.toStrongTrans),
  ∀ actMod : (∀ (T : Scheme.{0}) (s : Γ(T, ⊤)),
    A.m T s ⋙ atTest(φ, T) ≅ atTest(φ, T) ⋙ B.m T s),
    nativeLiftIntertwines bc A B a b LP LQ ca cb M K φ τ actMod →
    (∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)) (z : fibre(N, T)),
    (actMod T (s * t)).hom.app z ≫ (B.assocIso T s t).hom.app (atTest(φ, T).obj z) =
    atTest(φ, T).map ((A.assocIso T s t).hom.app z) ≫
      (actMod T s).hom.app ((A.m T t).obj z) ≫ (B.m T s).map ((actMod T t).hom.app z)) := by
  intro _ P Q a b LP LQ ca ma cb mb M K φ τ actMod hInt T s t z
  refine fiberIntertwiner_mul LP LQ M K φ τ (z := z) (zt := (A.m T t).obj z)
    (zst := (A.m T (s * t)).obj z) (zss := (A.m T s).obj ((A.m T t).obj z))
    ((A.assocIso T s t).hom.app z)
    (yt := (B.m T t).obj (atTest(φ, T).obj z)) (yst := (B.m T (s * t)).obj (atTest(φ, T).obj z))
    (ys := (B.m T s).obj (atTest(φ, T).obj ((A.m T t).obj z)))
    (yss := (B.m T s).obj ((B.m T t).obj (atTest(φ, T).obj z)))
    ((B.assocIso T s t).hom.app (atTest(φ, T).obj z)) ((B.m T s).map ((actMod T t).hom.app z))
    ((actMod T t).hom.app z) ((actMod T (s * t)).hom.app z)
    ((actMod T s).hom.app ((A.m T t).obj z))
    (intrinsicConeActionCompareAt ca T t z) (intrinsicConeActionCompareAt ca T (s * t) z)
    (intrinsicConeActionCompareAt ca T s ((A.m T t).obj z))
    (intrinsicConeActionCompareAt cb T t (atTest(φ, T).obj z))
    (intrinsicConeActionCompareAt cb T (s * t) (atTest(φ, T).obj z))
    (intrinsicConeActionCompareAt cb T s (atTest(φ, T).obj ((A.m T t).obj z)))
    (intrinsicConeActionCompareAt cb T s ((B.m T t).obj (atTest(φ, T).obj z)))
    ?_ (compareAt_mul bc A B a b LP LQ ca cb ma mb M φ τ T s t z) ?_ ?_ ?_
  · have h := compareAt_map cb s (w := atTest(φ, T).obj ((A.m T t).obj z))
      (w' := (B.m T t).obj (atTest(φ, T).obj z)) ((actMod T t).hom.app z)
    dsimp only at h
    with_reducible exact h
  · have h := hInt.compare T t z
    dsimp only at h
    with_reducible exact h
  · have h := hInt.compare T (s * t) z
    dsimp only at h
    with_reducible exact h
  · have h := hInt.compare T s ((A.m T t).obj z)
    dsimp only at h
    with_reducible exact h

end HodgeAtoms.Stack

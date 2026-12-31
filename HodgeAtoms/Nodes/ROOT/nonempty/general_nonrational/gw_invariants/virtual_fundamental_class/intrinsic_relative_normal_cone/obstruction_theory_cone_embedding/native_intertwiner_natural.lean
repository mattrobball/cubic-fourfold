module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwines
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.fiber_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.compare_points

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
theorem nativeLift_intertwiner_natural {Base : Scheme.{0}}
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
      ∀ (cb : IntrinsicConeActionComparisonMaps B LQ bc b),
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
    (∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (s : Γ(T, ⊤))
    (z : fibre(N, T)),
    let u₁ := (N.toSchPseudofunctor.map f.op.toLoc).toFunctor
    let u₂ := (V.toSchPseudofunctor.map f.op.toLoc).toFunctor
    let φf := (φ.naturality f.op.toLoc).hom.toNatTrans
    (actMod T' (f.appTop s)).hom.app (u₁.obj z) ≫
      (B.m T' (f.appTop s)).map (φf.app z) ≫
      pullScalar(B, πV, p, f, s, atTest(φ, T).obj z) =
    atTest(φ, T').map (pullScalar(A, πN, p, f, s, z)) ≫
      φf.app ((A.m T s).obj z) ≫ u₂.map ((actMod T s).hom.app z)) := by
  intro _ P Q a b LP LQ ca cb M K φ τ actMod hInt T T' f s z
  obtain ⟨g, hg₁, hg₂⟩ := compareAt_source_natural ca f s z
  obtain ⟨k, hk₁, hk₂⟩ := compareAt_target_natural cb φ f s z
  refine fiberIntertwiner_natural LP LQ M K φ τ f (z := z) (z₁ := (A.m T s).obj z)
    (z₁' := (A.m T' (f.appTop s)).obj ((N.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z)) (pullScalar(A, πN, p, f, s, z))
    (y₁ := (B.m T s).obj (atTest(φ, T).obj z))
    (y₁' := (B.m T' (f.appTop s)).obj (atTest(φ, T').obj ((N.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z)))
    ((B.m T' (f.appTop s)).map ((φ.naturality f.op.toLoc).hom.toNatTrans.app z) ≫
      pullScalar(B, πV, p, f, s, atTest(φ, T).obj z))
    ((actMod T s).hom.app z) ((actMod T' (f.appTop s)).hom.app ((N.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z))
    (intrinsicConeActionCompareAt ca T s z)
    (intrinsicConeActionCompareAt ca T' (f.appTop s) ((N.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z))
    (intrinsicConeActionCompareAt cb T s (atTest(φ, T).obj z))
    (intrinsicConeActionCompareAt cb T' (f.appTop s) (atTest(φ, T').obj ((N.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z)))
    ⟨g, hg₁, hg₂⟩ ⟨k, hk₁, hk₂⟩ (hInt.compare T s z) ?_
  have h := hInt.compare T' (f.appTop s)
    ((N.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z)
  dsimp only at h
  with_reducible exact h

end HodgeAtoms.Stack

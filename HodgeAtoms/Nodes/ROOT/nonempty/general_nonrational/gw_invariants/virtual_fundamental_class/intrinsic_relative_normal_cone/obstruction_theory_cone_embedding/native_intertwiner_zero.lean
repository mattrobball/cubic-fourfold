module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwines
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.fiber_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.compare_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.folded_clause_defs.api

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
theorem nativeLift_intertwiner_zero {Base : Scheme.{0}}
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
      intrinsicConeScalarUnitZeroComparison ca →
      ∀ (cb : IntrinsicConeActionComparisonMaps B LQ bc b),
      intrinsicConeScalarUnitZeroComparison cb →
      ∀ (M : PicardStackMorphism P Q
        (fun z => LP.monoidal z.as.unop) (fun z => LQ.monoidal z.as.unop)
        (fun z => LP.symmetric z.as.unop) (fun z => LQ.symmetric z.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f)),
      ∀ K : PicardStackScalarCompatibility LP LQ M,
      ∀ φ : N.toSchPseudofunctor ⟶ V.toSchPseudofunctor,
      ∀ τ : Pseudofunctor.CoGrothendieck.map φ ⋙ b.functor ≅
        a.functor ⋙ Pseudofunctor.CoGrothendieck.map (totalStackMorphism M.toStrongTrans),
  let f := map (totalStackMorphism M.toStrongTrans)
  ∀ hproj : f ⋙ map (totalStackProj Q) = map (totalStackProj P),
  ∀ (θ : map (φ ≫ πV) ⋙ bc ≅ map πN ⋙ bc)
    (ζ : map (A.zeroSection ≫ φ) ⋙ b.functor ≅ map B.zeroSection ⋙ b.functor),
  θ = (
    Functor.isoWhiskerRight (mapCompIso φ πV) bc ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (map φ) cb.projection ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight τ (map (totalStackProj Q)) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft a.functor (eqToIso hproj) ≪≫ ca.projection.symm) →
  ζ = (
    Functor.isoWhiskerRight (mapCompIso A.zeroSection φ) b.functor ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (map A.zeroSection) τ ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ca.zero f ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft bc ((mapCompIso (scalarZeroSection LP) (totalStackMorphism M.toStrongTrans)).symm ≪≫
      coGrothendieckMapIso (totalStackZeroComparison LP LQ M K).1) ≪≫ cb.zero.symm) →
  ∀ (overX : φ ≫ πV ≅ πN) (zeroMod : A.zeroSection ≫ φ ≅ B.zeroSection),
    (∀ x, bc.map (totalModificationComponent overX x).hom = θ.hom.app x) →
    (∀ x, b.functor.map (totalModificationComponent zeroMod x).hom = ζ.hom.app x) →
  ∀ actMod : (∀ (T : Scheme.{0}) (s : Γ(T, ⊤)),
    A.m T s ⋙ atTest(φ, T) ≅ atTest(φ, T) ⋙ B.m T s),
    nativeLiftIntertwines bc A B a b LP LQ ca cb M K φ τ actMod →
    (∀ (T : Scheme.{0}) (z : fibre(N, T)),
    atTest(φ, T).map ((A.zeroIso T).hom.app z) ≫
      (zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(πN, T).obj z) =
    (actMod T 0).hom.app z ≫ (B.zeroIso T).hom.app (atTest(φ, T).obj z) ≫
      atTest(B.zeroSection, T).map ((overX.hom.as.app ⟨op T⟩).toNatTrans.app z)) := by
  intro _ P Q a b LP LQ ca ua cb ub M K φ τ _ hproj θ ζ hθ hζ overX zeroMod hθm hζm actMod hInt T z
  obtain ⟨eu, hu₁, hu₂⟩ := compareAt_zero ca ua T z
  obtain ⟨ev, hv₁, hv₂⟩ := compareAt_zero cb ub T (atTest(φ, T).obj z)
  refine fiberIntertwiner_zero LP LQ M K φ τ ca.projection cb.projection ca.zero cb.zero hproj
    θ ζ hθ hζ overX zeroMod hθm hζm (z := z) (z₁ := (A.m T 0).obj z) ((A.zeroIso T).hom.app z)
    (y₁ := (B.m T 0).obj (atTest(φ, T).obj z)) ((actMod T 0).hom.app z)
    ((B.zeroIso T).hom.app (atTest(φ, T).obj z))
    (intrinsicConeActionCompareAt ca T 0 z)
    (intrinsicConeActionCompareAt cb T 0 (atTest(φ, T).obj z))
    (HodgeAtoms.sectionSigma_apply false _) (HodgeAtoms.sectionSigma_apply false _)
    ((HodgeAtoms.scalarZeta_apply LP _).trans (coGrothendieckMapIso_hom_app _ _).symm)
    ((HodgeAtoms.scalarZeta_apply LQ _).trans (coGrothendieckMapIso_hom_app _ _).symm)
    (hInt.compare T 0 z) ⟨eu, ?_, ?_⟩ ⟨ev, ?_, ?_⟩
  · with_reducible exact hu₁
  · with_reducible exact hu₂
  · with_reducible exact hv₁
  · with_reducible exact hv₂

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor
set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  (show IsDeligneMumford (schemeStack T) from
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T))
set_option quotPrecheck false in
local notation "EtaleRing" T:max => ringCatSheaf (structureSheafCommRing (Rep T))
set_option quotPrecheck false in
local notation "EtaleStructureMap" i:max =>
  (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)).structureMap

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding characterization of `realizesAffineObstruction`. -/
theorem realizesAffineObstruction_iff {U U' : Scheme.{u}} [IsAffine U] {S : StackInGroupoids.{u}}
    (q : Rep U ⟶ S.toSchPseudofunctor) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation (X := schemeStack U) (S := S) q)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing U))]
    (i : U ⟶ U') (hi : IsSquareZeroThickening i) (q' : Rep U' ⟶ S.toSchPseudofunctor)
    (γ : AffineExtensionComparison (U := U) (U' := U') (S := S) i q' q)
    {J_et : SheafOfModules.{u + 1} (EtaleRing U)}
    (eJ : cotangentKernelInQuotientRing.{u + 1} (EtaleStructureMap i) ≅ J_et)
    (ξ : RelativeDmCotangentPresentation.cotangentObject (X := schemeStack U)
      (SchemeDM U) hS A ⟶
      ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (EtaleRing U)) 0).obj J_et)⟦(1 : ℤ)⟧) :
    @realizesAffineObstruction U U' _ S q hS A _ i hi q' γ J_et eJ ξ ↔
      ∃ (e : RelativeDmCotangentPresentation.cotangentObject (X := schemeStack U)
            (SchemeDM U) hS A ≅
          (squareZeroTestCotangentPullback (SchemeDM U).isAlgebraicStack hS q (𝟙 _)
            A (RelativeDmCotangentPresentation.ofSmoothAtlas (SchemeDM U) hS A.base)).1),
        e.hom ≫ (squareZeroTestCotangentPullback (SchemeDM U).isAlgebraicStack hS q (𝟙 _)
            A (RelativeDmCotangentPresentation.ofSmoothAtlas (SchemeDM U) hS A.base)).2 =
          (dmDerivedPullbackIdentityIso (schemeStack U) (SchemeDM U)).inv.app
              (RelativeDmCotangentPresentation.cotangentObject (X := schemeStack U)
                (SchemeDM U) hS A) ≫
            (RelativeDmCotangentDescent (X := schemeStack U) (S := S)
              (X' := schemeStack U) (S' := S) (SchemeDM U) (SchemeDM U) hS hS q
              ((𝟙 _) ≫ q) (𝟙 _) (𝟙 _)
              (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) ((𝟙 _) ≫ q)).symm
              A (RelativeDmCotangentPresentation.ofSmoothAtlas (SchemeDM U) hS
                A.base)).val ∧
        ∃ D : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack U')
            (schemeStackMap i),
          e.hom ≫ squareZeroObstructionClass (SchemeDM U).isAlgebraicStack hS i hi q (𝟙 _)
              q' (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫ γ.symmIso)
              A (RelativeDmCotangentPresentation.ofSmoothAtlas (SchemeDM U) hS A.base) D ≫
            (CategoryTheory.shiftFunctor _ (1 : ℤ)).map
              ((DerivedCategory.singleFunctor _ 0).map eJ.hom) = ξ := by
  rfl

/-- Unfolding characterization of `realizesAllAffineObstructions`. -/
theorem realizesAllAffineObstructions_iff {U : Scheme.{u}} [IsAffine U]
    {S : StackInGroupoids.{u}}
    (q : Rep U ⟶ S.toSchPseudofunctor) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation (X := schemeStack U) (S := S) q)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing U))]
    (R : CommRingCat.{u}) (eU : U ≅ Spec R) (J : ModuleCat.{u} R) :
    realizesAllAffineObstructions (U := U) (S := S) q hS A R eU J ↔
      ∀ ξ : RelativeDmCotangentPresentation.cotangentObject (X := schemeStack U)
            (SchemeDM U) hS A ⟶
          ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (EtaleRing U)) 0).obj
            ((SheafOfModules.restrictScalars (structureSheafComparison
              (schemeStack U)).hom).obj ((etaleAssociatedModuleFunctor R U eU).obj J)))⟦(1 : ℤ)⟧,
        ∃ (V : Scheme.{u}) (_ : IsAffine V) (j : U ⟶ V)
          (hj : IsSquareZeroThickening j) (qV : Rep V ⟶ S.toSchPseudofunctor)
          (γ : AffineExtensionComparison (U := U) (U' := V) (S := S) j qV q)
          (eJ : cotangentKernelInQuotientRing.{u + 1} (EtaleStructureMap j) ≅
            (SheafOfModules.restrictScalars (structureSheafComparison
              (schemeStack U)).hom).obj ((etaleAssociatedModuleFunctor R U eU).obj J)),
          @realizesAffineObstruction U V _ S q hS A _ j hj qV γ
            ((SheafOfModules.restrictScalars (structureSheafComparison
              (schemeStack U)).hom).obj ((etaleAssociatedModuleFunctor R U eU).obj J)) eJ ξ := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding characterization of `splitAffineObstructionZero`. -/
theorem splitAffineObstructionZero_iff {U : Scheme.{u}} [IsAffine U] {S : StackInGroupoids.{u}}
    (R : CommRingCat.{u}) (eU : U ≅ Spec R) (J : ModuleCat.{u} R)
    (q : Rep U ⟶ S.toSchPseudofunctor) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation (X := schemeStack U) (S := S) q)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing U))] :
    letI : Module (MulOpposite R) J :=
      Module.compHom J (RingEquiv.toOpposite R).symm.toRingHom
    letI : IsCentralScalar R J := ⟨fun _ _ => rfl⟩
    splitAffineObstructionZero (U := U) (S := S) R eU J q hS A ↔
      ∃ (hi : IsSquareZeroThickening (eU.hom ≫
            Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom)))
        (γ : AffineExtensionComparison
            (U := U) (U' := Spec (CommRingCat.of (TrivSqZeroExt R J))) (S := S)
            (eU.hom ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom))
            (schemeStackMap (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R J)) ≫ eU.inv) ≫ q)
            q)
        (eJ : cotangentKernelInQuotientRing.{u + 1}
            (EtaleStructureMap (eU.hom ≫
              Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom))) ≅
          (SheafOfModules.restrictScalars (structureSheafComparison
            (schemeStack U)).hom).obj ((etaleAssociatedModuleFunctor R U eU).obj J)),
        @realizesAffineObstruction U (Spec (CommRingCat.of (TrivSqZeroExt R J))) _ S q hS A _
            (eU.hom ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom)) hi
            (schemeStackMap (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R J)) ≫ eU.inv) ≫ q)
            γ ((SheafOfModules.restrictScalars (structureSheafComparison
              (schemeStack U)).hom).obj ((etaleAssociatedModuleFunctor R U eU).obj J)) eJ 0 ∧
          hasAffineRetractionLift
            (U := U) (U' := Spec (CommRingCat.of (TrivSqZeroExt R J))) (S := S)
            (eU.hom ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom))
            q (schemeStackMap (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R J)) ≫ eU.inv) ≫ q)
            γ (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R J)) ≫ eU.inv) := by
  rfl

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu_comm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeDmCotangentModulePullback_reflectsAcyclic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry HomologicalComplex Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

set_option hygiene false in
set_option quotPrecheck false in
/-- The structure ring of the total small étale site of the Čech presentation of an atlas. -/
local notation "CechRing" X:max hX:max a:max =>
  ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        (𝟙 (StackInGroupoids.toSchPseudofunctor X)) (SmoothAtlas.map a))
      (fun n => (relativeCechAlgebraicSpaceModels (IsDeligneMumford.isAlgebraicStack hX)
        (𝟙 (StackInGroupoids.toSchPseudofunctor X)) (stackIdentity_isRepresentable X) a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels (IsDeligneMumford.isAlgebraicStack hX)
        (𝟙 (StackInGroupoids.toSchPseudofunctor X)) (stackIdentity_isRepresentable X) a n).1.2)))

/-- The degreewise module pullback along the augmentation of the Cech
presentation reflects quasi-isomorphisms between complexes with flat terms. -/
@[blueprint "relative_dm_cotangent_module_pullback_conservative"]
theorem relativeDmCotangentModulePullback_reflectsQuasiIso
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (a : SmoothAtlas X.toSchPseudofunctor) :
    letI : (Sheaf.modulePullback _ _
        (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) a hX)).Additive :=
      (CategoryTheory.Sheaf.flatKFlatCochainPullbackMuCommAdditiveAux _ _
        (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) a hX))
    ∀ (P Q : CochainComplex (SheafOfModules.{u + 1} (EtaleRing X)) ℤ),
      (∀ i, Flat.{u + 1} (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)) (P.X i)) →
      (∀ i, Flat.{u + 1} (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)) (Q.X i)) →
      ∀ (f : P ⟶ Q),
        QuasiIso (((Sheaf.modulePullback _ _
          (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
            (stackIdentity_isRepresentable X) a hX)).mapHomologicalComplex (ComplexShape.up ℤ)).map f) →
          QuasiIso f := by
  intro P Q hPflat hQflat f hf
  let φA := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) a hX
  have hAdd : (Sheaf.modulePullback (R := structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)) _ φA).Additive :=
    CategoryTheory.Sheaf.flatKFlatCochainPullbackMuCommAdditiveAux _ _ φA
  letI := hAdd
  have hCone_flat : ∀ k, Flat.{u + 1}
      (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))
      ((CochainComplex.mappingCone f).X k) := by
    have flat_of_iso : ∀ {F G : SheafOfModules.{u + 1} (EtaleRing X)}, (F ≅ G) →
        Flat.{u + 1} (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)) F →
        Flat.{u + 1} (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)) G :=
      fun e hF => (exactFunctor _ _).prop_of_iso
        ((MonoidalCategory.tensoringLeft (SheafOfModules.{u + 1} (EtaleRing X))).mapIso e) hF
    have flat_biprod : ∀ {F G : SheafOfModules.{u + 1} (EtaleRing X)},
        Flat.{u + 1} (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)) F →
        Flat.{u + 1} (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)) G →
        Flat.{u + 1} (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)) (F ⊞ G) := by
      intro F G hF hG
      let H₁ : SheafOfModules.{u + 1} (EtaleRing X) ⥤ SheafOfModules.{u + 1} (EtaleRing X) :=
        tensorLeft F
      let H₂ : SheafOfModules.{u + 1} (EtaleRing X) ⥤ SheafOfModules.{u + 1} (EtaleRing X) :=
        tensorLeft G
      have : HasBinaryBiproducts
          (SheafOfModules.{u + 1} (EtaleRing X) ⥤ SheafOfModules.{u + 1} (EtaleRing X)) :=
        HasBinaryBiproducts.of_hasBinaryProducts
      have : PreservesBinaryBiproducts (curriedTensor (SheafOfModules.{u + 1} (EtaleRing X))) :=
        preservesBinaryBiproducts_of_preservesBiproducts _
      have e : tensorLeft (F ⊞ G) ≅ H₁ ⊞ H₂ :=
        (curriedTensor (SheafOfModules.{u + 1} (EtaleRing X))).mapBiprod F G
      have eL : (pair H₁ H₂).flip ⋙ (evaluation _ _).obj ⟨WalkingPair.left⟩ ≅ H₁ :=
        flipCompEvaluation _ _
      have eR : (pair H₁ H₂).flip ⋙ (evaluation _ _).obj ⟨WalkingPair.right⟩ ≅ H₂ :=
        flipCompEvaluation _ _
      have hF₁ : PreservesFiniteLimits H₁ := hF.1
      have hF₂ : PreservesFiniteColimits H₁ := hF.2
      have hG₁ : PreservesFiniteLimits H₂ := hG.1
      have hG₂ : PreservesFiniteColimits H₂ := hG.2
      refine ⟨?_, ?_⟩
      · have : PreservesFiniteLimits (pair H₁ H₂).flip :=
          preservesFiniteLimits_of_evaluation _ (fun k => by
            rcases k with ⟨_ | _⟩
            · exact preservesFiniteLimits_of_natIso eL.symm
            · exact preservesFiniteLimits_of_natIso eR.symm)
        exact preservesFiniteLimits_of_natIso
          (e ≪≫ biprod.isoProd H₁ H₂ ≪≫ limitIsoFlipCompLim (pair H₁ H₂)).symm
      · have : PreservesFiniteColimits (pair H₁ H₂).flip :=
          preservesFiniteColimits_of_evaluation _ (fun k => by
            rcases k with ⟨_ | _⟩
            · exact preservesFiniteColimits_of_natIso eL.symm
            · exact preservesFiniteColimits_of_natIso eR.symm)
        exact preservesFiniteColimits_of_natIso
          (e ≪≫ biprod.isoCoprod H₁ H₂ ≪≫ colimitIsoFlipCompColim (pair H₁ H₂)).symm
    intro k
    exact flat_of_iso (homotopyCofiber.XIsoBiprod f k (k + 1) rfl).symm
      (flat_biprod (hPflat (k + 1)) (hQflat k))
  have hCone_pullback_acyc :
      (((Sheaf.modulePullback (R := structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)) _ φA).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (CochainComplex.mappingCone f)).Acyclic := by
    have e : ((Sheaf.modulePullback (R := structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)) _ φA).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (CochainComplex.mappingCone f) ≅
        CochainComplex.mappingCone
          (((Sheaf.modulePullback (R := structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)) _ φA).mapHomologicalComplex (ComplexShape.up ℤ)).map f) :=
      CochainComplex.mappingCone.mapHomologicalComplexIso (H := Sheaf.modulePullback (R := structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)) _ φA) f
    exact fun i => HomologicalComplex.ExactAt.of_iso
      ((CochainComplex.quasiIso_iff_acyclic_mappingCone
        (((Sheaf.modulePullback (R := structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)) _ φA).mapHomologicalComplex (ComplexShape.up ℤ)).map f)).1 hf i) e.symm
  exact (CochainComplex.quasiIso_iff_acyclic_mappingCone f).2
    (relativeDmCotangentModulePullback_reflectsAcyclic hX a (CochainComplex.mappingCone f)
      hCone_flat hCone_pullback_acyc)

end HodgeAtoms.Stack

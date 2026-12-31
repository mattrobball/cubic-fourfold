module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_locally_perfect
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.slice_restriction_quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.presented_modules_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_dual_tensor_dual_locally_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
import StacksFrontier.AlgebraicGeometry.HigherDirectImage.Basic
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.affine_etale_slice_homology_qcoh

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard

/-- On a Deligne--Mumford stack `X`, the homology sheaves of a cochain complex of
quasi-coherent modules over the structure sheaf on the small étale site are
quasi-coherent. -/
theorem dmEtaleHomology_isQuasicoherent (X : StackInGroupoids.{u})
    (hX : IsDeligneMumford X)
    (K : CochainComplex (SheafOfModules.{u + 1}
      (structureSheaf X.toSchPseudofunctor)) ℤ)
    (hK : ∀ i, (K.X i).IsQuasicoherent) (n : ℤ) :
    (K.homology n).IsQuasicoherent := by
  obtain ⟨I, U, hcov, hU⟩ := dmAffineEtale_coversTop X hX
  have hpres : ∀ i, Nonempty (((K.homology n).over (U i)).Presentation) := by
    intro i
    haveI : ∀ V : Over (U i), HasSheafify
        (((etaleTopology X.toSchPseudofunctor).over (U i)).over V) AddCommGrpCat.{u + 1} :=
      fun V => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
    let Fover := SheafOfModules.overFunctor.{u + 1}
      (structureSheaf X.toSchPseudofunctor) (U i)
    let Sm := Fover.mapHomologicalComplex (ComplexShape.up ℤ)
    have hExact := sliceModuleRestriction_exact
      (structureSheaf X.toSchPseudofunctor) (U i)
    haveI : Limits.PreservesFiniteLimits Fover := hExact.1.1
    haveI : Limits.PreservesFiniteColimits Fover := hExact.1.2
    haveI : Fover.PreservesHomology :=
      CategoryTheory.Functor.preservesHomologyOfExact Fover
    have hSliceK : ∀ j, ((Sm.obj K).X j).IsQuasicoherent := by
      intro j
      exact sliceRestriction_isQuasicoherent (K.X j) (hK j) (U i)
    have hHomSlice : ((Sm.obj K).homology n).IsQuasicoherent :=
      affineEtaleSlice_homology_qcoh X hX (U i) (hU i) (Sm.obj K) hSliceK n
    obtain ⟨presSlice⟩ :=
      affineSlice_qcoh_presentation X hX (U i) (hU i) ((Sm.obj K).homology n) hHomSlice
    have hisoOver : Fover.obj (K.homology n) ≅ (Sm.obj K).homology n :=
      ((K.sc n).mapHomologyIso Fover).symm
    exact ⟨presSlice.ofIsIso hisoOver.symm.hom⟩
  haveI : ∀ V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, HasSheafify
      ((etaleTopology X.toSchPseudofunctor).over V) AddCommGrpCat.{u + 1} :=
    fun V => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  let q : SheafOfModules.QuasicoherentData.{u + 1, u + 1, u + 1, u + 1} (K.homology n) :=
    { I := I
      X := U
      coversTop := hcov
      presentation := fun i => (hpres i).some }
  exact q.isQuasicoherent

/-- The internal-Hom dual of an étale-locally perfect object of `D_qc(X)`, transported back
along the equivalence of derived module categories, has quasi-coherent cohomology sheaves. -/
@[blueprint "etale_perfect_dual_tensor_dual_qc"]
theorem etalePerfectDualTensorDualQc
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (P : (qcDerivedSubcategory X.toSchPseudofunctor).FullSubcategory)
    (hP : etaleLocallyPerfect X.toSchPseudofunctor P) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let A := SheafOfModules.{u + 1} (ringCatSheaf R)
    letI := derivedSheafLocallySmall (ringCatSheaf R)
    letI : HasDerivedCategory.{u + 1} A :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard A))
    letI := derived_monoidal_structure R
    letI := derivedSheafMonoidalClosedData R
    let e := etaleDerivedModuleEquivalence X hX
    let Y := e.functor.obj P.obj
    let D := ((CategoryTheory.MonoidalClosed.internalHom.flip).obj (𝟙_ _)).obj (op Y)
    qcDerivedSubcategory X.toSchPseudofunctor (e.inverse.obj D) := by
  classical
  let R := structureSheafCommRing X.toSchPseudofunctor
  let A := SheafOfModules.{u + 1} (ringCatSheaf R)
  letI := derivedSheafLocallySmall (ringCatSheaf R)
  letI hsmallA : HasDerivedCategory.{u + 1} A :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard A))
  letI := derived_monoidal_structure R
  letI := derivedSheafMonoidalClosedData R
  let e := etaleDerivedModuleEquivalence X hX
  let Y := e.functor.obj P.obj
  let D := ((CategoryTheory.MonoidalClosed.internalHom.flip).obj (𝟙_ _)).obj (op Y)
  show ∀ n : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) n).obj
    (e.inverse.obj D)).IsQuasicoherent
  intro n
  obtain ⟨I, U, hcov, hU⟩ := etalePerfectDualTensorDualChartModel X hX P hP
  have hpres : ∀ i, Nonempty ((((DerivedCategory.homologyFunctor
        (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) n).obj
      (e.inverse.obj D))).over (U i)).Presentation := by
    intro i
    obtain ⟨haff, a, b, G, hbnd, hflf, hisoG0⟩ := hU i
    obtain ⟨hisoG⟩ := hisoG0
    haveI : ∀ V : Over (U i), HasSheafify
        (((etaleTopology X.toSchPseudofunctor).over (U i)).over V) AddCommGrpCat.{u + 1} :=
      fun V => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
    haveI : Limits.HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
      etaleSite_hasPullbacks X.toSchPseudofunctor
    haveI : Limits.HasBinaryProducts (Over (U i)) :=
      CategoryTheory.Over.ConstructProducts.over_binaryProduct_of_pullback
    have hGqc : ∀ j, (G.X j).IsQuasicoherent := by
      intro j
      by_cases hj : (j < a ∨ b < j)
      · exact Stacks.AlgebraicGeometry.HigherDirectImage.isQuasicoherent_of_isZero
          (hbnd j hj)
      · push_neg at hj
        obtain ⟨hja, hjb⟩ := hj
        obtain ⟨hLoc, _hPres⟩ := hflf j hja hjb
        haveI : (G.X j).IsLocallyFree := hLoc
        exact SheafOfModules.instIsQuasicoherentOfIsLocallyFree (G.X j)
    have hHomGqc : (G.homology n).IsQuasicoherent :=
      affineEtaleSlice_homology_qcoh X hX (U i) haff G hGqc n
    obtain ⟨presG⟩ :=
      affineSlice_qcoh_presentation X hX (U i) haff (G.homology n) hHomGqc
    let Fover := SheafOfModules.overFunctor.{u + 1}
      (structureSheaf X.toSchPseudofunctor) (U i)
    let Sm := Fover.mapHomologicalComplex (ComplexShape.up ℤ)
    let QS0 := DerivedCategory.Q
      (C := SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    let QSi := DerivedCategory.Q
      (C := SheafOfModules.{u + 1} ((structureSheaf X.toSchPseudofunctor).over (U i)))
    let LS := Localization.lift (Sm ⋙ QSi)
      (sliceRestriction_inverts_quasiIso X.toSchPseudofunctor (U i)) QS0
    have hExact := sliceModuleRestriction_exact
      (structureSheaf X.toSchPseudofunctor) (U i)
    haveI : Limits.PreservesFiniteLimits Fover := hExact.1.1
    haveI : Limits.PreservesFiniteColimits Fover := hExact.1.2
    haveI : Fover.PreservesHomology :=
      CategoryTheory.Functor.preservesHomologyOfExact Fover
    haveI : Localization.Lifting QS0
        (HomologicalComplex.quasiIso
          (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
            (ComplexShape.up ℤ)) (Sm ⋙ QSi) LS :=
      CategoryTheory.Localization.liftingLift _ _ _
    let K := QS0.objPreimage (e.inverse.obj D)
    have hK : QS0.obj K ≅ e.inverse.obj D := DerivedCategory.Q.objObjPreimageIso _
    have hisoOver : Fover.obj ((DerivedCategory.homologyFunctor
          (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) n).obj
        (e.inverse.obj D)) ≅ G.homology n := by
      calc Fover.obj ((DerivedCategory.homologyFunctor
              (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) n).obj
            (e.inverse.obj D))
          ≅ Fover.obj ((DerivedCategory.homologyFunctor
              (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) n).obj
            (QS0.obj K)) :=
            Fover.mapIso ((DerivedCategory.homologyFunctor _ n).mapIso hK.symm)
        _ ≅ Fover.obj (K.homology n) :=
            Fover.mapIso ((DerivedCategory.homologyFunctorFactors _ n).app K)
        _ ≅ (Sm.obj K).homology n := ((K.sc n).mapHomologyIso Fover).symm
        _ ≅ (DerivedCategory.homologyFunctor
              (SheafOfModules.{u + 1}
                ((structureSheaf X.toSchPseudofunctor).over (U i))) n).obj
            (QSi.obj (Sm.obj K)) :=
            ((DerivedCategory.homologyFunctorFactors _ n).app (Sm.obj K)).symm
        _ ≅ (DerivedCategory.homologyFunctor
              (SheafOfModules.{u + 1}
                ((structureSheaf X.toSchPseudofunctor).over (U i))) n).obj
            (LS.obj (QS0.obj K)) :=
            (DerivedCategory.homologyFunctor _ n).mapIso
              ((Localization.Lifting.iso QS0
                (HomologicalComplex.quasiIso
                  (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
                    (ComplexShape.up ℤ)) (Sm ⋙ QSi) LS).app K).symm
        _ ≅ (DerivedCategory.homologyFunctor
              (SheafOfModules.{u + 1}
                ((structureSheaf X.toSchPseudofunctor).over (U i))) n).obj
            (LS.obj (e.inverse.obj D)) :=
            (DerivedCategory.homologyFunctor _ n).mapIso (LS.mapIso hK)
        _ ≅ (DerivedCategory.homologyFunctor
              (SheafOfModules.{u + 1}
                ((structureSheaf X.toSchPseudofunctor).over (U i))) n).obj
            (QSi.obj G) :=
            (DerivedCategory.homologyFunctor _ n).mapIso hisoG
        _ ≅ G.homology n :=
            (DerivedCategory.homologyFunctorFactors _ n).app G
    exact ⟨presG.ofIsIso hisoOver.symm.hom⟩
  haveI : ∀ V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, HasSheafify
      ((etaleTopology X.toSchPseudofunctor).over V) AddCommGrpCat.{u + 1} :=
    fun V => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  let q : SheafOfModules.QuasicoherentData.{u + 2, u + 1, u + 1, u + 1}
      ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) n).obj
        (e.inverse.obj D)) :=
    { I := I
      X := U
      coversTop := hcov
      presentation := fun i => (hpres i).some }
  exact q.isQuasicoherent

end HodgeAtoms.Stack

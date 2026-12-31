module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_locally_perfect
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPullbackFinitePresentation
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentRestrictScalars
import StacksFrontier.AlgebraicGeometry.FormalGeometry.DerivedCompletionRinged.RestrictScalars

@[expose] public noncomputable section

open CategoryTheory Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The object transported along the equivalence of derived module categories, applied to an
étale-locally perfect object of `D_qc(X)`, is represented on each chart of an étale cover by a
bounded complex of finite locally free modules on the slice; the derived restriction to the
slice along the commutative structure sheaf inverts quasi-isomorphisms. -/
@[blueprint "etale_perfect_dual_tensor_transport_charts"]
theorem etalePerfectDualTensor_transport_charts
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
    let e := etaleDerivedModuleEquivalence X hX
    let Y := e.functor.obj P.obj
    ∃ (I : Type (u + 2)) (U : I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (hInv : ∀ i, (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (ringCatSheaf R))
          (ComplexShape.up ℤ)).IsInvertedBy
        (((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) (U i)).mapHomologicalComplex
          (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q)),
      (etaleTopology X.toSchPseudofunctor).CoversTop U ∧
      ∀ i, ∃ (a b : ℤ)
        (E : CochainComplex (SheafOfModules.{u + 1} ((ringCatSheaf R).over (U i))) ℤ),
        (∀ n : ℤ, (n < a ∨ b < n) → IsZero (E.X n)) ∧
        (∀ n : ℤ, a ≤ n → n ≤ b →
          SheafOfModules.isFiniteLocallyFree ((ringCatSheaf R).over (U i)) (E.X n)) ∧
        Nonempty ((Localization.lift
            (((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) (U i)).mapHomologicalComplex
              (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q)
            (hInv i)
            DerivedCategory.Q).obj Y ≅
          (DerivedCategory.Q (C := SheafOfModules.{u + 1} ((ringCatSheaf R).over (U i)))).obj E) := by
  classical
  let R := structureSheafCommRing X.toSchPseudofunctor
  let A := SheafOfModules.{u + 1} (ringCatSheaf R)
  letI := derivedSheafLocallySmall (ringCatSheaf R)
  letI : HasDerivedCategory.{u + 1} A :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard A))
  let e := etaleDerivedModuleEquivalence X hX
  let Y := e.functor.obj P.obj
  obtain ⟨I, U, hcov, hU⟩ := hP
  have hInv : ∀ i, (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (ringCatSheaf R))
      (ComplexShape.up ℤ)).IsInvertedBy
      (((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) (U i)).mapHomologicalComplex
        (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q) := by
    intro i
    let Fover := SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) (U i)
    have hF : Fover.PreservesHomology := by
      have hExact := sliceModuleRestriction_exact (ringCatSheaf R) (U i)
      letI : PreservesFiniteLimits Fover := hExact.1.1
      letI : PreservesFiniteColimits Fover := hExact.1.2
      exact Functor.preservesHomologyOfExact Fover
    intro K L f hf
    rw [Functor.comp_map, DerivedCategory.isIso_Q_map_iff_quasiIso]
    let : QuasiIso f := (HomologicalComplex.mem_quasiIso_iff f).mp hf
    let : Fover.PreservesHomology := hF
    exact inferInstance
  refine ⟨I, U, hInv, hcov, fun i => ?_⟩
  obtain ⟨-, a, b, E, hbnd, hflf, hiso⟩ := hU i
  let αi : (ringCatSheaf R).over (U i) ⟶ (structureSheaf X.toSchPseudofunctor).over (U i) :=
    ((etaleTopology X.toSchPseudofunctor).overPullback RingCat.{u + 1} (U i)).map
      (structureSheafComparison X).hom
  haveI : IsIso αi := Functor.map_isIso _ _
  let Fi := SheafOfModules.restrictScalars.{u + 1} αi
  let Ei := (Fi.mapHomologicalComplex (ComplexShape.up ℤ)).obj E
  refine ⟨a, b, Ei, ?_, ?_, ?_⟩
  · intro n hn
    show IsZero (Fi.obj (E.X n))
    exact Fi.map_isZero (hbnd n hn)
  · intro n hna hnb
    show SheafOfModules.isFiniteLocallyFree ((ringCatSheaf R).over (U i)) (Fi.obj (E.X n))
    obtain ⟨hLoc, hPres⟩ := hflf n hna hnb
    haveI : (E.X n).IsLocallyFree := hLoc
    haveI : (E.X n).IsFinitePresentation := hPres
    haveI : ∀ V : Over (U i), HasSheafify
        (((etaleTopology X.toSchPseudofunctor).over (U i)).over V) AddCommGrpCat.{u + 1} :=
      fun V => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
    obtain ⟨q, hq⟩ := SheafOfModules.IsLocallyFree.exists_isLocallyFreeData (M := E.X n)
    obtain ⟨σ, hσ⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData (E.X n)
    let q' : (Fi.obj (E.X n)).LocalGeneratorsData :=
      { I := q.I
        X := q.X
        coversTop := q.coversTop
        generators := fun j => (q.generators j).mapIso
          (SheafOfModules.restrictScalars.{u + 1}
            (Stacks.SheafOfModules.overRingHom αi (q.X j)))
          (Stacks.SheafOfModules.restrictScalarsUnitIsoOfHom
            (Stacks.SheafOfModules.overRingHom αi (q.X j))).symm (Iso.refl _) }
    let σ' : (Fi.obj (E.X n)).QuasicoherentData :=
      { I := σ.I
        X := σ.X
        coversTop := σ.coversTop
        presentation := fun j => (σ.presentation j).map
          (SheafOfModules.restrictScalars.{u + 1}
            (Stacks.SheafOfModules.overRingHom αi (σ.X j)))
          (Stacks.SheafOfModules.restrictScalarsUnitIsoOfHom
            (Stacks.SheafOfModules.overRingHom αi (σ.X j))).symm }
    refine ⟨⟨⟨q', ⟨fun j => ?_⟩⟩⟩, ⟨⟨σ', ⟨fun j => ?_⟩⟩⟩⟩
    · haveI := hq.isIso j
      show IsIso ((q.generators j).mapIso
        (SheafOfModules.restrictScalars.{u + 1}
          (Stacks.SheafOfModules.overRingHom αi (q.X j)))
        (Stacks.SheafOfModules.restrictScalarsUnitIsoOfHom
          (Stacks.SheafOfModules.overRingHom αi (q.X j))).symm (Iso.refl _)).π
      infer_instance
    · haveI := hσ.isFinite_presentation j
      constructor
      · exact ⟨by
          show Finite (((σ.presentation j).map
            (SheafOfModules.restrictScalars.{u + 1}
              (Stacks.SheafOfModules.overRingHom αi (σ.X j)))
            (Stacks.SheafOfModules.restrictScalarsUnitIsoOfHom
              (Stacks.SheafOfModules.overRingHom αi (σ.X j))).symm).generators.I)
          rw [SheafOfModules.Presentation.map_generators_I]
          infer_instance⟩
      · exact ⟨by
          show Finite (((σ.presentation j).map
            (SheafOfModules.restrictScalars.{u + 1}
              (Stacks.SheafOfModules.overRingHom αi (σ.X j)))
            (Stacks.SheafOfModules.restrictScalarsUnitIsoOfHom
              (Stacks.SheafOfModules.overRingHom αi (σ.X j))).symm).relations.I)
          rw [SheafOfModules.Presentation.map_relations_I]
          infer_instance⟩
  · obtain ⟨hisoE⟩ := hiso
    let hsmallA : HasDerivedCategory.{u + 1} A :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard A))
    let ε := Localization.uniq
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard A))
      (@DerivedCategory.Q _ _ _ hsmallA)
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    let e_std := Classical.choose (Classical.choose_spec (Classical.choose_spec
      (structureSheafDerivedModuleEquivalence X hX)))
    haveI : Limits.PreservesFiniteLimits
        (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom) :=
      Classical.choose (structureSheafDerivedModuleEquivalence X hX)
    haveI : Limits.PreservesFiniteColimits
        (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom) :=
      Classical.choose (Classical.choose_spec
        (structureSheafDerivedModuleEquivalence X hX))
    have hfun := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (structureSheafDerivedModuleEquivalence X hX)))).1
    haveI : Fi.IsEquivalence :=
      (sheafRestrictEquiv (asIso αi)).isEquivalence_functor
    let QSi := DerivedCategory.Q
      (C := SheafOfModules.{u + 1} ((structureSheaf X.toSchPseudofunctor).over (U i)))
    let QTi := DerivedCategory.Q
      (C := SheafOfModules.{u + 1} ((ringCatSheaf R).over (U i)))
    let LS := Localization.lift
      (((SheafOfModules.overFunctor.{u + 1} (structureSheaf X.toSchPseudofunctor)
          (U i)).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ QSi)
      (sliceRestriction_inverts_quasiIso X.toSchPseudofunctor (U i))
      (DerivedCategory.Q (C := SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)))
    let LA := Localization.lift
      (((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R)
          (U i)).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ QTi)
      (hInv i) (@DerivedCategory.Q _ _ _ hsmallA)
    let Φ1 := (e_std.functor ⋙ ε.functor) ⋙ LA
    let Φ2 := LS ⋙ Fi.mapDerivedCategory
    let QS0 := DerivedCategory.Q
      (C := SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    let F0m := (SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison X).hom).mapHomologicalComplex (ComplexShape.up ℤ)
    let Am := ((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R)
      (U i)).mapHomologicalComplex (ComplexShape.up ℤ))
    let Sm := ((SheafOfModules.overFunctor.{u + 1} (structureSheaf X.toSchPseudofunctor)
      (U i)).mapHomologicalComplex (ComplexShape.up ℤ))
    let Fim := Fi.mapHomologicalComplex (ComplexShape.up ℤ)
    let QstdA := @DerivedCategory.Q _ _ _ (HasDerivedCategory.standard A)
    let QsmallA := @DerivedCategory.Q _ _ _ hsmallA
    have a1 : QS0 ⋙ e_std.functor ≅ F0m ⋙ QstdA := by
      rw [hfun]
      exact @Functor.mapDerivedCategoryFactors _ _ _ (HasDerivedCategory.standard _)
        _ _ _ (HasDerivedCategory.standard _) _ _ _ _
    have a2 : QstdA ⋙ ε.functor ≅ QsmallA :=
      Localization.compUniqFunctor _ _ _
    have a3 : QsmallA ⋙ LA ≅ Am ⋙ QTi :=
      Localization.fac _ _ _
    have b1 : QS0 ⋙ LS ≅ Sm ⋙ QSi :=
      Localization.fac _ _ _
    have b2 : QSi ⋙ Fi.mapDerivedCategory ≅ Fim ⋙ QTi :=
      Fi.mapDerivedCategoryFactors
    have c1 : F0m ⋙ Am ≅ Sm ⋙ Fim :=
      (Functor.mapHomologicalComplexCompIso
        (eqToIso (Stacks.AlgebraicGeometry.RingedSite.restrictScalars_comp_overFunctor
          (structureSheafComparison X).hom (U i))) _).trans
        (Functor.mapHomologicalComplexCompIso (Iso.refl _) _).symm
    have hcompLeft : QS0 ⋙ Φ1 ≅ Sm ⋙ Fim ⋙ QTi :=
      (Functor.associator QS0 (e_std.functor ⋙ ε.functor) LA).symm ≪≫
        Functor.isoWhiskerRight ((Functor.associator QS0 e_std.functor ε.functor).symm ≪≫
          Functor.isoWhiskerRight a1 ε.functor) LA ≪≫
        Functor.isoWhiskerRight ((Functor.associator F0m QstdA ε.functor).symm ≪≫
          Functor.isoWhiskerLeft F0m a2) LA ≪≫
        ((Functor.associator F0m QsmallA LA).symm ≪≫ Functor.isoWhiskerLeft F0m a3) ≪≫
        (Functor.associator F0m Am QTi).symm ≪≫ Functor.isoWhiskerRight c1 QTi ≪≫
        Functor.associator Sm Fim QTi
    have hcompRight : QS0 ⋙ Φ2 ≅ Sm ⋙ Fim ⋙ QTi :=
      (Functor.associator QS0 LS Fi.mapDerivedCategory).symm ≪≫
        Functor.isoWhiskerRight b1 Fi.mapDerivedCategory ≪≫
        Functor.associator Sm QSi Fi.mapDerivedCategory ≪≫
        Functor.isoWhiskerLeft Sm b2
    have Φiso : Φ1 ≅ Φ2 :=
      (Localization.fullyFaithfulWhiskeringLeft QS0
        (HomologicalComplex.quasiIso
          (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
            (ComplexShape.up ℤ))
        (DerivedCategory (SheafOfModules.{u + 1} ((ringCatSheaf R).over (U i))))).preimageIso
        (hcompLeft ≪≫ hcompRight.symm)
    exact ⟨(Φiso.app P.obj) ≪≫ (Fi.mapDerivedCategory.mapIso hisoE) ≪≫
      (Fi.mapDerivedCategoryFactors.app E)⟩

end HodgeAtoms.Stack

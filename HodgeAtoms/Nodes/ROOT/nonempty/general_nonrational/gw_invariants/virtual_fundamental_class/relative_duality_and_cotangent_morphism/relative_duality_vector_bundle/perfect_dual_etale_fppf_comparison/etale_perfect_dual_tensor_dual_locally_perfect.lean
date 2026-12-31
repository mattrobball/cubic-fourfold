module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_locally_perfect
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPullbackFinitePresentation
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentRestrictScalars
import StacksFrontier.AlgebraicGeometry.FormalGeometry.DerivedCompletionRinged.RestrictScalars
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_of_bounded_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_slice_restriction_dual_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_slice_total_left_pullback_monoidal_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_projection_ringed_morphism
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard

private theorem dualSliceComplexBoundsFlf
    (X : StackInGroupoids.{u}) (Uobj : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (a b : ℤ)
    (Ei : CochainComplex (SheafOfModules.{u + 1}
      ((ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over Uobj)) ℤ)
    (hbndEi : ∀ n : ℤ, (n < a ∨ b < n) → IsZero (Ei.X n))
    (hflfEi : ∀ n : ℤ, a ≤ n → n ≤ b →
      SheafOfModules.isFiniteLocallyFree
        ((ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over Uobj) (Ei.X n)) :
    (∀ n : ℤ, (n < -b ∨ -a < n) →
      IsZero (((sheafCochainDual ((structureSheafCommRing X.toSchPseudofunctor).over Uobj)).obj
        (op Ei)).X n)) ∧
    (∀ n : ℤ, -b ≤ n → n ≤ -a →
      SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Uobj))
        (((sheafCochainDual ((structureSheafCommRing X.toSchPseudofunctor).over Uobj)).obj
          (op Ei)).X n)) := by
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Dc := (sheafCochainDual (R.over Uobj)).obj (op Ei)
  have hihom0 : ∀ M : SheafOfModules.{u + 1} (ringCatSheaf (R.over Uobj)), IsZero M →
      ∀ N : SheafOfModules.{u + 1} (ringCatSheaf (R.over Uobj)), IsZero ((ihom M).obj N) := by
    intro M hM N
    rw [IsZero.iff_id_eq_zero]
    apply MonoidalClosed.uncurry_injective
    exact ((tensorRight _).map_isZero hM).eq_of_src _ _
  letI : MonoidalCategory (SheafOfModules.{u + 1} ((ringCatSheaf R).over Uobj)) :=
    TauCeti.SheafOfModules.monoidalCategory (R.over Uobj)
  have eD : ∀ n : ℤ, Dc.X n ≅
      ((MonoidalClosed.internalHom.flip).obj
        (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf (R.over Uobj))))).obj
        (op (Ei.X (-n) : SheafOfModules.{u + 1} (ringCatSheaf (R.over Uobj)))) :=
    fun n => CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) n
  have hbndDc : ∀ n : ℤ, (n < -b ∨ -a < n) → IsZero (Dc.X n) := by
    intro n hn
    have hEi : -n < a ∨ b < -n := by
      rcases hn with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    exact (hihom0 _ (hbndEi (-n) hEi) _).of_iso (eD n)
  have hflfDc : ∀ n : ℤ, -b ≤ n → n ≤ -a →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (R.over Uobj)) (Dc.X n) := by
    intro n hn1 hn2
    have h1 : a ≤ -n := by omega
    have h2 : -n ≤ b := by omega
    obtain ⟨hLoc, hPres⟩ := hflfEi (-n) h1 h2
    let M : SheafOfModules.{u + 1} (ringCatSheaf (R.over Uobj)) := Ei.X (-n)
    haveI : M.IsLocallyFree := hLoc
    haveI : M.IsFinitePresentation := hPres
    haveI : M.IsFiniteType :=
      @SheafOfModules.instIsFiniteTypeOfIsFinitePresentation _ _ _ _ _ _ M hPres
    haveI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
      etaleSite_hasPullbacks X.toSchPseudofunctor
    haveI : ∀ V : Over Uobj, HasSheafify
        (((etaleTopology X.toSchPseudofunctor).over Uobj).over V) AddCommGrpCat.{u + 1} :=
      fun V => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
    haveI : ∀ (V : Over Uobj) (W : Over V), HasSheafify
        ((((etaleTopology X.toSchPseudofunctor).over Uobj).over V).over W) AddCommGrpCat.{u + 1} :=
      fun V W => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
    have hihomflf := SheafOfModules.isFiniteLocallyFree_ihom_unit M
    exact (SheafOfModules.isFiniteLocallyFree _).prop_of_iso (eD n).symm hihomflf
  exact ⟨hbndDc, hflfDc⟩

private theorem flf_restrictScalars_inv_over
    (X : StackInGroupoids.{u}) (Uobj : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (β : (structureSheaf X.toSchPseudofunctor).over Uobj ⟶
      ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Uobj))
    [IsIso β]
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Uobj)))
    (hM : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Uobj)) M) :
    SheafOfModules.isFiniteLocallyFree ((structureSheaf X.toSchPseudofunctor).over Uobj)
      ((SheafOfModules.restrictScalars.{u + 1} β).obj M) := by
  obtain ⟨hLoc, hPres⟩ := hM
  haveI : M.IsLocallyFree := hLoc
  haveI : M.IsFinitePresentation := hPres
  haveI : ∀ V : Over Uobj, HasSheafify
      (((etaleTopology X.toSchPseudofunctor).over Uobj).over V) AddCommGrpCat.{u + 1} :=
    fun V => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : ∀ Xobj : Over Uobj, IsIso (Stacks.SheafOfModules.overRingHom β Xobj) :=
    fun Xobj => Functor.map_isIso _ _
  obtain ⟨q, hq⟩ := SheafOfModules.IsLocallyFree.exists_isLocallyFreeData (M := M)
  obtain ⟨σ, hσ⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData M
  let q' : ((SheafOfModules.restrictScalars.{u + 1} β).obj M).LocalGeneratorsData :=
    { I := q.I
      X := q.X
      coversTop := q.coversTop
      generators := fun j => (q.generators j).mapIso
        (SheafOfModules.restrictScalars.{u + 1}
          (Stacks.SheafOfModules.overRingHom β (q.X j)))
        (Stacks.SheafOfModules.restrictScalarsUnitIsoOfHom
          (Stacks.SheafOfModules.overRingHom β (q.X j))).symm (Iso.refl _) }
  let σ' : ((SheafOfModules.restrictScalars.{u + 1} β).obj M).QuasicoherentData :=
    { I := σ.I
      X := σ.X
      coversTop := σ.coversTop
      presentation := fun j => (σ.presentation j).map
        (SheafOfModules.restrictScalars.{u + 1}
          (Stacks.SheafOfModules.overRingHom β (σ.X j)))
        (Stacks.SheafOfModules.restrictScalarsUnitIsoOfHom
          (Stacks.SheafOfModules.overRingHom β (σ.X j))).symm }
  refine ⟨⟨⟨q', ⟨fun j => ?_⟩⟩⟩, ⟨⟨σ', ⟨fun j => ?_⟩⟩⟩⟩
  · haveI := hq.isIso j
    show IsIso ((q.generators j).mapIso
      (SheafOfModules.restrictScalars.{u + 1}
        (Stacks.SheafOfModules.overRingHom β (q.X j)))
      (Stacks.SheafOfModules.restrictScalarsUnitIsoOfHom
        (Stacks.SheafOfModules.overRingHom β (q.X j))).symm (Iso.refl _)).π
    infer_instance
  · haveI := hσ.isFinite_presentation j
    constructor
    · exact ⟨by
        show Finite (((σ.presentation j).map
          (SheafOfModules.restrictScalars.{u + 1}
            (Stacks.SheafOfModules.overRingHom β (σ.X j)))
          (Stacks.SheafOfModules.restrictScalarsUnitIsoOfHom
            (Stacks.SheafOfModules.overRingHom β (σ.X j))).symm).generators.I)
        rw [SheafOfModules.Presentation.map_generators_I]
        infer_instance⟩
    · exact ⟨by
        show Finite (((σ.presentation j).map
          (SheafOfModules.restrictScalars.{u + 1}
            (Stacks.SheafOfModules.overRingHom β (σ.X j)))
          (Stacks.SheafOfModules.restrictScalarsUnitIsoOfHom
            (Stacks.SheafOfModules.overRingHom β (σ.X j))).symm).relations.I)
        rw [SheafOfModules.Presentation.map_relations_I]
        infer_instance⟩

set_option backward.isDefEq.respectTransparency false
/-- Restriction to a small étale chart `U` of the derived internal dual of the transport of
`Pobj` along `etaleDerivedModuleEquivalence X hX`, for the closed monoidal structure
`derivedSheafMonoidalClosedData`, is the localization of the signed cochain dual of a bounded
finite locally free model `Ei` of the restricted transport; cf.
`derivedSheafDual_of_bounded_finite_locally_free` and `sheafCochainDual`. -/
private theorem sliceDualModelIso
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (Pobj : DerivedCategory (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)))
    (Uobj : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    letI := derivedSheafLocallySmall
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
    letI hderA : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
    ∀ (a b : ℤ)
    (Ei : CochainComplex (SheafOfModules.{u + 1}
      ((ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over Uobj)) ℤ)
    (hbndEi : ∀ n : ℤ, (n < a ∨ b < n) → IsZero (Ei.X n))
    (hflfEi : ∀ n : ℤ, a ≤ n → n ≤ b →
      SheafOfModules.isFiniteLocallyFree
        ((ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over Uobj) (Ei.X n))
    (hInv : (HomologicalComplex.quasiIso
        (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
          (ComplexShape.up ℤ)).IsInvertedBy
      (((SheafOfModules.overFunctor.{u + 1}
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Uobj).mapHomologicalComplex
            (ComplexShape.up ℤ)) ⋙
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))))
    (hisoStd : Nonempty ((Localization.lift
        (((SheafOfModules.overFunctor.{u + 1}
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Uobj).mapHomologicalComplex
            (ComplexShape.up ℤ)) ⋙
          (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))) hInv
        (@DerivedCategory.Q _ _ _ hderA)).obj
          ((etaleDerivedModuleEquivalence X hX).functor.obj Pobj) ≅
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _)).obj Ei)),
    letI := @derived_monoidal_structure _ _ _ _ _ _
      (structureSheafCommRing X.toSchPseudofunctor) hderA
    letI := @derivedSheafMonoidalClosedData _ _ _ _ _ _
      (structureSheafCommRing X.toSchPseudofunctor) hderA
    Nonempty ((Localization.lift
        (((SheafOfModules.overFunctor.{u + 1}
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Uobj).mapHomologicalComplex
            (ComplexShape.up ℤ)) ⋙
          (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))) hInv
        (@DerivedCategory.Q _ _ _ hderA)).obj
        (((MonoidalClosed.internalHom.flip).obj
          (𝟙_ (DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
            (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))))).obj
          (op ((etaleDerivedModuleEquivalence X hX).functor.obj Pobj))) ≅
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _)).obj
        ((sheafCochainDual ((structureSheafCommRing X.toSchPseudofunctor).over Uobj)).obj
          (op Ei))) := by
  intro a b Ei hbndEi hflfEi hInv hisoStd
  let R := structureSheafCommRing X.toSchPseudofunctor
  let A := SheafOfModules.{u + 1} (ringCatSheaf R)
  let e := etaleDerivedModuleEquivalence X hX
  let Y := e.functor.obj Pobj
  letI := derivedSheafLocallySmall (ringCatSheaf R)
  letI hderA : HasDerivedCategory.{u + 1} A :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI := @derived_monoidal_structure _ _ _ _ _ _ R hderA
  letI := @derivedSheafMonoidalClosedData _ _ _ _ _ _ R hderA
  let D := ((MonoidalClosed.internalHom.flip).obj
    (𝟙_ (DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R))))).obj (op Y)
  let QTi := DerivedCategory.Q
    (C := SheafOfModules.{u + 1} ((ringCatSheaf R).over Uobj))
  let LA := Localization.lift
    (((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R)
        Uobj).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ QTi)
    hInv (@DerivedCategory.Q _ _ _ hderA)
  let Dc := (sheafCochainDual (R.over Uobj)).obj (op Ei)
  letI hsmallSlice : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (R.over Uobj))) := by
    letI := derivedSheafLocallySmall (ringCatSheaf (R.over Uobj))
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI hsmallSliceOver : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} ((ringCatSheaf R).over Uobj)) :=
    inferInstanceAs (HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (R.over Uobj))))
  letI := @derived_monoidal_structure _ _ _ _ _ _ R hderA
  letI := @derived_monoidal_structure _ _ _ _ _ _ (R.over Uobj) hsmallSlice
  letI := derived_symmetric_monoidal_tensor R
  letI := derived_symmetric_monoidal_tensor (R.over Uobj)
  letI := @derivedSheafMonoidalClosedData _ _ _ _ _ _ R hderA
  letI := @derivedSheafMonoidalClosedData _ _ _ _ _ _ (R.over Uobj) hsmallSlice
  letI := (sliceModuleRestriction_exact (ringCatSheaf R) Uobj).1.1
  letI := (sliceModuleRestriction_exact (ringCatSheaf R) Uobj).1.2
  letI : MonoidalCategory (DerivedCategory
      (SheafOfModules.{u + 1} ((ringCatSheaf R).over Uobj))) :=
    @derived_monoidal_structure _ _ _ _ _ _ (R.over Uobj) hsmallSlice
  letI : SymmetricCategory (DerivedCategory
      (SheafOfModules.{u + 1} ((ringCatSheaf R).over Uobj))) :=
    derived_symmetric_monoidal_tensor (R.over Uobj)
  letI : MonoidalClosed (DerivedCategory
      (SheafOfModules.{u + 1} ((ringCatSheaf R).over Uobj))) :=
    @derivedSheafMonoidalClosedData _ _ _ _ _ _ (R.over Uobj) hsmallSlice
  obtain ⟨rFl, eFl, _tFl, hStructFl, _hsecFl, _hmodFl⟩ :=
    sliceProjectionRingedMorphism R Uobj
  obtain ⟨b0, hb0, m, aiso, ha, hagree⟩ :=
    derivedSliceTotalLeftPullback_monoidalIso Uobj R rFl eFl hStructFl
  letI := m
  let Gsmall := @Functor.mapDerivedCategory _ _ _ hderA _ _ _ hsmallSliceOver
    (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) Uobj) _ _ _
  haveI hcompIso : IsIso (monoidalInternalDualComparison Gsmall Y) :=
    derivedSliceRestriction_dualIsIso Uobj R rFl b0 hb0 m aiso ha hagree Y
  let εi := Localization.uniq (@DerivedCategory.Q _ _ _ hsmallSliceOver)
    (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
    (HomologicalComplex.quasiIso
      (SheafOfModules.{u + 1} ((ringCatSheaf R).over Uobj)) (ComplexShape.up ℤ))
  have hεG : ∀ Z, Nonempty (εi.functor.obj (Gsmall.obj Z) ≅ LA.obj Z) := by
    intro Z
    let K := (@DerivedCategory.Q _ _ _ hderA).objPreimage Z
    have hK : (@DerivedCategory.Q _ _ _ hderA).obj K ≅ Z :=
      DerivedCategory.Q.objObjPreimageIso Z
    refine ⟨?_⟩
    calc εi.functor.obj (Gsmall.obj Z)
        ≅ εi.functor.obj (Gsmall.obj ((@DerivedCategory.Q _ _ _ hderA).obj K)) :=
          εi.functor.mapIso (Gsmall.mapIso hK.symm)
      _ ≅ εi.functor.obj ((@DerivedCategory.Q _ _ _ hsmallSliceOver).obj
          (((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R)
            Uobj).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :=
          εi.functor.mapIso
            ((@Functor.mapDerivedCategoryFactors _ _ _ hderA _ _ _ hsmallSliceOver
              (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) Uobj) _ _ _).app K)
      _ ≅ QTi.obj (((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R)
            Uobj).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
          (Localization.compUniqFunctor _ _ _).app _
      _ ≅ LA.obj ((@DerivedCategory.Q _ _ _ hderA).obj K) :=
          ((Localization.fac
            (((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R)
              Uobj).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ QTi) hInv
            (@DerivedCategory.Q _ _ _ hderA)).app K).symm
      _ ≅ LA.obj Z :=
          LA.mapIso hK
  have hisoSmall : Nonempty (Gsmall.obj Y ≅ (@DerivedCategory.Q _ _ _ hsmallSliceOver).obj Ei) := by
    obtain ⟨hAY⟩ := hεG Y
    obtain ⟨hisoStd'⟩ := hisoStd
    have hεQ : εi.functor.obj ((@DerivedCategory.Q _ _ _ hsmallSliceOver).obj Ei) ≅
        QTi.obj Ei := (Localization.compUniqFunctor _ _ _).app Ei
    exact ⟨(εi.unitIso.symm.app _).symm ≪≫
      εi.inverse.mapIso (hAY ≪≫ hisoStd' ≪≫ hεQ.symm) ≪≫ (εi.unitIso.symm.app _)⟩
  have hdualSmall : Nonempty (Gsmall.obj D ≅ (@DerivedCategory.Q _ _ _ hsmallSliceOver).obj Dc) := by
    obtain ⟨hisoSmallIso⟩ := hisoSmall
    let Ei' : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf (R.over Uobj))) ℤ :=
      Ei
    have hisoSmall' : Gsmall.obj Y ≅ (@DerivedCategory.Q _ _ _ hsmallSlice).obj Ei' :=
      hisoSmallIso
    refine ⟨?_⟩
    calc Gsmall.obj D
        ≅ ((MonoidalClosed.internalHom.flip).obj (𝟙_ _)).obj (op (Gsmall.obj Y)) :=
          asIso (monoidalInternalDualComparison Gsmall Y)
      _ ≅ ((MonoidalClosed.internalHom.flip).obj (𝟙_ _)).obj
          (op ((@DerivedCategory.Q _ _ _ hsmallSlice).obj Ei')) :=
          ((MonoidalClosed.internalHom.flip).obj (𝟙_ _)).mapIso hisoSmall'.symm.op
      _ ≅ (@DerivedCategory.Q _ _ _ hsmallSliceOver).obj Dc :=
          derivedSheafDual_of_bounded_finite_locally_free (R.over Uobj) Ei' a b
            hbndEi hflfEi
  obtain ⟨hdualSmallIso⟩ := hdualSmall
  have hεD : εi.functor.obj (Gsmall.obj D) ≅ QTi.obj Dc :=
    (εi.functor.mapIso hdualSmallIso) ≪≫ ((Localization.compUniqFunctor _ _ _).app Dc)
  obtain ⟨hAD⟩ := hεG D
  exact ⟨hAD.symm ≪≫ hεD⟩

/-- Chart model for the internal-Hom dual of an étale-locally perfect object: on an étale cover
by affine objects, the derived restriction of the transported-back dual is a bounded complex of
finite locally free modules. This is the existential conclusion of
`etalePerfectDualTensorDualLocallyPerfect` without the quasi-coherence hypothesis on the dual. -/
theorem etalePerfectDualTensorDualChartModel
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
    ∃ (I : Type (u + 2)) (U : I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor),
      (etaleTopology X.toSchPseudofunctor).CoversTop U ∧
      ∀ i, IsAffineEtaleObject (U i) ∧
        ∃ (a b : ℤ)
          (E : CochainComplex (SheafOfModules.{u + 1}
            ((structureSheaf X.toSchPseudofunctor).over (U i))) ℤ),
          (∀ n : ℤ, (n < a ∨ b < n) → IsZero (E.X n)) ∧
          (∀ n : ℤ, a ≤ n → n ≤ b →
            SheafOfModules.isFiniteLocallyFree
              ((structureSheaf X.toSchPseudofunctor).over (U i)) (E.X n)) ∧
          Nonempty ((Localization.lift
              (((SheafOfModules.overFunctor.{u + 1}
                  (structureSheaf X.toSchPseudofunctor) (U i)).mapHomologicalComplex
                (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q)
              (sliceRestriction_inverts_quasiIso X.toSchPseudofunctor (U i))
              DerivedCategory.Q).obj (e.inverse.obj D) ≅
            DerivedCategory.Q.obj E) := by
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
  refine ⟨I, U, hcov, fun i => ?_⟩
  obtain ⟨haff, a, b, E, hbnd, hflf, hisoE0⟩ := hU i
  let αi : (ringCatSheaf R).over (U i) ⟶ (structureSheaf X.toSchPseudofunctor).over (U i) :=
    ((etaleTopology X.toSchPseudofunctor).overPullback RingCat.{u + 1} (U i)).map
      (structureSheafComparison X).hom
  haveI : IsIso αi := Functor.map_isIso _ _
  let αiIso : (ringCatSheaf R).over (U i) ≅ (structureSheaf X.toSchPseudofunctor).over (U i) :=
    asIso αi
  let Fi := SheafOfModules.restrictScalars.{u + 1} αi
  let Ei := (Fi.mapHomologicalComplex (ComplexShape.up ℤ)).obj E
  have hbndEi : ∀ n : ℤ, (n < a ∨ b < n) → IsZero (Ei.X n) := by
    intro n hn
    show IsZero (Fi.obj (E.X n))
    exact Fi.map_isZero (hbnd n hn)
  have hflfEi : ∀ n : ℤ, a ≤ n → n ≤ b →
      SheafOfModules.isFiniteLocallyFree ((ringCatSheaf R).over (U i)) (Ei.X n) := by
    intro n hna hnb
    haveI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
      etaleSite_hasPullbacks X.toSchPseudofunctor
    show SheafOfModules.isFiniteLocallyFree ((ringCatSheaf R).over (U i)) (Fi.obj (E.X n))
    exact restrictScalarsIso_isFiniteLocallyFree αiIso (E.X n) (hflf n hna hnb)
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
  have hisoStd : Nonempty (LA.obj Y ≅ QTi.obj Ei) := by
    obtain ⟨hisoE⟩ := hisoE0
    let hsmallA' : HasDerivedCategory.{u + 1} A :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard A))
    let ε := Localization.uniq
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard A))
      (@DerivedCategory.Q _ _ _ hsmallA')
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
    let QsmallA := @DerivedCategory.Q _ _ _ hsmallA'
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
  let Dc := (sheafCochainDual (R.over (U i))).obj (op Ei)
  obtain ⟨hbndDc, hflfDc⟩ := dualSliceComplexBoundsFlf X (U i) a b Ei hbndEi hflfEi
  let Gi := SheafOfModules.restrictScalars.{u + 1} αiIso.inv
  let G := (Gi.mapHomologicalComplex (ComplexShape.up ℤ)).obj Dc
  have hbndG : ∀ n : ℤ, (n < -b ∨ -a < n) → IsZero (G.X n) := by
    intro n hn
    show IsZero (Gi.obj (Dc.X n))
    exact Gi.map_isZero (hbndDc n hn)
  have hflfG : ∀ n : ℤ, -b ≤ n → n ≤ -a →
      SheafOfModules.isFiniteLocallyFree ((structureSheaf X.toSchPseudofunctor).over (U i))
        (G.X n) := by
    intro n hn1 hn2
    show SheafOfModules.isFiniteLocallyFree ((structureSheaf X.toSchPseudofunctor).over (U i))
      (Gi.obj (Dc.X n))
    let β : (structureSheaf X.toSchPseudofunctor).over (U i) ⟶
        ringCatSheaf (R.over (U i)) := αiIso.inv
    haveI : IsIso β := αiIso.isIso_inv
    exact flf_restrictScalars_inv_over X (U i) β (Dc.X n) (hflfDc n hn1 hn2)
  refine ⟨haff, -b, -a, G, hbndG, hflfG, ?_⟩
  haveI : PreservesFiniteLimits Fi := (sheafRestrictEquivalence (asIso αi)).2.1
  haveI : PreservesFiniteColimits Fi := (sheafRestrictEquivalence (asIso αi)).2.2
  haveI : PreservesFiniteLimits Gi := (sheafRestrictEquivalence (asIso αi).symm).2.1
  haveI : PreservesFiniteColimits Gi := (sheafRestrictEquivalence (asIso αi).symm).2.2
  have hReflect : ∀ (Z1 Z2 : DerivedCategory
        (SheafOfModules.{u + 1} ((structureSheaf X.toSchPseudofunctor).over (U i)))),
      Nonempty (Fi.mapDerivedCategory.obj Z1 ≅ Fi.mapDerivedCategory.obj Z2) →
      Nonempty (Z1 ≅ Z2) := by
    intro Z1 Z2 h
    obtain ⟨hiso⟩ := h
    have hcompIso : Fi.mapDerivedCategory ⋙ Gi.mapDerivedCategory ≅
        𝟭 (DerivedCategory (SheafOfModules.{u + 1}
          ((structureSheaf X.toSchPseudofunctor).over (U i)))) :=
      (Functor.mapDerivedCategoryCompIso Fi Gi) ≪≫
        NatIso.mapDerivedCategory (sheafRestrictEquiv (asIso αi)).unitIso.symm ≪≫
        Functor.mapDerivedCategoryIdIso _
    exact ⟨(hcompIso.app Z1).symm ≪≫ Gi.mapDerivedCategory.mapIso hiso ≪≫
      (hcompIso.app Z2)⟩
  have hFiG : Fi.mapDerivedCategory.obj (QSi.obj G) ≅ QTi.obj Dc := by
    have hcomp : (Gi.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        Fi.mapHomologicalComplex (ComplexShape.up ℤ)) ≅
        𝟭 (CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf (R.over (U i)))) ℤ) :=
      Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℤ) ≪≫
        NatIso.mapHomologicalComplex (sheafRestrictEquiv (asIso αi)).counitIso
          (ComplexShape.up ℤ) ≪≫
        Functor.mapHomologicalComplexIdIso _ _
    exact (Fi.mapDerivedCategoryFactors.app G) ≪≫ QTi.mapIso (hcomp.app Dc)
  have hcomm : Nonempty (Fi.mapDerivedCategory.obj (LS.obj (e.inverse.obj D)) ≅
      LA.obj D) := by
    let QS0 := DerivedCategory.Q
      (C := SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    let F0m := (SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison X).hom).mapHomologicalComplex (ComplexShape.up ℤ)
    let Am := ((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R)
      (U i)).mapHomologicalComplex (ComplexShape.up ℤ))
    let Sm := ((SheafOfModules.overFunctor.{u + 1} (structureSheaf X.toSchPseudofunctor)
      (U i)).mapHomologicalComplex (ComplexShape.up ℤ))
    let Fim := Fi.mapHomologicalComplex (ComplexShape.up ℤ)
    let e_std := Classical.choose (Classical.choose_spec (Classical.choose_spec
      (structureSheafDerivedModuleEquivalence X hX)))
    let εglob := Localization.uniq
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard A))
      (@DerivedCategory.Q _ _ _ hsmallA)
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    haveI : PreservesFiniteLimits
        (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom) :=
      Classical.choose (structureSheafDerivedModuleEquivalence X hX)
    haveI : PreservesFiniteColimits
        (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom) :=
      Classical.choose (Classical.choose_spec
        (structureSheafDerivedModuleEquivalence X hX))
    have hfun := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (structureSheafDerivedModuleEquivalence X hX)))).1
    have a1 : QS0 ⋙ e_std.functor ≅ F0m ⋙
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard A)) := by
      rw [hfun]
      exact @Functor.mapDerivedCategoryFactors _ _ _ (HasDerivedCategory.standard _)
        _ _ _ (HasDerivedCategory.standard _) _ _ _ _
    have hpoint : ∀ Cpx : CochainComplex
        (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) ℤ,
        Nonempty (e.functor.obj (QS0.obj Cpx) ≅
          (@DerivedCategory.Q _ _ _ hsmallA).obj (F0m.obj Cpx)) := by
      intro Cpx
      exact ⟨(εglob.functor.mapIso (a1.app Cpx)) ≪≫
        ((Localization.compUniqFunctor _ _ _).app (F0m.obj Cpx))⟩
    have c1 : F0m ⋙ Am ≅ Sm ⋙ Fim :=
      (Functor.mapHomologicalComplexCompIso
        (eqToIso (Stacks.AlgebraicGeometry.RingedSite.restrictScalars_comp_overFunctor
          (structureSheafComparison X).hom (U i))) _).trans
        (Functor.mapHomologicalComplexCompIso (Iso.refl _) _).symm
    haveI : Localization.Lifting QS0
        (HomologicalComplex.quasiIso
          (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
            (ComplexShape.up ℤ)) (Sm ⋙ QSi) LS :=
      CategoryTheory.Localization.liftingLift _ _ _
    let Z := e.inverse.obj D
    let K := QS0.objPreimage Z
    have hK : QS0.obj K ≅ Z := DerivedCategory.Q.objObjPreimageIso Z
    obtain ⟨hpointK⟩ := hpoint K
    refine ⟨?_⟩
    calc Fi.mapDerivedCategory.obj (LS.obj Z)
        ≅ Fi.mapDerivedCategory.obj (LS.obj (QS0.obj K)) :=
          Fi.mapDerivedCategory.mapIso (LS.mapIso hK.symm)
      _ ≅ Fi.mapDerivedCategory.obj (QSi.obj (Sm.obj K)) :=
          Fi.mapDerivedCategory.mapIso
            ((Localization.Lifting.iso QS0
              (HomologicalComplex.quasiIso
                (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
                  (ComplexShape.up ℤ)) (Sm ⋙ QSi) LS).app K)
      _ ≅ QTi.obj (Fim.obj (Sm.obj K)) :=
          Fi.mapDerivedCategoryFactors.app _
      _ ≅ QTi.obj (Am.obj (F0m.obj K)) :=
          QTi.mapIso (c1.symm.app K)
      _ ≅ LA.obj ((@DerivedCategory.Q _ _ _ hsmallA).obj (F0m.obj K)) :=
          ((Localization.fac (Am ⋙ QTi) (hInv i)
            (@DerivedCategory.Q _ _ _ hsmallA)).app (F0m.obj K)).symm
      _ ≅ LA.obj (e.functor.obj (QS0.obj K)) :=
          LA.mapIso hpointK.symm
      _ ≅ LA.obj (e.functor.obj Z) :=
          LA.mapIso (e.functor.mapIso hK)
      _ ≅ LA.obj D :=
          LA.mapIso (e.counitIso.app D)
  have hLAdual : Nonempty (LA.obj D ≅ QTi.obj Dc) := by
    exact sliceDualModelIso X hX P.obj (U i) a b Ei hbndEi hflfEi (hInv i) hisoStd
  obtain ⟨hcommIso⟩ := hcomm
  obtain ⟨hLAiso⟩ := hLAdual
  exact hReflect _ _ ⟨hcommIso ≪≫ hLAiso ≪≫ hFiG.symm⟩


/-- The internal-Hom dual of an étale-locally perfect object of `D_qc(X)`, transported back
along the equivalence of derived module categories and known to have quasi-coherent cohomology
sheaves, is étale-locally perfect. -/
@[blueprint "etale_perfect_dual_tensor_dual_locally_perfect"]
theorem etalePerfectDualTensorDualLocallyPerfect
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
    ∀ hD : qcDerivedSubcategory X.toSchPseudofunctor (e.inverse.obj D),
      etaleLocallyPerfect X.toSchPseudofunctor ⟨e.inverse.obj D, hD⟩ := by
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
  show ∀ hD : qcDerivedSubcategory X.toSchPseudofunctor (e.inverse.obj D),
    etaleLocallyPerfect X.toSchPseudofunctor ⟨e.inverse.obj D, hD⟩
  intro _hD
  exact etalePerfectDualTensorDualChartModel X hX P hP

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_local_perfect_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_local_perfect_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalOnCover.FiniteLocallyFreeOfTerminal
import StacksFrontier.CategoryTheory.Sites.Modules.FiniteLocallyFreeOfRankLocalOnCover
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u w

attribute [local instance] HasDerivedCategory.standard

private theorem isFiniteLocallyFree_over_slice {C : Type w} [SmallCategory C] [HasPullbacks C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (U : C) [∀ X : Over U, HasSheafify ((J.over U).over X) AddCommGrpCat.{w}]
    [∀ X : Over U, ((J.over U).over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (M : SheafOfModules.{w} (ringCatSheaf R))
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) M) :
    SheafOfModules.isFiniteLocallyFree ((ringCatSheaf R).over U) (M.over U) := by
  obtain ⟨q, hq1, hq2⟩ :=
    (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType M).mp hM
  have hS : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree M := ⟨⟨q, hq1, hq2⟩⟩
  have hO := Stacks.SheafOfModules.isFiniteLocallyFreeOnSite_of_isFiniteLocallyFree M hS
  have hU := Stacks.SheafOfModules.IsFiniteLocallyFreeOnSite.over hO U
  have h := Stacks.SheafOfModules.isFiniteLocallyFree_of_isFiniteLocallyFreeOnSite
    (Over.mkIdTerminal (X := U)) (M.over U) hU
  obtain ⟨q', h1, h2⟩ := h.exists_isFiniteLocallyFreeData
  have := h1
  have := h2
  exact ⟨q'.isLocallyFree, q'.isFinitePresentation⟩

/-- Étale local perfect presentations only depend on the isomorphism class of the object. -/
@[blueprint "etale_local_perfect_presentation_of_iso"]
theorem etaleLocalPerfectPresentation_of_iso
    (X : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u})
    (K K' : DerivedCategory (SheafOfModules.{u + 1} (structureSheaf X))) (a b : ℤ)
    (i : K ≅ K') (h : etaleLocalPerfectPresentation X K a b) :
    etaleLocalPerfectPresentation X K' a b := by
  rw [etaleLocalPerfectPresentation_iff] at h ⊢
  obtain ⟨I, U, hU, hh⟩ := h
  refine ⟨I, U, hU, fun j => ⟨(hh j).1, ?_⟩⟩
  obtain ⟨E, h1, h2, ⟨e⟩⟩ := (hh j).2
  exact ⟨E, h1, h2, ⟨(Localization.lift _ (sliceRestriction_inverts_quasiIso X (U j))
    DerivedCategory.Q).mapIso i.symm ≪≫ e⟩⟩

/-- A bounded complex of finite locally free modules over the commutative structure sheaf of a
Deligne–Mumford stack, read as an object over the structure sheaf, has étale local perfect
presentations in the same degrees. -/
@[blueprint "etale_local_perfect_presentation_of_finite_locally_free_complex"]
theorem etaleLocalPerfectPresentation_of_finiteLocallyFree_complex
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (K : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ℤ) (a b : ℤ)
    (hzero : ∀ n : ℤ, (n < a ∨ b < n) → IsZero (K.X n))
    (hfree : ∀ n : ℤ, a ≤ n → n ≤ b → SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (K.X n))
    :
    letI := derivedSheafLocallySmall (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
    letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso (SheafOfModules.{u + 1}
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
    ∀ L : DerivedCategory.{u + 1} (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))),
      Nonempty (L ≅ DerivedCategory.Q.obj K) →
        etaleLocalPerfectPresentation X.toSchPseudofunctor
          ((etaleDerivedModuleEquivalence X hX).inverse.obj L) a b := by
  intro L hL
  obtain ⟨eL⟩ := hL
  let Y := X.toSchPseudofunctor
  let c := structureSheafComparison X
  let E := sheafRestrictEquiv c
  let B := SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y))
  let A := SheafOfModules.{u + 1} (structureSheaf Y)
  letI : HasDerivedCategory A := HasDerivedCategory.standard A
  let comparison := structureSheafDerivedModuleEquivalence X hX
  let e := comparison.choose_spec.choose_spec.choose
  have : E.functor.Additive :=
    inferInstanceAs (SheafOfModules.restrictScalars.{u + 1} c.hom).Additive
  have : E.inverse.Additive := inferInstance
  let KH := (E.inverse.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  have hbig : Nonempty (e.inverse.obj
      ((@DerivedCategory.Q B _ _ (HasDerivedCategory.standard B)).obj K) ≅
        DerivedCategory.Q.obj KH) := by
    letI := comparison.choose
    letI := comparison.choose_spec.choose
    let B' := SheafOfModules.{u + 1} ((sheafCompose (etaleTopology Y)
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj (structureSheafCommRing Y))
    letI : HasDerivedCategory B' := HasDerivedCategory.standard B'
    have h1 : e.functor = (SheafOfModules.restrictScalars.{u + 1} c.hom).mapDerivedCategory :=
      comparison.choose_spec.choose_spec.choose_spec.1
    let kIso : ((SheafOfModules.restrictScalars.{u + 1} c.hom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj KH ≅ K :=
      HomologicalComplex.Hom.isoOfComponents (fun n => E.counitIso.app (K.X n))
        (fun i j _ => (E.counitIso.hom.naturality (K.d i j)).symm)
    have α : e.functor.obj (DerivedCategory.Q.obj KH) ≅ DerivedCategory.Q.obj K :=
      eqToIso (by rw [h1]; rfl) ≪≫
        ((SheafOfModules.restrictScalars.{u + 1} c.hom).mapDerivedCategoryFactors).app KH ≪≫
        DerivedCategory.Q.mapIso kIso
    exact ⟨e.inverse.mapIso α.symm ≪≫ (e.unitIso.app _).symm⟩
  have hL' : Nonempty ((etaleDerivedModuleEquivalence X hX).inverse.obj L ≅
      DerivedCategory.Q.obj KH) := by
    have h := etaleDerivedModuleEquivalence_inverse X hX
    dsimp only at h
    rw [h]
    letI := derivedSheafLocallySmall (ringCatSheaf (structureSheafCommRing Y))
    letI : HasDerivedCategory B := HasDerivedCategory.standard B
    obtain ⟨b⟩ := hbig
    exact ⟨e.inverse.mapIso ((Localization.uniq _ DerivedCategory.Q
      (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))).functor.mapIso eL ≪≫
      (Localization.compUniqFunctor _ DerivedCategory.Q
        (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))).app K) ≪≫ b⟩
  obtain ⟨eH⟩ := hL'
  obtain ⟨I, U, hU, haff⟩ := dmAffineEtale_coversTop X hX
  have : HasPullbacks (AlgebraicSpaceEtaleObject Y) := etaleSite_hasPullbacks Y
  have : ∀ V : AlgebraicSpaceEtaleObject Y,
      HasSheafify ((etaleTopology Y).over V) AddCommGrpCat.{u + 1} :=
    fun _ => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  have : ∀ (V : AlgebraicSpaceEtaleObject Y) (W : Over V),
      HasSheafify (((etaleTopology Y).over V).over W) AddCommGrpCat.{u + 1} :=
    fun _ _ => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  have : ∀ (V : AlgebraicSpaceEtaleObject Y) (W : Over V) (Z : Over W),
      HasSheafify ((((etaleTopology Y).over V).over W).over Z) AddCommGrpCat.{u + 1} :=
    fun _ _ _ => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  refine (etaleLocalPerfectPresentation_iff Y _ a b).mpr
    ⟨ULift.{u + 2} I, fun i => U i.down, ?_, fun i => ⟨haff i.down, ?_⟩⟩
  · intro W
    refine (etaleTopology Y).superset_covering ?_ (hU W)
    rintro V g ⟨i, hi⟩
    exact ⟨ULift.up i, hi⟩
  refine ⟨((SheafOfModules.overFunctor.{u + 1} (structureSheaf Y)
    (U i.down)).mapHomologicalComplex (ComplexShape.up ℤ)).obj KH, ?_, ?_, ?_⟩
  · intro n hn
    exact (SheafOfModules.overFunctor.{u + 1} (structureSheaf Y) (U i.down)).map_isZero
      (E.inverse.map_isZero (hzero n hn))
  · intro n h1 h2
    have hover := isFiniteLocallyFree_over_slice (U i.down) (structureSheafCommRing Y) (K.X n)
      (hfree n h1 h2)
    exact restrictScalarsIso_isFiniteLocallyFree
      (((Over.forget (U i.down)).sheafPushforwardContinuous RingCat.{u + 1}
        ((etaleTopology Y).over (U i.down)) (etaleTopology Y)).mapIso c.symm)
      ((K.X n).over (U i.down)) hover
  · exact ⟨(Localization.lift _ (sliceRestriction_inverts_quasiIso Y (U i.down))
      DerivedCategory.Q).mapIso eH ≪≫ (Localization.fac _
        (sliceRestriction_inverts_quasiIso Y (U i.down)) DerivedCategory.Q).app KH⟩

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.short_exact
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.split_sequence
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsExactness

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u w

/-- Ringed-topos module pullback preserves short exact sequences of finite locally free
sheaves of modules, in any universe. The lemma `modulePullback_shortExact_of_finiteLocallyFree`
is the case of universe 1. -/
theorem modulePullback_shortExact_of_finiteLocallyFree_gen
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (R : Sheaf J CommRingCat.{w}) (S_ring : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S_ring)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S_ring))]
    [(Sheaf.modulePullback R S_ring φ).Additive]
    (S1 : ShortComplex (SheafOfModules.{w} (ringCatSheaf R))) (hS : S1.ShortExact)
    (h₁ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) S1.X₁)
    (h₂ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) S1.X₂)
    (h₃ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) S1.X₃) :
    (S1.map (Sheaf.modulePullback R S_ring φ)).ShortExact := by
  let pull := Sheaf.modulePullback R S_ring φ
  let sR := DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) 0
  let sS := DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S_ring)) 0
  have : PreservesColimits pull :=
    (Sheaf.modulePullbackDirectImageAdjunction R S_ring φ).leftAdjoint_preservesColimits
  have : Epi (pull.map S1.g) := by
    have := hS.epi_g
    infer_instance
  have hExact : (S1.map pull).Exact :=
    ShortComplex.exact_of_g_is_cokernel (S1.map pull)
      (CokernelCofork.mapIsColimit _ hS.gIsCokernel pull)
  have hMono : Mono (pull.map S1.f) := by
    let Lf := Sheaf.ringedToposTotalLeftPullback R S_ring φ
    obtain ⟨⟨hLfCS, hLfTri⟩, -, -⟩ := Sheaf.ringedToposTotalLeftPullback_structures R S_ring φ
    let : Lf.CommShift ℤ := hLfCS
    have : Lf.IsTriangulated := hLfTri
    have hDist := Lf.map_distinguished _ hS.singleTriangle_distinguished
    have hDistRot := Pretriangulated.inv_rot_of_distTriang _ hDist
    have hH0Ex := (DerivedCategory.homologyFunctor _ 0).map_distinguished_exact _ hDistRot
    have : IsIso (ringedToposSinglePullbackComparison φ 0 S1.X₁) :=
      singlePullbackIsIsoOfFiniteLocallyFree R S_ring φ _ h₁
    have : IsIso (ringedToposSinglePullbackComparison φ 0 S1.X₂) :=
      singlePullbackIsIsoOfFiniteLocallyFree R S_ring φ _ h₂
    have : IsIso (ringedToposSinglePullbackComparison φ 0 S1.X₃) :=
      singlePullbackIsIsoOfFiniteLocallyFree R S_ring φ _ h₃
    have hZero : IsZero ((DerivedCategory.homologyFunctor _ 0).obj
        ((Lf.obj (sR.obj S1.X₃))⟦(-1 : ℤ)⟧)) := by
      have e1 : (Lf.obj (sR.obj S1.X₃))⟦(-1 : ℤ)⟧ ≅ (sS.obj (pull.obj S1.X₃))⟦(-1 : ℤ)⟧ :=
        (shiftFunctor _ (-1 : ℤ)).mapIso (asIso (ringedToposSinglePullbackComparison φ 0 S1.X₃))
      have e2 : (DerivedCategory.homologyFunctor _ 0).obj ((sS.obj (pull.obj S1.X₃))⟦(-1 : ℤ)⟧) ≅
          (DerivedCategory.homologyFunctor _ (-1)).obj (sS.obj (pull.obj S1.X₃)) :=
        ((DerivedCategory.homologyFunctor _ 0).shiftIso (-1) 0 (-1) (by omega)).app _
      have hz : IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj (sS.obj (pull.obj S1.X₃))) :=
        (ShortComplex.isZero_homology_of_isZero_X₂ _
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
            (pull.obj S1.X₃) (-1) (by decide))).of_iso
          ((DerivedCategory.homologyFunctor _ (-1)).mapIso
              ((DerivedCategory.singleFunctorIsoCompQ _ 0).app (pull.obj S1.X₃)) ≪≫
            (DerivedCategory.homologyFunctorFactors _ (-1)).app _)
      exact hz.of_iso ((DerivedCategory.homologyFunctor _ 0).mapIso e1 ≪≫ e2)
    have hMonoLf : Mono ((DerivedCategory.homologyFunctor _ 0).map (Lf.map (sR.map S1.f))) :=
      hH0Ex.mono_g (hZero.eq_of_src _ _)
    have hNat : Lf.map (sR.map S1.f) ≫ ringedToposSinglePullbackComparison φ 0 S1.X₂ =
        ringedToposSinglePullbackComparison φ 0 S1.X₁ ≫ sS.map (pull.map S1.f) := by
      dsimp only [ringedToposSinglePullbackComparison, derivedSingleCochainComparison, sR, sS, Lf, pull]
      rw [← Functor.map_comp_assoc,
        (DerivedCategory.singleFunctorIsoCompQ _ 0).hom.naturality S1.f,
        Functor.map_comp_assoc]
      dsimp only [Functor.comp_map]
      have hnat1 := (Sheaf.ringedToposPullbackCochainComparison R S_ring φ).naturality
        ((CochainComplex.singleFunctor _ 0).map S1.f)
      dsimp only [Functor.comp_map] at hnat1
      rw [reassoc_of% hnat1]
      simp only [Category.assoc]
      congr 1; congr 1
      rw [← DerivedCategory.Q.map_comp_assoc]
      have hnat2 : ((Sheaf.modulePullback R S_ring φ).mapHomologicalComplex (ComplexShape.up ℤ)).map
            ((CochainComplex.singleFunctor _ 0).map S1.f) ≫
          (HomologicalComplex.singleMapHomologicalComplex (Sheaf.modulePullback R S_ring φ)
            (ComplexShape.up ℤ) 0).hom.app S1.X₂ =
          (HomologicalComplex.singleMapHomologicalComplex (Sheaf.modulePullback R S_ring φ)
            (ComplexShape.up ℤ) 0).hom.app S1.X₁ ≫
          (CochainComplex.singleFunctor _ 0).map ((Sheaf.modulePullback R S_ring φ).map S1.f) :=
        (HomologicalComplex.singleMapHomologicalComplex (Sheaf.modulePullback R S_ring φ)
          (ComplexShape.up ℤ) 0).hom.naturality S1.f
      rw [hnat2, DerivedCategory.Q.map_comp_assoc]
      congr 1
      exact (DerivedCategory.singleFunctorIsoCompQ _ 0).inv.naturality _
    let eX (X : SheafOfModules.{w} (ringCatSheaf R))
        [IsIso (ringedToposSinglePullbackComparison φ 0 X)] :
        (DerivedCategory.homologyFunctor _ 0).obj (Lf.obj (sR.obj X)) ≅ pull.obj X :=
      (DerivedCategory.homologyFunctor _ 0).mapIso
          (asIso (ringedToposSinglePullbackComparison φ 0 X)) ≪≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app (pull.obj X)
    have hsq : pull.map S1.f = (eX S1.X₁).inv ≫
        (DerivedCategory.homologyFunctor _ 0).map (Lf.map (sR.map S1.f)) ≫ (eX S1.X₂).hom := by
      rw [Iso.eq_inv_comp]
      dsimp [eX]
      simp only [Category.assoc, ← Functor.map_comp_assoc, hNat]
      simp only [Functor.map_comp, Category.assoc]
      congr 1
      exact ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.naturality
        (pull.map S1.f)).symm
    rw [hsq]
    infer_instance
  exact ShortComplex.ShortExact.mk' hExact hMono (show Epi (pull.map S1.g) from inferInstance)

set_option quotPrecheck false

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)

attribute [-instance] CategoryTheory.catToReflQuiver in
attribute [-instance] Stacks.CategoryTheory.Abelian.abelianRegular in
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback in
set_option synthInstance.maxSize 512 in
/-- A short exact sequence of small étale modules whose terms come from finite locally free
modules pulls back, along any morphism of Deligne-Mumford stacks, to a short exact sequence
between the small étale modules of the pulled-back finite locally free modules. -/
theorem exists_toEtale_shortExact_pullback {X' X : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (S : ShortComplex (SheafOfModules.{u + 1} (ringCatSheaf (RingEt[X])))) (hS : S.ShortExact)
    (h₁ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (RingEt[X])) S.X₁)
    (h₂ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (RingEt[X])) S.X₂)
    (h₃ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (RingEt[X])) S.X₃)
    (E₁ E₂ E₃ : StackFiniteLocallyFreeModule X)
    (e₁ : EtaleOf E₁ ≅ S.X₁) (e₂ : EtaleOf E₂ ≅ S.X₂) (e₃ : EtaleOf E₃ ≅ S.X₃) :
    ∃ (f : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback i E₁) ⟶
        stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback i E₂))
      (g : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback i E₂) ⟶
        stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback i E₃))
      (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact := by
  have := smallEtaleHasDerivedCategory X
  have := smallEtaleHasDerivedCategory X'
  have hAdd : (Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
      (inducedEtaleRingedToposMorphism i hX hX')).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (RingEt[X]) (RingEt[X'])
      (inducedEtaleRingedToposMorphism i hX hX')).choose
  let pull := Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
    (inducedEtaleRingedToposMorphism i hX hX')
  have hMap : (S.map pull).ShortExact :=
    modulePullback_shortExact_of_finiteLocallyFree_gen (RingEt[X]) (RingEt[X'])
      (inducedEtaleRingedToposMorphism i hX hX') S hS h₁ h₂ h₃
  let rS := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X').inv
  have hU : ((S.map pull).map rS).ShortExact :=
    Stacks.SheafOfModules.ChangeOfRings.shortExact_map_restrictScalars
      (structureSheafComparison X').inv hMap
  obtain ⟨q₁⟩ := stackFiniteLocallyFree_toEtale_pullback_iso i hX hX' E₁
  obtain ⟨q₂⟩ := stackFiniteLocallyFree_toEtale_pullback_iso i hX hX' E₂
  obtain ⟨q₃⟩ := stackFiniteLocallyFree_toEtale_pullback_iso i hX hX' E₃
  have a₁ : rationalSectionPullbackTarget i hX' hX (stackFiniteLocallyFree_toEtale E₁) ≅
      ((S.map pull).map rS).X₁ := rS.mapIso (pull.mapIso e₁)
  have a₂ : rationalSectionPullbackTarget i hX' hX (stackFiniteLocallyFree_toEtale E₂) ≅
      ((S.map pull).map rS).X₂ := rS.mapIso (pull.mapIso e₂)
  have a₃ : rationalSectionPullbackTarget i hX' hX (stackFiniteLocallyFree_toEtale E₃) ≅
      ((S.map pull).map rS).X₃ := rS.mapIso (pull.mapIso e₃)
  exact HodgeAtoms.exists_shortExact_of_iso hU (q₁.symm.trans a₁) (q₂.symm.trans a₂)
    (q₃.symm.trans a₃)

/-- The same along a composite `W ⟶ Z ⟶ X` through a stack `Z` that need not be
Deligne-Mumford, for the iterated pullbacks. -/
theorem exists_toEtale_shortExact_pullback_pullback {W Z X : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom W Z) (q : StackInGroupoids.Hom Z X)
    (hX : IsDeligneMumford X) (hW : IsDeligneMumford W)
    (S : ShortComplex (SheafOfModules.{u + 1} (ringCatSheaf (RingEt[X])))) (hS : S.ShortExact)
    (h₁ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (RingEt[X])) S.X₁)
    (h₂ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (RingEt[X])) S.X₂)
    (h₃ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (RingEt[X])) S.X₃)
    (E₁ E₂ E₃ : StackFiniteLocallyFreeModule X)
    (e₁ : EtaleOf E₁ ≅ S.X₁) (e₂ : EtaleOf E₂ ≅ S.X₂) (e₃ : EtaleOf E₃ ≅ S.X₃) :
    ∃ (f : stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_pullback q E₁)) ⟶
        stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_pullback q E₂)))
      (g : stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_pullback q E₂)) ⟶
        stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_pullback q E₃)))
      (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact := by
  obtain ⟨f, g, w, h⟩ := exists_toEtale_shortExact_pullback
    (show StackInGroupoids.Hom W X from (show W ⟶ Z from p) ≫ (show Z ⟶ X from q)) hX hW S hS h₁ h₂ h₃
    E₁ E₂ E₃ e₁ e₂ e₃
  exact HodgeAtoms.exists_shortExact_of_iso h
    (stackFiniteLocallyFree_toEtaleIso_of_carrierIso (stackFiniteLocallyFree_pullbackCompIso p q E₁))
    (stackFiniteLocallyFree_toEtaleIso_of_carrierIso (stackFiniteLocallyFree_pullbackCompIso p q E₂))
    (stackFiniteLocallyFree_toEtaleIso_of_carrierIso (stackFiniteLocallyFree_pullbackCompIso p q E₃))

end HodgeAtoms.Stack

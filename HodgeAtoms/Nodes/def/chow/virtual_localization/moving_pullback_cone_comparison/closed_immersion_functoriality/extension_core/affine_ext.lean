module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.affine_sections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Quasicoherent
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Homology.Homotopy
import StacksFrontier.Homology.DerivedCategory.HomFromSingleNonzero
import StacksFrontier.Algebra.Homology.DerivedCategory.ProjectiveCorepresents
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.TopSingleProjection
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.Basic.ExtOneAndVanishing
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.MapBijectiveOne
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_global_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposPullbackLowerShriek
import StacksFrontier.CategoryTheory.Sites.Modules.OverFunctorExact
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u v w

set_option quotPrecheck false in
local notation "EtaleRing(" W ")" => ringCatSheaf
  (structureSheafCommRing (schemeStack W).toSchPseudofunctor)

/-- The first extension group from a finite locally free module to a
quasi-coherent module on the small étale site of an affine scheme vanishes. -/
theorem coneSpecialization_affineExt
    (W : Scheme.{u}) [IsAffine W] [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing(W)))]
    (B M : SheafOfModules.{u + 1} (EtaleRing(W)))
    (hB : SheafOfModules.isFiniteLocallyFree (EtaleRing(W)) B)
    (hM : M.IsQuasicoherent) :
    ∀ f : DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj B) ⟶
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ (-1)).obj M), f = 0 := by
  suffices hsplit : ∀ (E : SheafOfModules.{u + 1} (EtaleRing(W))) (i : M ⟶ E) (p : E ⟶ B) (h : i ≫ p = 0),
      (ShortComplex.mk i p h).ShortExact → ∃ s : B ⟶ E, s ≫ p = 𝟙 B by
    intro f
    have : HasExt.{u+1} (SheafOfModules.{u + 1} (EtaleRing(W))) := hasExt_of_hasDerivedCategory (SheafOfModules.{u + 1} (EtaleRing(W)))
    set isoM := ((DerivedCategory.singleFunctors (SheafOfModules.{u + 1} (EtaleRing(W)))).shiftIso 1 (-1) 0 (by norm_num)).app M with hisoM
    set f' : CategoryTheory.ShiftedHom ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (EtaleRing(W))) 0).obj B)
        ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (EtaleRing(W))) 0).obj M) ((1 : ℕ) : ℤ) := f ≫ isoM.inv with hf'def
    set x : CategoryTheory.Abelian.Ext B M 1 :=
      CategoryTheory.Abelian.Ext.homEquiv.symm f' with hxdef
    obtain ⟨E, i, p, h0, hSE, hext⟩ :=
      (Stacks.CategoryTheory.Abelian.Ext.extClass_surjective_and_eq_iff_iso_and_baerSum (SheafOfModules.{u + 1} (EtaleRing(W))) B M).1 x
    obtain ⟨s, hs⟩ := hsplit E i p h0 hSE
    have hx0 : x = 0 := by
      rw [← hext]
      exact (Stacks.CategoryTheory.ShortComplex.ShortExact.extClass_eq_zero_of_comp_eq_id hSE) s hs
    have hf'0 : f' = 0 := by
      have h0eq : CategoryTheory.Abelian.Ext.homEquiv (0 : CategoryTheory.Abelian.Ext B M 1) = 0 :=
        map_zero CategoryTheory.Abelian.Ext.homAddEquiv
      calc f' = CategoryTheory.Abelian.Ext.homEquiv x := by simp [hxdef]
        _ = CategoryTheory.Abelian.Ext.homEquiv 0 := by rw [hx0]
        _ = 0 := h0eq
    have hcomp : f ≫ isoM.inv = 0 := by
      rw [← hf'def]
      exact hf'0
    calc f = f ≫ isoM.inv ≫ isoM.hom := by simp
      _ = 0 := by rw [← Category.assoc, hcomp]; simp

  intro E i p h hSE
  have hX : IsDeligneMumford (schemeStack W) := schemeStack_isDeligneMumford W
  have : HasPullbacks (AlgebraicSpaceEtaleObject (schemeStack W).toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  have : HasBinaryProducts (AlgebraicSpaceEtaleObject (schemeStack W).toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts _ hX
  have : HasSheafify (etaleTopology (schemeStack W).toSchPseudofunctor)
      AddCommGrpCat.{u + 1} :=
    Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  have : ∀ X : AlgebraicSpaceEtaleObject (schemeStack W).toSchPseudofunctor,
      HasSheafify ((etaleTopology (schemeStack W).toSchPseudofunctor).over X)
        AddCommGrpCat.{u + 1} :=
    fun X => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  have : ∀ (X : AlgebraicSpaceEtaleObject (schemeStack W).toSchPseudofunctor)
      (Y : Over X), HasSheafify
        (((etaleTopology (schemeStack W).toSchPseudofunctor).over X).over Y)
        AddCommGrpCat.{u + 1} :=
    fun X Y => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  let : MonoidalCategory (SheafOfModules.{u + 1} (EtaleRing(W))) :=
    TauCeti.SheafOfModules.monoidalCategory
      (structureSheafCommRing (schemeStack W).toSchPseudofunctor)
  have := hB.1
  have := hB.2
  have : PreservesFiniteColimits (ihom B) :=
    preservesFiniteColimits_of_natIso (asIso (TauCeti.dualTensorIhom B))
  set T := (ShortComplex.mk i p h).map (ihom B) with hTdef
  have hT : T.ShortExact := hSE.map_of_exact _
  have hker : T.X₁.IsQuasicoherent :=
    SheafOfModules.isQuasicoherent_ihom_of_isLocallyFree B M
  set u : SheafOfModules.unit (EtaleRing(W)) ⟶ T.X₃ :=
    MonoidalClosed.curry (MonoidalCategory.rightUnitor B).hom with hudef
  obtain ⟨t, ht⟩ := coneSpecialization_affineSections W T.f T.g T.zero hT hker
    (T.X₃.unitHomEquiv u)
  set v : SheafOfModules.unit (EtaleRing(W)) ⟶ T.X₂ :=
    T.X₂.unitHomEquiv.symm t with hvdef
  have hv : v ≫ (ihom B).map p = u := by
    have h1 : v ≫ T.g = T.X₃.unitHomEquiv.symm (SheafOfModules.sectionsMap T.g t) :=
      SheafOfModules.unitHomEquiv_symm_comp t T.g
    rw [ht, Equiv.symm_apply_apply] at h1
    exact h1
  refine ⟨(MonoidalCategory.rightUnitor B).inv ≫ MonoidalClosed.uncurry v, ?_⟩
  calc ((MonoidalCategory.rightUnitor B).inv ≫ MonoidalClosed.uncurry v) ≫ p
      = (MonoidalCategory.rightUnitor B).inv ≫
          MonoidalClosed.uncurry (v ≫ (ihom B).map p) := by
        rw [Category.assoc, MonoidalClosed.uncurry_natural_right]
    _ = (MonoidalCategory.rightUnitor B).inv ≫ MonoidalClosed.uncurry u := by
        rw [hv]
    _ = (MonoidalCategory.rightUnitor B).inv ≫
          (MonoidalCategory.rightUnitor B).hom := by
        rw [hudef, MonoidalClosed.uncurry_curry]
    _ = 𝟙 B := (MonoidalCategory.rightUnitor B).inv_hom_id

end HodgeAtoms

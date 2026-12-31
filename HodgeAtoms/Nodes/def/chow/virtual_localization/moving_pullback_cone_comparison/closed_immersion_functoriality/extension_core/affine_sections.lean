module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_global_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposPullbackLowerShriek
import StacksFrontier.CategoryTheory.Sites.Modules.OverFunctorExact
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.affine_sections_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u v w

set_option quotPrecheck false in
local notation "EtaleRing(" W ")" => ringCatSheaf
  (structureSheafCommRing (schemeStack W).toSchPseudofunctor)

/-- Global sections on the small étale site of an affine scheme lift through an epimorphism with quasi-coherent kernel. -/
theorem coneSpecialization_affineSections
    (W : Scheme.{u}) [IsAffine W]
    {K F G : SheafOfModules.{u + 1} (EtaleRing(W))}
    (i : K ⟶ F) (p : F ⟶ G) (h : i ≫ p = 0)
    (hSE : (ShortComplex.mk i p h).ShortExact)
    (hK : K.IsQuasicoherent)
    (s : G.sections) :
    ∃ t : F.sections, SheafOfModules.sectionsMap p t = s := by
  have hX : IsDeligneMumford (schemeStack W) := schemeStack_isDeligneMumford W
  let hterm := schemeEtaleObjIdentityIsTerminal W
  have haff : IsAffineEtaleObject (schemeEtaleObj W (𝟙 W)) := by
    rw [isAffineEtaleObject_iff]
    exact ⟨W, inferInstance,
      ⟨eqToIso (schemeEtaleComparisonFunctor_obj_V W (Scheme.Etale.mk (𝟙 W)))⟩⟩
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
  have hK' : ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack W)).inv).obj K).IsQuasicoherent := isQuasicoherent_restrictScalars_of_iso (structureSheafComparison (schemeStack W)).symm hK
  have hKover : (((SheafOfModules.restrictScalars
      (structureSheafComparison (schemeStack W)).inv).obj K).over
        (schemeEtaleObj W (𝟙 W))).IsQuasicoherent :=
    SheafOfModules.isQuasicoherent_over _ _
  set E := SheafOfModules.restrictScalars (structureSheafComparison (schemeStack W)).inv
    with hEdef
  have : E.IsEquivalence := Stacks.SheafOfModules.isEquivalence_restrictScalars _
  set S : ShortComplex (SheafOfModules.{u + 1} (EtaleRing(W))) :=
    ShortComplex.mk i p h with hSdef
  have hS2 : (S.map E).ShortExact := hSE.map_of_exact E
  set Ov := SheafOfModules.overFunctor (structureSheaf (schemeStack W).toSchPseudofunctor)
    (schemeEtaleObj W (𝟙 W)) with hOvdef
  set S3 := (S.map E).map Ov with hS3def
  have hS3 : S3.ShortExact :=
    Stacks.SheafOfModules.shortExact_map_overFunctor _ _ _ hS2
  have : Epi S3.g := hS3.epi_g
  have : Mono S3.f := hS3.mono_f
  have hkerIso : kernel S3.g ≅ S3.X₁ :=
    ((hS3.exact.fIsKernel).conePointUniqueUpToIso (Limits.limit.isLimit _)).symm
  have hKker : (kernel S3.g).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent _).prop_of_iso hkerIso.symm hKover
  set ss : (Ov.obj (E.obj G)).sections :=
    (Ov.obj (E.obj G)).val.sectionsMk (fun Y => s.val (op Y.unop.left)) (by
      intro Y₁ Y₂ f
      exact s.property _) with hssdef
  obtain ⟨ts, hts⟩ := affineSlice_sections_lift (schemeStack W) hX
    (schemeEtaleObj W (𝟙 W)) haff S3.g hKker ss
  have htU : S3.g.val.app (op (Over.mk (𝟙 (schemeEtaleObj W (𝟙 W)))))
      (ts.val (op (Over.mk (𝟙 (schemeEtaleObj W (𝟙 W)))))) =
      s.val (op (schemeEtaleObj W (𝟙 W))) := by
    have h := congrArg (fun q => q.val (op (Over.mk (𝟙 (schemeEtaleObj W (𝟙 W)))))) hts
    rw [PresheafOfModules.sectionsMap_coe] at h
    exact h
  have htU' : p.val.app (op (schemeEtaleObj W (𝟙 W)))
      (ts.val (op (Over.mk (𝟙 (schemeEtaleObj W (𝟙 W)))))) =
      s.val (op (schemeEtaleObj W (𝟙 W))) := by
    exact htU
  refine ⟨F.val.sectionsMk (fun V => F.val.map ((hterm.from V.unop).op)
    (ts.val (op (Over.mk (𝟙 (schemeEtaleObj W (𝟙 W))))))) ?_, ?_⟩
  · intro V₁ V₂ f
    have hcomp : (hterm.from V₁.unop).op ≫ f = (hterm.from V₂.unop).op := by
      have h2 : f.unop ≫ hterm.from V₁.unop = hterm.from V₂.unop :=
        hterm.hom_ext _ _
      have h3 := congrArg Quiver.Hom.op h2
      rw [op_comp, Quiver.Hom.op_unop] at h3
      exact h3
    have hmap := ConcreteCategory.congr_hom
      (F.val.presheaf.map_comp (hterm.from V₁.unop).op f)
      (ts.val (op (Over.mk (𝟙 (schemeEtaleObj W (𝟙 W))))))
    rw [hcomp] at hmap
    exact hmap.symm
  · apply Subtype.ext
    funext V
    show p.val.app V (F.val.map ((hterm.from V.unop).op)
      (ts.val (op (Over.mk (𝟙 (schemeEtaleObj W (𝟙 W))))))) = s.val V
    have step1 : p.val.app V (F.val.map ((hterm.from V.unop).op)
          (ts.val (op (Over.mk (𝟙 (schemeEtaleObj W (𝟙 W)))))))
        = G.val.map ((hterm.from V.unop).op)
            (p.val.app (op (schemeEtaleObj W (𝟙 W)))
              (ts.val (op (Over.mk (𝟙 (schemeEtaleObj W (𝟙 W))))))) :=
      ConcreteCategory.congr_hom (p.val.naturality ((hterm.from V.unop).op))
        (ts.val (op (Over.mk (𝟙 (schemeEtaleObj W (𝟙 W))))))
    rw [step1, htU']
    exact s.property ((hterm.from V.unop).op)
end HodgeAtoms

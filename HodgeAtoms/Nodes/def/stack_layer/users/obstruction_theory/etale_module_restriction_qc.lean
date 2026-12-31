module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_restriction_qc_affine
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etaleRealizationCoverCoversTop
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.fibre_products
import Oka.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalOnCover.Quasicoherence
import StacksFrontier.CategoryTheory.Sites.Modules.SliceRestrictionColimits
import Mathlib.AlgebraicGeometry.Cover.Open

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The restriction of the étale module realization of a quasi-coherent module to the site over
any scheme object `V` is quasi-coherent. -/
@[blueprint "etale_module_restriction_qc"]
theorem etaleModuleRealizationOverIsQuasicoherent (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent) :
    let S := (ofAlgSpace X).toSchPseudofunctor
    let R_sheaf : Sheaf (schemeObjectSite S) RingCat.{u + 1} :=
      ⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩
    let M := etaleModuleRealization X Z g N hN
    ∀ (V : InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object)),
      (SheafOfModules.isQuasicoherent (R_sheaf.over V)) (M.over V) := by
  intro S R_sheaf M V
  haveI : Limits.HasPullbacks (InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object)) :=
    schemeObjectSite_hasPullbacks X
  classical
  let 𝒰 := V.U.affineCover
  have hiso : ∀ {A B : AlgSpace.{u}} (e : A ≅ B), IsEtaleSpaceHom e.hom := by
    intro A B e
    refine isEtaleSpaceHom_of_isPullback e.hom (fun T t => ?_)
    refine ⟨yoneda.obj T, IsAlgebraicSpace.yoneda_obj T, t ≫ e.inv.hom,
      yoneda.map (𝟙 T), ?_, ?_⟩
    · exact IsPullback.of_vert_isIso ⟨by simp [Category.assoc]⟩
    · exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 T)).2
        (inferInstance : Etale (𝟙 T))
  have htoX : IsRepresentableWith (HoldsViaSome @Etale) V.toX := by
    have h1 : IsRepresentableWith (HoldsViaSome @Etale)
        (HodgeAtoms.Stack.ofPresheafHom V.chart.inv.hom) :=
      (isEtaleSpaceHom_iff _).mp (hiso V.chart.symm)
    exact compositionRepresentableEtale _ _ h1 V.object.isEtale
  let Wi : 𝒰.I₀ → InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object) := fun i =>
    { object := { V := AlgSpace.ofScheme.obj (𝒰.X i)
                  v := (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝒰.f i))).vcomp V.toX
                  isEtale := compositionRepresentableEtale _ _
                   ((isEtaleSpaceHom_iff _).mp
                     ((schemeYoneda_morphism_isEtale_iff V.U (𝒰.X i) (𝒰.f i)).1
                       inferInstance)) htoX }
      U := 𝒰.X i
      chart := Iso.refl _ }
  let ai : ∀ i, Wi i ⟶ V := fun i => InducedCategory.homMk
    (EtaleSiteHom.ofComponents (AlgSpace.ofScheme.map (𝒰.f i) ≫ V.chart.inv)
      (fun _ _ => Iso.refl _) (by intros; exact Subsingleton.elim _ _))
  have hpre : ∀ i, AlgSpace.ofScheme.preimage
      ((Wi i).chart.inv ≫ (ai i).hom.φ ≫ V.chart.hom) =
        (show (Wi i).U = 𝒰.X i from rfl) ▸ (𝒰.f i) := by
    intro i
    have e1 : (Wi i).chart.inv ≫ (ai i).hom.φ ≫ V.chart.hom =
        AlgSpace.ofScheme.map (𝒰.f i) := by
      show (𝟙 _) ≫ (AlgSpace.ofScheme.map (𝒰.f i) ≫ V.chart.inv) ≫ V.chart.hom = _
      simp [Category.assoc]
    rw [e1]
    show AlgSpace.ofScheme.preimage (AlgSpace.ofScheme.map (𝒰.f i)) = 𝒰.f i
    apply AlgSpace.ofScheme.map_injective
    rw [AlgSpace.ofScheme.map_preimage]
  have hcover := etaleRealizationCover_coversTop X V 𝒰 Wi ai (fun i => rfl) hpre
  haveI : ∀ (p : Σ (i : 𝒰.I₀) (Y : Over V), Y ⟶ Over.mk (ai i)),
      ((M.over V).over p.2.1).IsQuasicoherent := by
    intro p
    obtain ⟨i, Y, φY⟩ := p
    obtain ⟨P0⟩ := etaleModuleRealizationOverAffinePresentation X Z g N hN (Wi i)
      inferInstance
    let ZY : Over (Wi i) := Over.mk φY.left
    haveI := Stacks.SheafOfModules.preservesColimits_overFunctor_of_small.{u + 1}
      (R_sheaf.over (Wi i)) ZY
    have step1 : ((M.over (Wi i)).over ZY).Presentation :=
      P0.map (SheafOfModules.overFunctor (R_sheaf.over (Wi i)) ZY) (Iso.refl _)
    have step2 : (M.over ZY.left).Presentation :=
      (step1.map (SheafOfModules.overOverEquivalence (Wi i) ZY).inverse
        (SheafOfModules.overOverEquivalenceInverseUnitIso (Wi i) ZY)).ofIsIso
        (SheafOfModules.overOverEquivalenceInverseObjIso M (Wi i) ZY).hom
    have step3 : ((M.over V).over Y).Presentation :=
      (step2.map (SheafOfModules.overOverEquivalence V Y).functor
        (SheafOfModules.overOverEquivalenceUnitIso V Y).symm).ofIsIso
        (SheafOfModules.overOverEquivalenceObjIso M V Y).hom
    haveI : Limits.HasBinaryProducts (Over Y) :=
      CategoryTheory.Over.ConstructProducts.over_binaryProduct_of_pullback
    exact step3.isQuasicoherent
  exact SheafOfModules.IsQuasicoherent.of_coversTop (M.over V)
    (fun p : Σ (i : 𝒰.I₀) (Y : Over V), Y ⟶ Over.mk (ai i) => p.2.1) hcover

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_restriction_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocalIsomorphism
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etaleRealizationCoverCoversTop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etaleRealizationPieceIsLocallyFree

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- If the chart pullback is trivialized by a finite free open cover of the chart scheme,
then the restricted étale realization is locally free. -/
@[blueprint "etale_realization_restriction_of_cover"]
theorem etaleRealizationRestrictionOfCover_isLocallyFree
    (X : AlgSpace.{u}) (Z : Scheme.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (N : Z.Modules) (hN : N.IsQuasicoherent)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (𝒰 : V.U.OpenCover.{u})
    (h𝒰 : ∀ i, ∃ I : Type u, Finite I ∧
      Nonempty ((Scheme.Modules.pullback (𝒰.f i)).obj
        ((Scheme.Modules.pullback
          (schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N) ≅
        SheafOfModules.free I)) :
    SheafOfModules.IsLocallyFree.{u + 1}
      ((etaleModuleRealization X Z g N hN).over V) := by
  classical
  let S := (ofAlgSpace X).toSchPseudofunctor
  let gT : S.StrongTrans (schemeStack Z).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom g.hom
  choose I hIfin eINonempty using h𝒰
  let eI := fun i => Classical.choice (eINonempty i)
  -- An isomorphism of algebraic spaces is an étale morphism.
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
  -- The scheme-chart object of `X` lying over `V` with chart `𝒰.X i`.
  let objW : 𝒰.I₀ → AlgebraicSpaceEtaleObject S := fun i =>
    { V := AlgSpace.ofScheme.obj (𝒰.X i)
      v := (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝒰.f i))).vcomp V.toX
      isEtale := compositionRepresentableEtale _ _
        ((isEtaleSpaceHom_iff _).mp
          ((schemeYoneda_morphism_isEtale_iff V.U (𝒰.X i) (𝒰.f i)).1 inferInstance)) htoX }
  let W : 𝒰.I₀ → InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object) := fun i =>
    ⟨objW i, 𝒰.X i, Iso.refl _⟩
  let a : ∀ i, W i ⟶ V := fun i => InducedCategory.homMk
    (EtaleSiteHom.ofComponents (U := objW i) (V := V.object)
      (AlgSpace.ofScheme.map (𝒰.f i) ≫ V.chart.inv)
      (fun T x => Iso.refl _) (by intros T T' u x; exact Subsingleton.elim _ _))
  have hφ : ∀ i, (a i).hom.φ = AlgSpace.ofScheme.map (𝒰.f i) ≫ V.chart.inv :=
    fun _ => rfl
  have hbase : ∀ i, schemeChartToBase (W i) gT =
      (𝒰.f i) ≫ schemeChartToBase V gT := by
    intro i
    have hmap : yoneda.map (schemeChartToBase (W i) gT) =
        yoneda.map ((𝒰.f i) ≫ schemeChartToBase V gT) := by
      simp only [schemeChartToBase, Functor.map_preimage, yoneda.map_comp]
      ext c x
      rfl
    exact yoneda.map_injective hmap
  have hU : ∀ i, (W i).U = 𝒰.X i := fun i => rfl
  have hpre : ∀ i, AlgSpace.ofScheme.preimage
      ((W i).chart.inv ≫ (a i).hom.φ ≫ V.chart.hom) = (hU i) ▸ (𝒰.f i) := by
    intro i
    have hchart : (W i).chart = Iso.refl _ := rfl
    simp only [hφ i, hchart, Iso.refl_inv, Category.comp_id,
      Iso.inv_hom_id, Category.assoc, AlgSpace.ofScheme.preimage_comp]
    change AlgSpace.ofScheme.preimage (𝟙 (AlgSpace.ofScheme.obj (𝒰.X i))) ≫
        AlgSpace.ofScheme.preimage (AlgSpace.ofScheme.map (𝒰.f i)) = (hU i) ▸ (𝒰.f i)
    rw [Functor.preimage_id, Functor.preimage_map, Category.id_comp]
  have hB := etaleRealizationCover_coversTop X V 𝒰 W a hU hpre
  haveI : ∀ (p : Σ (i : 𝒰.I₀) (Y : Over V), Y ⟶ Over.mk (a i)),
      (((etaleModuleRealization X Z g N hN).over V).over p.2.1).IsLocallyFree :=
    fun p => etaleRealizationPiece_isLocallyFree X Z g N hN V 𝒰 W a hU hpre
      hbase I eI p.1 p.2.1 p.2.2
  exact SheafOfModules.IsLocallyFree.of_coversTop
    (M := (etaleModuleRealization X Z g N hN).over V)
    (fun (p : Σ (i : 𝒰.I₀) (Y : Over V), Y ⟶ Over.mk (a i)) => p.2.1) hB

end HodgeAtoms.Stack

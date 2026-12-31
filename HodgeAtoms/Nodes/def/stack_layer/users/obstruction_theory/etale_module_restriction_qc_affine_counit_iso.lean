module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules_public.associatedSheafFunctor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_restriction_qc_affine_counit_iso_affine
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etaleRealizationCoverCoversTop
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import Mathlib.AlgebraicGeometry.Cover.Open
import StacksFrontier.CategoryTheory.Sites.Modules.LocallyBijectiveCovering

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u uC vC uR vM

/-- A morphism of sheaves of modules which is an isomorphism on sections over a
sieve-generating family of objects is an isomorphism. -/
private theorem isIso_of_isIso_val_app_on {C' : Type uC} [Category.{vC} C']
    {J' : GrothendieckTopology C'} {R' : Sheaf J' RingCat.{uR}}
    {M' N' : SheafOfModules.{vM} R'} (f : M' ⟶ N') (P : C' → Prop)
    (hcov : ∀ W : C', Sieve.generate (fun Z (_ : Z ⟶ W) => P Z) ∈ J' W)
    (hiso : ∀ T : C', P T → IsIso (f.val.app (op T))) :
    IsIso f := by
  refine Stacks.SheafOfModules.isIso_of_bijective_val_app_on f P hcov ?_
  intro T hT
  haveI := hiso T hT
  exact ConcreteCategory.bijective_of_isIso _

/-- If the counit component is an isomorphism at every affine-chart object over `W`,
then the counit at the restricted realization over `W` is an isomorphism: the affine
charts cover every object of the slice site over `W`. -/
private theorem etaleModuleRealizationOverAffineCounitIsIsoOfComponent (X : AlgSpace.{u})
    (Z : Scheme.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules)
    (hN : N.IsQuasicoherent) :
    let S := (ofAlgSpace X).toSchPseudofunctor
    let R_sheaf : Sheaf (schemeObjectSite S) RingCat.{u + 1} :=
      ⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩
    let M := etaleModuleRealization X Z g N hN
    ∀ (W : InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object)),
      IsAffine W.U →
      (∀ (T : Over W), IsAffine T.left.U →
        IsIso (((associatedSheafAdjunction (R_sheaf.over W)
          Over.mkIdTerminal).counit.app (M.over W)).val.app (op T))) →
      IsIso ((associatedSheafAdjunction (R_sheaf.over W)
        Over.mkIdTerminal).counit.app (M.over W)) := by
  intro S R_sheaf M W hW hcomp
  classical
  have hcov : ∀ T : Over W, Sieve.generate (fun (Y : Over W) (_ : Y ⟶ T) => IsAffine Y.left.U) ∈
      ((schemeObjectSite S).over W) T := by
    intro T
    let 𝒰 := T.left.U.affineCover
    have hiso : ∀ {A B : AlgSpace.{u}} (e : A ≅ B), IsEtaleSpaceHom e.hom := by
      intro A B e
      refine isEtaleSpaceHom_of_isPullback e.hom (fun T₀ t => ?_)
      refine ⟨yoneda.obj T₀, IsAlgebraicSpace.yoneda_obj T₀, t ≫ e.inv.hom,
        yoneda.map (𝟙 T₀), ?_, ?_⟩
      · exact IsPullback.of_vert_isIso ⟨by simp [Category.assoc]⟩
      · exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 T₀)).2
          (inferInstance : Etale (𝟙 T₀))
    have htoX : IsRepresentableWith (HoldsViaSome @Etale) T.left.toX := by
      have h1 : IsRepresentableWith (HoldsViaSome @Etale)
          (HodgeAtoms.Stack.ofPresheafHom T.left.chart.inv.hom) :=
        (isEtaleSpaceHom_iff _).mp (hiso T.left.chart.symm)
      exact compositionRepresentableEtale _ _ h1 T.left.object.isEtale
    let Wi : 𝒰.I₀ → InducedCategory (AlgebraicSpaceEtaleObject S)
        (fun A : SchemeChartEtaleObjectData S => A.object) := fun i =>
      { object := { V := AlgSpace.ofScheme.obj (𝒰.X i)
                    v := (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝒰.f i))).vcomp
                      T.left.toX
                    isEtale := compositionRepresentableEtale _ _
                     ((isEtaleSpaceHom_iff _).mp
                       ((schemeYoneda_morphism_isEtale_iff T.left.U (𝒰.X i) (𝒰.f i)).1
                         inferInstance)) htoX }
        U := 𝒰.X i
        chart := Iso.refl _ }
    let ai : ∀ i, Wi i ⟶ T.left := fun i => InducedCategory.homMk
      (EtaleSiteHom.ofComponents (AlgSpace.ofScheme.map (𝒰.f i) ≫ T.left.chart.inv)
        (fun _ _ => Iso.refl _) (by intros; exact Subsingleton.elim _ _))
    have hpre : ∀ i, AlgSpace.ofScheme.preimage
        ((Wi i).chart.inv ≫ (ai i).hom.φ ≫ T.left.chart.hom) =
          (show (Wi i).U = 𝒰.X i from rfl) ▸ (𝒰.f i) := by
      intro i
      have e1 : (Wi i).chart.inv ≫ (ai i).hom.φ ≫ T.left.chart.hom =
          AlgSpace.ofScheme.map (𝒰.f i) := by
        show (𝟙 _) ≫ (AlgSpace.ofScheme.map (𝒰.f i) ≫ T.left.chart.inv) ≫
          T.left.chart.hom = _
        simp [Category.assoc]
      rw [e1]
      show AlgSpace.ofScheme.preimage (AlgSpace.ofScheme.map (𝒰.f i)) = 𝒰.f i
      apply AlgSpace.ofScheme.map_injective
      rw [AlgSpace.ofScheme.map_preimage]
    have hcover := etaleRealizationCover_coversTop X T.left 𝒰 Wi ai (fun i => rfl) hpre
    have hmem := hcover (Over.mk (𝟙 T.left))
    rw [GrothendieckTopology.mem_over_iff] at hmem
    have hstep1 : Sieve.generate (Presieve.ofArrows Wi ai) ∈
        schemeObjectSite S T.left := by
      refine (schemeObjectSite S).superset_covering ?_ hmem
      intro Z₀ h hh
      rw [Sieve.overEquiv_iff, Sieve.mem_ofObjects_iff] at hh
      obtain ⟨⟨i, Y, φY⟩, ⟨a⟩⟩ := hh
      have ha : a.left ≫ Y.hom = h := by
        have h1 := Over.w a
        simpa using h1
      have hφ : φY.left ≫ ai i = Y.hom := Over.w φY
      refine ⟨Wi i, a.left ≫ φY.left, ai i, Presieve.ofArrows.mk i, ?_⟩
      calc (a.left ≫ φY.left) ≫ ai i = a.left ≫ Y.hom := by
            rw [Category.assoc, hφ]
        _ = h := ha
    have hstep2 : Sieve.generate (Presieve.ofArrows Wi ai) ≤
        Sieve.overEquiv T
          (Sieve.generate (fun (Y : Over W) (_ : Y ⟶ T) => IsAffine Y.left.U)) := by
      intro Z₀ h hh
      obtain ⟨Y₀, k, g, hg, rfl⟩ := hh
      obtain ⟨i⟩ := hg
      rw [Sieve.overEquiv_iff]
      have hb : (Sieve.generate
          (fun (Y : Over W) (_ : Y ⟶ T) => IsAffine Y.left.U))
          (Over.homMk (ai i) (by simp) :
            Over.mk (ai i ≫ T.hom) ⟶ T) :=
        ⟨Over.mk (ai i ≫ T.hom), 𝟙 _, Over.homMk (ai i) (by simp),
          show IsAffine (𝒰.X i) from inferInstance, by simp⟩
      have hcomp : (Over.homMk (k ≫ ai i) (by simp) :
            Over.mk ((k ≫ ai i) ≫ T.hom) ⟶ T) =
          (Over.homMk k (by simp [Category.assoc]) :
            Over.mk ((k ≫ ai i) ≫ T.hom) ⟶ Over.mk (ai i ≫ T.hom)) ≫
          (Over.homMk (ai i) (by simp) :
            Over.mk (ai i ≫ T.hom) ⟶ T) := by
        ext
        simp [Category.assoc]
      rw [hcomp]
      exact (Sieve.generate
        (fun (Y : Over W) (_ : Y ⟶ T) => IsAffine Y.left.U)).downward_closed hb _
    rw [GrothendieckTopology.mem_over_iff]
    exact (schemeObjectSite S).superset_covering hstep2 hstep1
  exact isIso_of_isIso_val_app_on _ _ hcov hcomp

/-- At a scheme object whose stored chart scheme is affine, the counit of the
associated-sheaf adjunction at the restricted realization is an isomorphism. -/
@[blueprint "etale_module_restriction_qc_affine_counit_iso"]
theorem etaleModuleRealizationOverAffineCounitIsIso (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent) :
    let S := (ofAlgSpace X).toSchPseudofunctor
    let R_sheaf : Sheaf (schemeObjectSite S) RingCat.{u + 1} :=
      ⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩
    let M := etaleModuleRealization X Z g N hN
    ∀ (W : InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object)),
      IsAffine W.U →
        IsIso ((associatedSheafAdjunction (R_sheaf.over W)
          Over.mkIdTerminal).counit.app (M.over W)) :=
  fun W hW => etaleModuleRealizationOverAffineCounitIsIsoOfComponent X Z g N hN W hW
    (etaleModuleRealizationOverAffineCounitIsIsoAtAffine X Z g N hN W hW)

end HodgeAtoms.Stack

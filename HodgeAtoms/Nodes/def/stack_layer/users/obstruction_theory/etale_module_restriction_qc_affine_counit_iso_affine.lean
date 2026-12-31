module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules_public.associatedSheafFunctor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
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
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_restriction_comparison_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.counit_app_bijective_of_tensor_comparison_affine
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_restriction_qc_affine_tensor_comparison_bijective

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- At an object over an affine-chart scheme object whose own stored chart scheme is
affine, the counit of the associated-sheaf adjunction at the restricted realization is an
isomorphism on sections. -/
@[blueprint "etale_module_restriction_qc_affine_counit_iso_affine"]
theorem etaleModuleRealizationOverAffineCounitIsIsoAtAffine (X : AlgSpace.{u})
    (Z : Scheme.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules)
    (hN : N.IsQuasicoherent) :
    let S := (ofAlgSpace X).toSchPseudofunctor
    let R_sheaf : Sheaf (schemeObjectSite S) RingCat.{u + 1} :=
      ⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩
    let M := etaleModuleRealization X Z g N hN
    ∀ (W : InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object)),
      IsAffine W.U → ∀ (T : Over W), IsAffine T.left.U →
        IsIso (((associatedSheafAdjunction (R_sheaf.over W)
          Over.mkIdTerminal).counit.app (M.over W)).val.app (op T)) := by
  intro S R_sheaf M W hW T hT
  classical
  have hbasis : ∀ Z : Over W,
      Sieve.generate (fun W' (_ : W' ⟶ Z) => IsAffine W'.left.U) ∈
        ((schemeObjectSite S).over W) Z := by
    intro Z
    let 𝒰 := Z.left.U.affineCover
    have hiso : ∀ {A B : AlgSpace.{u}} (e : A ≅ B), IsEtaleSpaceHom e.hom := by
      intro A B e
      refine isEtaleSpaceHom_of_isPullback e.hom (fun T₀ t => ?_)
      refine ⟨yoneda.obj T₀, IsAlgebraicSpace.yoneda_obj T₀, t ≫ e.inv.hom,
        yoneda.map (𝟙 T₀), ?_, ?_⟩
      · exact IsPullback.of_vert_isIso ⟨by simp [Category.assoc]⟩
      · exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 T₀)).2
          (inferInstance : Etale (𝟙 T₀))
    have htoX : IsRepresentableWith (HoldsViaSome @Etale) Z.left.toX := by
      have h1 : IsRepresentableWith (HoldsViaSome @Etale)
          (HodgeAtoms.Stack.ofPresheafHom Z.left.chart.inv.hom) :=
        (isEtaleSpaceHom_iff _).mp (hiso Z.left.chart.symm)
      exact compositionRepresentableEtale _ _ h1 Z.left.object.isEtale
    let Wi : 𝒰.I₀ → InducedCategory (AlgebraicSpaceEtaleObject S)
        (fun A : SchemeChartEtaleObjectData S => A.object) := fun i =>
      { object := { V := AlgSpace.ofScheme.obj (𝒰.X i)
                    v := (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝒰.f i))).vcomp
                      Z.left.toX
                    isEtale := compositionRepresentableEtale _ _
                     ((isEtaleSpaceHom_iff _).mp
                       ((schemeYoneda_morphism_isEtale_iff Z.left.U (𝒰.X i) (𝒰.f i)).1
                         inferInstance)) htoX }
        U := 𝒰.X i
        chart := Iso.refl _ }
    let ai : ∀ i, Wi i ⟶ Z.left := fun i => InducedCategory.homMk
      (EtaleSiteHom.ofComponents (AlgSpace.ofScheme.map (𝒰.f i) ≫ Z.left.chart.inv)
        (fun _ _ => Iso.refl _) (by intros; exact Subsingleton.elim _ _))
    have hpre : ∀ i, AlgSpace.ofScheme.preimage
        ((Wi i).chart.inv ≫ (ai i).hom.φ ≫ Z.left.chart.hom) =
          (show (Wi i).U = 𝒰.X i from rfl) ▸ (𝒰.f i) := by
      intro i
      have e1 : (Wi i).chart.inv ≫ (ai i).hom.φ ≫ Z.left.chart.hom =
          AlgSpace.ofScheme.map (𝒰.f i) := by
        show (𝟙 _) ≫ (AlgSpace.ofScheme.map (𝒰.f i) ≫ Z.left.chart.inv) ≫
          Z.left.chart.hom = _
        simp [Category.assoc]
      rw [e1]
      show AlgSpace.ofScheme.preimage (AlgSpace.ofScheme.map (𝒰.f i)) = 𝒰.f i
      apply AlgSpace.ofScheme.map_injective
      rw [AlgSpace.ofScheme.map_preimage]
    have hcover := etaleRealizationCover_coversTop X Z.left 𝒰 Wi ai (fun i => rfl) hpre
    have hmem := hcover (Over.mk (𝟙 Z.left))
    rw [GrothendieckTopology.mem_over_iff] at hmem
    have hstep1 : Sieve.generate (Presieve.ofArrows Wi ai) ∈
        schemeObjectSite S Z.left := by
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
        Sieve.overEquiv Z
          (Sieve.generate (fun (Y : Over W) (_ : Y ⟶ Z) => IsAffine Y.left.U)) := by
      intro Z₀ h hh
      obtain ⟨Y₀, k, g, hg, rfl⟩ := hh
      obtain ⟨i⟩ := hg
      rw [Sieve.overEquiv_iff]
      have hb : (Sieve.generate
          (fun (Y : Over W) (_ : Y ⟶ Z) => IsAffine Y.left.U))
          (Over.homMk (ai i) (by simp) :
            Over.mk (ai i ≫ Z.hom) ⟶ Z) :=
        ⟨Over.mk (ai i ≫ Z.hom), 𝟙 _, Over.homMk (ai i) (by simp),
          show IsAffine (𝒰.X i) from inferInstance, by simp⟩
      have hcomp : (Over.homMk (k ≫ ai i) (by simp) :
            Over.mk ((k ≫ ai i) ≫ Z.hom) ⟶ Z) =
          (Over.homMk k (by simp [Category.assoc]) :
            Over.mk ((k ≫ ai i) ≫ Z.hom) ⟶ Over.mk (ai i ≫ Z.hom)) ≫
          (Over.homMk (ai i) (by simp) :
            Over.mk (ai i ≫ Z.hom) ⟶ Z) := by
        ext
        simp [Category.assoc]
      rw [hcomp]
      exact (Sieve.generate
        (fun (Y : Over W) (_ : Y ⟶ Z) => IsAffine Y.left.U)).downward_closed hb _
    rw [GrothendieckTopology.mem_over_iff]
    exact (schemeObjectSite S).superset_covering hstep2 hstep1
  exact counitApp_bijective_of_tensorComparison_bijective (R_sheaf.over W)
    Over.mkIdTerminal (fun T : Over W => IsAffine T.left.U) hbasis (M.over W)
    (fun adj₁ T hT => etaleModuleRestrictionTensorComparisonBijective X Z g N hN W hW T hT adj₁) T hT

end HodgeAtoms.Stack

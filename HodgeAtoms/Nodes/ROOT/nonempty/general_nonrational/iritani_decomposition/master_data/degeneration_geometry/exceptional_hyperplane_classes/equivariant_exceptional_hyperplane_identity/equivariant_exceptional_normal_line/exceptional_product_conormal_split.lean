module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.lifted_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.Modules.Biprod
public import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.boundary_map_cartier_global_dual_biprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.affine_chart_conormal_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.conormal_square_section_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.product_center_affine_cotangent_b_desc_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.center_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_time_chart_unit_appLE
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.FullyFaithful
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.CategoryTheory.Monoidal.Closed.Unit
import TauCeti.CategoryTheory.Monoidal.Closed.Curry
import TauCeti.CategoryTheory.Monoidal.Closed.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.product_time_vanish
import StacksFrontier.AlgebraicGeometry.ModuleLimits.EventualMapEq
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DifferentialGradedToposDirectImageCofree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_flat_iso
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvariance.AffineEtaleDominating
import StacksFrontier.CategoryTheory.Monoidal.Rigid
import StacksFrontier.AlgebraicGeometry.Pushout.FlatSectionsDescent
import StacksCore.CategoryTheory.Limits.Shapes.BinaryBiproducts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.product_conormal_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.projective_time_chart
import StacksFrontier.RingTheory.GradedAlgebra.HomogeneousAnnihilator
import Oka.RingTheory.MvPolynomial.HomogeneousLocalization

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "pback" => Scheme.Modules.pullback

-- The linearization of the dual uses the inverse of the original action on sheaves.
local notation "dualMap[" f "," X "]" =>
  NatTrans.app (MonoidalClosed.pre f) (𝟙_ (Scheme.Modules X))

private theorem dualBiprodUnitIsoAux {W : Scheme.{0}} (M : W.Modules) :
    ∃ e : SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules)) ≅
        SheafOfModules.dual M ⊞ (𝟙_ W.Modules),
      e.hom ≫ biprod.fst =
        (MonoidalClosed.pre (biprod.inl : M ⟶ M ⊞ (𝟙_ W.Modules))).app
          (𝟙_ W.Modules) ∧
      e.hom ≫ biprod.snd =
        (MonoidalClosed.pre (biprod.inr : (𝟙_ W.Modules) ⟶ M ⊞ (𝟙_ W.Modules))).app
            (𝟙_ W.Modules) ≫
          (MonoidalClosed.unitIsoSelf (𝟙_ W.Modules)).hom := by
  let q : SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules)) ⟶
      SheafOfModules.dual M :=
    (MonoidalClosed.pre (biprod.inl : M ⟶ M ⊞ (𝟙_ W.Modules))).app (𝟙_ W.Modules)
  let s : SheafOfModules.dual M ⟶ SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules)) :=
    (MonoidalClosed.pre (biprod.fst : M ⊞ (𝟙_ W.Modules) ⟶ M)).app (𝟙_ W.Modules)
  let r0 : SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules)) ⟶
      (ihom (𝟙_ W.Modules)).obj (𝟙_ W.Modules) :=
    (MonoidalClosed.pre (biprod.inr : (𝟙_ W.Modules) ⟶ M ⊞ (𝟙_ W.Modules))).app
      (𝟙_ W.Modules)
  let r : SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules)) ⟶ (𝟙_ W.Modules) :=
    r0 ≫ (MonoidalClosed.unitIsoSelf (𝟙_ W.Modules)).hom
  let t : (𝟙_ W.Modules) ⟶ SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules)) :=
    MonoidalClosed.curry' (biprod.snd : M ⊞ (𝟙_ W.Modules) ⟶ (𝟙_ W.Modules))
  have hsq0 : s ≫ q = 𝟙 (SheafOfModules.dual M) := by
    have h : MonoidalClosed.pre (biprod.fst : M ⊞ (𝟙_ W.Modules) ⟶ M) ≫
        MonoidalClosed.pre (biprod.inl : M ⟶ M ⊞ (𝟙_ W.Modules)) = 𝟙 (ihom M) := by
      rw [← MonoidalClosed.pre_map, biprod.inl_fst, MonoidalClosed.pre_id]
    exact NatTrans.congr_app h (𝟙_ W.Modules)
  have hs0 : s ≫ r0 = @Zero.zero _ (CategoryTheory.Limits.HasZeroMorphisms.zero _ _) := by
    have h : MonoidalClosed.pre (biprod.fst : M ⊞ (𝟙_ W.Modules) ⟶ M) ≫
        MonoidalClosed.pre (biprod.inr : (𝟙_ W.Modules) ⟶ M ⊞ (𝟙_ W.Modules)) = 0 := by
      rw [← MonoidalClosed.pre_map]
      ext X
      simp only [biprod.inr_fst, CategoryTheory.MonoidalClosed.pre_app_zero]
      rfl
    have h2 := NatTrans.congr_app h (𝟙_ W.Modules)
    exact h2
  have hcurry'0 : ∀ {A B : W.Modules} [Closed A] [Closed B],
      MonoidalClosed.curry' (0 : A ⟶ B) = 0 := by
    intro A B _ _
    have hu0 : MonoidalClosed.uncurry
        (0 : (𝟙_ W.Modules) ⟶ (ihom A).obj B) = 0 := by
      show ((ihom.adjunction A).homEquiv _ _).symm 0 = 0
      rw [CategoryTheory.Adjunction.homEquiv_symm_apply]
      simp only [Functor.map_zero, Limits.zero_comp]
    have hcurry0 : MonoidalClosed.curry (0 : A ⊗ (𝟙_ W.Modules) ⟶ B) = 0 := by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_curry, hu0]
    show MonoidalClosed.curry ((ρ_ A).hom ≫ 0) = 0
    rw [comp_zero]
    exact hcurry0
  have htq : t ≫ q = @Zero.zero _ (CategoryTheory.Limits.HasZeroMorphisms.zero _ _) := by
    show MonoidalClosed.curry' (biprod.snd : M ⊞ (𝟙_ W.Modules) ⟶ (𝟙_ W.Modules)) ≫
      (MonoidalClosed.pre biprod.inl).app (𝟙_ W.Modules) =
        @Zero.zero _ (CategoryTheory.Limits.HasZeroMorphisms.zero _ _)
    rw [MonoidalClosed.curry'_pre_app, biprod.inl_snd]
    exact hcurry'0
  have htr0 : t ≫ r0 = MonoidalClosed.curry' (𝟙 (𝟙_ W.Modules)) := by
    show MonoidalClosed.curry' (biprod.snd : M ⊞ (𝟙_ W.Modules) ⟶ (𝟙_ W.Modules)) ≫
      (MonoidalClosed.pre biprod.inr).app (𝟙_ W.Modules) = _
    rw [MonoidalClosed.curry'_pre_app, biprod.inr_snd]
  have htr : t ≫ r = 𝟙 (𝟙_ W.Modules) := by
    have h1 : MonoidalClosed.curry' (𝟙 (𝟙_ W.Modules)) =
        (MonoidalClosed.unitIsoSelf (𝟙_ W.Modules)).inv := by
      rw [MonoidalClosed.unitIsoSelf_inv]
      simp only [MonoidalClosed.curry', Category.comp_id]
      congr 1
      monoidal_coherence
    calc t ≫ r = (t ≫ r0) ≫ (MonoidalClosed.unitIsoSelf (𝟙_ W.Modules)).hom :=
          (Category.assoc t r0 _).symm
      _ = MonoidalClosed.curry' (𝟙 (𝟙_ W.Modules)) ≫
            (MonoidalClosed.unitIsoSelf (𝟙_ W.Modules)).hom := by
          rw [htr0]
      _ = 𝟙 (𝟙_ W.Modules) := by rw [h1, Iso.inv_hom_id]
  have hsr : s ≫ r = @Zero.zero _ (CategoryTheory.Limits.HasZeroMorphisms.zero _ _) := by
    calc s ≫ r = (s ≫ r0) ≫ (MonoidalClosed.unitIsoSelf (𝟙_ W.Modules)).hom :=
          (Category.assoc s r0 _).symm
      _ = @Zero.zero _ (CategoryTheory.Limits.HasZeroMorphisms.zero _ _) := by
          rw [hs0]
          exact Limits.zero_comp
  let Φ : (SheafOfModules.dual M) ⊞ (𝟙_ W.Modules) ⟶
      SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules)) :=
    biprod.desc s t
  let Ψ : SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules)) ⟶
      (SheafOfModules.dual M) ⊞ (𝟙_ W.Modules) :=
    biprod.lift q r
  have hΦq : Φ ≫ q = biprod.fst := by
    apply biprod.hom_ext'
    · calc biprod.inl ≫ Φ ≫ q = (biprod.inl ≫ Φ) ≫ q :=
            (Category.assoc biprod.inl Φ q).symm
        _ = s ≫ q := by rw [show biprod.inl ≫ Φ = s from biprod.inl_desc s t]
        _ = 𝟙 _ := hsq0
        _ = biprod.inl ≫ biprod.fst :=
            (biprod.inl_fst (X := SheafOfModules.dual M) (Y := (𝟙_ W.Modules))).symm
    · exact (Category.assoc biprod.inr Φ q).symm.trans
        (by
          letI : HasBinaryBiproduct (SheafOfModules.dual M) (𝟙_ W.Modules) := inferInstance
          rw [show biprod.inr ≫ Φ = t from biprod.inr_desc s t]
          exact htq.trans (biprod.inr_fst (X := SheafOfModules.dual M)
            (Y := (𝟙_ W.Modules))).symm)
  have hΦr : Φ ≫ r = biprod.snd := by
    apply biprod.hom_ext'
    · calc biprod.inl ≫ Φ ≫ r = (biprod.inl ≫ Φ) ≫ r :=
            (Category.assoc biprod.inl Φ r).symm
        _ = s ≫ r := by rw [show biprod.inl ≫ Φ = s from biprod.inl_desc s t]
        _ = @Zero.zero _ (CategoryTheory.Limits.HasZeroMorphisms.zero _ _) := hsr
        _ = biprod.inl ≫ biprod.snd :=
            (biprod.inl_snd (X := SheafOfModules.dual M) (Y := (𝟙_ W.Modules))).symm
    · exact (Category.assoc biprod.inr Φ r).symm.trans
        (by
          letI : HasBinaryBiproduct (SheafOfModules.dual M) (𝟙_ W.Modules) := inferInstance
          rw [show biprod.inr ≫ Φ = t from biprod.inr_desc s t]
          exact htr.trans (biprod.inr_snd (X := SheafOfModules.dual M)
            (Y := (𝟙_ W.Modules))).symm)
  have hΦΨ : Φ ≫ Ψ = 𝟙 ((SheafOfModules.dual M) ⊞ (𝟙_ W.Modules)) := by
    apply biprod.hom_ext
    · calc (Φ ≫ Ψ) ≫ biprod.fst = Φ ≫ (Ψ ≫ biprod.fst) :=
            Category.assoc Φ Ψ biprod.fst
        _ = Φ ≫ q := by
            rw [show Ψ ≫ biprod.fst = q from biprod.lift_fst q r]
        _ = biprod.fst := hΦq
        _ = (𝟙 ((SheafOfModules.dual M) ⊞ (𝟙_ W.Modules))) ≫ biprod.fst :=
            (Category.id_comp biprod.fst).symm
    · calc (Φ ≫ Ψ) ≫ biprod.snd = Φ ≫ (Ψ ≫ biprod.snd) :=
            Category.assoc Φ Ψ biprod.snd
        _ = Φ ≫ r := by
            rw [show Ψ ≫ biprod.snd = r from biprod.lift_snd q r]
        _ = biprod.snd := hΦr
        _ = (𝟙 ((SheafOfModules.dual M) ⊞ (𝟙_ W.Modules))) ≫ biprod.snd :=
            (Category.id_comp biprod.snd).symm
  have hΨΦ : Ψ ≫ Φ = 𝟙 (SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules))) := by
    letI : (MonoidalCategory.tensorRight
        (SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules)))).IsLeftAdjoint :=
      ⟨_, ⟨Stacks.CategoryTheory.tensorRightIhomAdjunction _⟩⟩
    refine MonoidalClosed.uncurry_injective (A := M ⊞ (𝟙_ W.Modules : W.Modules))
      (X := (𝟙_ W.Modules)) (Y := SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules))) ?_
    have hc := @CategoryTheory.Limits.isColimitOfPreserves _ _ _ _ _ _ _
      (MonoidalCategory.tensorRight
        (SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules))))
      _ (BinaryBiproduct.isColimit M (𝟙_ W.Modules))
      (CategoryTheory.Limits.PreservesColimitsOfShape.preservesColimit
        (K := CategoryTheory.Limits.pair M (𝟙_ W.Modules))
        (F := MonoidalCategory.tensorRight
          (SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules)))))
    apply hc.hom_ext
    rintro ⟨b⟩
    cases b
    · have e1 := (@MonoidalClosed.uncurry_pre_app W.Modules _ inferInstance
          (M ⊞ (𝟙_ W.Modules : W.Modules)) M (𝟙_ W.Modules)
          (SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules))) _ _
          (Ψ ≫ Φ) biprod.inl).symm
      have e2 := @MonoidalClosed.uncurry_pre_app W.Modules _ inferInstance
          (M ⊞ (𝟙_ W.Modules : W.Modules)) M (𝟙_ W.Modules)
          (SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules))) _ _
          (𝟙 (SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules)))) biprod.inl
      have key : (biprod.inl : M ⟶ M ⊞ (𝟙_ W.Modules)) ▷
          SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules)) ≫
          MonoidalClosed.uncurry (Ψ ≫ Φ) =
        (biprod.inl : M ⟶ M ⊞ (𝟙_ W.Modules)) ▷
          SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules)) ≫
          MonoidalClosed.uncurry (𝟙 (SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules)))) := by
        rw [e1, ← e2]
        congr 1
        have hq : (Ψ ≫ Φ) ≫ q =
            (𝟙 (SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules)))) ≫ q := by
          rw [Category.assoc, hΦq, Category.id_comp]
          exact biprod.lift_fst q r
        exact hq
      exact key
    · have key2 : (Ψ ≫ Φ) ≫ r0 = r0 := by
        apply (cancel_mono (MonoidalClosed.unitIsoSelf (𝟙_ W.Modules)).hom).mp
        calc ((Ψ ≫ Φ) ≫ r0) ≫ (MonoidalClosed.unitIsoSelf (𝟙_ W.Modules)).hom =
              (Ψ ≫ Φ) ≫ (r0 ≫ (MonoidalClosed.unitIsoSelf (𝟙_ W.Modules)).hom) :=
              Category.assoc _ _ _
          _ = (Ψ ≫ Φ) ≫ r := rfl
          _ = Ψ ≫ (Φ ≫ r) := Category.assoc _ _ _
          _ = Ψ ≫ biprod.snd := by rw [hΦr]
          _ = r := biprod.lift_snd q r
          _ = r0 ≫ (MonoidalClosed.unitIsoSelf (𝟙_ W.Modules)).hom := rfl
      have e1 := (@MonoidalClosed.uncurry_pre_app W.Modules _ inferInstance
          (M ⊞ (𝟙_ W.Modules : W.Modules)) (𝟙_ W.Modules) (𝟙_ W.Modules)
          (SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules))) _ _
          (Ψ ≫ Φ) biprod.inr).symm
      have e2 := @MonoidalClosed.uncurry_pre_app W.Modules _ inferInstance
          (M ⊞ (𝟙_ W.Modules : W.Modules)) (𝟙_ W.Modules) (𝟙_ W.Modules)
          (SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules))) _ _
          (𝟙 (SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules)))) biprod.inr
      have key : (biprod.inr : (𝟙_ W.Modules) ⟶ M ⊞ (𝟙_ W.Modules)) ▷
          SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules)) ≫
          MonoidalClosed.uncurry (Ψ ≫ Φ) =
        (biprod.inr : (𝟙_ W.Modules) ⟶ M ⊞ (𝟙_ W.Modules)) ▷
          SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules)) ≫
          MonoidalClosed.uncurry (𝟙 (SheafOfModules.dual ((M ⊞ 𝟙_ W.Modules : W.Modules)))) := by
        rw [e1, ← e2]
        congr 1
      exact key
  exact ⟨⟨Ψ, Φ, hΨΦ, hΦΨ⟩, biprod.lift_fst q r, biprod.lift_snd q r⟩

set_option backward.isDefEq.respectTransparency false in
private theorem timeClassNaturality {U U' P P' : Scheme.{0}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {q : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i']
    (comm : i' ≫ q = h ≫ i) (V : P.Opens) (V' : P'.Opens) (hV' : V' ≤ q ⁻¹ᵁ V)
    (g : Γ(i.ker.sheaf, V)) (g' : Γ(i'.ker.sheaf, V'))
    (hg : (i'.ker.sheafι.val.app (Opposite.op V')).hom g' =
      (q.appLE V V' hV').hom ((i.ker.sheafι.val.app (Opposite.op V)).hom g))
    (hi : ⊤ ≤ i ⁻¹ᵁ V) (hi' : ⊤ ≤ i' ⁻¹ᵁ V') :
    (pullbackObjUnitIso h).inv ≫ (pback h).map
        ((unitHomEquivTop i.conormal.obj).symm
          (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
            (i.pullbackSectionsLE i.ker.sheaf V ⊤ hi g))) ≫
      Stack.conormalSquareMap comm =
      (unitHomEquivTop i'.conormal.obj).symm
        (Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.inv ⊤
          (i'.pullbackSectionsLE i'.ker.sheaf V' ⊤ hi' g')) := by
  let s := Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
    (i.pullbackSections i.ker.sheaf V g)
  have hs : (Scheme.Modules.presheaf i.conormal.obj).map (homOfLE hi).op s =
      Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
        (i.pullbackSectionsLE i.ker.sheaf V ⊤ hi g) := by
    simpa only [s, Scheme.Hom.pullbackSectionsLE_apply] using
      Stacks.AlgebraicGeometry.ModuleLimits.Hom_app_presheaf_map
        i.conormalObjIsoPullbackKer.inv hi (i.pullbackSections i.ker.sheaf V g)
  have hO : ⊤ ≤ h ⁻¹ᵁ (i ⁻¹ᵁ V) :=
    (show ⊤ ≤ h ⁻¹ᵁ ⊤ from le_top).trans
      ((TopologicalSpace.Opens.map h.base).map (homOfLE hi)).le
  have hpull : h.pullbackSections i.conormal.obj ⊤
      (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
        (i.pullbackSectionsLE i.ker.sheaf V ⊤ hi g)) =
      h.pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ V) ⊤ hO s := by
    rw [← hs]
    calc h.pullbackSections i.conormal.obj ⊤ _ =
        h.pullbackSectionsLE i.conormal.obj ⊤ ⊤ h.preimage_top.ge _ :=
          (Scheme.Hom.pullbackSectionsLE_top h i.conormal.obj _).symm
      _ = h.pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ V) ⊤ hO s :=
        h.pullbackSectionsLE_map i.conormal.obj (i ⁻¹ᵁ V) ⊤ hO (homOfLE hi) _ s
  have hform := conormalSquareMap_app_pullbackSectionsLE comm V V' hV' g g' hg ⊤ hO hi'
  apply (unitHomEquivTop i'.conormal.obj).injective
  let b : U'.Modules := (pback h).obj i.conormal.obj
  let v : 𝟙_ U'.Modules ⟶ b :=
    (pullbackObjUnitIso h).inv ≫ (pback h).map
      ((unitHomEquivTop i.conormal.obj).symm
        (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
          (i.pullbackSectionsLE i.ker.sheaf V ⊤ hi g)))
  have heval : (unitHomEquivTop i'.conormal.obj).symm
      (Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.inv ⊤
        (i'.pullbackSectionsLE i'.ker.sheaf V' ⊤ hi' g')) = v ≫ Stack.conormalSquareMap comm := by
    apply (unitHomEquivTop i'.conormal.obj).injective
    rw [Equiv.apply_symm_apply, unitHomEquivTop_comp]
    dsimp only [v]
    rw [← unitHomEquivTop_symm_pullbackSections, Equiv.apply_symm_apply, hpull]
    exact hform.symm
  simpa only [v, Category.assoc] using congrArg (unitHomEquivTop i'.conormal.obj) heval.symm

set_option backward.isDefEq.respectTransparency false in
theorem normalizedOpenConormalClass {B P P' : Scheme.{0}}
    (i : B ⟶ P) (i' : B ⟶ P') (q : P' ⟶ P)
    [IsClosedImmersion i] [IsClosedImmersion i'] [IsOpenImmersion q]
    (hq : i' ≫ q = i) (V : P.Opens) (hV : ⊤ ≤ q ⁻¹ᵁ V)
    (g : Γ(i.ker.sheaf, V)) (g' : Γ(i'.ker.sheaf, ⊤))
    (hg : (i'.ker.sheafι.val.app (Opposite.op ⊤)).hom g' =
      (q.appLE V ⊤ hV).hom ((i.ker.sheafι.val.app (Opposite.op V)).hom g))
    (hi : ⊤ ≤ i ⁻¹ᵁ V) (u : 𝟙_ B.Modules ⟶ i.conormal.obj)
    (hgen : (u ≫ (pullbackId B).inv.app _ ≫ Stack.conormalSquareMap
      (hq.trans (Category.id_comp _).symm)).app ⊤ (1 : Γ(B, ⊤)) =
      Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.inv ⊤
        (i'.pullbackSectionsLE i'.ker.sheaf ⊤ ⊤ le_top g')) :
    u = (unitHomEquivTop i.conormal.obj).symm
      (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
        (i.pullbackSectionsLE i.ker.sheaf V ⊤ hi g)) := by
  let comm : i' ≫ q = (𝟙 B) ≫ i := hq.trans (Category.id_comp _).symm
  have sq : IsPullback i' (𝟙 B) q i :=
    (Stacks.Etale.isPullback_of_comp_mono i q i' hq).flip
  haveI : IsIso (Stack.conormalSquareMap comm) := conormalSquareFlatIso sq
  let d := (pullbackId B).inv.app i.conormal.obj ≫ Stack.conormalSquareMap comm
  haveI : IsIso d := inferInstance
  let b : 𝟙_ B.Modules ⟶ i.conormal.obj :=
    (unitHomEquivTop i.conormal.obj).symm
      (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
        (i.pullbackSectionsLE i.ker.sheaf V ⊤ hi g))
  let b' : 𝟙_ B.Modules ⟶ i'.conormal.obj :=
    (unitHomEquivTop i'.conormal.obj).symm
      (Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.inv ⊤
        (i'.pullbackSectionsLE i'.ker.sheaf ⊤ ⊤ le_top g'))
  have hunit : (pullbackObjUnitIso (𝟙 B)).inv =
      (pullbackId B).inv.app (𝟙_ B.Modules) := by
    have e : pullbackObjUnitIso (𝟙 B) = (pullbackId B).app (𝟙_ B.Modules) :=
      Iso.ext (pullbackObjUnitIso_id B)
    exact congrArg Iso.inv e
  have htransport := timeClassNaturality comm V ⊤ hV g g' hg hi le_top
  change (pullbackObjUnitIso (𝟙 B)).inv ≫ (pback (𝟙 B)).map b ≫
    Stack.conormalSquareMap comm = b' at htransport
  have hb : b ≫ d = b' := by
    dsimp only [d]
    calc b ≫ ((pullbackId B).inv.app _ ≫ Stack.conormalSquareMap comm) =
        ((pullbackId B).inv.app (𝟙_ B.Modules) ≫ (pback (𝟙 B)).map b) ≫
          Stack.conormalSquareMap comm := by
            have hn : b ≫ (pullbackId B).inv.app i.conormal.obj =
                (pullbackId B).inv.app (𝟙_ B.Modules) ≫ (pback (𝟙 B)).map b := by
              simpa only [Functor.id_map] using (pullbackId B).inv.naturality b
            exact (Category.assoc b ((pullbackId B).inv.app i.conormal.obj)
              (Stack.conormalSquareMap comm)).symm.trans
              (congrArg (fun (k : (𝟙_ B.Modules) ⟶ (pback (𝟙 B)).obj i.conormal.obj) =>
                k ≫ Stack.conormalSquareMap comm) hn)
      _ = b' := by rw [← hunit]; exact htransport
  have hu : u ≫ d = b' := by
    apply (unitHomEquivTop i'.conormal.obj).injective
    rw [show unitHomEquivTop i'.conormal.obj b' =
      Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.inv ⊤
        (i'.pullbackSectionsLE i'.ker.sheaf ⊤ ⊤ le_top g') from
      Equiv.apply_symm_apply _ _]
    have heval : (u ≫ d).app ⊤ (1 : Γ(B, ⊤)) =
        Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.inv ⊤
          (i'.pullbackSectionsLE i'.ker.sheaf ⊤ ⊤ le_top g') := by
      dsimp only [d, comm]
      exact hgen
    rw [unitHomEquivTop_apply, ← Scheme.Modules.Hom.app_apply]
    exact heval
  apply (cancel_mono d).mp
  exact hu.trans hb.symm

set_option backward.isDefEq.respectTransparency false in
/-- The zero chart of the projective line over `ℂ` is an open immersion, and the time section of
the chart is the pullback of `x₁ / x₀`. -/
theorem projectiveZeroChartFacts :
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
    let x0 := MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)
    let x1 := MvPolynomial.X (R := ULift.{0} ℤ) (1 : Fin 2)
    let h0 := MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)
    let h1 := MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (1 : Fin 2)
    let R0 := CommRingCat.of (HomogeneousLocalization.Away 𝒜 x0)
    let ι0 := Proj.awayι 𝒜 x0 h0 Nat.zero_lt_one
    let P0 := pullback (terminal.from S) (terminal.from (Spec R0))
    let b0 := pullback.snd (terminal.from S) (terminal.from (Spec R0))
    let a0 : P0 ⟶ ProjectiveSpace (Fin 2) S :=
      pullback.lift (pullback.fst _ _) (b0 ≫ ι0) (terminal.hom_ext _ _)
    let U₀ := Proj.basicOpen 𝒜 x0
    let π₂ := pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
    let V := π₂ ⁻¹ᵁ U₀
    let t₀ := Proj.awayToSection 𝒜 x0 (HomogeneousLocalization.Away.mk 𝒜 h0 1 x1 h1)
    let r : Γ(ProjectiveSpace (Fin 2) S, V) := π₂.app U₀ t₀
    let t := b0.appTop ((Scheme.ΓSpecIso R0).inv
      (HomogeneousLocalization.Away.mk 𝒜 h0 1 x1 h1))
    ∃ hpre : a0 ⁻¹ᵁ V = ⊤, IsOpenImmersion a0 ∧ a0.appLE V ⊤ hpre.ge r = t := by
  intro 𝒜 x0 x1 h0 h1 R0 ι0 P0 b0 a0 U₀ π₂ V t₀ r t
  have ha0pre : a0 ⁻¹ᵁ V = ⊤ := by
    apply top_unique
    change ⊤ ≤ (a0 ≫ π₂) ⁻¹ᵁ U₀
    have hcomp : a0 ≫ π₂ = b0 ≫ ι0 := by
      exact pullback.lift_snd _ _ _
    rw [hcomp, Scheme.Hom.comp_preimage]
    exact (show ⊤ ≤ b0 ⁻¹ᵁ ⊤ from le_top).trans
      ((TopologicalSpace.Opens.map b0.base).map
        (homOfLE (Proj.top_le_awayι_preimage_basicOpen h0 Nat.zero_lt_one))).le
  haveI : IsOpenImmersion ι0 := by
    change IsOpenImmersion ((Proj.basicOpenIsoSpec 𝒜 x0 h0 Nat.zero_lt_one).inv ≫ U₀.ι)
    infer_instance
  let m := pullback.map (terminal.from S) (terminal.from (Spec R0))
    (terminal.from S) (terminal.from (Proj 𝒜)) (𝟙 S) ι0 (𝟙 _)
    (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  have ha0eq : a0 = m := by
    apply pullback.hom_ext
    · simp only [a0, m, pullback.map, pullback.lift_fst, Category.comp_id]
      exact (pullback.lift_fst _ _ _).symm
    · simp only [a0, m, pullback.map, pullback.lift_snd]
      exact (pullback.lift_snd _ _ _).symm
  haveI : IsOpenImmersion a0 := by
    rw [ha0eq]
    infer_instance
  have ha0t : a0.appLE V ⊤ ha0pre.ge r = t := by
    have hraw := exceptionalTimeChartUnitAppLE ha0pre
    change a0.appLE V ⊤ ha0pre.ge
      (π₂.appLE U₀ V le_rfl ((Proj.basicOpenIsoAway 𝒜 x0 h0 Nat.zero_lt_one).hom
        (HomogeneousLocalization.Away.mk 𝒜 h0 1 x1 h1))) = t at hraw
    rw [Proj.basicOpenIsoAway_hom, Scheme.Hom.appLE_eq_app] at hraw
    exact hraw
  exact ⟨ha0pre, inferInstance, ha0t⟩

set_option profiler true in
set_option backward.isDefEq.respectTransparency false in
/-- The conormal sheaf of the product centre `Z × {[1 : 0]}` in `X × ℙ¹` splits:
the pullback of the dual of `E = N ⊕ O` along the centre identification `eZ` is
the conormal of the centre, the first summand component is `conormalSquareMap`
of the first projection, and the second summand component is the transport of
the time unit `u` by `conormalSquareMap` of the second projection. The unit `u`
is required to be the time generator: on the zero chart `P0` of `ℙ¹`, at a closed
point `z0` over `[1 : 0]` where `t = v₁ / v₀` vanishes, the transport of `u` along
`conormalSquareMap` sends `1` to the conormal class of `t`. -/
@[blueprint "exceptional_product_conormal_split"]
theorem exceptional_product_conormal_split (X : Over S) (Z : X.left.IdealSheafData) :
    let P : Over S := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    let Y := X ⊗ P
    let fZ := Z.subschemeι ≫ X.hom
    let Zover : Over S := Over.mk fZ
    let zero := scalingActionEndpoint (B := S) (0 : Fin 2)
    let i : Zover ⊗ 𝟙_ (Over S) ⟶ Y := Over.homMk Z.subschemeι rfl ⊗ₘ zero
    let I := i.left.ker
    let x0 := MvPolynomial.X (R := ULift.{0} ℤ) (0 : Fin 2)
    let x1 := MvPolynomial.X (R := ULift.{0} ℤ) (1 : Fin 2)
    let h0 := MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)
    let h1 := MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (1 : Fin 2)
    let R0 := CommRingCat.of (HomogeneousLocalization.Away
      (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) x0)
    let ι0 := Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) x0 h0
      Nat.zero_lt_one
    let P0 := pullback (terminal.from S) (terminal.from (Spec R0))
    let b0 : P0 ⟶ Spec R0 := pullback.snd _ _
    let a0 : P0 ⟶ P.left :=
      pullback.lift (pullback.fst _ _) (b0 ≫ ι0) (terminal.hom_ext _ _)
    let t := b0.appTop ((Scheme.ΓSpecIso R0).inv
      (HomogeneousLocalization.Away.mk
        (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) h0 1 x1 h1))
    ∀ (eZ : I.subscheme ≅ Z.subscheme)
      (hx : I.subschemeι ≫ (fst X P).left = eZ.hom ≫ Z.subschemeι)
      (ht : I.subschemeι ≫ (snd X P).left = (eZ.hom ≫ fZ) ≫ zero.left)
      (hC : Scheme.Modules.isFiniteLocallyFree Z.subscheme
        (Scheme.Hom.conormal Z.subschemeι).obj)
      (hzcl : IsClosedImmersion zero.left),
    letI := hzcl
    ∀ (u : 𝟙_ (Scheme.Modules S) ⟶ (Scheme.Hom.conormal zero.left).obj)
      (z0 : S ⟶ P0) (hz0cl : IsClosedImmersion z0) (hz0 : z0 ≫ a0 = zero.left)
      (hm : t ∈ z0.ker.sections ⊤),
      letI := hz0cl
      (u ≫ (pullbackId S).inv.app _ ≫ Stack.conormalSquareMap
          (i := zero.left) (i' := z0) (q := a0) (h := 𝟙 S)
          (hz0.trans (Category.id_comp _).symm)).app ⊤ (1 : Γ(S, ⊤)) =
        Scheme.Modules.Hom.app z0.conormalObjIsoPullbackKer.inv ⊤
          (z0.pullbackSectionsLE z0.ker.sheaf ⊤ ⊤ le_top (z0.ker.sectionMk t hm)) →
      let C : Scheme.Modules _ := (Scheme.Hom.conormal Z.subschemeι).obj
      let N : Z.subscheme.Modules := SheafOfModules.dual C
      let O := 𝟙_ Z.subscheme.Modules
      let E := N ⊞ O
      let G : Z.subscheme.Modules := SheafOfModules.dual E
      let c : FiniteLocallyFreeSheaf Z.subscheme := ⟨C, hC⟩
      ∃ (split : (pback eZ.hom).obj G ≅ (Scheme.Hom.conormal I.subschemeι).obj),
        (pback eZ.hom).map (c.evalIso.hom.hom ≫
            dualMap[biprod.fst (X := N) (Y := O), Z.subscheme]) ≫
          split.hom = Stack.conormalSquareMap hx ∧
        (pback eZ.hom).map (dualMap[biprod.snd (X := N) (Y := O), Z.subscheme]) ≫
          split.hom =
          (pback eZ.hom).map ((λ_ (SheafOfModules.dual O)).inv ≫
            (CategoryTheory.ihom.ev O).app O) ≫
          (pullbackObjUnitIso eZ.hom).hom ≫
          (pullbackObjUnitIso (eZ.hom ≫ fZ)).inv ≫
          (pback (eZ.hom ≫ fZ)).map u ≫
          @Stack.conormalSquareMap _ _ _ _ _ _ _ _ hzcl _ ht := by
  intro P Y fZ Zover zero i I x0 x1 h0 h1 R0 ι0 P0 b0 a0 t eZ hx ht hC hzcl
  intro u z0 hz0cl hz0 hm hgen
  intro C N O E G c
  obtain ⟨eG, heGfst, heGsnd⟩ := dualBiprodUnitIsoAux N
  let tail' : (pback eZ.hom).obj O ⟶ (Scheme.Hom.conormal I.subschemeι).obj :=
    (pullbackObjUnitIso eZ.hom).hom ≫
      (pullbackObjUnitIso (eZ.hom ≫ fZ)).inv ≫
      (pback (eZ.hom ≫ fZ)).map u ≫
      @Stack.conormalSquareMap _ _ _ _ _ _ _ _ hzcl _ ht
  let f1 : (pback eZ.hom).obj (SheafOfModules.dual N) ⟶
      (Scheme.Hom.conormal I.subschemeι).obj :=
    (pback eZ.hom).map c.evalIso.inv.hom ≫ Stack.conormalSquareMap hx
  let pbHom := biprod.lift (X := (pback eZ.hom).obj (SheafOfModules.dual N))
    (Y := (pback eZ.hom).obj O) ((pback eZ.hom).map biprod.fst)
    ((pback eZ.hom).map biprod.snd)
  let Φ : (pback eZ.hom).obj G ⟶ (Scheme.Hom.conormal I.subschemeι).obj :=
    (pback eZ.hom).map eG.hom ≫ pbHom ≫ biprod.desc f1 tail'
  have hdescIso : IsIso (biprod.desc f1 tail') := by
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
    let π₂ := pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
    let U₀ := Proj.basicOpen 𝒜 (MvPolynomial.X 0)
    let t₀ := Proj.awayToSection 𝒜 (MvPolynomial.X 0)
      (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.isHomogeneous_X _ 0) 1
        (MvPolynomial.X (R := ULift.{0} ℤ) (1 : Fin 2)) (MvPolynomial.isHomogeneous_X _ _))
    let q := (snd X P).left ≫ π₂
    let j := I.subschemeι
    let f := eZ.hom ≫ fZ
    have hj : j ≫ q = f ≫ zero.left ≫ π₂ := by
      dsimp only [q, j, f]
      rw [← Category.assoc, ht, Category.assoc]
    obtain ⟨k, hk, hkU, hz, hrange, hr, hzero⟩ := projectiveTimeChart
    have hv : ⊤ ≤ j ⁻¹ᵁ (q ⁻¹ᵁ U₀) := by
      change ⊤ ≤ (j ≫ q) ⁻¹ᵁ U₀
      rw [hj]
      exact (show ⊤ ≤ f ⁻¹ᵁ ⊤ from le_top).trans
        ((TopologicalSpace.Opens.map f.base).map (homOfLE hz)).le
    have hm' : q.app U₀ t₀ ∈ j.ker.sections (q ⁻¹ᵁ U₀) := by
      apply (Scheme.Hom.mem_ker_sections_iff j).mpr
      let W := (j ≫ q) ⁻¹ᵁ U₀
      have hh : ⊤ ≤ (f ≫ (zero.left ≫ π₂)) ⁻¹ᵁ U₀ :=
        (show ⊤ ≤ f ⁻¹ᵁ ⊤ from le_top).trans
          ((TopologicalSpace.Opens.map f.base).map (homOfLE hz)).le
      have hc : (j ≫ q).appLE U₀ W le_rfl t₀ =
          f.appLE ⊤ W le_top ((zero.left ≫ π₂).appLE U₀ ⊤ hz t₀) := by
        have hc1 := ConcreteCategory.congr_hom
          (Stacks.AlgebraicGeometry.Scheme.Hom.appLE_congr_hom hj U₀ W le_rfl
            (le_top.trans hh)) t₀
        have hc2 := ConcreteCategory.congr_hom
          (Scheme.Hom.appLE_comp_appLE f (zero.left ≫ π₂) U₀ ⊤ W hz le_top) t₀
        exact hc1.trans hc2.symm
      rw [hzero, map_zero, Scheme.Hom.appLE_eq_app] at hc
      exact hc
    let g : Γ(j.ker.sheaf, q ⁻¹ᵁ U₀) := j.ker.sectionMk _ hm'
    have hg : j.ker.sheafι.app _ g = q.app U₀ t₀ :=
      j.ker.sheafι_app_sectionMk _ hm'
    let b₂ : 𝟙_ I.subscheme.Modules ⟶ j.conormal.obj :=
      (Scheme.Modules.unitHomEquivTop j.conormal.obj).symm
        (Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
          (j.pullbackSectionsLE j.ker.sheaf _ ⊤ hv g))
    have sq : IsPullback (fst X P).left q (terminal.from X.left) (terminal.from (Proj 𝒜)) := by
      have h₁ : IsPullback (fst X P).left (snd X P).left X.hom P.hom :=
        IsPullback.of_hasPullback X.hom P.hom
      have h₂ : IsPullback P.hom π₂ (terminal.from S) (terminal.from (Proj 𝒜)) :=
        IsPullback.of_hasPullback (terminal.from S) (terminal.from (Proj 𝒜))
      have hs := h₁.paste_vert h₂
      rw [terminal.hom_ext (X.hom ≫ terminal.from S) (terminal.from X.left)] at hs
      exact hs
    have hcover : IsIso (biprod.desc (Stack.conormalSquareMap hx) b₂) :=
      productConormalCover Z sq eZ hx k U₀ hrange t₀ hkU hr hv g hg
    have htime : tail' = (pullbackObjUnitIso eZ.hom).hom ≫ b₂ := by
      let V := π₂ ⁻¹ᵁ U₀
      let r : Γ(P.left, V) := π₂.app U₀ t₀
      have hzeroV : ⊤ ≤ zero.left ⁻¹ᵁ V := by
        change ⊤ ≤ (zero.left ≫ π₂) ⁻¹ᵁ U₀
        exact hz
      have hr : r ∈ zero.left.ker.sections V := by
        have h := productTimeVanishGeneral zero.left π₂ (𝟙 S) (zero.left ≫ π₂)
          (Category.id_comp _).symm U₀ t₀ hz hzero
        exact h.2
      let g₀ : Γ(zero.left.ker.sheaf, V) := zero.left.ker.sectionMk r hr
      let c₀ : Γ(zero.left.conormal.obj, ⊤) :=
        Scheme.Modules.Hom.app zero.left.conormalObjIsoPullbackKer.inv ⊤
          (zero.left.pullbackSectionsLE zero.left.ker.sheaf V ⊤ hzeroV g₀)
      have hu : u = (unitHomEquivTop zero.left.conormal.obj).symm c₀ := by
        obtain ⟨ha0pre, ha0open, ha0t⟩ := projectiveZeroChartFacts
        letI : IsOpenImmersion a0 := ha0open
        have hcompat : (z0.ker.sheafι.val.app (Opposite.op ⊤)).hom (z0.ker.sectionMk t hm) =
            (a0.appLE V ⊤ ha0pre.ge).hom
              ((zero.left.ker.sheafι.val.app (Opposite.op V)).hom g₀) := by
          change Scheme.Modules.Hom.app z0.ker.sheafι ⊤ (z0.ker.sectionMk t hm) =
            a0.appLE V ⊤ ha0pre.ge (Scheme.Modules.Hom.app zero.left.ker.sheafι V g₀)
          have ha0t' : a0.appLE V ⊤ ha0pre.ge r = t := ha0t
          exact (z0.ker.sheafι_app_sectionMk t hm).trans
            (ha0t'.symm.trans (congrArg (a0.appLE V ⊤ ha0pre.ge).hom
              (zero.left.ker.sheafι_app_sectionMk r hr).symm))
        exact normalizedOpenConormalClass zero.left z0 a0 hz0 V ha0pre.ge
          g₀ (z0.ker.sectionMk t hm) hcompat hzeroV u hgen
      have hg₀ : (j.ker.sheafι.val.app (Opposite.op (q ⁻¹ᵁ U₀))).hom g =
          ((snd X P).left.appLE V (q ⁻¹ᵁ U₀) le_rfl).hom
            ((zero.left.ker.sheafι.val.app (Opposite.op V)).hom g₀) := by
        change Scheme.Modules.Hom.app j.ker.sheafι _ g =
          (snd X P).left.appLE V (q ⁻¹ᵁ U₀) le_rfl
            (Scheme.Modules.Hom.app zero.left.ker.sheafι V g₀)
        rw [hg, show Scheme.Modules.Hom.app zero.left.ker.sheafι V g₀ = r from
          zero.left.ker.sheafι_app_sectionMk r hr]
        dsimp only [r, q, V]
        erw [Scheme.Hom.appLE_eq_app, Scheme.Hom.comp_app, ConcreteCategory.comp_apply]
      have htransport : (pullbackObjUnitIso f).inv ≫
          (pback f).map ((unitHomEquivTop zero.left.conormal.obj).symm c₀) ≫
          Stack.conormalSquareMap ht = b₂ := by
        exact timeClassNaturality ht V (q ⁻¹ᵁ U₀) le_rfl g₀ g hg₀ hzeroV hv
      dsimp only [tail']
      rw [hu]
      exact congrArg (fun v => (pullbackObjUnitIso eZ.hom).hom ≫ v) htransport
    have hfactor : biprod.desc f1 tail' =
        biprod.map ((pback eZ.hom).map c.evalIso.inv.hom)
          (pullbackObjUnitIso eZ.hom).hom ≫
          biprod.desc (Stack.conormalSquareMap hx) b₂ := by
      rw [Stacks.CategoryTheory.Limits.biprod.map_desc]
      rw [htime]
      rfl
    rw [hfactor]
    letI := hcover
    letI : IsIso (biprod.map ((pback eZ.hom).map c.evalIso.inv.hom)
        (pullbackObjUnitIso eZ.hom).hom) := by
      exact Iso.isIso_hom (biprod.mapIso
        ((pback eZ.hom).mapIso
          ⟨c.evalIso.inv.hom, c.evalIso.hom.hom,
            congrArg (fun φ => φ.hom) c.evalIso.inv_hom_id,
            congrArg (fun φ => φ.hom) c.evalIso.hom_inv_id⟩)
        (pullbackObjUnitIso eZ.hom))
    infer_instance
  have hΦdef : Φ = (pback eZ.hom).map eG.hom ≫ pbHom ≫ biprod.desc f1 tail' := rfl
  have hf1def : f1 = (pback eZ.hom).map c.evalIso.inv.hom ≫
      Stack.conormalSquareMap hx := rfl
  have htaildef : tail' = (pullbackObjUnitIso eZ.hom).hom ≫
      (pullbackObjUnitIso (eZ.hom ≫ fZ)).inv ≫
      (pback (eZ.hom ≫ fZ)).map u ≫
      @Stack.conormalSquareMap _ _ _ _ _ _ _ _ hzcl _ ht := rfl
  have heval : c.evalIso.hom.hom ≫ c.evalIso.inv.hom = 𝟙 C := by
    have h := Iso.hom_inv_id c.evalIso
    exact congrArg (fun φ : c ⟶ c => φ.hom) h
  have hpre0 : (MonoidalClosed.pre (biprod.fst : N ⊞ O ⟶ N)).app
        (𝟙_ Z.subscheme.Modules) ≫
      (MonoidalClosed.pre (biprod.inr : O ⟶ N ⊞ O)).app (𝟙_ Z.subscheme.Modules) = 0 := by
    have h : MonoidalClosed.pre (biprod.fst : N ⊞ O ⟶ N) ≫
        MonoidalClosed.pre (biprod.inr : O ⟶ N ⊞ O) = 0 := by
      rw [← MonoidalClosed.pre_map]
      ext X
      simp only [biprod.inr_fst, CategoryTheory.MonoidalClosed.pre_app_zero]
      rfl
    exact NatTrans.congr_app h _
  have hpre1 : (MonoidalClosed.pre (biprod.snd : N ⊞ O ⟶ O)).app
        (𝟙_ Z.subscheme.Modules) ≫
      (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ O)).app (𝟙_ Z.subscheme.Modules) = 0 := by
    have h : MonoidalClosed.pre (biprod.snd : N ⊞ O ⟶ O) ≫
        MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ O) = 0 := by
      rw [← MonoidalClosed.pre_map]
      ext X
      simp only [biprod.inl_snd, CategoryTheory.MonoidalClosed.pre_app_zero]
      rfl
    exact NatTrans.congr_app h _
  have hpreid1 : (MonoidalClosed.pre (biprod.fst : N ⊞ O ⟶ N)).app
        (𝟙_ Z.subscheme.Modules) ≫
      (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ O)).app (𝟙_ Z.subscheme.Modules) =
        𝟙 (SheafOfModules.dual N) := by
    have h : MonoidalClosed.pre (biprod.fst : N ⊞ O ⟶ N) ≫
        MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ O) = 𝟙 (ihom N) := by
      rw [← MonoidalClosed.pre_map, biprod.inl_fst, MonoidalClosed.pre_id]
    exact NatTrans.congr_app h _
  have hpreid2 : (MonoidalClosed.pre (biprod.snd : N ⊞ O ⟶ O)).app
        (𝟙_ Z.subscheme.Modules) ≫
      (MonoidalClosed.pre (biprod.inr : O ⟶ N ⊞ O)).app (𝟙_ Z.subscheme.Modules) =
        𝟙 (SheafOfModules.dual O) := by
    have h : MonoidalClosed.pre (biprod.snd : N ⊞ O ⟶ O) ≫
        MonoidalClosed.pre (biprod.inr : O ⟶ N ⊞ O) = 𝟙 (ihom O) := by
      rw [← MonoidalClosed.pre_map, biprod.inr_snd, MonoidalClosed.pre_id]
    exact NatTrans.congr_app h _
  have h1comp : dualMap[biprod.fst (X := N) (Y := O), Z.subscheme] ≫ eG.hom =
      biprod.inl := by
    apply biprod.hom_ext
    · calc (dualMap[biprod.fst (X := N) (Y := O), Z.subscheme] ≫ eG.hom) ≫
            biprod.fst =
          dualMap[biprod.fst (X := N) (Y := O), Z.subscheme] ≫ (eG.hom ≫ biprod.fst) :=
          Category.assoc _ _ _
        _ = dualMap[biprod.fst (X := N) (Y := O), Z.subscheme] ≫
            (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ O)).app
              (𝟙_ Z.subscheme.Modules) := by rw [heGfst]
        _ = 𝟙 _ := hpreid1
        _ = biprod.inl ≫ biprod.fst := biprod.inl_fst.symm
    · calc (dualMap[biprod.fst (X := N) (Y := O), Z.subscheme] ≫ eG.hom) ≫
            biprod.snd =
          dualMap[biprod.fst (X := N) (Y := O), Z.subscheme] ≫ (eG.hom ≫ biprod.snd) :=
          Category.assoc _ _ _
        _ = dualMap[biprod.fst (X := N) (Y := O), Z.subscheme] ≫
            ((MonoidalClosed.pre (biprod.inr : O ⟶ N ⊞ O)).app
              (𝟙_ Z.subscheme.Modules) ≫
              (MonoidalClosed.unitIsoSelf (𝟙_ Z.subscheme.Modules)).hom) := by
            rw [heGsnd]
        _ = (dualMap[biprod.fst (X := N) (Y := O), Z.subscheme] ≫
            (MonoidalClosed.pre (biprod.inr : O ⟶ N ⊞ O)).app
              (𝟙_ Z.subscheme.Modules)) ≫
              (MonoidalClosed.unitIsoSelf (𝟙_ Z.subscheme.Modules)).hom :=
            (Category.assoc _ _ _).symm
        _ = 0 := by rw [hpre0]; exact Limits.zero_comp
        _ = biprod.inl ≫ biprod.snd := biprod.inl_snd.symm
  have hmapinl : (pback eZ.hom).map biprod.inl ≫ pbHom =
        biprod.inl (X := (pback eZ.hom).obj (SheafOfModules.dual N))
          (Y := (pback eZ.hom).obj O) := by
    show (pback eZ.hom).map biprod.inl ≫
      biprod.lift ((pback eZ.hom).map biprod.fst) ((pback eZ.hom).map biprod.snd) = _
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, ← Functor.map_comp, biprod.inl_fst,
        CategoryTheory.Functor.map_id, biprod.inl_fst]
    · rw [Category.assoc, biprod.lift_snd, ← Functor.map_comp, biprod.inl_snd,
        Functor.map_zero, biprod.inl_snd]
  have heq1 : (pback eZ.hom).map (c.evalIso.hom.hom ≫
        dualMap[biprod.fst (X := N) (Y := O), Z.subscheme]) ≫ Φ =
      Stack.conormalSquareMap hx := by
    calc (pback eZ.hom).map (c.evalIso.hom.hom ≫
          dualMap[biprod.fst (X := N) (Y := O), Z.subscheme]) ≫ Φ
        = (pback eZ.hom).map c.evalIso.hom.hom ≫ (pback eZ.hom).map biprod.inl ≫
          pbHom ≫ biprod.desc f1 tail' := by
          rw [hΦdef, Functor.map_comp, ← Category.assoc, ← Functor.map_comp,
            ← Functor.map_comp, Category.assoc, h1comp, Functor.map_comp,
            Category.assoc] <;> rfl
      _ = (pback eZ.hom).map c.evalIso.hom.hom ≫
          (biprod.inl ≫ biprod.desc f1 tail') := by
          rw [← Category.assoc ((pback eZ.hom).map biprod.inl) _ (biprod.desc f1 tail')]
          exact congrArg (fun ψ => (pback eZ.hom).map c.evalIso.hom.hom ≫ ψ ≫
            biprod.desc f1 tail') hmapinl
      _ = (pback eZ.hom).map c.evalIso.hom.hom ≫ f1 := by
          rw [biprod.inl_desc]
      _ = Stack.conormalSquareMap hx := by
          rw [hf1def, ← Category.assoc, ← Functor.map_comp, heval,
            CategoryTheory.Functor.map_id]
          exact Category.id_comp _
  have hθ : (MonoidalClosed.unitIsoSelf O).hom =
      (λ_ (SheafOfModules.dual O)).inv ≫ (CategoryTheory.ihom.ev O).app O :=
    MonoidalClosed.unitIsoSelf_hom O
  have h2comp : dualMap[biprod.snd (X := N) (Y := O), Z.subscheme] ≫ eG.hom =
      (MonoidalClosed.unitIsoSelf O).hom ≫ biprod.inr := by
    apply biprod.hom_ext
    · calc (dualMap[biprod.snd (X := N) (Y := O), Z.subscheme] ≫ eG.hom) ≫
            biprod.fst =
          dualMap[biprod.snd (X := N) (Y := O), Z.subscheme] ≫ (eG.hom ≫ biprod.fst) :=
          Category.assoc _ _ _
        _ = dualMap[biprod.snd (X := N) (Y := O), Z.subscheme] ≫
            (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ O)).app
              (𝟙_ Z.subscheme.Modules) := by rw [heGfst]
        _ = 0 := by rw [hpre1]
        _ = (MonoidalClosed.unitIsoSelf O).hom ≫ biprod.inr ≫ biprod.fst := by
            simp only [biprod.inr_fst, Limits.comp_zero]
    · calc (dualMap[biprod.snd (X := N) (Y := O), Z.subscheme] ≫ eG.hom) ≫
            biprod.snd =
          dualMap[biprod.snd (X := N) (Y := O), Z.subscheme] ≫ (eG.hom ≫ biprod.snd) :=
          Category.assoc _ _ _
        _ = dualMap[biprod.snd (X := N) (Y := O), Z.subscheme] ≫
            ((MonoidalClosed.pre (biprod.inr : O ⟶ N ⊞ O)).app
              (𝟙_ Z.subscheme.Modules) ≫
              (MonoidalClosed.unitIsoSelf (𝟙_ Z.subscheme.Modules)).hom) := by
            rw [heGsnd]
        _ = (MonoidalClosed.unitIsoSelf (𝟙_ Z.subscheme.Modules)).hom := by
            rw [← Category.assoc, hpreid2]; exact Category.id_comp _
        _ = (MonoidalClosed.unitIsoSelf O).hom ≫ biprod.inr ≫ biprod.snd := by
            rw [biprod.inr_snd]; exact (Category.comp_id _).symm
  have hmapinr : (pback eZ.hom).map biprod.inr ≫ pbHom =
        biprod.inr (X := (pback eZ.hom).obj (SheafOfModules.dual N))
          (Y := (pback eZ.hom).obj O) := by
    show (pback eZ.hom).map biprod.inr ≫
      biprod.lift ((pback eZ.hom).map biprod.fst) ((pback eZ.hom).map biprod.snd) = _
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, ← Functor.map_comp, biprod.inr_fst,
        Functor.map_zero, biprod.inr_fst]
    · rw [Category.assoc, biprod.lift_snd, ← Functor.map_comp, biprod.inr_snd,
        CategoryTheory.Functor.map_id, biprod.inr_snd]
  have heq2 : (pback eZ.hom).map (dualMap[biprod.snd (X := N) (Y := O), Z.subscheme]) ≫ Φ =
      (pback eZ.hom).map ((λ_ (SheafOfModules.dual O)).inv ≫
          (CategoryTheory.ihom.ev O).app O) ≫
        (pullbackObjUnitIso eZ.hom).hom ≫
        (pullbackObjUnitIso (eZ.hom ≫ fZ)).inv ≫
        (pback (eZ.hom ≫ fZ)).map u ≫
        @Stack.conormalSquareMap _ _ _ _ _ _ _ _ hzcl _ ht := by
    rw [hΦdef, ← Category.assoc, ← Functor.map_comp, h2comp,
      Functor.map_comp, Category.assoc,
      ← Category.assoc ((pback eZ.hom).map biprod.inr) _ (biprod.desc f1 tail'),
      hmapinr, biprod.inr_desc, hθ, htaildef]
  have hpbIso : IsIso pbHom :=
    Stacks.CategoryTheory.Limits.biprod.isIso_lift_map (pback eZ.hom)
      (SheafOfModules.dual N) O
  have hΦiso : IsIso Φ := by
    haveI := hpbIso
    haveI := hdescIso
    exact inferInstanceAs (IsIso ((pback eZ.hom).map eG.hom ≫ pbHom ≫
      biprod.desc f1 tail'))
  letI := hΦiso
  exact ⟨asIso Φ, heq1, heq2⟩

end HodgeAtoms

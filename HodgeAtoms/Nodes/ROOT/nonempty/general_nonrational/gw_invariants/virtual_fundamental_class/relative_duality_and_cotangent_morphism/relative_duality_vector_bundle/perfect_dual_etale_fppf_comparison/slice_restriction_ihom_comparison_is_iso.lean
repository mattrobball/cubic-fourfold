module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_restriction_derived_monoidal_general
import Mathlib.CategoryTheory.Yoneda
import StacksFrontier.CategoryTheory.Adjunction.ProjectionFormulaOfClosed
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Closed
import StacksFrontier.CategoryTheory.Sites.Modules.ExtensionByZeroExactness
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPullback.DerivedPullbackProjectionFormula
import StacksFrontier.Topology.Sheaves.Cohomology.ExtensionByZero.DerivedAdjunction
import StacksFrontier.Homology.MapHomologicalComplexMonoidalTensorator
import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic
import TauCeti.CategoryTheory.Monoidal.Closed.ProjectionFormula
import StacksFrontier.CategoryTheory.Sites.Modules.SliceRestrictionColimits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
import TauCeti.Algebra.Homology.Monoidal.Braiding
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import StacksFrontier.Homology.DerivedCategory.ZeroDifferentialCoproduct
import Mathlib.CategoryTheory.Adjunction.Restrict
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.CoherentTensorExtension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.flat_cochain_localization

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TauCeti.SheafOfModules

namespace HodgeAtoms.Stack

universe u w w' v₁ v₂ u₁ u₂ u₃ u₄ v₃ v₄

/-- The internal-Hom comparison of a lax monoidal right adjoint is an isomorphism
when the mate of the projection formula for its left adjoint at the source object
is an isomorphism. -/
private theorem ihomComparison_isIso_of_leftProjection
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [MonoidalClosed C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [MonoidalClosed D]
    (F : C ⥤ D) [F.LaxMonoidal] (A : D ⥤ C) (h : A ⊣ F) (P : C)
    (hproj : ∀ Y : D, IsIso ((h.homEquiv (F.obj P ⊗ Y) (P ⊗ A.obj Y)).symm
      ((F.obj P ◁ h.unit.app Y) ≫ Functor.LaxMonoidal.μ F P (A.obj Y)))) :
    ∀ Q : C, IsIso ((F.ihomComparison P).app Q) := by
  intro Q
  apply CategoryTheory.isIso_of_yoneda_map_bijective
  intro Y
  set σ : A.obj (F.obj P ⊗ Y) ⟶ P ⊗ A.obj Y :=
    (h.homEquiv _ _).symm ((F.obj P ◁ h.unit.app Y) ≫
      Functor.LaxMonoidal.μ F P (A.obj Y)) with hσdef
  have : IsIso σ := hproj Y
  have hσ : h.homEquiv _ _ σ =
      (F.obj P ◁ h.unit.app Y) ≫ Functor.LaxMonoidal.μ F P (A.obj Y) := by
    rw [hσdef]; exact Equiv.apply_symm_apply _ _
  have hpre : Function.Bijective (fun f : (P ⊗ A.obj Y ⟶ Q) => σ ≫ f) :=
    Function.bijective_iff_has_inverse.2
      ⟨fun f => inv σ ≫ f, fun f => by simp, fun f => by simp⟩
  have hfun : (fun x : (Y ⟶ F.obj ((ihom P).obj Q)) => x ≫ (F.ihomComparison P).app Q) =
      (ihom.adjunction (F.obj P)).homEquiv Y (F.obj Q) ∘
        (h.homEquiv (F.obj P ⊗ Y) Q) ∘
        (fun f : (P ⊗ A.obj Y ⟶ Q) => σ ≫ f) ∘
        ((ihom.adjunction P).homEquiv (A.obj Y) Q).symm ∘
        (h.homEquiv Y ((ihom P).obj Q)).symm := by
    funext x
    simp only [Function.comp_apply]
    set a : A.obj Y ⟶ (ihom P).obj Q := (h.homEquiv Y ((ihom P).obj Q)).symm x with hadef
    have ha : h.unit.app Y ≫ F.map a = x := by
      have h1 : h.homEquiv Y ((ihom P).obj Q) a = x := Equiv.apply_symm_apply _ _
      rwa [Adjunction.homEquiv_unit] at h1
    have hsymmP : ((ihom.adjunction P).homEquiv (A.obj Y) Q).symm a =
        MonoidalClosed.uncurry a := by
      rw [Equiv.symm_apply_eq, MonoidalClosed.homEquiv_apply_eq,
        MonoidalClosed.curry_uncurry]
    have hL : MonoidalClosed.uncurry (x ≫ (F.ihomComparison P).app Q) =
        F.obj P ◁ x ≫ Functor.LaxMonoidal.μ F P ((ihom P).obj Q) ≫
          F.map ((ihom.ev P).app Q) := by
      rw [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        Functor.ihomComparison_ev]
    have hσunit : h.unit.app (F.obj P ⊗ Y) ≫ F.map σ =
        (F.obj P ◁ h.unit.app Y) ≫ Functor.LaxMonoidal.μ F P (A.obj Y) := by
      rw [← hσ, Adjunction.homEquiv_unit]
    have hR : MonoidalClosed.uncurry ((ihom.adjunction (F.obj P)).homEquiv Y (F.obj Q)
        (h.homEquiv (F.obj P ⊗ Y) Q
          (σ ≫ ((ihom.adjunction P).homEquiv (A.obj Y) Q).symm a))) =
        F.obj P ◁ x ≫ Functor.LaxMonoidal.μ F P ((ihom P).obj Q) ≫
          F.map ((ihom.ev P).app Q) := by
      calc MonoidalClosed.uncurry ((ihom.adjunction (F.obj P)).homEquiv Y (F.obj Q)
            (h.homEquiv (F.obj P ⊗ Y) Q
              (σ ≫ ((ihom.adjunction P).homEquiv (A.obj Y) Q).symm a)))
          = h.unit.app (F.obj P ⊗ Y) ≫ F.map (σ ≫ MonoidalClosed.uncurry a) := by
            rw [MonoidalClosed.homEquiv_apply_eq, MonoidalClosed.uncurry_curry, hsymmP,
              Adjunction.homEquiv_unit]
        _ = (F.obj P ◁ h.unit.app Y) ≫ Functor.LaxMonoidal.μ F P (A.obj Y) ≫
              F.map (P ◁ a) ≫ F.map ((ihom.ev P).app Q) := by
            rw [MonoidalClosed.uncurry_eq, Functor.map_comp, ← Category.assoc,
              hσunit, Functor.map_comp]
            simp only [Category.assoc]
        _ = (F.obj P ◁ h.unit.app Y) ≫
              (Functor.LaxMonoidal.μ F P (A.obj Y) ≫ F.map (P ◁ a)) ≫
              F.map ((ihom.ev P).app Q) := by
            simp only [Category.assoc]
        _ = (F.obj P ◁ h.unit.app Y) ≫
              (F.obj P ◁ F.map a ≫ Functor.LaxMonoidal.μ F P ((ihom P).obj Q)) ≫
              F.map ((ihom.ev P).app Q) := by
            rw [(Functor.LaxMonoidal.μ_natural_right F P a).symm]
        _ = ((F.obj P ◁ h.unit.app Y) ≫ F.obj P ◁ F.map a) ≫
              Functor.LaxMonoidal.μ F P ((ihom P).obj Q) ≫
              F.map ((ihom.ev P).app Q) := by
            simp only [Category.assoc]
        _ = F.obj P ◁ x ≫ Functor.LaxMonoidal.μ F P ((ihom P).obj Q) ≫
              F.map ((ihom.ev P).app Q) := by
            rw [← MonoidalCategory.whiskerLeft_comp, ha]
    apply MonoidalClosed.uncurry_injective
    rw [hL, hR]
  have hcompBij : Function.Bijective
      ((ihom.adjunction (F.obj P)).homEquiv Y (F.obj Q) ∘
        (h.homEquiv (F.obj P ⊗ Y) Q) ∘
        (fun f : (P ⊗ A.obj Y ⟶ Q) => σ ≫ f) ∘
        ((ihom.adjunction P).homEquiv (A.obj Y) Q).symm ∘
        (h.homEquiv Y ((ihom P).obj Q)).symm) :=
    ((ihom.adjunction (F.obj P)).homEquiv Y (F.obj Q)).bijective.comp
      (((h.homEquiv (F.obj P ⊗ Y) Q).bijective.comp hpre).comp
        (((ihom.adjunction P).homEquiv (A.obj Y) Q).symm.bijective.comp
          (h.homEquiv Y ((ihom P).obj Q)).symm.bijective))
  rw [← hfun] at hcompBij
  exact hcompBij

/-- The projection-formula mate of a lax monoidal right adjoint is an isomorphism
at every pair of objects if it is so at every pair coming from essentially
surjective functors into the two categories. -/
private theorem leftProjection_isIso_of_essSurj
    {C₀ : Type u₃} [Category.{v₃} C₀]
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D₀ : Type u₄} [Category.{v₄} D₀]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    (F : C ⥤ D) [F.LaxMonoidal] (A : D ⥤ C) (h : A ⊣ F)
    (LA : C₀ ⥤ C) [LA.EssSurj] (LB : D₀ ⥤ D) [LB.EssSurj]
    (hproj : ∀ (X : C₀) (Z : D₀), IsIso ((h.homEquiv
        (F.obj (LA.obj X) ⊗ LB.obj Z) (LA.obj X ⊗ A.obj (LB.obj Z))).symm
      ((F.obj (LA.obj X) ◁ h.unit.app (LB.obj Z)) ≫
        Functor.LaxMonoidal.μ F (LA.obj X) (A.obj (LB.obj Z))))) :
    ∀ (P : C) (Y : D), IsIso ((h.homEquiv (F.obj P ⊗ Y) (P ⊗ A.obj Y)).symm
      ((F.obj P ◁ h.unit.app Y) ≫ Functor.LaxMonoidal.μ F P (A.obj Y))) := by
  set σ : ∀ (P : C) (Y : D), A.obj (F.obj P ⊗ Y) ⟶ P ⊗ A.obj Y :=
    fun P Y => (h.homEquiv _ _).symm
      ((F.obj P ◁ h.unit.app Y) ≫ Functor.LaxMonoidal.μ F P (A.obj Y)) with hσdef
  have hσtrans : ∀ (P : C) (Y : D), h.homEquiv _ _ (σ P Y) =
      (F.obj P ◁ h.unit.app Y) ≫ Functor.LaxMonoidal.μ F P (A.obj Y) := by
    intro P Y
    show h.homEquiv _ _ ((h.homEquiv _ _).symm _) = _
    exact Equiv.apply_symm_apply _ _
  have hσnatP : ∀ {P P' : C} (f : P ⟶ P') (Y : D),
      A.map (F.map f ▷ Y) ≫ σ P' Y = σ P Y ≫ (f ▷ A.obj Y) := by
    intro P P' f Y
    apply (h.homEquiv (F.obj P ⊗ Y) (P' ⊗ A.obj Y)).injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
      hσtrans P' Y, hσtrans P Y]
    calc (F.map f ▷ Y) ≫ ((F.obj P' ◁ h.unit.app Y) ≫
          Functor.LaxMonoidal.μ F P' (A.obj Y))
        = ((F.map f ▷ Y) ≫ (F.obj P' ◁ h.unit.app Y)) ≫
          Functor.LaxMonoidal.μ F P' (A.obj Y) := (Category.assoc _ _ _).symm
      _ = ((F.obj P ◁ h.unit.app Y) ≫ (F.map f ▷ F.obj (A.obj Y))) ≫
          Functor.LaxMonoidal.μ F P' (A.obj Y) :=
          congrArg (· ≫ Functor.LaxMonoidal.μ F P' (A.obj Y))
            (MonoidalCategory.whisker_exchange (F.map f) (h.unit.app Y)).symm
      _ = (F.obj P ◁ h.unit.app Y) ≫ ((F.map f ▷ F.obj (A.obj Y)) ≫
          Functor.LaxMonoidal.μ F P' (A.obj Y)) := Category.assoc _ _ _
      _ = (F.obj P ◁ h.unit.app Y) ≫ (Functor.LaxMonoidal.μ F P (A.obj Y) ≫
          F.map (f ▷ A.obj Y)) := by
          rw [Functor.LaxMonoidal.μ_natural_left]
      _ = ((F.obj P ◁ h.unit.app Y) ≫ Functor.LaxMonoidal.μ F P (A.obj Y)) ≫
          F.map (f ▷ A.obj Y) := (Category.assoc _ _ _).symm
  have hσnatY : ∀ (P : C) {Y Y' : D} (g : Y ⟶ Y'),
      A.map (F.obj P ◁ g) ≫ σ P Y' = σ P Y ≫ (P ◁ A.map g) := by
    intro P Y Y' g
    apply (h.homEquiv (F.obj P ⊗ Y) (P ⊗ A.obj Y')).injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
      hσtrans P Y', hσtrans P Y]
    have hunit : g ≫ h.unit.app Y' = h.unit.app Y ≫ F.map (A.map g) := by
      have hn := h.unit.naturality g
      simpa only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map]
        using hn
    calc (F.obj P ◁ g) ≫ ((F.obj P ◁ h.unit.app Y') ≫
          Functor.LaxMonoidal.μ F P (A.obj Y'))
        = ((F.obj P ◁ g) ≫ (F.obj P ◁ h.unit.app Y')) ≫
          Functor.LaxMonoidal.μ F P (A.obj Y') := (Category.assoc _ _ _).symm
      _ = (F.obj P ◁ (g ≫ h.unit.app Y')) ≫
          Functor.LaxMonoidal.μ F P (A.obj Y') := by
          rw [MonoidalCategory.whiskerLeft_comp]
      _ = (F.obj P ◁ (h.unit.app Y ≫ F.map (A.map g))) ≫
          Functor.LaxMonoidal.μ F P (A.obj Y') := by rw [hunit]
      _ = ((F.obj P ◁ h.unit.app Y) ≫ (F.obj P ◁ F.map (A.map g))) ≫
          Functor.LaxMonoidal.μ F P (A.obj Y') := by
          rw [MonoidalCategory.whiskerLeft_comp]
      _ = (F.obj P ◁ h.unit.app Y) ≫ ((F.obj P ◁ F.map (A.map g)) ≫
          Functor.LaxMonoidal.μ F P (A.obj Y')) := Category.assoc _ _ _
      _ = (F.obj P ◁ h.unit.app Y) ≫ (Functor.LaxMonoidal.μ F P (A.obj Y) ≫
          F.map (P ◁ A.map g)) := by
          rw [Functor.LaxMonoidal.μ_natural_right]
      _ = ((F.obj P ◁ h.unit.app Y) ≫ Functor.LaxMonoidal.μ F P (A.obj Y)) ≫
          F.map (P ◁ A.map g) := (Category.assoc _ _ _).symm
  intro P Y
  show IsIso (σ P Y)
  set X : C₀ := LA.objPreimage P with hXdef
  set Z : D₀ := LB.objPreimage Y with hZdef
  have eP : LA.obj X ≅ P := LA.objObjPreimageIso P
  have eY : LB.obj Z ≅ Y := LB.objObjPreimageIso Y
  haveI : IsIso eP.hom := inferInstance
  haveI : IsIso eY.hom := inferInstance
  haveI : IsIso (σ (LA.obj X) (LB.obj Z)) := hproj X Z
  have hmid : IsIso (σ P (LB.obj Z)) := by
    have hnat := hσnatP eP.hom (LB.obj Z)
    haveI : IsIso (A.map (F.map eP.hom ▷ LB.obj Z) ≫ σ P (LB.obj Z)) := by
      rw [hnat]
      infer_instance
    haveI : IsIso (A.map (F.map eP.hom ▷ LB.obj Z)) := inferInstance
    exact IsIso.of_isIso_comp_left (A.map (F.map eP.hom ▷ LB.obj Z)) _
  haveI : IsIso (σ P (LB.obj Z)) := hmid
  have hnatY := hσnatY P eY.hom
  haveI : IsIso (A.map (F.obj P ◁ eY.hom) ≫ σ P Y) := by
    rw [hnatY]
    infer_instance
  haveI : IsIso (A.map (F.obj P ◁ eY.hom)) := inferInstance
  exact IsIso.of_isIso_comp_left (A.map (F.obj P ◁ eY.hom)) _

/-- Derived restriction of module sheaves to a slice has an exact left adjoint:
extension by zero along `Over.forget U`. Its derived functor is a left adjoint to
derived restriction, and the unit of the derived adjunction at `Q.obj K` is computed
by the degreewise unit through the localization comparisons. -/
private theorem sliceDerivedRestriction_hasExactLeftAdjoint
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} ((ringCatSheaf R).over U))] :
    letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf R) U).1.1
    letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
    ∃ (A : SheafOfModules.{u} ((ringCatSheaf R).over U) ⥤
        SheafOfModules.{u} (ringCatSheaf R))
      (hA : A ⊣ SheafOfModules.overFunctor (ringCatSheaf R) U)
      (hAdd : A.Additive) (hLimA : PreservesFiniteLimits A)
      (hColA : PreservesFiniteColimits A),
      letI := hAdd
      letI := hLimA
      letI := hColA
      ∃ (hD : A.mapDerivedCategory ⊣
        (SheafOfModules.overFunctor (ringCatSheaf R) U).mapDerivedCategory),
      ∀ K : CochainComplex (SheafOfModules.{u} ((ringCatSheaf R).over U)) ℤ,
        hD.unit.app (DerivedCategory.Q.obj K) =
          DerivedCategory.Q.map (((Stacks.CategoryTheory.Adjunction.mapHomologicalComplex hA) (ComplexShape.up ℤ)).unit.app K) ≫
            (SheafOfModules.overFunctor (ringCatSheaf R) U).mapDerivedCategoryFactors.inv.app
              ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
            (SheafOfModules.overFunctor (ringCatSheaf R) U).mapDerivedCategory.map
              (A.mapDerivedCategoryFactors.inv.app K) := by
  haveI : (SheafOfModules.pushforward.{u} (F := Over.forget U)
      (𝟙 ((ringCatSheaf R).over U))).IsRightAdjoint :=
    Stacks.Sites.ExtensionByZero.sheafRestrictionIsRightAdjoint J (ringCatSheaf R) U
  set A := SheafOfModules.pullback.{u} (F := Over.forget U)
    (𝟙 ((ringCatSheaf R).over U)) with hAdef
  have hadj : A ⊣ SheafOfModules.overFunctor (ringCatSheaf R) U :=
    SheafOfModules.pullbackPushforwardAdjunction (𝟙 ((ringCatSheaf R).over U))
  have hexA : exactFunctor _ _ A :=
    Stacks.Sites.ExtensionByZero.extensionByZero_exact J (ringCatSheaf R) U
  have hlimA : PreservesFiniteLimits A := ((exactFunctor_iff A).mp hexA).1
  have hcolA : PreservesFiniteColimits A := ((exactFunctor_iff A).mp hexA).2
  haveI := hlimA
  haveI := hcolA
  have haddA : A.Additive := A.additive_of_preserves_binary_products
  haveI := haddA
  haveI : PreservesFiniteLimits (SheafOfModules.overFunctor (ringCatSheaf R) U) :=
    (sliceModuleRestriction_exact (ringCatSheaf R) U).1.1
  haveI : PreservesFiniteColimits (SheafOfModules.overFunctor (ringCatSheaf R) U) :=
    (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
  refine ⟨A, hadj, haddA, hlimA, hcolA, Stacks.CategoryTheory.Adjunction.mapDerivedCategory hadj, ?_⟩
  intro K
  exact Stacks.CategoryTheory.Adjunction.mapDerivedCategory_unit_app_Q hadj K

/-- At the ordinary sheaf level, restriction of sheaves of modules to a slice
satisfies the projection formula for any left adjoint of restriction: the
transpose of `F(P) ◁ unit` followed by the tensorator is an isomorphism. -/
private theorem sliceRestriction_projection_isIso
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (A : SheafOfModules.{u} ((ringCatSheaf R).over U) ⥤
      SheafOfModules.{u} (ringCatSheaf R))
    (h : A ⊣ SheafOfModules.overFunctor (ringCatSheaf R) U)
    (P : SheafOfModules.{u} (ringCatSheaf R))
    (Y : SheafOfModules.{u} ((ringCatSheaf R).over U)) :
    letI : MonoidalCategory (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
      TauCeti.SheafOfModules.monoidalCategory (R.over U)
    letI : MonoidalClosed (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
      TauCeti.SheafOfModules.monoidalClosed (R.over U)
    letI : (SheafOfModules.overFunctor (ringCatSheaf R) U).Monoidal :=
      _root_.SheafOfModules.overFunctorMonoidal R U
    IsIso ((h.homEquiv
        ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj P ⊗ Y)
        (P ⊗ A.obj Y)).symm
      (((SheafOfModules.overFunctor (ringCatSheaf R) U).obj P ◁ h.unit.app Y) ≫
        Functor.LaxMonoidal.μ (SheafOfModules.overFunctor (ringCatSheaf R) U)
          P (A.obj Y))) := by
  letI : MonoidalCategory (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.monoidalCategory (R.over U)
  letI : MonoidalClosed (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.monoidalClosed (R.over U)
  letI : (SheafOfModules.overFunctor (ringCatSheaf R) U).Monoidal :=
    _root_.SheafOfModules.overFunctorMonoidal R U
  show IsIso ((h.homEquiv
      ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj P ⊗ Y)
      (P ⊗ A.obj Y)).symm
    (((SheafOfModules.overFunctor (ringCatSheaf R) U).obj P ◁ h.unit.app Y) ≫
      Functor.LaxMonoidal.μ (SheafOfModules.overFunctor (ringCatSheaf R) U)
        P (A.obj Y)))
  have hgen := Stacks.CategoryTheory.InternalHomTransfer.isIso_projection_of_tensorHomBijective_of_isIso
    (MonoidalCategory.tensoringRight _) (MonoidalCategory.tensoringRight _) h
    (fun X B => (Functor.Monoidal.μIso (SheafOfModules.overFunctor (ringCatSheaf R) U) B X).symm)
    (by
      intro X X' f B
      show (SheafOfModules.overFunctor (ringCatSheaf R) U).map (B ◁ f) ≫
          Functor.OplaxMonoidal.δ (SheafOfModules.overFunctor (ringCatSheaf R) U) B X' =
        Functor.OplaxMonoidal.δ (SheafOfModules.overFunctor (ringCatSheaf R) U) B X ≫
          ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj B ◁
            (SheafOfModules.overFunctor (ringCatSheaf R) U).map f)
      exact (Functor.OplaxMonoidal.δ_natural_right
        (SheafOfModules.overFunctor (ringCatSheaf R) U) B f).symm)
    (fun M => (ihom P).obj M) (fun M => (ihom.ev P).app M)
    (by
      intro M Z
      have hfun : (fun g : Z ⟶ (ihom P).obj M =>
          ((MonoidalCategory.tensoringRight _).map g).app P ≫ (ihom.ev P).app M) =
          ((ihom.adjunction P).homEquiv Z M).symm := by
        funext g
        have hsymm : ((ihom.adjunction P).homEquiv Z M).symm g =
            MonoidalClosed.uncurry g := by
          rw [Equiv.symm_apply_eq, MonoidalClosed.homEquiv_apply_eq,
            MonoidalClosed.curry_uncurry]
        have hmap : ((MonoidalCategory.tensoringRight _).map g).app P = P ◁ g := rfl
        rw [hmap, ← MonoidalClosed.uncurry_eq, ← hsymm]
      rw [hfun]
      exact Equiv.bijective _)
    (fun M => (ihom ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj P)).obj
      ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj M))
    (fun M => (ihom.ev ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj P)).app
      ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj M))
    (by
      intro M Z
      have hfun : (fun g : Z ⟶
            (ihom ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj P)).obj
              ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj M) =>
          ((MonoidalCategory.tensoringRight _).map g).app
              ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj P) ≫
            (ihom.ev ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj P)).app
              ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj M)) =
          ((ihom.adjunction ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj P)).homEquiv
            Z ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj M)).symm := by
        funext g
        have hsymm : ((ihom.adjunction
              ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj P)).homEquiv
              Z ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj M)).symm g =
            MonoidalClosed.uncurry g := by
          rw [Equiv.symm_apply_eq, MonoidalClosed.homEquiv_apply_eq,
            MonoidalClosed.curry_uncurry]
        have hmap : ((MonoidalCategory.tensoringRight _).map g).app
              ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj P) =
            (SheafOfModules.overFunctor (ringCatSheaf R) U).obj P ◁ g := rfl
        rw [hmap, ← MonoidalClosed.uncurry_eq, ← hsymm]
      rw [hfun]
      exact Equiv.bijective _)
    (fun M => ((SheafOfModules.overFunctor (ringCatSheaf R) U).ihomComparison P).app M)
    (by
      intro M
      exact Functor.ihomComparison_ev (SheafOfModules.overFunctor (ringCatSheaf R) U) P M)
    (by
      intro M
      have happ : IsIso ((P.overIhomComparison R U).app M) := inferInstance
      rw [_root_.SheafOfModules.overIhomComparison_def] at happ
      exact happ)
    Y
  simpa [Functor.Monoidal.μIso] using hgen

/-- The projection formula mate for an additive monoidal functor with additive left
adjoint, transported to cochain complexes: if the degreewise (module-level) projection
mate is an isomorphism for every pair of objects, then the corresponding mate for the
induced adjunction on cochain complexes, for the monoidal structure on complexes induced
by `F.mapHomologicalComplexMonoidal`, is an isomorphism. -/
private theorem cochain_projection_isIso
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Abelian C]
    [(curriedTensor C).Additive] [∀ X : C, ((curriedTensor C).obj X).Additive]
    [∀ (X₁ X₂ : GradedObject ℤ C), X₁.HasTensor X₂]
    [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
    [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
    [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), X₁.HasTensor₄ObjExt X₂ X₃ X₄]
    [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
    [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Abelian D]
    [(curriedTensor D).Additive] [∀ X : D, ((curriedTensor D).obj X).Additive]
    [∀ (X₁ X₂ : GradedObject ℤ D), X₁.HasTensor X₂]
    [∀ X : D, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).obj X)]
    [∀ X : D, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj X)]
    [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D), X₁.HasTensor₄ObjExt X₂ X₃ X₄]
    [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
    [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
    {F : C ⥤ D} [F.Additive] [F.Monoidal]
    [∀ n : ℤ, PreservesColimitsOfShape
      (Discrete ↥((ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹' {n})) F]
    {A : D ⥤ C} [A.Additive] (h : A ⊣ F)
    (hproj : ∀ (P₀ : C) (Y₀ : D), IsIso ((h.homEquiv (F.obj P₀ ⊗ Y₀)
      (P₀ ⊗ A.obj Y₀)).symm
      ((F.obj P₀ ◁ h.unit.app Y₀) ≫ Functor.LaxMonoidal.μ F P₀ (A.obj Y₀))))
    (P : CochainComplex C ℤ) (Y : CochainComplex D ℤ) :
    letI : (F.mapHomologicalComplex (ComplexShape.up ℤ)).Monoidal :=
      (Stacks.CategoryTheory.Functor.mapHomologicalComplexMonoidal F)
    IsIso ((((Stacks.CategoryTheory.Adjunction.mapHomologicalComplex h) (ComplexShape.up ℤ)).homEquiv
      (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ⊗ Y)
      (P ⊗ ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y))).symm
      ((((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ◁
          ((Stacks.CategoryTheory.Adjunction.mapHomologicalComplex h) (ComplexShape.up ℤ)).unit.app Y) ≫
        Functor.LaxMonoidal.μ (F.mapHomologicalComplex (ComplexShape.up ℤ)) P
          ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y))) := by
  set σc : (A.mapHomologicalComplex (ComplexShape.up ℤ)).obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P ⊗ Y) ⟶ P ⊗ (A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y :=
    (((Stacks.CategoryTheory.Adjunction.mapHomologicalComplex h) (ComplexShape.up ℤ)).homEquiv _ _).symm (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P ◁ ((Stacks.CategoryTheory.Adjunction.mapHomologicalComplex h) (ComplexShape.up ℤ)).unit.app Y) ≫
      Functor.LaxMonoidal.μ (F.mapHomologicalComplex (ComplexShape.up ℤ)) P ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y)) with hσdef
  have hunitf : ∀ (W : CochainComplex D ℤ) (q : ℤ),
      (((Stacks.CategoryTheory.Adjunction.mapHomologicalComplex h) (ComplexShape.up ℤ)).unit.app W).f q = h.unit.app (W.X q) := fun _ _ => rfl
  have hσtrans : ((Stacks.CategoryTheory.Adjunction.mapHomologicalComplex h) (ComplexShape.up ℤ)).homEquiv _ _ σc =
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P ◁ ((Stacks.CategoryTheory.Adjunction.mapHomologicalComplex h) (ComplexShape.up ℤ)).unit.app Y) ≫ Functor.LaxMonoidal.μ (F.mapHomologicalComplex (ComplexShape.up ℤ)) P ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) := by
    rw [hσdef]; exact Equiv.apply_symm_apply _ _
  have hσf : ∀ n : ℤ, h.unit.app (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P ⊗ Y).X n) ≫ F.map (σc.f n) =
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P ◁ ((Stacks.CategoryTheory.Adjunction.mapHomologicalComplex h) (ComplexShape.up ℤ)).unit.app Y).f n ≫ (Functor.LaxMonoidal.μ (F.mapHomologicalComplex (ComplexShape.up ℤ)) P ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y)).f n := by
    intro n
    have h1 := ((Stacks.CategoryTheory.Adjunction.mapHomologicalComplex h) (ComplexShape.up ℤ)).homEquiv_unit (X := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P ⊗ Y) (Y := P ⊗ (A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) (f := σc)
    rw [hσtrans] at h1
    have h2 := congrArg (fun φ => φ.f n) h1
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f] at h2
    rw [hunitf] at h2
    exact h2.symm
  have hιΦ : ∀ (p q n : ℤ) (hpq : p + q = n),
      HomologicalComplex.ιTensorObj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) Y p q n hpq ≫
        (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P ◁ ((Stacks.CategoryTheory.Adjunction.mapHomologicalComplex h) (ComplexShape.up ℤ)).unit.app Y).f n ≫ (Functor.LaxMonoidal.μ (F.mapHomologicalComplex (ComplexShape.up ℤ)) P ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y)).f n) =
        (F.obj (P.X p) ◁ h.unit.app (Y.X q)) ≫
          Functor.LaxMonoidal.μ F (P.X p) (A.obj (Y.X q)) ≫
            F.map (HomologicalComplex.ιTensorObj P ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) p q n hpq) := by
    intro p q n hpq
    have hw : HomologicalComplex.ιTensorObj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) Y p q n hpq ≫
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P ◁ ((Stacks.CategoryTheory.Adjunction.mapHomologicalComplex h) (ComplexShape.up ℤ)).unit.app Y).f n =
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P).X p ◁ (((Stacks.CategoryTheory.Adjunction.mapHomologicalComplex h) (ComplexShape.up ℤ)).unit.app Y).f q ≫
          HomologicalComplex.ιTensorObj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y)) p q n hpq :=
      Stacks.HomologicalComplex.Monoidal.ι_whiskerLeft ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) (((Stacks.CategoryTheory.Adjunction.mapHomologicalComplex h) (ComplexShape.up ℤ)).unit.app Y) p q n hpq
    have hmu : HomologicalComplex.ιTensorObj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y)) p q n hpq ≫
        (Functor.LaxMonoidal.μ (F.mapHomologicalComplex (ComplexShape.up ℤ)) P ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y)).f n =
        Functor.LaxMonoidal.μ F (P.X p) (((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y).X q) ≫
          F.map (HomologicalComplex.ιTensorObj P ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) p q n hpq) :=
      Stacks.CategoryTheory.Functor.ι_mu_mapHomologicalComplex F P ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) p q n hpq
    rw [← Category.assoc, hw, hunitf, Category.assoc, hmu]
    simp only [Functor.mapHomologicalComplex_obj_X]
  have hkey : ∀ (p q n : ℤ) (hpq : p + q = n),
      A.map (HomologicalComplex.ιTensorObj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) Y p q n hpq) ≫ σc.f n =
        ((h.homEquiv (F.obj (P.X p) ⊗ Y.X q) (P.X p ⊗ A.obj (Y.X q))).symm
          ((F.obj (P.X p) ◁ h.unit.app (Y.X q)) ≫
            Functor.LaxMonoidal.μ F (P.X p) (A.obj (Y.X q)))) ≫
          HomologicalComplex.ιTensorObj P ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) p q n hpq := by
    intro p q n hpq
    set σmod : A.obj (F.obj (P.X p) ⊗ Y.X q) ⟶ P.X p ⊗ A.obj (Y.X q) :=
      (h.homEquiv _ _).symm ((F.obj (P.X p) ◁ h.unit.app (Y.X q)) ≫
        Functor.LaxMonoidal.μ F (P.X p) (A.obj (Y.X q))) with hσmoddef
    have hσmodtrans : h.unit.app (F.obj (P.X p) ⊗ Y.X q) ≫ F.map σmod =
        (F.obj (P.X p) ◁ h.unit.app (Y.X q)) ≫
          Functor.LaxMonoidal.μ F (P.X p) (A.obj (Y.X q)) := by
      have h1 := h.homEquiv_unit (X := F.obj (P.X p) ⊗ Y.X q)
        (Y := P.X p ⊗ A.obj (Y.X q)) (f := σmod)
      have h2 : h.homEquiv _ _ σmod =
          (F.obj (P.X p) ◁ h.unit.app (Y.X q)) ≫
            Functor.LaxMonoidal.μ F (P.X p) (A.obj (Y.X q)) := by
        rw [hσmoddef]; exact Equiv.apply_symm_apply _ _
      rw [h2] at h1
      exact h1.symm
    have hunitι : h.unit.app (F.obj (P.X p) ⊗ Y.X q) ≫
        F.map (A.map (HomologicalComplex.ιTensorObj
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) Y p q n hpq)) =
        HomologicalComplex.ιTensorObj
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) Y p q n hpq ≫
          h.unit.app ((((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ⊗ Y).X n) := by
      have hn := h.unit.naturality (HomologicalComplex.ιTensorObj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) Y p q n hpq)
      simp only [Functor.id_map, Functor.comp_map] at hn
      exact hn.symm
    have hL : h.unit.app (F.obj (P.X p) ⊗ Y.X q) ≫
        F.map (A.map (HomologicalComplex.ιTensorObj
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) Y p q n hpq) ≫
          σc.f n) =
        (F.obj (P.X p) ◁ h.unit.app (Y.X q)) ≫
          Functor.LaxMonoidal.μ F (P.X p) (A.obj (Y.X q)) ≫
            F.map (HomologicalComplex.ιTensorObj P
              ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) p q n hpq) := by
      rw [Functor.map_comp, ← Category.assoc, hunitι, Category.assoc, hσf n,
        hιΦ p q n hpq]
    have hR : h.unit.app (F.obj (P.X p) ⊗ Y.X q) ≫
        F.map (σmod ≫ HomologicalComplex.ιTensorObj P
          ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) p q n hpq) =
        (F.obj (P.X p) ◁ h.unit.app (Y.X q)) ≫
          Functor.LaxMonoidal.μ F (P.X p) (A.obj (Y.X q)) ≫
            F.map (HomologicalComplex.ιTensorObj P
              ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) p q n hpq) := by
      rw [Functor.map_comp, ← Category.assoc, hσmodtrans, Category.assoc]
    apply (h.homEquiv (F.obj (P.X p) ⊗ Y.X q)
      ((P ⊗ (A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y).X n)).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, hL, hR]
  have hιeq : ∀ (p q n : ℤ) (hpq : p + q = n),
      HomologicalComplex.ιTensorObj P
          ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) p q n hpq =
        GradedObject.Monoidal.ιTensorObj P.X
          (((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y).X) p q n hpq :=
    fun _ _ _ _ => rfl
  have hιeqD : ∀ (p q n : ℤ) (hpq : p + q = n),
      GradedObject.Monoidal.ιTensorObj
          (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P).X)
          (((𝟭 (CochainComplex D ℤ)).obj Y).X) p q n hpq =
        HomologicalComplex.ιTensorObj
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
          ((𝟭 (CochainComplex D ℤ)).obj Y) p q n hpq :=
    fun _ _ _ _ => rfl
  have hιeqD2 : ∀ (p q n : ℤ) (hpq : p + q = n),
      HomologicalComplex.ιTensorObj
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P)
          ((𝟭 (CochainComplex D ℤ)).obj Y) p q n hpq =
        HomologicalComplex.ιTensorObj
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) Y p q n hpq :=
    fun _ _ _ _ => rfl
  have hunitιAll : ∀ (p q n : ℤ) (hpq : p + q = n),
      h.unit.app (F.obj (P.X p) ⊗ Y.X q) ≫
        F.map (A.map (HomologicalComplex.ιTensorObj
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) Y p q n hpq)) =
        HomologicalComplex.ιTensorObj
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) Y p q n hpq ≫
          h.unit.app ((((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ⊗ Y).X n) := by
    intro p q n hpq
    have hn := h.unit.naturality (HomologicalComplex.ιTensorObj
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) Y p q n hpq)
    simp only [Functor.id_map, Functor.comp_map] at hn
    exact hn.symm
  have hσmodtransAll : ∀ (p q : ℤ),
      h.unit.app (F.obj (P.X p) ⊗ Y.X q) ≫
        F.map ((h.homEquiv (F.obj (P.X p) ⊗ Y.X q) (P.X p ⊗ A.obj (Y.X q))).symm
          ((F.obj (P.X p) ◁ h.unit.app (Y.X q)) ≫
            Functor.LaxMonoidal.μ F (P.X p) (A.obj (Y.X q)))) =
        (F.obj (P.X p) ◁ h.unit.app (Y.X q)) ≫
          Functor.LaxMonoidal.μ F (P.X p) (A.obj (Y.X q)) := by
    intro p q
    have h1 := h.homEquiv_unit (X := F.obj (P.X p) ⊗ Y.X q)
      (Y := P.X p ⊗ A.obj (Y.X q))
      (f := (h.homEquiv (F.obj (P.X p) ⊗ Y.X q) (P.X p ⊗ A.obj (Y.X q))).symm
        ((F.obj (P.X p) ◁ h.unit.app (Y.X q)) ≫
          Functor.LaxMonoidal.μ F (P.X p) (A.obj (Y.X q))))
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm
  have hdeg : ∀ n : ℤ, IsIso (σc.f n) := by
    intro n
    refine ⟨⟨GradedObject.Monoidal.tensorObjDesc (fun p q hpq =>
      @inv _ _ _ _ ((h.homEquiv (F.obj (P.X p) ⊗ Y.X q) (P.X p ⊗ A.obj (Y.X q))).symm
        ((F.obj (P.X p) ◁ h.unit.app (Y.X q)) ≫
          Functor.LaxMonoidal.μ F (P.X p) (A.obj (Y.X q)))) (hproj (P.X p) (Y.X q)) ≫
        A.map (HomologicalComplex.ιTensorObj
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) Y p q n hpq)), ?_, ?_⟩⟩
    · have hΦτ : ((((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P ◁
            ((Stacks.CategoryTheory.Adjunction.mapHomologicalComplex h) (ComplexShape.up ℤ)).unit.app Y).f n ≫
          (Functor.LaxMonoidal.μ (F.mapHomologicalComplex (ComplexShape.up ℤ)) P
            ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y)).f n) ≫
          F.map (GradedObject.Monoidal.tensorObjDesc (fun p q hpq =>
            @inv _ _ _ _ ((h.homEquiv (F.obj (P.X p) ⊗ Y.X q)
                (P.X p ⊗ A.obj (Y.X q))).symm
              ((F.obj (P.X p) ◁ h.unit.app (Y.X q)) ≫
                Functor.LaxMonoidal.μ F (P.X p) (A.obj (Y.X q)))) (hproj (P.X p) (Y.X q)) ≫
              A.map (HomologicalComplex.ιTensorObj
                ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) Y p q n hpq)))) =
          h.unit.app ((((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ⊗ Y).X n) := by
        apply GradedObject.Monoidal.tensorObj_ext
        intro p q hpq
        conv_lhs => rw [← Category.assoc, hιeqD p q n hpq, hιeqD2 p q n hpq, hιΦ p q n hpq]
        rw [hιeq p q n hpq]
        simp only [Category.assoc, ← Functor.map_comp,
          GradedObject.Monoidal.ι_tensorObjDesc]
        rw [Functor.map_comp]
        conv_lhs => rw [← Category.assoc]
        conv_lhs => rw (occs := [1]) [← hσmodtransAll p q]
        conv_lhs => rw [Category.assoc _ (F.map ((h.homEquiv (F.obj (P.X p) ⊗ Y.X q)
            (P.X p ⊗ A.obj (Y.X q))).symm ((F.obj (P.X p) ◁ h.unit.app (Y.X q)) ≫
              Functor.LaxMonoidal.μ F (P.X p) (A.obj (Y.X q))))) _,
          ← Functor.map_comp, ← Functor.map_comp, IsIso.hom_inv_id_assoc]
        rw [hunitιAll p q n hpq, ← hιeqD2 p q n hpq, ← hιeqD p q n hpq]
      apply (h.homEquiv ((((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ⊗ Y).X n)
        (A.obj ((((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ⊗ Y).X n))).injective
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp,
        ← Category.assoc, hσf n, hΦτ]
      simp
    · apply GradedObject.Monoidal.tensorObj_ext
      intro p q hpq
      conv_lhs => rw [← Category.assoc, GradedObject.Monoidal.ι_tensorObjDesc]
      simp only [Category.assoc, hkey p q n hpq]
      simp only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp, Category.comp_id]
      rw [← hιeq p q n hpq]
      exact (Category.comp_id _).symm
  haveI := hdeg
  have hiso : IsIso σc := HomologicalComplex.Hom.isIso_of_components σc
  rw [hσdef] at hiso
  exact hiso

set_option synthInstance.maxSize 512 in
set_option backward.isDefEq.respectTransparency false in
/-- The exact left adjoint to slice restriction sends a K-flat complex with flat
terms on the slice to a K-flat complex with flat terms on the base: at the level of
objects this is the projection formula, and at the level of complexes it is the
cochain projection formula applied to a test acyclic complex on the base. -/
private theorem sliceLeftAdjoint_preserves_flatKFlat
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} ((ringCatSheaf R).over U))]
    (A : SheafOfModules.{u} ((ringCatSheaf R).over U) ⥤
      SheafOfModules.{u} (ringCatSheaf R))
    (hA : A ⊣ SheafOfModules.overFunctor (ringCatSheaf R) U)
    (hAdd : A.Additive) (hLimA : PreservesFiniteLimits A)
    (hColA : PreservesFiniteColimits A) :
    letI := hAdd
    letI := hLimA
    letI := hColA
    letI : MonoidalCategory (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
      TauCeti.SheafOfModules.monoidalCategory (R.over U)
    letI : MonoidalPreadditive (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
      TauCeti.SheafOfModules.monoidalPreadditive (R.over U)
    letI : (SheafOfModules.overFunctor (ringCatSheaf R) U).Monoidal :=
      _root_.SheafOfModules.overFunctorMonoidal R U
    ∀ Y : CochainComplex (SheafOfModules.{u} ((ringCatSheaf R).over U)) ℤ,
      Y.IsKFlat → (∀ n, Flat (R.over U) (Y.X n)) →
      CochainComplex.IsKFlat ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) ∧
        ∀ n, Flat R (((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y).X n) := by
  letI : MonoidalCategory (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.monoidalCategory (R.over U)
  letI : MonoidalPreadditive (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.monoidalPreadditive (R.over U)
  letI : SymmetricCategory (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.symmetricCategory (R.over U)
  letI : MonoidalClosed (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.monoidalClosed (R.over U)
  letI := hAdd
  letI := hLimA
  letI := hColA
  letI : (SheafOfModules.overFunctor (ringCatSheaf R) U).Monoidal :=
    _root_.SheafOfModules.overFunctorMonoidal R U
  haveI : PreservesFiniteLimits (SheafOfModules.overFunctor (ringCatSheaf R) U) :=
    (sliceModuleRestriction_exact (ringCatSheaf R) U).1.1
  haveI : PreservesFiniteColimits (SheafOfModules.overFunctor (ringCatSheaf R) U) :=
    (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
  haveI : (SheafOfModules.overFunctor (ringCatSheaf R) U).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _
      (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
  letI : Limits.PreservesColimitsOfSize.{u, u}
      (SheafOfModules.overFunctor (ringCatSheaf R) U) :=
    Stacks.SheafOfModules.preservesColimits_overFunctor_of_small (ringCatSheaf R) U
  haveI : ∀ n : ℤ, Limits.PreservesColimitsOfShape
      (Discrete ↥((ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹' {n}))
      (SheafOfModules.overFunctor (ringCatSheaf R) U) :=
    fun n => Stacks.CategoryTheory.Limits.preservesColimitsOfShape_discrete_shrink
      (SheafOfModules.overFunctor (ringCatSheaf R) U) _
  intro Y hYk hYflat
  -- The module-level projection mate `σ P B : A (F P ⊗ B) ⟶ P ⊗ A B`.
  set σ : ∀ (P : SheafOfModules.{u} (ringCatSheaf R))
      (B : SheafOfModules.{u} ((ringCatSheaf R).over U)),
      A.obj ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj P ⊗ B) ⟶ P ⊗ A.obj B :=
    fun P B => (hA.homEquiv _ _).symm
      (((SheafOfModules.overFunctor (ringCatSheaf R) U).obj P ◁ hA.unit.app B) ≫
        Functor.LaxMonoidal.μ (SheafOfModules.overFunctor (ringCatSheaf R) U) P
          (A.obj B)) with hσdef
  have hσiso : ∀ (P : SheafOfModules.{u} (ringCatSheaf R))
      (B : SheafOfModules.{u} ((ringCatSheaf R).over U)), IsIso (σ P B) :=
    fun P B => sliceRestriction_projection_isIso R U A hA P B
  have hσtrans : ∀ (P : SheafOfModules.{u} (ringCatSheaf R))
      (B : SheafOfModules.{u} ((ringCatSheaf R).over U)),
      hA.homEquiv _ _ (σ P B) =
        ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj P ◁ hA.unit.app B) ≫
          Functor.LaxMonoidal.μ (SheafOfModules.overFunctor (ringCatSheaf R) U) P
            (A.obj B) := by
    intro P B
    show hA.homEquiv _ _ ((hA.homEquiv _ _).symm _) = _
    exact Equiv.apply_symm_apply _ _
  -- Naturality of `σ` in the base variable, by transposing across `hA`.
  have hσnat : ∀ {P P' : SheafOfModules.{u} (ringCatSheaf R)} (f : P ⟶ P')
      (B : SheafOfModules.{u} ((ringCatSheaf R).over U)),
      A.map ((SheafOfModules.overFunctor (ringCatSheaf R) U).map f ▷ B) ≫ σ P' B =
        σ P B ≫ (f ▷ A.obj B) := by
    intro P P' f B
    apply (hA.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
      hσtrans P' B, hσtrans P B, ← whisker_exchange_assoc]
    dsimp only [Functor.comp_obj]
    rw [Functor.LaxMonoidal.μ_natural_left, Category.assoc]
  have hσnatInv' : ∀ {P P' : SheafOfModules.{u} (ringCatSheaf R)} (f : P ⟶ P')
      (B : SheafOfModules.{u} ((ringCatSheaf R).over U)),
      (f ▷ A.obj B) ≫ inv (σ P' B) =
        inv (σ P B) ≫ A.map ((SheafOfModules.overFunctor (ringCatSheaf R) U).map f ▷ B) := by
    intro P P' f B
    haveI := hσiso P B
    haveI := hσiso P' B
    apply (cancel_mono (σ P' B)).mp
    simp only [Category.assoc, hσnat f B, IsIso.inv_hom_id, IsIso.inv_hom_id_assoc,
      Category.id_comp, Category.comp_id]
  have hσnatInv : ∀ {P P' : SheafOfModules.{u} (ringCatSheaf R)} (f : P ⟶ P')
      (B : SheafOfModules.{u} ((ringCatSheaf R).over U))
      {Z : SheafOfModules.{u} (ringCatSheaf R)}
      (h : A.obj ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj P' ⊗ B) ⟶ Z),
      (f ▷ A.obj B) ≫ inv (σ P' B) ≫ h =
        inv (σ P B) ≫ A.map ((SheafOfModules.overFunctor (ringCatSheaf R) U).map f ▷ B) ≫ h := by
    intro P P' f B Z h
    simp only [← Category.assoc, hσnatInv' f B]
  -- Termwise flatness: `tensorLeft (A B) ≅ F ⋙ tensorLeft B ⋙ A` by braidings and `σ`.
  have hAflat : ∀ B : SheafOfModules.{u} ((ringCatSheaf R).over U),
      Flat (R.over U) B → Flat R (A.obj B) := by
    intro B hB
    haveI : ∀ P, IsIso (σ P B) := fun P => hσiso P B
    have eB : tensorLeft (A.obj B) ≅
        (SheafOfModules.overFunctor (ringCatSheaf R) U ⋙ tensorLeft B ⋙ A) :=
      NatIso.ofComponents (fun P => (β_ (A.obj B) P) ≪≫ (asIso (σ P B)).symm ≪≫
        A.mapIso (β_ B ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj P)).symm) (by
        intro P P' f
        show (A.obj B ◁ f) ≫ ((β_ (A.obj B) P').hom ≫ inv (σ P' B) ≫
            A.map (β_ B ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj P')).inv) =
          ((β_ (A.obj B) P).hom ≫ inv (σ P B) ≫
            A.map (β_ B ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj P)).inv) ≫
            A.map (B ◁ (SheafOfModules.overFunctor (ringCatSheaf R) U).map f)
        simp only [Category.assoc,
          BraidedCategory.braiding_naturality_right_assoc,
          BraidedCategory.braiding_inv_naturality_left_assoc,
          BraidedCategory.braiding_inv_naturality_left, ← Functor.map_comp,
          hσnatInv f B])
    have hBex : exactFunctor (SheafOfModules.{u} ((ringCatSheaf R).over U))
        (SheafOfModules.{u} ((ringCatSheaf R).over U)) (tensorLeft B) := hB
    have hlimB : PreservesFiniteLimits (tensorLeft B) :=
      ((exactFunctor_iff _).mp hBex).1
    have hcolB : PreservesFiniteColimits (tensorLeft B) :=
      ((exactFunctor_iff _).mp hBex).2
    haveI := hlimB
    haveI := hcolB
    show exactFunctor (SheafOfModules.{u} (ringCatSheaf R))
      (SheafOfModules.{u} (ringCatSheaf R)) (tensorLeft (A.obj B))
    rw [exactFunctor_iff]
    exact ⟨preservesFiniteLimits_of_natIso eB.symm,
      preservesFiniteColimits_of_natIso eB.symm⟩
  refine ⟨?_, fun n => hAflat (Y.X n) (hYflat n)⟩
  -- K-flatness: test against an acyclic complex `K` on the base.
  haveI : ((SheafOfModules.overFunctor (ringCatSheaf R) U).mapHomologicalComplex
      (ComplexShape.up ℤ)).Monoidal :=
    (Stacks.CategoryTheory.Functor.mapHomologicalComplexMonoidal (SheafOfModules.overFunctor (ringCatSheaf R) U))
  constructor
  intro K hK
  haveI := hYk
  have hFK : (((SheafOfModules.overFunctor (ringCatSheaf R) U).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K).Acyclic :=
    fun i => HomologicalComplex.ExactAt.map (hK i)
      (SheafOfModules.overFunctor (ringCatSheaf R) U)
  have hYK : (HomologicalComplex.tensorObj Y
      (((SheafOfModules.overFunctor (ringCatSheaf R) U).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K)).Acyclic :=
    CochainComplex.IsKFlat.acyclic_tensor _ hFK
  have hAYK : ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (HomologicalComplex.tensorObj Y
        (((SheafOfModules.overFunctor (ringCatSheaf R) U).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K))).Acyclic :=
    fun i => HomologicalComplex.ExactAt.map (hYK i) A
  let pack : ∀ {X Y : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ}
      {f : X ⟶ Y}, IsIso f → (X ≅ Y) := by
    intro X Y f hf
    letI := hf
    exact asIso f
  let eproj := pack (cochain_projection_isIso hA
    (fun P B => sliceRestriction_projection_isIso R U A hA P B) K Y)
  have e : HomologicalComplex.tensorObj
        ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) K ≅
      (A.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (HomologicalComplex.tensorObj Y
          (((SheafOfModules.overFunctor (ringCatSheaf R) U).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)) :=
    (β_ ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) K) ≪≫
      eproj.symm ≪≫
      (A.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
        (β_ (((SheafOfModules.overFunctor (ringCatSheaf R) U).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) Y)
  intro i
  exact (hAYK i).of_iso e.symm

/-- Comparison of the left projection mates of two lax monoidal right adjoints
under strong monoidal functors and a monoidal comparison of the right adjoints,
assuming the unit square for the comparison of left adjoints. -/
private theorem leftProjection_comparison
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    {C' : Type u₃} [Category.{v₃} C'] [MonoidalCategory C']
    {D' : Type u₄} [Category.{v₄} D'] [MonoidalCategory D']
    (F : C ⥤ D) [F.LaxMonoidal] (A : D ⥤ C) (h : A ⊣ F)
    (F' : C' ⥤ D') [F'.LaxMonoidal] (A' : D' ⥤ C') (h' : A' ⊣ F')
    (LA : C ⥤ C') [LA.Monoidal] (LB : D ⥤ D') [LB.Monoidal]
    (e : LA ⋙ F' ≅ F ⋙ LB) [e.hom.IsMonoidal]
    (a : LB ⋙ A' ≅ A ⋙ LA)
    (hunit : ∀ Y : D, h'.unit.app (LB.obj Y) ≫ F'.map (a.hom.app Y) ≫
      e.hom.app (A.obj Y) = LB.map (h.unit.app Y)) (X : C) (Y : D) :
    ((h'.homEquiv (F'.obj (LA.obj X) ⊗ LB.obj Y)
        (LA.obj X ⊗ A'.obj (LB.obj Y))).symm
      ((F'.obj (LA.obj X) ◁ h'.unit.app (LB.obj Y)) ≫
        Functor.LaxMonoidal.μ F' (LA.obj X) (A'.obj (LB.obj Y)))) ≫
        (LA.obj X ◁ a.hom.app Y) ≫ Functor.LaxMonoidal.μ LA X (A.obj Y) =
      A'.map ((e.hom.app X ▷ LB.obj Y) ≫ Functor.LaxMonoidal.μ LB (F.obj X) Y) ≫
        a.hom.app (F.obj X ⊗ Y) ≫
        LA.map ((h.homEquiv (F.obj X ⊗ Y) (X ⊗ A.obj Y)).symm
          ((F.obj X ◁ h.unit.app Y) ≫ Functor.LaxMonoidal.μ F X (A.obj Y))) := by
  set σ : A.obj (F.obj X ⊗ Y) ⟶ X ⊗ A.obj Y :=
    (h.homEquiv (F.obj X ⊗ Y) (X ⊗ A.obj Y)).symm
      ((F.obj X ◁ h.unit.app Y) ≫ Functor.LaxMonoidal.μ F X (A.obj Y)) with hσdef
  set σ' : A'.obj (F'.obj (LA.obj X) ⊗ LB.obj Y) ⟶ LA.obj X ⊗ A'.obj (LB.obj Y) :=
    (h'.homEquiv (F'.obj (LA.obj X) ⊗ LB.obj Y)
      (LA.obj X ⊗ A'.obj (LB.obj Y))).symm
      ((F'.obj (LA.obj X) ◁ h'.unit.app (LB.obj Y)) ≫
        Functor.LaxMonoidal.μ F' (LA.obj X) (A'.obj (LB.obj Y))) with hσ'def
  have hσtrans : h.homEquiv (F.obj X ⊗ Y) (X ⊗ A.obj Y) σ =
      (F.obj X ◁ h.unit.app Y) ≫ Functor.LaxMonoidal.μ F X (A.obj Y) := by
    rw [hσdef]; exact Equiv.apply_symm_apply _ _
  have hσ'trans : h'.homEquiv _ _ σ' =
      (F'.obj (LA.obj X) ◁ h'.unit.app (LB.obj Y)) ≫
        Functor.LaxMonoidal.μ F' (LA.obj X) (A'.obj (LB.obj Y)) := by
    rw [hσ'def]; exact Equiv.apply_symm_apply _ _
  have hσunit : h.unit.app (F.obj X ⊗ Y) ≫ F.map σ =
      (F.obj X ◁ h.unit.app Y) ≫ Functor.LaxMonoidal.μ F X (A.obj Y) := by
    rw [← hσtrans, Adjunction.homEquiv_unit]
  have hunit' : (h'.unit.app (LB.obj Y) ≫ F'.map (a.hom.app Y)) ≫
        e.hom.app (A.obj Y) = LB.map (h.unit.app Y) := by
    rw [Category.assoc]
    exact hunit Y
  have hunitAssoc : ∀ {Z : D'} (k : LB.obj (F.obj (A.obj (F.obj X ⊗ Y))) ⟶ Z),
      h'.unit.app (LB.obj (F.obj X ⊗ Y)) ≫ F'.map (a.hom.app (F.obj X ⊗ Y)) ≫
        e.hom.app (A.obj (F.obj X ⊗ Y)) ≫ k =
      LB.map (h.unit.app (F.obj X ⊗ Y)) ≫ k := by
    intro Z k
    simp only [← Category.assoc]
    rw [Category.assoc (h'.unit.app _) (F'.map (a.hom.app _)) (e.hom.app _),
      hunit (F.obj X ⊗ Y)]
  have htens : Functor.LaxMonoidal.μ F' (LA.obj X) (LA.obj (A.obj Y)) ≫
        F'.map (Functor.LaxMonoidal.μ LA X (A.obj Y)) ≫
        e.hom.app (X ⊗ A.obj Y) =
      (e.hom.app X ⊗ₘ e.hom.app (A.obj Y)) ≫
        Functor.LaxMonoidal.μ LB (F.obj X) (F.obj (A.obj Y)) ≫
        LB.map (Functor.LaxMonoidal.μ F X (A.obj Y)) := by
    have ht := NatTrans.IsMonoidal.tensor (τ := e.hom) X (A.obj Y)
    simp only [Functor.LaxMonoidal.comp_μ, Category.assoc] at ht
    exact ht
  have htHom : e.hom.app X ⊗ₘ e.hom.app (A.obj Y) =
      (e.hom.app X ▷ F'.obj (LA.obj (A.obj Y))) ≫
        (LB.obj (F.obj X) ◁ e.hom.app (A.obj Y)) := by
    rw [MonoidalCategory.tensorHom_def']
    exact MonoidalCategory.whisker_exchange _ _
  have hnatσ : F'.map (LA.map σ) ≫ e.hom.app (X ⊗ A.obj Y) =
      e.hom.app (A.obj (F.obj X ⊗ Y)) ≫ LB.map (F.map σ) := by
    have hn := e.hom.naturality σ
    simpa only [Functor.comp_map] using hn
  have hL : h'.homEquiv _ _
        (σ' ≫ (LA.obj X ◁ a.hom.app Y) ≫
          Functor.LaxMonoidal.μ LA X (A.obj Y)) ≫
        e.hom.app (X ⊗ A.obj Y) =
      (e.hom.app X ▷ LB.obj Y) ≫ Functor.LaxMonoidal.μ LB (F.obj X) Y ≫
        LB.map ((F.obj X ◁ h.unit.app Y) ≫
          Functor.LaxMonoidal.μ F X (A.obj Y)) := by
    calc h'.homEquiv _ _
          (σ' ≫ (LA.obj X ◁ a.hom.app Y) ≫
            Functor.LaxMonoidal.μ LA X (A.obj Y)) ≫ e.hom.app (X ⊗ A.obj Y)
        = (((F'.obj (LA.obj X) ◁ h'.unit.app (LB.obj Y)) ≫
            Functor.LaxMonoidal.μ F' (LA.obj X) (A'.obj (LB.obj Y))) ≫
            F'.map ((LA.obj X ◁ a.hom.app Y) ≫
              Functor.LaxMonoidal.μ LA X (A.obj Y))) ≫
            e.hom.app (X ⊗ A.obj Y) := by
          rw [Adjunction.homEquiv_naturality_right, hσ'trans]
      _ = (((F'.obj (LA.obj X) ◁ h'.unit.app (LB.obj Y)) ≫
            Functor.LaxMonoidal.μ F' (LA.obj X) (A'.obj (LB.obj Y))) ≫
            (F'.map (LA.obj X ◁ a.hom.app Y) ≫
              F'.map (Functor.LaxMonoidal.μ LA X (A.obj Y)))) ≫
            e.hom.app (X ⊗ A.obj Y) := by
          rw [Functor.map_comp]
      _ = (F'.obj (LA.obj X) ◁ h'.unit.app (LB.obj Y)) ≫
            Functor.LaxMonoidal.μ F' (LA.obj X) (A'.obj (LB.obj Y)) ≫
            F'.map (LA.obj X ◁ a.hom.app Y) ≫
            F'.map (Functor.LaxMonoidal.μ LA X (A.obj Y)) ≫
            e.hom.app (X ⊗ A.obj Y) := by
          simp only [Category.assoc]
      _ = (F'.obj (LA.obj X) ◁ h'.unit.app (LB.obj Y)) ≫
            (F'.obj (LA.obj X) ◁ F'.map (a.hom.app Y)) ≫
            Functor.LaxMonoidal.μ F' (LA.obj X) (LA.obj (A.obj Y)) ≫
            F'.map (Functor.LaxMonoidal.μ LA X (A.obj Y)) ≫
            e.hom.app (X ⊗ A.obj Y) := by
          exact congrArg (fun φ => (F'.obj (LA.obj X) ◁
              h'.unit.app (LB.obj Y)) ≫ φ)
            (Functor.LaxMonoidal.μ_natural_right_assoc F' (LA.obj X)
              (a.hom.app Y)
              (F'.map (Functor.LaxMonoidal.μ LA X (A.obj Y)) ≫
                e.hom.app (X ⊗ A.obj Y))).symm
      _ = (F'.obj (LA.obj X) ◁ (h'.unit.app (LB.obj Y) ≫
              F'.map (a.hom.app Y))) ≫
            Functor.LaxMonoidal.μ F' (LA.obj X) (LA.obj (A.obj Y)) ≫
            F'.map (Functor.LaxMonoidal.μ LA X (A.obj Y)) ≫
            e.hom.app (X ⊗ A.obj Y) := by
          rw [← MonoidalCategory.whiskerLeft_comp_assoc]
      _ = (F'.obj (LA.obj X) ◁ (h'.unit.app (LB.obj Y) ≫
              F'.map (a.hom.app Y))) ≫
            (e.hom.app X ⊗ₘ e.hom.app (A.obj Y)) ≫
            Functor.LaxMonoidal.μ LB (F.obj X) (F.obj (A.obj Y)) ≫
            LB.map (Functor.LaxMonoidal.μ F X (A.obj Y)) := by
          rw [htens]
      _ = (F'.obj (LA.obj X) ◁ (h'.unit.app (LB.obj Y) ≫
              F'.map (a.hom.app Y))) ≫
            (e.hom.app X ▷ F'.obj (LA.obj (A.obj Y))) ≫
            (LB.obj (F.obj X) ◁ e.hom.app (A.obj Y)) ≫
            Functor.LaxMonoidal.μ LB (F.obj X) (F.obj (A.obj Y)) ≫
            LB.map (Functor.LaxMonoidal.μ F X (A.obj Y)) := by
          rw [htHom]
          simp only [Category.assoc]
      _ = (e.hom.app X ▷ LB.obj Y) ≫
            (LB.obj (F.obj X) ◁ (h'.unit.app (LB.obj Y) ≫
              F'.map (a.hom.app Y))) ≫
            (LB.obj (F.obj X) ◁ e.hom.app (A.obj Y)) ≫
            Functor.LaxMonoidal.μ LB (F.obj X) (F.obj (A.obj Y)) ≫
            LB.map (Functor.LaxMonoidal.μ F X (A.obj Y)) := by
          exact MonoidalCategory.whisker_exchange_assoc (e.hom.app X)
            (h'.unit.app (LB.obj Y) ≫ F'.map (a.hom.app Y))
            ((LB.obj (F.obj X) ◁ e.hom.app (A.obj Y)) ≫
              Functor.LaxMonoidal.μ LB (F.obj X) (F.obj (A.obj Y)) ≫
              LB.map (Functor.LaxMonoidal.μ F X (A.obj Y)))
      _ = (e.hom.app X ▷ LB.obj Y) ≫
            (LB.obj (F.obj X) ◁ ((h'.unit.app (LB.obj Y) ≫
              F'.map (a.hom.app Y)) ≫ e.hom.app (A.obj Y))) ≫
            Functor.LaxMonoidal.μ LB (F.obj X) (F.obj (A.obj Y)) ≫
            LB.map (Functor.LaxMonoidal.μ F X (A.obj Y)) := by
          rw [← MonoidalCategory.whiskerLeft_comp_assoc]
      _ = (e.hom.app X ▷ LB.obj Y) ≫
            (LB.obj (F.obj X) ◁ LB.map (h.unit.app Y)) ≫
            Functor.LaxMonoidal.μ LB (F.obj X) (F.obj (A.obj Y)) ≫
            LB.map (Functor.LaxMonoidal.μ F X (A.obj Y)) := by
          rw [hunit']
      _ = (e.hom.app X ▷ LB.obj Y) ≫
            Functor.LaxMonoidal.μ LB (F.obj X) Y ≫
            LB.map (F.obj X ◁ h.unit.app Y) ≫
            LB.map (Functor.LaxMonoidal.μ F X (A.obj Y)) := by
          exact congrArg (fun φ => (e.hom.app X ▷ LB.obj Y) ≫ φ)
            (Functor.LaxMonoidal.μ_natural_right_assoc LB (F.obj X)
              (h.unit.app Y)
              (LB.map (Functor.LaxMonoidal.μ F X (A.obj Y))))
      _ = (e.hom.app X ▷ LB.obj Y) ≫
            Functor.LaxMonoidal.μ LB (F.obj X) Y ≫
            LB.map ((F.obj X ◁ h.unit.app Y) ≫
              Functor.LaxMonoidal.μ F X (A.obj Y)) := by
          rw [← Functor.map_comp]
  have hR : h'.homEquiv _ _
        (A'.map ((e.hom.app X ▷ LB.obj Y) ≫
            Functor.LaxMonoidal.μ LB (F.obj X) Y) ≫
          a.hom.app (F.obj X ⊗ Y) ≫ LA.map σ) ≫
        e.hom.app (X ⊗ A.obj Y) =
      (e.hom.app X ▷ LB.obj Y) ≫ Functor.LaxMonoidal.μ LB (F.obj X) Y ≫
        LB.map ((F.obj X ◁ h.unit.app Y) ≫
          Functor.LaxMonoidal.μ F X (A.obj Y)) := by
    calc h'.homEquiv _ _
          (A'.map ((e.hom.app X ▷ LB.obj Y) ≫
              Functor.LaxMonoidal.μ LB (F.obj X) Y) ≫
            a.hom.app (F.obj X ⊗ Y) ≫ LA.map σ) ≫
          e.hom.app (X ⊗ A.obj Y)
        = (((e.hom.app X ▷ LB.obj Y) ≫
              Functor.LaxMonoidal.μ LB (F.obj X) Y) ≫
            h'.homEquiv _ _ (a.hom.app (F.obj X ⊗ Y) ≫ LA.map σ)) ≫
            e.hom.app (X ⊗ A.obj Y) := by
          rw [Adjunction.homEquiv_naturality_left]
      _ = (((e.hom.app X ▷ LB.obj Y) ≫
              Functor.LaxMonoidal.μ LB (F.obj X) Y) ≫
            (h'.homEquiv _ _ (a.hom.app (F.obj X ⊗ Y)) ≫
              F'.map (LA.map σ))) ≫ e.hom.app (X ⊗ A.obj Y) := by
          rw [Adjunction.homEquiv_naturality_right]
      _ = (((e.hom.app X ▷ LB.obj Y) ≫
              Functor.LaxMonoidal.μ LB (F.obj X) Y) ≫
            ((h'.unit.app (LB.obj (F.obj X ⊗ Y)) ≫
              F'.map (a.hom.app (F.obj X ⊗ Y))) ≫
              F'.map (LA.map σ))) ≫ e.hom.app (X ⊗ A.obj Y) := by
          rw [Adjunction.homEquiv_unit]
      _ = (e.hom.app X ▷ LB.obj Y) ≫
            Functor.LaxMonoidal.μ LB (F.obj X) Y ≫
            h'.unit.app (LB.obj (F.obj X ⊗ Y)) ≫
            F'.map (a.hom.app (F.obj X ⊗ Y)) ≫
            F'.map (LA.map σ) ≫ e.hom.app (X ⊗ A.obj Y) := by
          simp only [Category.assoc]
      _ = (e.hom.app X ▷ LB.obj Y) ≫
            Functor.LaxMonoidal.μ LB (F.obj X) Y ≫
            h'.unit.app (LB.obj (F.obj X ⊗ Y)) ≫
            F'.map (a.hom.app (F.obj X ⊗ Y)) ≫
            e.hom.app (A.obj (F.obj X ⊗ Y)) ≫
            LB.map (F.map σ) := by
          rw [hnatσ]
      _ = (e.hom.app X ▷ LB.obj Y) ≫
            Functor.LaxMonoidal.μ LB (F.obj X) Y ≫
            LB.map (h.unit.app (F.obj X ⊗ Y)) ≫
            LB.map (F.map σ) := by
          rw [hunitAssoc]
      _ = (e.hom.app X ▷ LB.obj Y) ≫
            Functor.LaxMonoidal.μ LB (F.obj X) Y ≫
            LB.map ((F.obj X ◁ h.unit.app Y) ≫
              Functor.LaxMonoidal.μ F X (A.obj Y)) := by
          rw [← Functor.map_comp, hσunit]
  haveI : IsIso (e.hom.app (X ⊗ A.obj Y)) := inferInstance
  apply (h'.homEquiv (F'.obj (LA.obj X) ⊗ LB.obj Y)
    (LA.obj (X ⊗ A.obj Y))).injective
  apply (cancel_mono (e.hom.app (X ⊗ A.obj Y))).mp
  exact hL.trans hR.symm

/-- Under the hypotheses of `leftProjection_comparison`, the projection mate of the
upper adjunction at `LA X, LB Y` is invertible if and only if `LA` applied to the
projection mate of the lower adjunction at `X, Y` is invertible. -/
private theorem leftProjection_isIso_iff_comparison
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    {C' : Type u₃} [Category.{v₃} C'] [MonoidalCategory C']
    {D' : Type u₄} [Category.{v₄} D'] [MonoidalCategory D']
    (F : C ⥤ D) [F.LaxMonoidal] (A : D ⥤ C) (h : A ⊣ F)
    (F' : C' ⥤ D') [F'.LaxMonoidal] (A' : D' ⥤ C') (h' : A' ⊣ F')
    (LA : C ⥤ C') [LA.Monoidal] (LB : D ⥤ D') [LB.Monoidal]
    (e : LA ⋙ F' ≅ F ⋙ LB) [e.hom.IsMonoidal]
    (a : LB ⋙ A' ≅ A ⋙ LA)
    (hunit : ∀ Y : D, h'.unit.app (LB.obj Y) ≫ F'.map (a.hom.app Y) ≫
      e.hom.app (A.obj Y) = LB.map (h.unit.app Y)) (X : C) (Y : D) :
    IsIso ((h'.homEquiv (F'.obj (LA.obj X) ⊗ LB.obj Y)
        (LA.obj X ⊗ A'.obj (LB.obj Y))).symm
      ((F'.obj (LA.obj X) ◁ h'.unit.app (LB.obj Y)) ≫
        Functor.LaxMonoidal.μ F' (LA.obj X) (A'.obj (LB.obj Y)))) ↔
      IsIso (LA.map ((h.homEquiv (F.obj X ⊗ Y) (X ⊗ A.obj Y)).symm
          ((F.obj X ◁ h.unit.app Y) ≫ Functor.LaxMonoidal.μ F X (A.obj Y)))) := by
  have key := leftProjection_comparison F A h F' A' h' LA LB e a hunit X Y
  constructor
  · intro hσ'
    have : IsIso (A'.map ((e.hom.app X ▷ LB.obj Y) ≫ Functor.LaxMonoidal.μ LB (F.obj X) Y) ≫
        a.hom.app (F.obj X ⊗ Y) ≫
        LA.map ((h.homEquiv (F.obj X ⊗ Y) (X ⊗ A.obj Y)).symm
          ((F.obj X ◁ h.unit.app Y) ≫ Functor.LaxMonoidal.μ F X (A.obj Y)))) := by
      rw [← key]; infer_instance
    have := IsIso.of_isIso_comp_left
      (A'.map ((e.hom.app X ▷ LB.obj Y) ≫ Functor.LaxMonoidal.μ LB (F.obj X) Y))
      (a.hom.app (F.obj X ⊗ Y) ≫
        LA.map ((h.homEquiv (F.obj X ⊗ Y) (X ⊗ A.obj Y)).symm
          ((F.obj X ◁ h.unit.app Y) ≫ Functor.LaxMonoidal.μ F X (A.obj Y))))
    exact IsIso.of_isIso_comp_left (a.hom.app (F.obj X ⊗ Y)) _
  · intro hσ
    have : IsIso (((h'.homEquiv (F'.obj (LA.obj X) ⊗ LB.obj Y)
        (LA.obj X ⊗ A'.obj (LB.obj Y))).symm
      ((F'.obj (LA.obj X) ◁ h'.unit.app (LB.obj Y)) ≫
        Functor.LaxMonoidal.μ F' (LA.obj X) (A'.obj (LB.obj Y)))) ≫
        (LA.obj X ◁ a.hom.app Y) ≫ Functor.LaxMonoidal.μ LA X (A.obj Y)) := by
      rw [key]; infer_instance
    exact IsIso.of_isIso_comp_right _
      ((LA.obj X ◁ a.hom.app Y) ≫ Functor.LaxMonoidal.μ LA X (A.obj Y))

/-- For an adjunction `A ⊣ F` with `F` strong monoidal, restricted to full monoidal
subcategories that `F` and `A` preserve, the projection mate of the restricted adjunction
is invertible at a pair of objects when the ambient projection mate is invertible there. -/
private theorem restrictFullyFaithful_leftProjection_isIso
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    (PC : ObjectProperty C) [PC.IsMonoidal] (PD : ObjectProperty D) [PD.IsMonoidal]
    (F : C ⥤ D) [F.Monoidal] (A : D ⥤ C) (h : A ⊣ F)
    (hF : ∀ X : PC.FullSubcategory, PD (F.obj X.obj))
    (hA : ∀ Y : PD.FullSubcategory, PC (A.obj Y.obj))
    (X : PC.FullSubcategory) (Y : PD.FullSubcategory)
    (hproj : IsIso ((h.homEquiv (F.obj X.obj ⊗ Y.obj) (X.obj ⊗ A.obj Y.obj)).symm
      ((F.obj X.obj ◁ h.unit.app Y.obj) ≫ Functor.LaxMonoidal.μ F X.obj (A.obj Y.obj)))) :
    IsIso (((h.restrictFullyFaithful PD.fullyFaithfulι PC.fullyFaithfulι
        (PC.liftCompιIso (PD.ι ⋙ A) hA).symm (PD.liftCompιIso (PC.ι ⋙ F) hF).symm).homEquiv
        ((PD.lift (PC.ι ⋙ F) hF).obj X ⊗ Y) (X ⊗ (PC.lift (PD.ι ⋙ A) hA).obj Y)).symm
      (((PD.lift (PC.ι ⋙ F) hF).obj X ◁
          (h.restrictFullyFaithful PD.fullyFaithfulι PC.fullyFaithfulι
            (PC.liftCompιIso (PD.ι ⋙ A) hA).symm
            (PD.liftCompιIso (PC.ι ⋙ F) hF).symm).unit.app Y) ≫
        Functor.LaxMonoidal.μ (PD.lift (PC.ι ⋙ F) hF) X ((PC.lift (PD.ι ⋙ A) hA).obj Y))) := by
  set hpc := h.restrictFullyFaithful PD.fullyFaithfulι PC.fullyFaithfulι
    (PC.liftCompιIso (PD.ι ⋙ A) hA).symm (PD.liftCompιIso (PC.ι ⋙ F) hF).symm with hpcdef
  have hunit : ∀ Y : PD.FullSubcategory,
      h.unit.app (PD.ι.obj Y) ≫ F.map ((PC.liftCompιIso (PD.ι ⋙ A) hA).symm.hom.app Y) ≫
        (PD.liftCompιIso (PC.ι ⋙ F) hF).symm.hom.app ((PC.lift (PD.ι ⋙ A) hA).obj Y) =
      PD.ι.map (hpc.unit.app Y) := fun Y =>
    (Adjunction.map_restrictFullyFaithful_unit_app h PD.fullyFaithfulι PC.fullyFaithfulι
      (PC.liftCompιIso (PD.ι ⋙ A) hA).symm (PD.liftCompιIso (PC.ι ⋙ F) hF).symm Y).symm
  have : NatTrans.IsMonoidal (PD.liftCompιIso (PC.ι ⋙ F) hF).symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (PD.liftCompιIso (PC.ι ⋙ F) hF).inv)
  have hiff := leftProjection_isIso_iff_comparison (PD.lift (PC.ι ⋙ F) hF)
    (PC.lift (PD.ι ⋙ A) hA) hpc F A h PC.ι PD.ι
    (PD.liftCompιIso (PC.ι ⋙ F) hF).symm (PC.liftCompιIso (PD.ι ⋙ A) hA).symm hunit X Y
  have := hiff.1 hproj
  exact isIso_of_reflects_iso _ PC.ι

set_option synthInstance.maxSize 512 in
set_option backward.isDefEq.respectTransparency false in
/-- The projection mate for termwise restriction to a slice and its exact left adjoint,
restricted to flat K-flat complexes on both sides (the subcategories of
`sliceRestrictionDerivedMonoidalCanonical`), is an isomorphism. -/
private theorem sliceRestrictionRestricted_projection_isIso
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} ((ringCatSheaf R).over U))]
    (A : SheafOfModules.{u} ((ringCatSheaf R).over U) ⥤
      SheafOfModules.{u} (ringCatSheaf R))
    (hAadj : A ⊣ SheafOfModules.overFunctor (ringCatSheaf R) U)
    (hAdd : A.Additive) (hLimA : PreservesFiniteLimits A)
    (hColA : PreservesFiniteColimits A) :
    letI := hAdd
    letI := hLimA
    letI := hColA
    letI : MonoidalCategory (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
      TauCeti.SheafOfModules.monoidalCategory (R.over U)
    letI : MonoidalPreadditive (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
      TauCeti.SheafOfModules.monoidalPreadditive (R.over U)
    letI : SymmetricCategory (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
      TauCeti.SheafOfModules.symmetricCategory (R.over U)
    letI : MonoidalClosed (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
      TauCeti.SheafOfModules.monoidalClosed (R.over U)
    let F : SheafOfModules.{u} (ringCatSheaf R) ⥤
          SheafOfModules.{u} ((ringCatSheaf R).over U) :=
        SheafOfModules.overFunctor (ringCatSheaf R) U
    letI : F.Monoidal := _root_.SheafOfModules.overFunctorMonoidal R U
    letI : Limits.PreservesFiniteLimits F :=
      (sliceModuleRestriction_exact (ringCatSheaf R) U).1.1
    letI : Limits.PreservesFiniteColimits F :=
      (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
    letI : F.Additive :=
      preservesFiniteColimits_le_additiveFunctor _ _ _
        (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
    letI : Limits.PreservesColimitsOfSize.{u, u} F :=
      Stacks.SheafOfModules.preservesColimits_overFunctor_of_small (ringCatSheaf R) U
    letI : ∀ n : ℤ, Limits.PreservesColimitsOfShape
        (Discrete ↥((ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹' {n})) F :=
      fun n => Stacks.CategoryTheory.Limits.preservesColimitsOfShape_discrete_shrink F _
    let Fmap : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ ⥤
          CochainComplex (SheafOfModules.{u} ((ringCatSheaf R).over U)) ℤ :=
        F.mapHomologicalComplex (ComplexShape.up ℤ)
    letI : Fmap.Monoidal := (Stacks.CategoryTheory.Functor.mapHomologicalComplexMonoidal F)
    let Amap : CochainComplex (SheafOfModules.{u} ((ringCatSheaf R).over U)) ℤ ⥤
          CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ :=
        A.mapHomologicalComplex (ComplexShape.up ℤ)
    let hc : Amap ⊣ Fmap := (Stacks.CategoryTheory.Adjunction.mapHomologicalComplex hAadj) (ComplexShape.up ℤ)
    let PA : ObjectProperty (HomotopyCategory (SheafOfModules.{u} (ringCatSheaf R))
        (ComplexShape.up ℤ)) :=
      fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n)
    let qA : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ ⥤
        HomotopyCategory (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ) :=
      HomotopyCategory.quotient _ _
    let PcA := PA.inverseImage qA
    letI : PcA.IsMonoidal := flat_kflat_monoidal_closure R
    let PB : ObjectProperty (HomotopyCategory
        (SheafOfModules.{u} (ringCatSheaf (R.over U))) (ComplexShape.up ℤ)) :=
      fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat (R.over U) (X.as.X n)
    let qB : CochainComplex (SheafOfModules.{u} (ringCatSheaf (R.over U))) ℤ ⥤
        HomotopyCategory (SheafOfModules.{u} (ringCatSheaf (R.over U)))
          (ComplexShape.up ℤ) :=
      HomotopyCategory.quotient _ _
    let PcB := PB.inverseImage qB
    letI : PcB.IsMonoidal := flat_kflat_monoidal_closure (R.over U)
    letI : PcA.ι.Monoidal := PcA.monoidalι
    letI : PcB.ι.Monoidal := PcB.monoidalι
    let hpres := sliceRestriction_preserves_flatKFlat U R
    let hF : ∀ X : PcA.FullSubcategory, PcB (Fmap.obj X.obj) :=
      fun X => ⟨hpres.2 X.obj X.property.2 X.property.1,
        fun n => hpres.1 _ (X.property.2 n)⟩
    let hApres : ∀ Y : PcB.FullSubcategory, PcA (Amap.obj Y.obj) :=
      fun Y => ⟨(sliceLeftAdjoint_preserves_flatKFlat R U A hAadj hAdd hLimA hColA
          Y.obj Y.property.1 Y.property.2).1,
        (sliceLeftAdjoint_preserves_flatKFlat R U A hAadj hAdd hLimA hColA
          Y.obj Y.property.1 Y.property.2).2⟩
    ∀ (X : PcA.FullSubcategory) (Y : PcB.FullSubcategory),
      IsIso (((hc.restrictFullyFaithful PcB.fullyFaithfulι PcA.fullyFaithfulι
          (PcA.liftCompιIso (PcB.ι ⋙ Amap) hApres).symm
          (PcB.liftCompιIso (PcA.ι ⋙ Fmap) hF).symm).homEquiv
          ((PcB.lift (PcA.ι ⋙ Fmap) hF).obj X ⊗ Y)
          (X ⊗ (PcA.lift (PcB.ι ⋙ Amap) hApres).obj Y)).symm
        (((PcB.lift (PcA.ι ⋙ Fmap) hF).obj X ◁
            (hc.restrictFullyFaithful PcB.fullyFaithfulι PcA.fullyFaithfulι
              (PcA.liftCompιIso (PcB.ι ⋙ Amap) hApres).symm
              (PcB.liftCompιIso (PcA.ι ⋙ Fmap) hF).symm).unit.app Y) ≫
          Functor.LaxMonoidal.μ (PcB.lift (PcA.ι ⋙ Fmap) hF) X
            ((PcA.lift (PcB.ι ⋙ Amap) hApres).obj Y))) := by
  intro F Fmap Amap hc PA qA PcA PB qB PcB hpres hF hApres X Y
  letI : MonoidalCategory (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.monoidalCategory (R.over U)
  letI : MonoidalPreadditive (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.monoidalPreadditive (R.over U)
  letI : SymmetricCategory (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.symmetricCategory (R.over U)
  letI : MonoidalClosed (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.monoidalClosed (R.over U)
  letI := hAdd
  letI := hLimA
  letI := hColA
  letI : F.Monoidal := _root_.SheafOfModules.overFunctorMonoidal R U
  letI : PcA.IsMonoidal := flat_kflat_monoidal_closure R
  letI : PcB.IsMonoidal := flat_kflat_monoidal_closure (R.over U)
  letI : PcA.ι.Monoidal := PcA.monoidalι
  letI : PcB.ι.Monoidal := PcB.monoidalι
  haveI : PreservesFiniteLimits F :=
    (sliceModuleRestriction_exact (ringCatSheaf R) U).1.1
  haveI : PreservesFiniteColimits F :=
    (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
  haveI : F.Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _
      (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
  haveI : Limits.PreservesColimitsOfSize.{u, u} F :=
    Stacks.SheafOfModules.preservesColimits_overFunctor_of_small (ringCatSheaf R) U
  haveI : ∀ n : ℤ, Limits.PreservesColimitsOfShape
      (Discrete ↥((ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹' {n})) F :=
    fun n => Stacks.CategoryTheory.Limits.preservesColimitsOfShape_discrete_shrink F _
  letI : Fmap.Monoidal := (Stacks.CategoryTheory.Functor.mapHomologicalComplexMonoidal F)
  have hproj : IsIso ((hc.homEquiv (Fmap.obj X.obj ⊗ Y.obj)
      (X.obj ⊗ Amap.obj Y.obj)).symm
      ((Fmap.obj X.obj ◁ hc.unit.app Y.obj) ≫
        Functor.LaxMonoidal.μ Fmap X.obj (Amap.obj Y.obj))) :=
    cochain_projection_isIso hAadj
      (fun P B => sliceRestriction_projection_isIso R U A hAadj P B) X.obj Y.obj
  exact restrictFullyFaithful_leftProjection_isIso PcA PcB Fmap Amap hc hF hApres X Y hproj

set_option synthInstance.maxSize 512 in
set_option backward.isDefEq.respectTransparency false in
/-- Transport of the unit identity for derived slice restriction from the
derived-category localization `Q` to the two flat K-flat cochain
localizations: for the comparisons `a` (for the left adjoint) and `e` (for
restriction) built from `quotientCompQhIso` and `mapDerivedCategoryFactors`,
the unit of the derived adjunction at `LB.obj Y`, followed by derived
restriction of `a` and by `e` at the restricted left adjoint, is `LB` of the
unit of the adjunction restricted to flat K-flat complexes. This needs no
monoidal instances on the localizations. -/
private theorem sliceRestriction_flatLocalization_unit_compatibility
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (ringCatSheaf (R.over U)))]
    (A : SheafOfModules.{u} ((ringCatSheaf R).over U) ⥤
      SheafOfModules.{u} (ringCatSheaf R))
    (hAadj : A ⊣ SheafOfModules.overFunctor (ringCatSheaf R) U)
    (hAdd : A.Additive) (hLimA : PreservesFiniteLimits A)
    (hColA : PreservesFiniteColimits A) :
    letI := hAdd
    letI := hLimA
    letI := hColA
    letI : HasDerivedCategory.{w'} (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
      inferInstanceAs (HasDerivedCategory.{w'} (SheafOfModules.{u} (ringCatSheaf (R.over U))))
    letI : MonoidalCategory (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
      TauCeti.SheafOfModules.monoidalCategory (R.over U)
    letI : MonoidalPreadditive (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
      TauCeti.SheafOfModules.monoidalPreadditive (R.over U)
    letI : SymmetricCategory (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
      TauCeti.SheafOfModules.symmetricCategory (R.over U)
    letI : MonoidalClosed (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
      TauCeti.SheafOfModules.monoidalClosed (R.over U)
    let F : SheafOfModules.{u} (ringCatSheaf R) ⥤
          SheafOfModules.{u} ((ringCatSheaf R).over U) :=
        SheafOfModules.overFunctor (ringCatSheaf R) U
    letI : Limits.PreservesFiniteLimits F :=
      (sliceModuleRestriction_exact (ringCatSheaf R) U).1.1
    letI : Limits.PreservesFiniteColimits F :=
      (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
    letI : F.Additive :=
      preservesFiniteColimits_le_additiveFunctor _ _ _
        (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
    let Fmap : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ ⥤
          CochainComplex (SheafOfModules.{u} ((ringCatSheaf R).over U)) ℤ :=
        F.mapHomologicalComplex (ComplexShape.up ℤ)
    let Amap : CochainComplex (SheafOfModules.{u} ((ringCatSheaf R).over U)) ℤ ⥤
          CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ :=
        A.mapHomologicalComplex (ComplexShape.up ℤ)
    let hc : Amap ⊣ Fmap := (Stacks.CategoryTheory.Adjunction.mapHomologicalComplex hAadj) (ComplexShape.up ℤ)
    let PA : ObjectProperty (HomotopyCategory (SheafOfModules.{u} (ringCatSheaf R))
        (ComplexShape.up ℤ)) :=
      fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n)
    let qA : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ ⥤
        HomotopyCategory (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ) :=
      HomotopyCategory.quotient _ _
    let PcA := PA.inverseImage qA
    let qpA : PcA.FullSubcategory ⥤ PA.FullSubcategory :=
      PA.lift (PcA.ι ⋙ qA) (fun X => X.property)
    let LhA := PA.ι ⋙ DerivedCategory.Qh
    let LA := qpA ⋙ LhA
    let PB : ObjectProperty (HomotopyCategory
        (SheafOfModules.{u} (ringCatSheaf (R.over U))) (ComplexShape.up ℤ)) :=
      fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat (R.over U) (X.as.X n)
    let qB : CochainComplex (SheafOfModules.{u} (ringCatSheaf (R.over U))) ℤ ⥤
        HomotopyCategory (SheafOfModules.{u} (ringCatSheaf (R.over U)))
          (ComplexShape.up ℤ) :=
      HomotopyCategory.quotient _ _
    let PcB := PB.inverseImage qB
    let qpB : PcB.FullSubcategory ⥤ PB.FullSubcategory :=
      PB.lift (PcB.ι ⋙ qB) (fun X => X.property)
    let LhB := PB.ι ⋙ DerivedCategory.Qh
    let LB := qpB ⋙ LhB
    let hpres := sliceRestriction_preserves_flatKFlat U R
    let hF : ∀ X : PcA.FullSubcategory, PcB (Fmap.obj X.obj) :=
      fun X => ⟨hpres.2 X.obj X.property.2 X.property.1,
        fun n => hpres.1 _ (X.property.2 n)⟩
    let hApres : ∀ Y : PcB.FullSubcategory, PcA (Amap.obj Y.obj) :=
      fun Y => ⟨(sliceLeftAdjoint_preserves_flatKFlat R U A hAadj hAdd hLimA hColA
          Y.obj Y.property.1 Y.property.2).1,
        (sliceLeftAdjoint_preserves_flatKFlat R U A hAadj hAdd hLimA hColA
          Y.obj Y.property.1 Y.property.2).2⟩
    let Fpc : PcA.FullSubcategory ⥤ PcB.FullSubcategory :=
      PcB.lift (PcA.ι ⋙ Fmap) hF
    let Apc : PcB.FullSubcategory ⥤ PcA.FullSubcategory :=
      PcA.lift (PcB.ι ⋙ Amap) hApres
    let e : LA ⋙ F.mapDerivedCategory ≅ Fpc ⋙ LB :=
      (Functor.isoWhiskerRight
          (Functor.isoWhiskerLeft PcA.ι (DerivedCategory.quotientCompQhIso _))
          F.mapDerivedCategory) ≪≫
        (Functor.isoWhiskerLeft PcA.ι F.mapDerivedCategoryFactors) ≪≫
        (Functor.isoWhiskerLeft (PcA.ι ⋙ Fmap)
          (DerivedCategory.quotientCompQhIso _)).symm
    let a : LB ⋙ A.mapDerivedCategory ≅ Apc ⋙ LA :=
      (Functor.isoWhiskerRight
          (Functor.isoWhiskerLeft PcB.ι (DerivedCategory.quotientCompQhIso _))
          A.mapDerivedCategory) ≪≫
        (Functor.isoWhiskerLeft PcB.ι A.mapDerivedCategoryFactors) ≪≫
        (Functor.isoWhiskerLeft (PcB.ι ⋙ Amap)
          (DerivedCategory.quotientCompQhIso _)).symm
    let hpc : Apc ⊣ Fpc := hc.restrictFullyFaithful PcB.fullyFaithfulι
      PcA.fullyFaithfulι (PcA.liftCompιIso (PcB.ι ⋙ Amap) hApres).symm
      (PcB.liftCompιIso (PcA.ι ⋙ Fmap) hF).symm
    ∀ (hD : A.mapDerivedCategory ⊣ F.mapDerivedCategory),
      (∀ K : CochainComplex (SheafOfModules.{u} ((ringCatSheaf R).over U)) ℤ,
        hD.unit.app (DerivedCategory.Q.obj K) =
          DerivedCategory.Q.map
              (((Stacks.CategoryTheory.Adjunction.mapHomologicalComplex hAadj) (ComplexShape.up ℤ)).unit.app K) ≫
            F.mapDerivedCategoryFactors.inv.app
              ((A.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
            F.mapDerivedCategory.map (A.mapDerivedCategoryFactors.inv.app K)) →
      ∀ Y : PcB.FullSubcategory,
        hD.unit.app (LB.obj Y) ≫ F.mapDerivedCategory.map (a.hom.app Y) ≫
          e.hom.app (Apc.obj Y) = LB.map (hpc.unit.app Y) := by
  intro F Fmap Amap hc PA qA PcA qpA LhA LA PB qB PcB qpB LhB LB hpres hF hApres
    Fpc Apc e a hpc hD hDunit Y
  letI := hAdd
  letI := hLimA
  letI := hColA
  letI : HasDerivedCategory.{w'} (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
    inferInstanceAs (HasDerivedCategory.{w'} (SheafOfModules.{u} (ringCatSheaf (R.over U))))
  letI : MonoidalCategory (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.monoidalCategory (R.over U)
  letI : MonoidalPreadditive (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.monoidalPreadditive (R.over U)
  letI : SymmetricCategory (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.symmetricCategory (R.over U)
  letI : MonoidalClosed (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.monoidalClosed (R.over U)
  letI : Limits.PreservesFiniteLimits F :=
    (sliceModuleRestriction_exact (ringCatSheaf R) U).1.1
  letI : Limits.PreservesFiniteColimits F :=
    (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
  letI : F.Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _
      (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
  have haapp : a.hom.app Y =
      A.mapDerivedCategory.map
          ((DerivedCategory.quotientCompQhIso
            (SheafOfModules.{u} ((ringCatSheaf R).over U))).hom.app Y.obj) ≫
        A.mapDerivedCategoryFactors.hom.app Y.obj ≫
        (DerivedCategory.quotientCompQhIso
          (SheafOfModules.{u} (ringCatSheaf R))).inv.app (Amap.obj Y.obj) := rfl
  have heapp : e.hom.app (Apc.obj Y) =
      F.mapDerivedCategory.map
          ((DerivedCategory.quotientCompQhIso
            (SheafOfModules.{u} (ringCatSheaf R))).hom.app (Amap.obj Y.obj)) ≫
        F.mapDerivedCategoryFactors.hom.app (Amap.obj Y.obj) ≫
        (DerivedCategory.quotientCompQhIso
          (SheafOfModules.{u} ((ringCatSheaf R).over U))).inv.app
            (Fmap.obj (Amap.obj Y.obj)) := rfl
  have hLBmap : LB.map (hpc.unit.app Y) =
      DerivedCategory.Qh.map (qB.map (PcB.ι.map (hpc.unit.app Y))) := rfl
  have hpcunit : PcB.ι.map (hpc.unit.app Y) = hc.unit.app Y.obj := by
    have h := Adjunction.map_restrictFullyFaithful_unit_app hc
      PcB.fullyFaithfulι PcA.fullyFaithfulι
      (PcA.liftCompιIso (PcB.ι ⋙ Amap) hApres).symm
      (PcB.liftCompιIso (PcA.ι ⋙ Fmap) hF).symm Y
    have h1 : (PcA.liftCompιIso (PcB.ι ⋙ Amap) hApres).inv.app Y = 𝟙 _ := rfl
    have h2 : (PcB.liftCompιIso (PcA.ι ⋙ Fmap) hF).inv.app (Apc.obj Y) = 𝟙 _ := rfl
    have key : PcB.ι.map (hpc.unit.app Y) =
        hc.unit.app Y.obj ≫
          Fmap.map ((PcA.liftCompιIso (PcB.ι ⋙ Amap) hApres).inv.app Y) ≫
          (PcB.liftCompιIso (PcA.ι ⋙ Fmap) hF).inv.app (Apc.obj Y) := h
    rw [h1, h2] at key
    exact key.trans ((Category.comp_id _).trans
      ((congrArg (fun φ => hc.unit.app Y.obj ≫ φ) (Fmap.map_id _)).trans
        (Category.comp_id _)))
  have hDunitK : hD.unit.app (DerivedCategory.Q.obj Y.obj) =
      DerivedCategory.Q.map (hc.unit.app Y.obj) ≫
        F.mapDerivedCategoryFactors.inv.app (Amap.obj Y.obj) ≫
        F.mapDerivedCategory.map (A.mapDerivedCategoryFactors.inv.app Y.obj) :=
    hDunit Y.obj
  have hnat : hD.unit.app (LB.obj Y) ≫
      F.mapDerivedCategory.map (A.mapDerivedCategory.map
        ((DerivedCategory.quotientCompQhIso
          (SheafOfModules.{u} ((ringCatSheaf R).over U))).hom.app Y.obj)) =
      (DerivedCategory.quotientCompQhIso
          (SheafOfModules.{u} ((ringCatSheaf R).over U))).hom.app Y.obj ≫
        hD.unit.app (DerivedCategory.Q.obj Y.obj) := by
    have hn := hD.unit.naturality
      ((DerivedCategory.quotientCompQhIso
        (SheafOfModules.{u} ((ringCatSheaf R).over U))).hom.app Y.obj)
    simp only [Functor.id_map, Functor.comp_map] at hn
    exact hn.symm
  have hnatAssoc : ∀ {Z : DerivedCategory (SheafOfModules.{u} ((ringCatSheaf R).over U))}
      (φ : F.mapDerivedCategory.obj
          (A.mapDerivedCategory.obj (DerivedCategory.Q.obj Y.obj)) ⟶ Z),
      hD.unit.app (LB.obj Y) ≫
        F.mapDerivedCategory.map (A.mapDerivedCategory.map
          ((DerivedCategory.quotientCompQhIso
            (SheafOfModules.{u} ((ringCatSheaf R).over U))).hom.app Y.obj)) ≫ φ =
        (DerivedCategory.quotientCompQhIso
            (SheafOfModules.{u} ((ringCatSheaf R).over U))).hom.app Y.obj ≫
          hD.unit.app (DerivedCategory.Q.obj Y.obj) ≫ φ := by
    intro Z φ
    calc hD.unit.app (LB.obj Y) ≫
          F.mapDerivedCategory.map (A.mapDerivedCategory.map
            ((DerivedCategory.quotientCompQhIso
              (SheafOfModules.{u} ((ringCatSheaf R).over U))).hom.app Y.obj)) ≫ φ
        = (hD.unit.app (LB.obj Y) ≫
            F.mapDerivedCategory.map (A.mapDerivedCategory.map
              ((DerivedCategory.quotientCompQhIso
                (SheafOfModules.{u} ((ringCatSheaf R).over U))).hom.app Y.obj))) ≫ φ :=
          (Category.assoc _ _ _).symm
      _ = ((DerivedCategory.quotientCompQhIso
              (SheafOfModules.{u} ((ringCatSheaf R).over U))).hom.app Y.obj ≫
            hD.unit.app (DerivedCategory.Q.obj Y.obj)) ≫ φ :=
          congrArg (· ≫ φ) hnat
      _ = (DerivedCategory.quotientCompQhIso
              (SheafOfModules.{u} ((ringCatSheaf R).over U))).hom.app Y.obj ≫
            hD.unit.app (DerivedCategory.Q.obj Y.obj) ≫ φ :=
          Category.assoc _ _ _
  have hqcAssoc : ∀ {Z : DerivedCategory (SheafOfModules.{u} ((ringCatSheaf R).over U))}
      (φ : DerivedCategory.Q.obj (Fmap.obj (Amap.obj Y.obj)) ⟶ Z),
      (DerivedCategory.quotientCompQhIso
          (SheafOfModules.{u} ((ringCatSheaf R).over U))).hom.app Y.obj ≫
          DerivedCategory.Q.map (hc.unit.app Y.obj) ≫ φ =
        DerivedCategory.Qh.map
            ((HomotopyCategory.quotient _ _).map (hc.unit.app Y.obj)) ≫
          (DerivedCategory.quotientCompQhIso
            (SheafOfModules.{u} ((ringCatSheaf R).over U))).hom.app
            (Fmap.obj (Amap.obj Y.obj)) ≫ φ := by
    intro Z φ
    have hn := (DerivedCategory.quotientCompQhIso
      (SheafOfModules.{u} ((ringCatSheaf R).over U))).hom.naturality
      (hc.unit.app Y.obj)
    simp only [Functor.comp_map] at hn
    calc (DerivedCategory.quotientCompQhIso
            (SheafOfModules.{u} ((ringCatSheaf R).over U))).hom.app Y.obj ≫
          DerivedCategory.Q.map (hc.unit.app Y.obj) ≫ φ
        = ((DerivedCategory.quotientCompQhIso
              (SheafOfModules.{u} ((ringCatSheaf R).over U))).hom.app Y.obj ≫
            DerivedCategory.Q.map (hc.unit.app Y.obj)) ≫ φ :=
          (Category.assoc _ _ _).symm
      _ = (DerivedCategory.Qh.map
              ((HomotopyCategory.quotient _ _).map (hc.unit.app Y.obj)) ≫
            (DerivedCategory.quotientCompQhIso
              (SheafOfModules.{u} ((ringCatSheaf R).over U))).hom.app
              (Fmap.obj (Amap.obj Y.obj))) ≫ φ :=
          congrArg (· ≫ φ) hn.symm
      _ = DerivedCategory.Qh.map
              ((HomotopyCategory.quotient _ _).map (hc.unit.app Y.obj)) ≫
            (DerivedCategory.quotientCompQhIso
              (SheafOfModules.{u} ((ringCatSheaf R).over U))).hom.app
              (Fmap.obj (Amap.obj Y.obj)) ≫ φ :=
          Category.assoc _ _ _
  rw [haapp, heapp, hLBmap, hpcunit]
  simp only [Functor.map_comp, Category.assoc, hnatAssoc, hDunitK,
    Iso.inv_hom_id_app_map_assoc, Iso.inv_hom_id_app_assoc, hqcAssoc,
    Iso.hom_inv_id_app, Category.comp_id, Functor.comp_obj]
  rfl

/-- Under the hypotheses of `leftProjection_isIso_iff_comparison`, with essentially
surjective comparison functors `LA`, `LB` whose strong monoidal structures (making `e`
monoidal) are only asserted to exist, and closed target categories: if the projection
mate of the lower adjunction is invertible everywhere, then the internal-Hom comparison
of the upper right adjoint is an isomorphism. -/
private theorem ihomComparison_isIso_of_projectionComparison
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    {C' : Type u₃} [Category.{v₃} C'] [MonoidalCategory C'] [MonoidalClosed C']
    {D' : Type u₄} [Category.{v₄} D'] [MonoidalCategory D'] [MonoidalClosed D']
    (F : C ⥤ D) [F.LaxMonoidal] (A : D ⥤ C) (h : A ⊣ F)
    (F' : C' ⥤ D') [F'.LaxMonoidal] (A' : D' ⥤ C') (h' : A' ⊣ F')
    (LA : C ⥤ C') [LA.EssSurj] (LB : D ⥤ D') [LB.EssSurj]
    (e : LA ⋙ F' ≅ F ⋙ LB) (a : LB ⋙ A' ≅ A ⋙ LA)
    (he : ∃ (mA : LA.Monoidal) (mB : LB.Monoidal),
      letI := mA
      letI := mB
      e.hom.IsMonoidal)
    (hunit : ∀ Y : D, h'.unit.app (LB.obj Y) ≫ F'.map (a.hom.app Y) ≫
      e.hom.app (A.obj Y) = LB.map (h.unit.app Y))
    (hproj : ∀ (X : C) (Y : D), IsIso ((h.homEquiv (F.obj X ⊗ Y) (X ⊗ A.obj Y)).symm
      ((F.obj X ◁ h.unit.app Y) ≫ Functor.LaxMonoidal.μ F X (A.obj Y)))) :
    ∀ P Q : C', IsIso ((F'.ihomComparison P).app Q) := by
  obtain ⟨mA, mB, he⟩ := he
  letI := mA
  letI := mB
  haveI : e.hom.IsMonoidal := he
  intro P
  apply ihomComparison_isIso_of_leftProjection F' A' h' P
  intro Y
  refine leftProjection_isIso_of_essSurj F' A' h' LA LB ?_ P Y
  intro X Z
  apply (leftProjection_isIso_iff_comparison F A h F' A' h' LA LB e a hunit X Z).mpr
  haveI := hproj X Z
  exact Functor.map_isIso LA _

/-- For the canonical strong monoidal structure on derived restriction to a slice
(`sliceRestrictionDerivedMonoidalCanonical`, induced by termwise restriction and
monoidal localization through flat K-flat complexes; an arbitrary strong monoidal
structure need not work, see proposal verdict 275305), the canonical comparison
from the derived restriction of an internal Hom to the internal Hom of the derived restrictions
is an isomorphism in every target degree. -/
@[blueprint "slice_restriction_ihom_comparison_is_iso"]
theorem sliceRestrictionIhomComparison_isIso
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (ringCatSheaf (R.over U)))] :
    letI := derived_monoidal_structure R
    letI := derived_monoidal_structure (R.over U)
    letI : HasDerivedCategory.{w'} (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
      inferInstanceAs (HasDerivedCategory.{w'} (SheafOfModules.{u} (ringCatSheaf (R.over U))))
    letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} ((ringCatSheaf R).over U))) :=
      derived_monoidal_structure (R.over U)
    letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf R) U).1.1
    letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
    letI : (SheafOfModules.overFunctor (ringCatSheaf R) U).mapDerivedCategory.Monoidal :=
      HodgeAtoms.sliceRestrictionDerivedMonoidalCanonical U R
    letI : MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
      derivedSheafMonoidalClosedData R
    letI : MonoidalClosed
        (DerivedCategory (SheafOfModules.{u} (ringCatSheaf (R.over U)))) :=
      derivedSheafMonoidalClosedData (R.over U)
    letI : MonoidalClosed
        (DerivedCategory (SheafOfModules.{u} ((ringCatSheaf R).over U))) :=
      derivedSheafMonoidalClosedData (R.over U)
    ∀ (P Q : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))),
      IsIso ((((SheafOfModules.overFunctor (ringCatSheaf R) U).mapDerivedCategory).ihomComparison
        P).app Q) := by
  set_option synthInstance.maxSize 512 in
  set_option backward.isDefEq.respectTransparency false in
  letI := derived_monoidal_structure R
  letI := derived_monoidal_structure (R.over U)
  letI : HasDerivedCategory.{w'} (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
    inferInstanceAs (HasDerivedCategory.{w'} (SheafOfModules.{u} (ringCatSheaf (R.over U))))
  letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} ((ringCatSheaf R).over U))) :=
    derived_monoidal_structure (R.over U)
  letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf R) U).1.1
  letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
  letI : (SheafOfModules.overFunctor (ringCatSheaf R) U).mapDerivedCategory.Monoidal :=
    HodgeAtoms.sliceRestrictionDerivedMonoidalCanonical U R
  letI : MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
    derivedSheafMonoidalClosedData R
  letI : MonoidalClosed
      (DerivedCategory (SheafOfModules.{u} ((ringCatSheaf R).over U))) :=
    derivedSheafMonoidalClosedData (R.over U)
  obtain ⟨A, hAadj, hAdd, hLimA, hColA, hD, hQ⟩ :=
    sliceDerivedRestriction_hasExactLeftAdjoint.{u, w, w'} R U
  letI := hAdd
  letI := hLimA
  letI := hColA
  letI : MonoidalCategory (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.monoidalCategory (R.over U)
  letI : MonoidalPreadditive (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.monoidalPreadditive (R.over U)
  letI : SymmetricCategory (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.symmetricCategory (R.over U)
  letI : MonoidalClosed (SheafOfModules.{u} ((ringCatSheaf R).over U)) :=
    TauCeti.SheafOfModules.monoidalClosed (R.over U)
  let F : SheafOfModules.{u} (ringCatSheaf R) ⥤
        SheafOfModules.{u} ((ringCatSheaf R).over U) :=
      SheafOfModules.overFunctor (ringCatSheaf R) U
  letI : F.Monoidal := _root_.SheafOfModules.overFunctorMonoidal R U
  haveI : Limits.PreservesFiniteLimits F :=
    (sliceModuleRestriction_exact (ringCatSheaf R) U).1.1
  haveI : Limits.PreservesFiniteColimits F :=
    (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
  haveI : F.Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _
      (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
  haveI : Limits.PreservesColimitsOfSize.{u, u} F :=
    Stacks.SheafOfModules.preservesColimits_overFunctor_of_small (ringCatSheaf R) U
  haveI : ∀ n : ℤ, Limits.PreservesColimitsOfShape
      (Discrete ↥((ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹' {n})) F :=
    fun n => Stacks.CategoryTheory.Limits.preservesColimitsOfShape_discrete_shrink F _
  let Fmap : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ ⥤
        CochainComplex (SheafOfModules.{u} ((ringCatSheaf R).over U)) ℤ :=
      F.mapHomologicalComplex (ComplexShape.up ℤ)
  letI : Fmap.Monoidal := (Stacks.CategoryTheory.Functor.mapHomologicalComplexMonoidal F)
  let Amap : CochainComplex (SheafOfModules.{u} ((ringCatSheaf R).over U)) ℤ ⥤
        CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ :=
      A.mapHomologicalComplex (ComplexShape.up ℤ)
  let hc : Amap ⊣ Fmap := (Stacks.CategoryTheory.Adjunction.mapHomologicalComplex hAadj) (ComplexShape.up ℤ)
  let PA : ObjectProperty (HomotopyCategory (SheafOfModules.{u} (ringCatSheaf R))
      (ComplexShape.up ℤ)) :=
    fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n)
  let qA : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ ⥤
      HomotopyCategory (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ) :=
    HomotopyCategory.quotient _ _
  let PcA := PA.inverseImage qA
  let qpA : PcA.FullSubcategory ⥤ PA.FullSubcategory :=
    PA.lift (PcA.ι ⋙ qA) (fun X => X.property)
  let LhA := PA.ι ⋙ DerivedCategory.Qh
  let LA := qpA ⋙ LhA
  let WA := (HomologicalComplex.quasiIso (SheafOfModules.{u} (ringCatSheaf R))
    (ComplexShape.up ℤ)).inverseImage PcA.ι
  let PB : ObjectProperty (HomotopyCategory
      (SheafOfModules.{u} (ringCatSheaf (R.over U))) (ComplexShape.up ℤ)) :=
    fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat (R.over U) (X.as.X n)
  let qB : CochainComplex (SheafOfModules.{u} (ringCatSheaf (R.over U))) ℤ ⥤
      HomotopyCategory (SheafOfModules.{u} (ringCatSheaf (R.over U)))
        (ComplexShape.up ℤ) :=
    HomotopyCategory.quotient _ _
  let PcB := PB.inverseImage qB
  let qpB : PcB.FullSubcategory ⥤ PB.FullSubcategory :=
    PB.lift (PcB.ι ⋙ qB) (fun X => X.property)
  let LhB := PB.ι ⋙ DerivedCategory.Qh
  let LB := qpB ⋙ LhB
  let WB := (HomologicalComplex.quasiIso (SheafOfModules.{u} (ringCatSheaf (R.over U)))
    (ComplexShape.up ℤ)).inverseImage PcB.ι
  letI : PcA.IsMonoidal := flat_kflat_monoidal_closure R
  letI : PcB.IsMonoidal := flat_kflat_monoidal_closure (R.over U)
  letI : PcA.ι.Monoidal := PcA.monoidalι
  letI : PcB.ι.Monoidal := PcB.monoidalι
  let hpres := sliceRestriction_preserves_flatKFlat U R
  let hF : ∀ X : PcA.FullSubcategory, PcB (Fmap.obj X.obj) :=
    fun X => ⟨hpres.2 X.obj X.property.2 X.property.1,
      fun n => hpres.1 _ (X.property.2 n)⟩
  let hApres : ∀ Y : PcB.FullSubcategory, PcA (Amap.obj Y.obj) :=
    fun Y => ⟨(sliceLeftAdjoint_preserves_flatKFlat R U A hAadj hAdd hLimA hColA
        Y.obj Y.property.1 Y.property.2).1,
      (sliceLeftAdjoint_preserves_flatKFlat R U A hAadj hAdd hLimA hColA
        Y.obj Y.property.1 Y.property.2).2⟩
  let Fpc : PcA.FullSubcategory ⥤ PcB.FullSubcategory :=
    PcB.lift (PcA.ι ⋙ Fmap) hF
  let Apc : PcB.FullSubcategory ⥤ PcA.FullSubcategory :=
    PcA.lift (PcB.ι ⋙ Amap) hApres
  letI : Fpc.Monoidal := Stacks.CategoryTheory.ObjectProperty.liftMonoidal PcB _ _
  let e : LA ⋙ F.mapDerivedCategory ≅ Fpc ⋙ LB :=
    (Functor.isoWhiskerRight
        (Functor.isoWhiskerLeft PcA.ι (DerivedCategory.quotientCompQhIso _))
        F.mapDerivedCategory) ≪≫
      (Functor.isoWhiskerLeft PcA.ι F.mapDerivedCategoryFactors) ≪≫
      (Functor.isoWhiskerLeft (PcA.ι ⋙ Fmap)
        (DerivedCategory.quotientCompQhIso _)).symm
  let a : LB ⋙ A.mapDerivedCategory ≅ Apc ⋙ LA :=
    (Functor.isoWhiskerRight
        (Functor.isoWhiskerLeft PcB.ι (DerivedCategory.quotientCompQhIso _))
        A.mapDerivedCategory) ≪≫
      (Functor.isoWhiskerLeft PcB.ι A.mapDerivedCategoryFactors) ≪≫
      (Functor.isoWhiskerLeft (PcB.ι ⋙ Amap)
        (DerivedCategory.quotientCompQhIso _)).symm
  let hpc : Apc ⊣ Fpc := hc.restrictFullyFaithful PcB.fullyFaithfulι
    PcA.fullyFaithfulι (PcA.liftCompιIso (PcB.ι ⋙ Amap) hApres).symm
    (PcB.liftCompιIso (PcA.ι ⋙ Fmap) hF).symm
  haveI : LA.IsLocalization WA := flatCochainLocalization R
  haveI : LB.IsLocalization WB := flatCochainLocalization (R.over U)
  haveI : LA.EssSurj := Localization.essSurj LA WA
  haveI : LB.EssSurj := Localization.essSurj LB WB
  have hmon := HodgeAtoms.sliceRestrictionDerivedComparison_isMonoidal.{u, w, w'} U R
  have hunit := sliceRestriction_flatLocalization_unit_compatibility R U A hAadj hAdd hLimA
    hColA hD hQ
  have hproj := sliceRestrictionRestricted_projection_isIso R U A hAadj hAdd hLimA hColA
  exact ihomComparison_isIso_of_projectionComparison Fpc Apc hpc F.mapDerivedCategory
    A.mapDerivedCategory hD LA LB e a hmon hunit hproj

end HodgeAtoms.Stack

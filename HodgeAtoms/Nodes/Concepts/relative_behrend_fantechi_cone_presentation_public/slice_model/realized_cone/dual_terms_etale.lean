module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_two_term_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- Naturality of the internal-dual comparison in the source object, for a strong monoidal
functor between closed monoidal categories. -/
theorem monoidalInternalDualComparison_naturality
    {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]
    (F : C ⥤ D) [F.Monoidal] {A B : C} (f : A ⟶ B) :
    monoidalInternalDualComparison F B ≫ (MonoidalClosed.pre (F.map f)).app (𝟙_ D) =
      F.map ((MonoidalClosed.pre f).app (𝟙_ C)) ≫ monoidalInternalDualComparison F A := by
  rw [monoidalInternalDualComparison_eq, monoidalInternalDualComparison_eq]
  calc
    ((F.ihomComparison B).app (𝟙_ C) ≫ (ihom (F.obj B)).map (Functor.OplaxMonoidal.η F)) ≫
        (MonoidalClosed.pre (F.map f)).app (𝟙_ D)
        = (F.ihomComparison B).app (𝟙_ C) ≫
            ((ihom (F.obj B)).map (Functor.OplaxMonoidal.η F) ≫
              (MonoidalClosed.pre (F.map f)).app (𝟙_ D)) := Category.assoc _ _ _
    _ = (F.ihomComparison B).app (𝟙_ C) ≫
          ((MonoidalClosed.pre (F.map f)).app (F.obj (𝟙_ C)) ≫
            (ihom (F.obj A)).map (Functor.OplaxMonoidal.η F)) := by
          rw [(MonoidalClosed.pre (F.map f)).naturality (Functor.OplaxMonoidal.η F)]
    _ = ((F.ihomComparison B).app (𝟙_ C) ≫
            (MonoidalClosed.pre (F.map f)).app (F.obj (𝟙_ C))) ≫
          (ihom (F.obj A)).map (Functor.OplaxMonoidal.η F) :=
          (Category.assoc _ _ _).symm
    _ = (F.map ((MonoidalClosed.pre f).app (𝟙_ C)) ≫
            (F.ihomComparison A).app (𝟙_ C)) ≫
          (ihom (F.obj A)).map (Functor.OplaxMonoidal.η F) := by
          congr 1
          exact (CategoryTheory.Functor.map_pre_app_comp_ihomComparison_app (F := F) f
            (𝟙_ C)).symm
    _ = F.map ((MonoidalClosed.pre f).app (𝟙_ C)) ≫
          ((F.ihomComparison A).app (𝟙_ C) ≫
            (ihom (F.obj A)).map (Functor.OplaxMonoidal.η F)) :=
          Category.assoc _ _ _

namespace Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- The explicit composite giving the dual-term comparison for one finite locally free module:
pull back along the inverse étale comparison, transport the given dual isomorphism, and compare
the internal dual of the pullback with the pullback of the internal dual. -/
noncomputable def dualTermIso
    {X M : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hM : IsDeligneMumford M)
    (g : StackInGroupoids.Hom M X)
    (M₀ : StackFiniteLocallyFreeModule X)
    (Y : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hY : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Y)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale M₀) ≅ Y.dual) :
    (SheafOfModules.restrictScalars (structureSheafComparison M).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M₀)) ≅
      ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing M.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hX hM)).obj Y).dual := by
  let R_X := structureSheafCommRing X.toSchPseudofunctor
  let R_M := structureSheafCommRing M.toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism g hX hM
  let T := Sheaf.modulePullback R_X R_M φ
  letI : T.Monoidal := Sheaf.modulePullbackMonoidal R_X R_M φ
  haveI hcmp : IsIso (stackFiniteLocallyFree_etalePullbackComparison g hX hM M₀) :=
    stackFiniteLocallyFree_etalePullbackComparison_iso g hX hM M₀
  haveI hdt : IsIso ((TauCeti.dualTensorIhom Y).app Y) :=
    (CategoryTheory.NatTrans.isIso_iff_isIso_app (TauCeti.dualTensorIhom Y)).mp
      (HodgeAtoms.isIso_dualTensorIhom_of_isFiniteLocallyFree R_X Y hY) Y
  letI : ExactPairing ((ihom Y).obj (𝟙_ _)) Y :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := Y)
  haveI hcomp : IsIso (monoidalInternalDualComparison T Y) :=
    HodgeAtoms.monoidalInternalDualComparison_isIso T Y ((ihom Y).obj (𝟙_ _))
  exact (asIso (stackFiniteLocallyFree_etalePullbackComparison g hX hM M₀)).symm ≪≫
    T.mapIso dualIso ≪≫ asIso (monoidalInternalDualComparison T Y)

theorem exists_dualTerm_isos
    {X B M : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X B}
    {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B}
    (E : RelativePerfectObstructionTheory p hX hB)
    (hM : IsDeligneMumford M) (g : StackInGroupoids.Hom M X)
    {M₀ M₁ : StackFiniteLocallyFreeModule X} (δ : M₀.carrier ⟶ M₁.carrier)
    (dualIso₀ : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale M₀) ≅ (E.resolution.X 0).dual)
    (dualIso₁ : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale M₁) ≅ (E.resolution.X (-1)).dual)
    (dualIsoEq : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ) ≫ dualIso₁.hom =
        dualIso₀.hom ≫ (MonoidalClosed.pre (E.resolution.d (-1) 0)).app
          (SheafOfModules.unit (ringCatSheaf
            (structureSheafCommRing X.toSchPseudofunctor))))
    (P : GlobalTwoTermPresentation M hM
        ((dmStackDerivedPullback g hX hM).obj (DerivedCategory.Q.obj E.resolution)))
    (n : P.neg ≅ (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing M.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hM)).obj (E.resolution.X (-1)))
    (z : P.zero ≅ (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing M.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hM)).obj (E.resolution.X 0))
    (hP : P.differential ≫ z.hom = n.hom ≫
      (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing M.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hM)).map (E.resolution.d (-1) 0)) :
    ∃ (b₀ : (SheafOfModules.restrictScalars (structureSheafComparison M).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M₀)) ≅ P.zero.dual)
      (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison M).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M₁)) ≅ P.neg.dual),
      b₀ = dualTermIso hX hM g M₀ (E.resolution.X 0) E.finiteLocallyFreeZero dualIso₀ ≪≫
            asIso ((MonoidalClosed.pre (C := SheafOfModules.{u + 1}
              (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor))) z.hom).app (𝟙_ _)) ∧
      b₁ = dualTermIso hX hM g M₁ (E.resolution.X (-1)) E.finiteLocallyFreeMinusOne dualIso₁ ≪≫
            asIso ((MonoidalClosed.pre (C := SheafOfModules.{u + 1}
              (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor))) n.hom).app (𝟙_ _)) ∧
      (SheafOfModules.restrictScalars (structureSheafComparison M).hom).map
          (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap g δ)) ≫ b₁.hom =
        b₀.hom ≫ (MonoidalClosed.pre (C := SheafOfModules.{u + 1}
          (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)))
          (A := P.zero) (B := P.neg) P.differential).app
          (SheafOfModules.unit (ringCatSheaf
            (structureSheafCommRing M.toSchPseudofunctor))) := by
  classical
  let R_X := structureSheafCommRing X.toSchPseudofunctor
  let R_M := structureSheafCommRing M.toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism g hX hM
  let C_X := SheafOfModules.{u + 1} (ringCatSheaf R_X)
  let C_M := SheafOfModules.{u + 1} (ringCatSheaf R_M)
  let T : C_X ⥤ C_M := Sheaf.modulePullback R_X R_M φ
  letI : T.Monoidal := Sheaf.modulePullbackMonoidal R_X R_M φ
  let toCommX := SheafOfModules.restrictScalars (structureSheafComparison X).hom
  let toCommM := SheafOfModules.restrictScalars (structureSheafComparison M).hom
  let U_X := SheafOfModules.unit (ringCatSheaf R_X)
  let U_M := SheafOfModules.unit (ringCatSheaf R_M)
  haveI hcmp0 : IsIso (stackFiniteLocallyFree_etalePullbackComparison g hX hM M₀) :=
    stackFiniteLocallyFree_etalePullbackComparison_iso g hX hM M₀
  haveI hcmp1 : IsIso (stackFiniteLocallyFree_etalePullbackComparison g hX hM M₁) :=
    stackFiniteLocallyFree_etalePullbackComparison_iso g hX hM M₁
  let cmp0 : T.obj (toCommX.obj (stackFiniteLocallyFree_toEtale M₀)) ≅
      toCommM.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M₀)) :=
    asIso (stackFiniteLocallyFree_etalePullbackComparison g hX hM M₀)
  let cmp1 : T.obj (toCommX.obj (stackFiniteLocallyFree_toEtale M₁)) ≅
      toCommM.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g M₁)) :=
    asIso (stackFiniteLocallyFree_etalePullbackComparison g hX hM M₁)
  let d := E.resolution.d (-1) 0
  let B := toCommM.map (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackMap g δ))
  let Xf := toCommX.map (stackFiniteLocallyFree_toEtaleMap δ)
  let comp0 := monoidalInternalDualComparison (C := C_X) (D := C_M) T (E.resolution.X 0)
  let comp1 := monoidalInternalDualComparison (C := C_X) (D := C_M) T (E.resolution.X (-1))
  let b0 := dualTermIso hX hM g M₀ (E.resolution.X 0) E.finiteLocallyFreeZero dualIso₀
  let b1 := dualTermIso hX hM g M₁ (E.resolution.X (-1)) E.finiteLocallyFreeMinusOne dualIso₁
  let preN := (MonoidalClosed.pre (C := C_M) n.hom).app U_M
  let preZ := (MonoidalClosed.pre (C := C_M) z.hom).app U_M
  let preP := (MonoidalClosed.pre (C := C_M) (A := P.zero) (B := P.neg) P.differential).app U_M
  have hd : d = E.resolution.d (-1) 0 := rfl
  have hdi : Xf ≫ dualIso₁.hom = dualIso₀.hom ≫
      (MonoidalClosed.pre (C := C_X) (A := E.resolution.X 0)
        (B := E.resolution.X (-1)) d).app U_X := by
    simpa only [d, U_X, C_X, R_X, toCommX, Xf] using dualIsoEq
  have hP' : P.differential ≫ z.hom = n.hom ≫ T.map d := by
    simpa only [d, T, C_X, C_M, R_X, R_M, φ] using hP
  have hnat : T.map Xf ≫ cmp1.hom = cmp0.hom ≫ B := by
    simpa only [cmp0, cmp1, B, Xf, T, C_X, C_M, toCommX, toCommM, R_X, R_M, φ,
      asIso_hom] using
      (stackFiniteLocallyFree_etalePullbackComparison_naturality g hX hM δ)
  have hcomp : T.map ((MonoidalClosed.pre (C := C_X)
        (A := E.resolution.X 0) (B := E.resolution.X (-1)) d).app U_X) ≫ comp1 =
      comp0 ≫ (MonoidalClosed.pre (C := C_M) (A := T.obj (E.resolution.X 0))
        (B := T.obj (E.resolution.X (-1))) (T.map d)).app U_M := by
    simpa only [U_X, U_M, comp0, comp1, d, C_X, C_M, T, R_X, R_M, φ,
      TauCeti.SheafOfModules.tensorUnit_eq] using
      (monoidalInternalDualComparison_naturality T d).symm
  have hb0 : b0.hom = CategoryTheory.inv cmp0.hom ≫
      T.map dualIso₀.hom ≫ comp0 := by
    simp only [b0, dualTermIso, comp0, T, C_X, C_M, cmp0, toCommX, toCommM, R_X, R_M,
      φ, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Functor.mapIso_hom]
  have hb1 : b1.hom = CategoryTheory.inv cmp1.hom ≫
      T.map dualIso₁.hom ≫ comp1 := by
    simp only [b1, dualTermIso, comp1, T, C_X, C_M, cmp1, toCommX, toCommM, R_X, R_M,
      φ, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Functor.mapIso_hom]
  have hB : B = CategoryTheory.inv cmp0.hom ≫ (T.map Xf ≫ cmp1.hom) := by
    rw [hnat, CategoryTheory.IsIso.inv_hom_id_assoc]
  have hL : B ≫ CategoryTheory.inv cmp1.hom =
      CategoryTheory.inv cmp0.hom ≫ T.map Xf := by
    calc
      B ≫ CategoryTheory.inv cmp1.hom
          = (CategoryTheory.inv cmp0.hom ≫ (T.map Xf ≫ cmp1.hom)) ≫
              CategoryTheory.inv cmp1.hom := by rw [hB]
      _ = CategoryTheory.inv cmp0.hom ≫
              ((T.map Xf ≫ cmp1.hom) ≫ CategoryTheory.inv cmp1.hom) :=
            Category.assoc _ _ _
      _ = CategoryTheory.inv cmp0.hom ≫
              (T.map Xf ≫ (cmp1.hom ≫ CategoryTheory.inv cmp1.hom)) := by
            rw [Category.assoc]
      _ = CategoryTheory.inv cmp0.hom ≫ T.map Xf := by
            rw [CategoryTheory.IsIso.hom_inv_id, Category.comp_id]
  have hpre1 : (MonoidalClosed.pre (C := C_M)
        (A := T.obj (E.resolution.X 0)) (B := T.obj (E.resolution.X (-1)))
        (T.map d)).app U_M ≫ preN =
      (MonoidalClosed.pre (C := C_M) (A := T.obj (E.resolution.X 0)) (B := P.neg)
        (n.hom ≫ T.map d)).app U_M := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map n.hom (T.map d)]
  have hpre2 : (MonoidalClosed.pre (C := C_M) (A := T.obj (E.resolution.X 0)) (B := P.neg)
        (P.differential ≫ z.hom)).app U_M = preZ ≫ preP := by
    rw [← NatTrans.comp_app, MonoidalClosed.pre_map P.differential z.hom]
  refine ⟨b0 ≪≫ asIso ((MonoidalClosed.pre (C := C_M) z.hom).app (𝟙_ C_M)),
    b1 ≪≫ asIso ((MonoidalClosed.pre (C := C_M) n.hom).app (𝟙_ C_M)),
    rfl, rfl, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, asIso_hom, asIso_hom]
  change B ≫ (b1.hom ≫ preN) = (b0.hom ≫ preZ) ≫ preP
  rw [hb1, hb0]
  simp only [Category.assoc]
  have h1 : B ≫ CategoryTheory.inv cmp1.hom ≫ T.map dualIso₁.hom ≫ comp1 ≫ preN =
      CategoryTheory.inv cmp0.hom ≫ T.map Xf ≫ T.map dualIso₁.hom ≫ comp1 ≫ preN := by
    calc
      B ≫ CategoryTheory.inv cmp1.hom ≫ T.map dualIso₁.hom ≫ comp1 ≫ preN
          = (B ≫ CategoryTheory.inv cmp1.hom) ≫
              (T.map dualIso₁.hom ≫ comp1 ≫ preN) :=
            (Category.assoc _ _ _).symm
      _ = (CategoryTheory.inv cmp0.hom ≫ T.map Xf) ≫
              (T.map dualIso₁.hom ≫ comp1 ≫ preN) := by
            rw [hL]
      _ = CategoryTheory.inv cmp0.hom ≫ T.map Xf ≫ T.map dualIso₁.hom ≫ comp1 ≫ preN :=
            Category.assoc _ _ _
  have hm : T.map Xf ≫ T.map dualIso₁.hom = T.map (Xf ≫ dualIso₁.hom) :=
    (T.map_comp Xf dualIso₁.hom).symm
  have h2 : CategoryTheory.inv cmp0.hom ≫ T.map Xf ≫ T.map dualIso₁.hom ≫ comp1 ≫ preN =
      CategoryTheory.inv cmp0.hom ≫ T.map (Xf ≫ dualIso₁.hom) ≫ comp1 ≫ preN := by
    calc
      CategoryTheory.inv cmp0.hom ≫ T.map Xf ≫ T.map dualIso₁.hom ≫ comp1 ≫ preN
          = CategoryTheory.inv cmp0.hom ≫ (T.map Xf ≫ T.map dualIso₁.hom) ≫ comp1 ≫ preN := by
            simp only [Category.assoc]
      _ = CategoryTheory.inv cmp0.hom ≫ T.map (Xf ≫ dualIso₁.hom) ≫ comp1 ≫ preN := by
            rw [hm]
  have h3 : CategoryTheory.inv cmp0.hom ≫ T.map (Xf ≫ dualIso₁.hom) ≫ comp1 ≫ preN =
      CategoryTheory.inv cmp0.hom ≫ T.map dualIso₀.hom ≫
        T.map ((MonoidalClosed.pre (C := C_X) (A := E.resolution.X 0)
          (B := E.resolution.X (-1)) d).app U_X) ≫ comp1 ≫ preN := by
    rw [hdi, T.map_comp]
    simp only [Category.assoc]
  have hc : T.map ((MonoidalClosed.pre (C := C_X) (A := E.resolution.X 0)
          (B := E.resolution.X (-1)) d).app U_X) ≫ comp1 ≫ preN =
      comp0 ≫ (MonoidalClosed.pre (C := C_M) (A := T.obj (E.resolution.X 0))
        (B := T.obj (E.resolution.X (-1))) (T.map d)).app U_M ≫ preN := by
    calc
      T.map ((MonoidalClosed.pre (C := C_X) (A := E.resolution.X 0)
            (B := E.resolution.X (-1)) d).app U_X) ≫ comp1 ≫ preN
          = (T.map ((MonoidalClosed.pre (C := C_X) (A := E.resolution.X 0)
              (B := E.resolution.X (-1)) d).app U_X) ≫ comp1) ≫ preN :=
            (Category.assoc _ _ _).symm
      _ = (comp0 ≫ (MonoidalClosed.pre (C := C_M) (A := T.obj (E.resolution.X 0))
              (B := T.obj (E.resolution.X (-1))) (T.map d)).app U_M) ≫ preN := by
            rw [hcomp]
      _ = comp0 ≫ (MonoidalClosed.pre (C := C_M) (A := T.obj (E.resolution.X 0))
              (B := T.obj (E.resolution.X (-1))) (T.map d)).app U_M ≫ preN :=
            Category.assoc _ _ _
  have h4 : CategoryTheory.inv cmp0.hom ≫ T.map dualIso₀.hom ≫
        T.map ((MonoidalClosed.pre (C := C_X) (A := E.resolution.X 0)
          (B := E.resolution.X (-1)) d).app U_X) ≫ comp1 ≫ preN =
      CategoryTheory.inv cmp0.hom ≫ T.map dualIso₀.hom ≫ comp0 ≫
        (MonoidalClosed.pre (C := C_M) (A := T.obj (E.resolution.X 0))
          (B := T.obj (E.resolution.X (-1))) (T.map d)).app U_M ≫ preN := by
    rw [hc]
  have h5 : CategoryTheory.inv cmp0.hom ≫ T.map dualIso₀.hom ≫ comp0 ≫
        (MonoidalClosed.pre (C := C_M) (A := T.obj (E.resolution.X 0))
          (B := T.obj (E.resolution.X (-1))) (T.map d)).app U_M ≫ preN =
      CategoryTheory.inv cmp0.hom ≫ T.map dualIso₀.hom ≫ comp0 ≫ preZ ≫ preP := by
    rw [hpre1, ← hP', hpre2]
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

end Stack

end HodgeAtoms

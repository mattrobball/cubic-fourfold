module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_conditions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_conditions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category_public.dmStackQcohDerivedCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules_public.associatedSheafFunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.slice_restriction_quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api

public section

open CategoryTheory
open HodgeAtoms.Stack
open AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules
open Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "Modules" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "EtaleRing" T:max =>
  ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition with the pulled-back morphism is bijective against
associated coefficients, from the split thickening and the lift torsor. -/
theorem bijective_precomp_fmap_phi_of_etaleAssociated
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom X S) (hp : HasSeparatedUnramifiedDiagonal p)
    (A : RelativeDmCotangentPresentation p)
    [HasDerivedCategory.{u + 1} (Modules X)]
    (E : DerivedCategory (Modules X)) (φ : E ⟶ A.cotangentObject hX hS)
    (hObstructionAndTorsor :
      ∀ (T T' : Scheme.{u}) (i : T ⟶ T') [IsAffine T] [IsAffine T']
        (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
        (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
        (γ : g ≫ p ≅ schemeStackMap i ≫ h'),
      let Y := twoFibreProductStack p h'
      let q : StackInGroupoids.Hom Y (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'
      let D := twoFibreProductStack (X := Y) (Y := schemeStack T') (Z := Y) q q
      ∀ (C : RelativeDmCotangentPresentation (X := Y) (S := schemeStack T') q)
        (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
          (schemeStackMap i))
        (AΔ : RelativeDmCotangentPresentation (X := Y) (S := D)
          (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) q))
        [HasDerivedCategory.{u + 1} (Modules Y)]
        [HasDerivedCategory.{u + 1} (Modules (schemeStack T))],
      let F := dmStackDerivedPullback (X := X) (X' := schemeStack T) g hX (SchemeDM T)
      let e := (bfSquareZeroCotangentModel hX hS i p hp g h' γ A C).choose
      bfSquareZeroLiftConditions hX.isAlgebraicStack hS i hi p hp g h' γ A C B AΔ
        (F.map φ ≫ e.hom))
    {T : Scheme.{u}} [IsAffine T] [HasDerivedCategory.{u + 1} (Modules (schemeStack T))]
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (R : CommRingCat.{u}) (eT : T ≅ Spec R) (J : ModuleCat.{u} R) :
    Function.Bijective (fun m : (dmStackDerivedPullback (X := X) (X' := schemeStack T) g hX (SchemeDM T)).obj (A.cotangentObject hX hS) ⟶
      (DerivedCategory.singleFunctor _ 0).obj ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack T)).hom).obj ((etaleAssociatedModuleFunctor R T eT).obj J)) => (dmStackDerivedPullback (X := X) (X' := schemeStack T) g hX (SchemeDM T)).map φ ≫ m) := by
  set F := dmStackDerivedPullback (X := X) (X' := schemeStack T) g hX (SchemeDM T) with hFdef
  set Aqc : RelativeDmCotangentPresentation (g ≫ p) :=
    RelativeDmCotangentPresentation.ofSmoothAtlas (SchemeDM T) hS
      hS.nonempty_smoothAtlas.some with hAqcdef
  let C1 : RelativeDmCotangentPresentation (X := schemeStack T) (S := S)
      ((𝟙 (schemeStack T).toSchPseudofunctor) ≫ (g ≫ p)) :=
    RelativeDmCotangentPresentation.ofSmoothAtlas (SchemeDM T) hS Aqc.base
  set d0 : F.obj (A.cotangentObject hX hS) ⟶
      RelativeDmCotangentPresentation.cotangentObject (X := schemeStack T) (SchemeDM T) hS Aqc :=
    (RelativeDmCotangentDescent (X := X) (S := S) (X' := schemeStack T) (S' := S) hX (SchemeDM T) hS hS p (g ≫ p) g (𝟙 _)
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g ≫ p)).symm A Aqc).val with hd0def
  have hSplitJ := affineObstructionRealization_split R T eT S (g ≫ p) J hS Aqc
  rw [splitAffineObstructionZero_iff] at hSplitJ
  letI : Module (MulOpposite R) J :=
    Module.compHom J (RingEquiv.toOpposite R).symm.toRingHom
  letI : IsCentralScalar R J := ⟨fun _ _ => rfl⟩
  set i_s : T ⟶ Spec (CommRingCat.of (TrivSqZeroExt R J)) :=
    eT.hom ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom) with hisdef
  set pr_s : Spec (CommRingCat.of (TrivSqZeroExt R J)) ⟶ T :=
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R J)) ≫ eT.inv with hprdef
  set q'_s : (schemeStack (Spec (CommRingCat.of (TrivSqZeroExt R J)))).toSchPseudofunctor ⟶
      S.toSchPseudofunctor := schemeStackMap pr_s ≫ (g ≫ p) with hq'sdef
  obtain ⟨his, γs, eJs, hreal_s, -⟩ := hSplitJ
  obtain ⟨e_s, hcompat_s, Ds, hξs⟩ :=
    (realizesAffineObstruction_iff (g ≫ p) hS Aqc _ his _ γs eJs 0).mp hreal_s
  set coeff_s := (CategoryTheory.shiftFunctor _ (1 : ℤ)).map
    ((DerivedCategory.singleFunctor _ 0).map eJs.hom) with hcoeffsdef
  haveI : IsIso coeff_s := inferInstanceAs (IsIso
    ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map
      ((DerivedCategory.singleFunctor _ 0).map eJs.hom)))
  set Cs : RelativeDmCotangentPresentation (X := twoFibreProductStack p q'_s)
      (S := schemeStack (Spec (CommRingCat.of (TrivSqZeroExt R J))))
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q'_s) :=
    RelativeDmCotangentPresentation.ofSmoothAtlas
      (squareZeroBaseChange_isDeligneMumford hX.isAlgebraicStack hS p hp q'_s).1
      (SchemeDM _).isAlgebraicStack
      (SchemeDM _).isAlgebraicStack.nonempty_smoothAtlas.some with hCsdef
  set AΔs := RelativeDmCotangentPresentation.ofSmoothAtlas
        (squareZeroBaseChange_isDeligneMumford hX.isAlgebraicStack hS p hp q'_s).1
        (dmRelativeSelfProduct_isDeligneMumford
          (squareZeroBaseChange_isDeligneMumford hX.isAlgebraicStack hS p hp q'_s).1
          (SchemeDM _) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q'_s)).isAlgebraicStack
        (dmRelativeSelfProduct_isDeligneMumford
          (squareZeroBaseChange_isDeligneMumford hX.isAlgebraicStack hS p hp q'_s).1
          (SchemeDM _) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q'_s)).isAlgebraicStack.nonempty_smoothAtlas.some with hAΔsdef
  haveI : HasDerivedCategory.{u + 1} (Modules (twoFibreProductStack p q'_s)) :=
    letI := derivedSheafLocallySmall
      (ringCatSheaf (structureSheafCommRing (twoFibreProductStack p q'_s).toSchPseudofunctor))
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  have hBF := hObstructionAndTorsor T _ i_s his g q'_s γs.symmIso Cs Ds (AΔs)
  have hBF' := (bfLiftConditions_iff _ _ _).mp
    ((bfSquareZeroLiftConditions_iff hX.isAlgebraicStack hS i_s his p hp g q'_s γs.symmIso
      A Cs Ds _ _).mp hBF)
  obtain ⟨hObsS, hTorsS⟩ := hBF'
  set OEs := squareZeroObstructionAndExtensions hX.isAlgebraicStack hS i_s his p hp g q'_s γs.symmIso A Cs Ds AΔs with hOEsdef
  let BCs := squareZeroBaseChangedCotangent hX.isAlgebraicStack hS i_s p hp g q'_s
      γs.symmIso A Cs
  let e_bc_s : F.obj (A.cotangentObject hX hS) ≅ BCs.1 :=
    (bfSquareZeroCotangentModel (T := T)
      (T' := Spec (CommRingCat.of (TrivSqZeroExt R J)))
      hX hS i_s p hp g q'_s γs.symmIso A Cs).choose
  let OB_s := squareZeroBaseChangedObstruction hX.isAlgebraicStack hS i_s his p hp g q'_s γs.symmIso A Cs Ds
  let ω_s := squareZeroObstructionClass (SchemeDM T).isAlgebraicStack hS i_s his
      (g ≫ p) (𝟙 _) q'_s
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g ≫ p) ≪≫ γs.symmIso)
      Aqc C1 Ds
  have hT1_s : e_bc_s.hom ≫ OB_s = d0 ≫ e_s.hom ≫ ω_s := by
    exact squareZeroBaseChangedObstruction_eq_obstructionClass hX hS p hp A i_s his g q'_s
      γs.symmIso Cs Aqc C1 Ds e_s hcompat_s
  have hωcast : e_s.hom ≫ ω_s = 0 := by
    apply (cancel_mono ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map
      ((DerivedCategory.singleFunctor _ 0).map eJs.hom))).mp
    rw [Limits.zero_comp, Category.assoc]
    convert hξs using 1 <;> simp [hisdef, hq'sdef, hcoeffsdef]
  have hωs0 : (OEs).2.2.1 = 0 := by
    apply (cancel_epi e_bc_s.hom).mp
    show e_bc_s.hom ≫ OB_s = e_bc_s.hom ≫ 0
    rw [hT1_s, hωcast, Limits.comp_zero, Limits.comp_zero]
  have hne_s : Nonempty (OEs).2.1 :=
    (OEs).2.2.2.2.2.1.down.mp hωs0
  obtain ⟨action_s, haction_s⟩ := hTorsS hne_s
  let Ks := (DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing.{u + 1} (inducedEtaleRingedToposMorphism (schemeStackMap i_s) (SchemeDM _) (SchemeDM T)).structureMap)
  letI : AddTorsor (BCs.1 ⟶ Ks)
      (OEs).2.1 :=
    (OEs).2.2.2.2.1 hne_s
  have hbij_old : Function.Bijective
      (fun m : BCs.1 ⟶ Ks => m +ᵥ hne_s.some) :=
    torsor_bij hne_s.some
  have hbij_fs : Function.Bijective
      (fun m : BCs.1 ⟶ Ks => (F.map φ ≫ e_bc_s.hom) ≫ m) := by
    letI := action_s
    have hbij_new : Function.Bijective
        (fun m : F.obj E ⟶ Ks => m +ᵥ hne_s.some) :=
      torsor_bij hne_s.some
    constructor
    · intro a b hab
      have hab' : (F.map φ ≫ e_bc_s.hom) ≫ a = (F.map φ ≫ e_bc_s.hom) ≫ b := hab
      have ha : a +ᵥ hne_s.some = ((F.map φ ≫ e_bc_s.hom) ≫ a) +ᵥ hne_s.some :=
        haction_s a hne_s.some
      have hb : b +ᵥ hne_s.some = ((F.map φ ≫ e_bc_s.hom) ≫ b) +ᵥ hne_s.some :=
        haction_s b hne_s.some
      exact hbij_old.injective (ha.trans ((congrArg (· +ᵥ hne_s.some) hab').trans hb.symm))
    · intro y
      obtain ⟨m', hm'⟩ := hbij_old.surjective (y +ᵥ hne_s.some)
      refine ⟨m', ?_⟩
      have ha : m' +ᵥ hne_s.some = ((F.map φ ≫ e_bc_s.hom) ≫ m') +ᵥ hne_s.some :=
        haction_s m' hne_s.some
      have hm'' : m' +ᵥ hne_s.some = y +ᵥ hne_s.some := hm'
      exact hbij_new.injective (by
        show ((F.map φ ≫ e_bc_s.hom) ≫ m') +ᵥ hne_s.some = y +ᵥ hne_s.some
        rw [← ha, hm''])
  have hbij_Fφ_Js : Function.Bijective
      (fun m : F.obj (A.cotangentObject hX hS) ⟶ Ks => F.map φ ≫ m) := by
    have key : ∀ m : F.obj (A.cotangentObject hX hS) ⟶
        Ks,
        (F.map φ ≫ e_bc_s.hom) ≫ (e_bc_s.inv ≫ m) = F.map φ ≫ m := by
      intro m
      rw [Category.assoc (F.map φ) e_bc_s.hom (e_bc_s.inv ≫ m),
        ← Category.assoc e_bc_s.hom e_bc_s.inv m, Iso.hom_inv_id, Category.id_comp]
    constructor
    · intro a b hab
      have hab' : F.map φ ≫ a = F.map φ ≫ b := hab
      have h2 : e_bc_s.inv ≫ a = e_bc_s.inv ≫ b := hbij_fs.injective (by
        show (F.map φ ≫ e_bc_s.hom) ≫ (e_bc_s.inv ≫ a) =
          (F.map φ ≫ e_bc_s.hom) ≫ (e_bc_s.inv ≫ b)
        rw [key a, key b, hab'])
      have h3 := congrArg (fun m => e_bc_s.hom ≫ m) h2
      simpa only [← Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp] using h3
    · intro y
      obtain ⟨m, hm⟩ := hbij_fs.surjective y
      refine ⟨e_bc_s.hom ≫ m, ?_⟩
      show F.map φ ≫ (e_bc_s.hom ≫ m) = y
      rw [← Category.assoc]
      exact hm
  have hpost : Function.Bijective
      (fun m : F.obj E ⟶ Ks =>
        m ≫ (DerivedCategory.singleFunctor _ 0).map eJs.hom) := by
    constructor
    · intro a b hab
      exact (cancel_mono _).mp hab
    · intro y
      refine ⟨y ≫ (DerivedCategory.singleFunctor _ 0).map eJs.inv, ?_⟩
      show (y ≫ (DerivedCategory.singleFunctor _ 0).map eJs.inv) ≫
        (DerivedCategory.singleFunctor _ 0).map eJs.hom = y
      rw [Category.assoc, ← Functor.map_comp (DerivedCategory.singleFunctor _ 0) eJs.inv eJs.hom,
        Iso.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.comp_id]
  have hpreinv : Function.Bijective
      (fun g : F.obj (A.cotangentObject hX hS) ⟶ (DerivedCategory.singleFunctor _ 0).obj
        ((SheafOfModules.restrictScalars
          (structureSheafComparison (schemeStack T)).hom).obj
          ((etaleAssociatedModuleFunctor R T eT).obj J)) =>
        g ≫ (DerivedCategory.singleFunctor _ 0).map eJs.inv) := by
    constructor
    · intro a b hab
      have h2 := congrArg (· ≫ (DerivedCategory.singleFunctor _ 0).map eJs.hom) hab
      simpa only [Category.assoc, ← Functor.map_comp (DerivedCategory.singleFunctor _ 0)
        eJs.inv eJs.hom, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id] using h2
    · intro y
      refine ⟨y ≫ (DerivedCategory.singleFunctor _ 0).map eJs.hom, ?_⟩
      show (y ≫ (DerivedCategory.singleFunctor _ 0).map eJs.hom) ≫
        (DerivedCategory.singleFunctor _ 0).map eJs.inv = y
      rw [Category.assoc, ← Functor.map_comp (DerivedCategory.singleFunctor _ 0) eJs.hom eJs.inv,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
  have hfun : (fun g : F.obj (A.cotangentObject hX hS) ⟶
        (DerivedCategory.singleFunctor _ 0).obj
          ((SheafOfModules.restrictScalars
            (structureSheafComparison (schemeStack T)).hom).obj
            ((etaleAssociatedModuleFunctor R T eT).obj J)) => F.map φ ≫ g) =
      (fun m : F.obj E ⟶ Ks =>
        m ≫ (DerivedCategory.singleFunctor _ 0).map eJs.hom) ∘
        ((fun m : F.obj (A.cotangentObject hX hS) ⟶ Ks =>
          F.map φ ≫ m) ∘
          (fun g : F.obj (A.cotangentObject hX hS) ⟶ (DerivedCategory.singleFunctor _ 0).obj
            ((SheafOfModules.restrictScalars
              (structureSheafComparison (schemeStack T)).hom).obj
              ((etaleAssociatedModuleFunctor R T eT).obj J)) =>
            g ≫ (DerivedCategory.singleFunctor _ 0).map eJs.inv)) := by
    funext m
    simp only [Function.comp_apply, Category.assoc,
      ← Functor.map_comp (DerivedCategory.singleFunctor _ 0) eJs.inv eJs.hom, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  rw [hfun]
  exact hpost.comp (hbij_Fφ_Js.comp hpreinv)

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition with the pulled-back morphism is injective against
shifted associated coefficients, from the obstruction criterion. -/
theorem injective_precomp_fmap_phi_of_etaleAssociated
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom X S) (hp : HasSeparatedUnramifiedDiagonal p)
    (A : RelativeDmCotangentPresentation p)
    [HasDerivedCategory.{u + 1} (Modules X)]
    (E : DerivedCategory (Modules X)) (φ : E ⟶ A.cotangentObject hX hS)
    (hObstructionAndTorsor :
      ∀ (T T' : Scheme.{u}) (i : T ⟶ T') [IsAffine T] [IsAffine T']
        (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
        (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
        (γ : g ≫ p ≅ schemeStackMap i ≫ h'),
      let Y := twoFibreProductStack p h'
      let q : StackInGroupoids.Hom Y (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'
      let D := twoFibreProductStack (X := Y) (Y := schemeStack T') (Z := Y) q q
      ∀ (C : RelativeDmCotangentPresentation (X := Y) (S := schemeStack T') q)
        (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
          (schemeStackMap i))
        (AΔ : RelativeDmCotangentPresentation (X := Y) (S := D)
          (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) q))
        [HasDerivedCategory.{u + 1} (Modules Y)]
        [HasDerivedCategory.{u + 1} (Modules (schemeStack T))],
      let F := dmStackDerivedPullback (X := X) (X' := schemeStack T) g hX (SchemeDM T)
      let e := (bfSquareZeroCotangentModel hX hS i p hp g h' γ A C).choose
      bfSquareZeroLiftConditions hX.isAlgebraicStack hS i hi p hp g h' γ A C B AΔ
        (F.map φ ≫ e.hom))
    {T : Scheme.{u}} [IsAffine T] [HasDerivedCategory.{u + 1} (Modules (schemeStack T))]
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (R : CommRingCat.{u}) (eT : T ≅ Spec R) (J : ModuleCat.{u} R) :
    Function.Injective (fun m : (dmStackDerivedPullback (X := X) (X' := schemeStack T) g hX (SchemeDM T)).obj (A.cotangentObject hX hS) ⟶
      ((DerivedCategory.singleFunctor _ 0).obj ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack T)).hom).obj ((etaleAssociatedModuleFunctor R T eT).obj J)))⟦(1 : ℤ)⟧ => (dmStackDerivedPullback (X := X) (X' := schemeStack T) g hX (SchemeDM T)).map φ ≫ m) := by
  set F := dmStackDerivedPullback (X := X) (X' := schemeStack T) g hX (SchemeDM T) with hFdef
  set Aqc : RelativeDmCotangentPresentation (g ≫ p) :=
    RelativeDmCotangentPresentation.ofSmoothAtlas (SchemeDM T) hS
      hS.nonempty_smoothAtlas.some with hAqcdef
  let C1j : RelativeDmCotangentPresentation (X := schemeStack T) (S := S)
      ((𝟙 (schemeStack T).toSchPseudofunctor) ≫ (g ≫ p)) :=
    RelativeDmCotangentPresentation.ofSmoothAtlas (SchemeDM T) hS Aqc.base
  set d0 : F.obj (A.cotangentObject hX hS) ⟶
      RelativeDmCotangentPresentation.cotangentObject (X := schemeStack T) (SchemeDM T) hS Aqc :=
    (RelativeDmCotangentDescent (X := X) (S := S) (X' := schemeStack T) (S' := S) hX (SchemeDM T) hS hS p (g ≫ p) g (𝟙 _)
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g ≫ p)).symm A Aqc).val with hd0def
  have hd0iso : IsIso d0 := by
    exact relativeDmCotangent_etale_isIso (X := X) (Y := schemeStack T) (S := S)
      hX (SchemeDM T) hS p g hg A Aqc
  intro ξ₁ ξ₂ hξ
  change F.map φ ≫ ξ₁ = F.map φ ≫ ξ₂ at hξ
  haveI := hd0iso
  set ξ' := (asIso d0).inv ≫ (ξ₁ - ξ₂) with hξ'def
  have hd0ξ : d0 ≫ ξ' = ξ₁ - ξ₂ := by
    have h1 : (asIso d0).hom ≫ (asIso d0).inv = 𝟙 _ := IsIso.hom_inv_id _
    rw [asIso_hom] at h1
    rw [hξ'def, ← Category.assoc, h1, Category.id_comp]
  have hξ'0 : F.map φ ≫ (ξ₁ - ξ₂) = 0 := by
    rw [Preadditive.comp_sub, hξ, sub_self]
  have hAllJ := affineObstructionRealization_realizesAll R T eT S (g ≫ p) J hS Aqc
  rw [realizesAllAffineObstructions_iff] at hAllJ
  obtain ⟨V, hV, j, hj, qV, γs, eJ, hreal⟩ := hAllJ ξ'
  haveI := hV
  obtain ⟨e_real, hcompat, Bj, hξeq⟩ :=
    (realizesAffineObstruction_iff (g ≫ p) hS Aqc j hj qV γs eJ ξ').mp hreal
  set coeff_j := (CategoryTheory.shiftFunctor _ (1 : ℤ)).map
    ((DerivedCategory.singleFunctor _ 0).map eJ.hom) with hcoeffjdef
  haveI : IsIso coeff_j := inferInstanceAs (IsIso
    ((CategoryTheory.shiftFunctor _ (1 : ℤ)).map
      ((DerivedCategory.singleFunctor _ 0).map eJ.hom)))
  set Cj : RelativeDmCotangentPresentation (X := twoFibreProductStack p qV)
      (S := schemeStack V) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p qV) :=
    RelativeDmCotangentPresentation.ofSmoothAtlas
      (squareZeroBaseChange_isDeligneMumford hX.isAlgebraicStack hS p hp qV).1
      (SchemeDM V).isAlgebraicStack
      (SchemeDM V).isAlgebraicStack.nonempty_smoothAtlas.some with hCjdef
  set AΔj := RelativeDmCotangentPresentation.ofSmoothAtlas
        (squareZeroBaseChange_isDeligneMumford hX.isAlgebraicStack hS p hp qV).1
        (dmRelativeSelfProduct_isDeligneMumford
          (squareZeroBaseChange_isDeligneMumford hX.isAlgebraicStack hS p hp qV).1
          (SchemeDM V) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p qV)).isAlgebraicStack
        (dmRelativeSelfProduct_isDeligneMumford
          (squareZeroBaseChange_isDeligneMumford hX.isAlgebraicStack hS p hp qV).1
          (SchemeDM V) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p qV)).isAlgebraicStack.nonempty_smoothAtlas.some with hAΔjdef
  haveI : HasDerivedCategory.{u + 1} (Modules (twoFibreProductStack p qV)) :=
    letI := derivedSheafLocallySmall
      (ringCatSheaf (structureSheafCommRing (twoFibreProductStack p qV).toSchPseudofunctor))
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  have hBFj := hObstructionAndTorsor T V j hj g qV γs.symmIso Cj Bj (AΔj)
  have hBFj' := (bfLiftConditions_iff _ _ _).mp
    ((bfSquareZeroLiftConditions_iff hX.isAlgebraicStack hS j hj p hp g qV γs.symmIso
      A Cj Bj _ _).mp hBFj)
  obtain ⟨hObsJ, -⟩ := hBFj'
  set OEj := squareZeroObstructionAndExtensions hX.isAlgebraicStack hS j hj p hp g qV γs.symmIso A Cj Bj AΔj with hOEjdef
  let BCj := squareZeroBaseChangedCotangent hX.isAlgebraicStack hS j p hp g qV γs.symmIso A Cj
  let e_bc_j : F.obj (A.cotangentObject hX hS) ≅ BCj.1 :=
    (bfSquareZeroCotangentModel (T := T) (T' := V)
      hX hS j p hp g qV γs.symmIso A Cj).choose
  let OB_j := squareZeroBaseChangedObstruction hX.isAlgebraicStack hS j hj p hp g qV γs.symmIso A Cj Bj
  let ω_j := squareZeroObstructionClass (SchemeDM T).isAlgebraicStack hS j hj (g ≫ p)
      (𝟙 _) qV (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g ≫ p) ≪≫ γs.symmIso)
      Aqc C1j Bj
  have hT1_j : e_bc_j.hom ≫ OB_j = d0 ≫ e_real.hom ≫ ω_j := by
    exact squareZeroBaseChangedObstruction_eq_obstructionClass hX hS p hp A j hj g qV
      γs.symmIso Cj Aqc C1j Bj e_real hcompat
  have hfω : (F.map φ ≫ e_bc_j.hom) ≫ OEj.2.2.1 = 0 := by
    have h1 : ((F.map φ ≫ e_bc_j.hom) ≫ OB_j) ≫ coeff_j = F.map φ ≫ (d0 ≫ ξ') := by
      have h2 : (e_bc_j.hom ≫ OB_j) ≫ coeff_j = d0 ≫ ξ' := by
        rw [hT1_j, Category.assoc, Category.assoc e_real.hom ω_j coeff_j, hξeq]
      calc
        ((F.map φ ≫ e_bc_j.hom) ≫ OB_j) ≫ coeff_j
            = F.map φ ≫ ((e_bc_j.hom ≫ OB_j) ≫ coeff_j) := by
                simp only [Category.assoc]
        _ = F.map φ ≫ (d0 ≫ ξ') := by rw [h2]
    have h2 : ((F.map φ ≫ e_bc_j.hom) ≫ OB_j) ≫ coeff_j = 0 ≫ coeff_j := by
      rw [h1, hd0ξ, hξ'0, Limits.zero_comp]
    exact (cancel_mono coeff_j).mp h2
  have hne_j : Nonempty (OEj).2.1 := hObsJ.mp hfω
  have hωj0 : (OEj).2.2.1 = 0 :=
    (OEj).2.2.2.2.2.1.down.mpr hne_j
  have hωid : ω_j = 0 := by
    apply (cancel_epi (d0 ≫ e_real.hom)).mp
    have h2 : (d0 ≫ e_real.hom) ≫ ω_j = e_bc_j.hom ≫ OEj.2.2.1 := by
      rw [Category.assoc, ← hT1_j]
      rfl
    rw [h2, hωj0, Limits.comp_zero, Limits.comp_zero]
  have hξ'eq0 : ξ' = 0 := by
    rw [← hξeq]
    change e_real.hom ≫ (ω_j ≫ coeff_j) = 0
    rw [hωid, Limits.zero_comp, Limits.comp_zero]
  have hsub : ξ₁ - ξ₂ = 0 := by
    rw [← hd0ξ, hξ'eq0, Limits.comp_zero]
  exact sub_eq_zero.mp hsub


end HodgeAtoms

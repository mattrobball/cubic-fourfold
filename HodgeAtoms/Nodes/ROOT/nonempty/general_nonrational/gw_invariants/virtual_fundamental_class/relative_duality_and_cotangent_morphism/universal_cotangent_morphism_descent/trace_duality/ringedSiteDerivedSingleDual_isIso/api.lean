module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_single_dual
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_single_dual
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.sourceData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.tensor_flat_terms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.tensor_kflat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.unit_flat_terms
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
import all Mathlib.CategoryTheory.Limits.HasLimits
public import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed
public import TauCeti.CategoryTheory.Monoidal.Rigid.Closed
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed CategoryTheory.Sheaf CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex (single singleObjXSelf ιTensorObj)

namespace HodgeAtoms

universe u w

set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 512 in
/-- A flat `R`-module sheaf in one degree over a ringed site is a flat-term K-flat complex. -/
theorem ringedSiteSingleIsFlatKFlat {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (M : (SheafOfModules.{u} (ringCatSheaf R))) (n : ℤ)
    (hM : _root_.Flat R M) :
    letI : MonoidalPreadditive (SheafOfModules.{u} (ringCatSheaf R)) :=
      TauCeti.SheafOfModules.monoidalPreadditive R
    let K := (CochainComplex.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) n).obj M
    CochainComplex.IsKFlat K ∧ ∀ i, _root_.Flat R (K.X i) := by
  let _ : MonoidalPreadditive (SheafOfModules.{u} (ringCatSheaf R)) := TauCeti.SheafOfModules.monoidalPreadditive R
  letI : Limits.PreservesFiniteLimits (tensorLeft M) := hM.1
  refine ⟨CochainComplex.isKFlat_single_of_flat M n, ?_⟩
  intro i
  by_cases hi : i = n
  · subst i
    exact (exactFunctor (SheafOfModules.{u} (ringCatSheaf R)) (SheafOfModules.{u} (ringCatSheaf R))).prop_of_iso
      ((tensoringLeft (SheafOfModules.{u} (ringCatSheaf R))).mapIso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n M).symm) hM
  · let U := HomologicalComplex.tensorUnit (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)
    have hK := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n M i hi
    have hU : Limits.IsZero (U.X 1) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
        (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) 1 (by decide)
    exact (exactFunctor (SheafOfModules.{u} (ringCatSheaf R)) (SheafOfModules.{u} (ringCatSheaf R))).prop_of_iso
      ((tensoringLeft (SheafOfModules.{u} (ringCatSheaf R))).mapIso (hU.iso hK)) (unit_flat_terms R 1)

set_option synthInstance.maxSize 512 in
/-- The unit comparison for singles is the localization functor's unit iso. -/
def ringedSiteDerivedTensorUnitIso {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))] :
    letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
      derived_monoidal_structure R
    𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) ≅
      (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (𝟙_ _) :=
  letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) := derived_monoidal_structure R
  (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (ringCatSheaf R))).app (HomologicalComplex.tensorUnit (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ))

set_option synthInstance.maxSize 512 in
/-- The tensor of a flat degree-zero sheaf with a flat sheaf in degree `n`,
over a ringed site, computed by the single-row totalization isomorphism. -/
noncomputable def ringedSiteDerivedSingleTensorIso {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (M N : (SheafOfModules.{u} (ringCatSheaf R))) (n : ℤ)
    (hM : _root_.Flat R M) (hN : _root_.Flat R N) :
    letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
      derived_monoidal_structure R
    (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj M ⊗
      (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) n).obj N ≅
      (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) n).obj (M ⊗ N) := by
  letI : MonoidalPreadditive (SheafOfModules.{u} (ringCatSheaf R)) := TauCeti.SheafOfModules.monoidalPreadditive R
  letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) := derived_monoidal_structure R
  let K := (CochainComplex.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj M
  let T := (CochainComplex.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) n).obj N
  let row := ((curriedTensor (SheafOfModules.{u} (ringCatSheaf R))).mapBifunctorSingleRowZeroNatIso M).app T
  let e := (HomologicalComplex.singleMapHomologicalComplex
    (tensorLeft M) (ComplexShape.up ℤ) n).app N
  exact ringedSiteDerivedFlatTensorIso R K T
      (ringedSiteSingleIsFlatKFlat R M 0 hM) (ringedSiteSingleIsFlatKFlat R N n hN) ≪≫
    DerivedCategory.Q.mapIso (row ≪≫ e)

set_option synthInstance.maxSize 512 in
/-- Bifunctoriality of the comparison for the tensor of two flat single complexes. -/
theorem ringedSiteDerivedSingleTensorIso_naturality {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    {M N M' N' : (SheafOfModules.{u} (ringCatSheaf R))} (n : ℤ) (f : M ⟶ M') (g : N ⟶ N')
    (hM : _root_.Flat R M) (hN : _root_.Flat R N)
    (hM' : _root_.Flat R M') (hN' : _root_.Flat R N') :
    letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
      derived_monoidal_structure R
    ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map f ⊗ₘ
        (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) n).map g) ≫
        (ringedSiteDerivedSingleTensorIso R M' N' n hM' hN').hom =
      (ringedSiteDerivedSingleTensorIso R M N n hM hN).hom ≫
        (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) n).map (f ⊗ₘ g) := by
  letI : MonoidalPreadditive (SheafOfModules.{u} (ringCatSheaf R)) := TauCeti.SheafOfModules.monoidalPreadditive R
  letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) := derived_monoidal_structure R
  let c := ComplexShape.up ℤ
  let K := single (SheafOfModules.{u} (ringCatSheaf R)) c 0
  let T := single (SheafOfModules.{u} (ringCatSheaf R)) c n
  let e (A' B : (SheafOfModules.{u} (ringCatSheaf R))) : HomologicalComplex.tensorObj (K.obj A') (T.obj B) ≅
      T.obj (A' ⊗ B) :=
    ((curriedTensor (SheafOfModules.{u} (ringCatSheaf R))).mapBifunctorSingleRowZeroNatIso A').app (T.obj B) ≪≫
      (HomologicalComplex.singleMapHomologicalComplex (tensorLeft A') c n).app B
  have entry (A' B : (SheafOfModules.{u} (ringCatSheaf R))) : (e A' B).inv.f n =
      (singleObjXSelf c n (A' ⊗ B)).hom ≫
        ((singleObjXSelf c 0 A').inv ⊗ₘ (singleObjXSelf c n B).inv) ≫
          ιTensorObj (K.obj A') (T.obj B) 0 n n (zero_add n) := by
    dsimp only [e, Iso.trans_inv, Iso.app_inv, HomologicalComplex.comp_f]
    rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      Functor.mapBifunctorSingleRowZeroNatIso_inv_app_f, Category.assoc, tensorHom_def',
      Category.assoc]
    rfl
  have hei : (e M N).inv ≫ HomologicalComplex.tensorHom (K.map f) (T.map g) =
      T.map (f ⊗ₘ g) ≫ (e M' N').inv := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi : i = n
    · subst i
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, entry, entry, Category.assoc,
        Category.assoc, HomologicalComplex.ι_tensorHom]
      dsimp only [K, T]
      simp only [HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc,
        ← Category.assoc (tensorHom _ _) (tensorHom _ _), tensorHom_comp_tensorHom]
    · exact (HomologicalComplex.isZero_single_obj_X c n (M ⊗ N) i hi).eq_of_src _ _
  have he : HomologicalComplex.tensorHom (K.map f) (T.map g) ≫ (e M' N').hom =
      (e M N).hom ≫ T.map (f ⊗ₘ g) := by
    rw [← cancel_epi (e M N).inv, ← Category.assoc, hei, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Iso.inv_hom_id_assoc]
  have ht := ringedSiteDerivedFlatTensorIso_naturality R (K.map f) (T.map g)
    (ringedSiteSingleIsFlatKFlat R M 0 hM) (ringedSiteSingleIsFlatKFlat R N n hN)
    (ringedSiteSingleIsFlatKFlat R M' 0 hM') (ringedSiteSingleIsFlatKFlat R N' n hN')
  change (DerivedCategory.Q.map (K.map f) ⊗ₘ DerivedCategory.Q.map (T.map g)) ≫
      (ringedSiteDerivedFlatTensorIso R (K.obj M') (T.obj N')
        (ringedSiteSingleIsFlatKFlat R M' 0 hM') (ringedSiteSingleIsFlatKFlat R N' n hN')).hom ≫
        DerivedCategory.Q.map (e M' N').hom =
    ((ringedSiteDerivedFlatTensorIso R (K.obj M) (T.obj N)
      (ringedSiteSingleIsFlatKFlat R M 0 hM) (ringedSiteSingleIsFlatKFlat R N n hN)).hom ≫
        DerivedCategory.Q.map (e M N).hom) ≫ DerivedCategory.Q.map (T.map (f ⊗ₘ g))
  refine ((reassoc_of% ht) (DerivedCategory.Q.map (e M' N').hom)).trans ?_
  have hm := congrArg (fun k => DerivedCategory.Q.map k) he
  rw [Functor.map_comp, Functor.map_comp] at hm
  rw [Category.assoc]
  exact congrArg (fun k => (ringedSiteDerivedFlatTensorIso R (K.obj M) (T.obj N)
    (ringedSiteSingleIsFlatKFlat R M 0 hM) (ringedSiteSingleIsFlatKFlat R N n hN)).hom ≫ k) hm

theorem eqToHomTensorHomEqToHomAux {C : Type*} [Category C] [MonoidalCategory C]
    {X X' Y Y' : C} (h : X = X') (h' : Y = Y') :
    (eqToHom h ⊗ₘ eqToHom h') = eqToHom (congrArg₂ (· ⊗ ·) h h') := by
  subst h
  subst h'
  simp

set_option synthInstance.maxSize 512 in
/-- The unit comparison for singles is the localization functor's unit iso. -/
theorem ringedSiteDerivedTensorUnitIso_hom_eq {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))] :
    letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
      derived_monoidal_structure R
    letI : MonoidalCategory (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) := HomologicalComplex.monoidalCategory (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)
    letI : (SchemeFlatCochain.sourceData R).flatKFlat.IsMonoidal :=
      flat_kflat_monoidal_closure R
    letI : (((SchemeFlatCochain.sourceData R).flatKFlat).ι ⋙
        DerivedCategory.Q (C := (SheafOfModules.{u} (ringCatSheaf R)))).Monoidal :=
      SchemeFlatCochain.quotientMonoidal R
    (ringedSiteDerivedTensorUnitIso R).hom =
      (Functor.Monoidal.εIso (((SchemeFlatCochain.sourceData R).flatKFlat).ι ⋙
        DerivedCategory.Q (C := (SheafOfModules.{u} (ringCatSheaf R))))).hom := by
  letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) := derived_monoidal_structure R
  letI : MonoidalCategory (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) := HomologicalComplex.monoidalCategory (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)
  letI : (SchemeFlatCochain.sourceData R).flatKFlat.IsMonoidal :=
    flat_kflat_monoidal_closure R
  letI : (((SchemeFlatCochain.sourceData R).flatKFlat).ι ⋙
      DerivedCategory.Q (C := (SheafOfModules.{u} (ringCatSheaf R)))).Monoidal :=
    SchemeFlatCochain.quotientMonoidal R
  letI : ((SchemeFlatCochain.localizationData R).functor).Monoidal :=
    SchemeFlatCochain.localizationMonoidal R
  have hεL : Functor.LaxMonoidal.ε
      ((SchemeFlatCochain.localizationData R).functor) = 𝟙 _ := rfl
  have htr := Functor.Monoidal.transport_ε
    (F := (SchemeFlatCochain.localizationData R).functor)
    (G := ((SchemeFlatCochain.sourceData R).flatKFlat).ι ⋙ DerivedCategory.Q)
    (i := Functor.isoWhiskerLeft (SchemeFlatCochain.sourceData R).flatKFlat.ι
      (DerivedCategory.quotientCompQhIso
        ((SheafOfModules.{u} (ringCatSheaf R)))))
  simp only [ringedSiteDerivedTensorUnitIso, Functor.Monoidal.εIso_hom]
  rw [htr, hεL]
  simp
  rfl

set_option synthInstance.maxSize 512 in
/-- Associator coherence for the single-complex tensor comparison in degree zero. -/
theorem ringedSiteDerivedSingleTensorIso_assoc_coherence {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    {M N P : (SheafOfModules.{u} (ringCatSheaf R))}
    (hM : _root_.Flat R M) (hN : _root_.Flat R N)
    (hP : _root_.Flat R P) (hMN : _root_.Flat R (M ⊗ N))
    (hNP : _root_.Flat R (N ⊗ P)) :
    letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
      derived_monoidal_structure R
    ((ringedSiteDerivedSingleTensorIso R M N 0 hM hN).hom ⊗ₘ
        𝟙 ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj P)) ≫
        (ringedSiteDerivedSingleTensorIso R (M ⊗ N) P 0 hMN hP).hom ≫
        (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map (α_ M N P).hom =
      (α_ ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj M)
          ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj N)
          ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj P)).hom ≫
        (𝟙 ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj M) ⊗ₘ
          (ringedSiteDerivedSingleTensorIso R N P 0 hN hP).hom) ≫
        (ringedSiteDerivedSingleTensorIso R M (N ⊗ P) 0 hM hNP).hom := by
  letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) := derived_monoidal_structure R
  letI : MonoidalPreadditive (SheafOfModules.{u} (ringCatSheaf R)) :=
    TauCeti.SheafOfModules.monoidalPreadditive R
  let K (A' : (SheafOfModules.{u} (ringCatSheaf R))) : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ :=
    (CochainComplex.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj A'
  let rZ (A' B : (SheafOfModules.{u} (ringCatSheaf R))) :
      HomologicalComplex.tensorObj (K A') (K B) ≅ K (A' ⊗ B) :=
    ((curriedTensor (SheafOfModules.{u} (ringCatSheaf R))).mapBifunctorSingleRowZeroNatIso A').app (K B) ≪≫
      (HomologicalComplex.singleMapHomologicalComplex (tensorLeft A')
        (ComplexShape.up ℤ) 0).app B
  have hKf (A' : (SheafOfModules.{u} (ringCatSheaf R))) (hA : _root_.Flat R A') :
      CochainComplex.IsKFlat (K A') ∧ ∀ i, _root_.Flat R ((K A').X i) :=
    ringedSiteSingleIsFlatKFlat R A' 0 hA
  have hKM : CochainComplex.IsKFlat (HomologicalComplex.tensorObj (K M) (K N)) ∧
      ∀ i, _root_.Flat R ((HomologicalComplex.tensorObj (K M) (K N)).X i) :=
    ⟨tensor_kflat R _ _ (hKf M hM).1 (hKf N hN).1,
      fun i => tensor_flat_terms R _ _ (hKf M hM).2 (hKf N hN).2 i⟩
  have hMP : CochainComplex.IsKFlat (HomologicalComplex.tensorObj (K N) (K P)) ∧
      ∀ i, _root_.Flat R ((HomologicalComplex.tensorObj (K N) (K P)).X i) :=
    ⟨tensor_kflat R _ _ (hKf N hN).1 (hKf P hP).1,
      fun i => tensor_flat_terms R _ _ (hKf N hN).2 (hKf P hP).2 i⟩
  have hzK (A' : (SheafOfModules.{u} (ringCatSheaf R))) (i : ℤ) (hi : i ≠ 0) : Limits.IsZero ((K A').X i) :=
    HomologicalComplex.isZero_single_obj_X _ 0 A' i hi
  have hzTens : ∀ {A' B : (SheafOfModules.{u} (ringCatSheaf R))}, Limits.IsZero A' → Limits.IsZero (A' ⊗ B) := by
    intro A' B hA
    rw [Limits.IsZero.iff_id_eq_zero] at hA ⊢
    calc 𝟙 (A' ⊗ B) = 𝟙 A' ⊗ₘ 𝟙 B := by rw [id_tensorHom_id]
      _ = 0 := by rw [hA]; simp
  have hC : (HomologicalComplex.tensorHom (rZ M N).hom (𝟙 (K P))) ≫
        (rZ (M ⊗ N) P).hom ≫
        (CochainComplex.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map (α_ M N P).hom =
      (α_ (K M) (K N) (K P)).hom ≫
        (HomologicalComplex.tensorHom (𝟙 (K M)) (rZ N P).hom) ≫
        (rZ M (N ⊗ P)).hom := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi : i = 0
    · subst hi
      apply CategoryTheory.Functor.map_tensorObj_hom_ext (𝟭 _)
      intro p q hpq
      by_cases hp : p = 0
      · subst hp
        have hq : q = 0 := by simpa using hpq
        subst hq
        apply CategoryTheory.Functor.map_tensorObj_hom_ext (tensorRight ((K P).X 0))
        intro a b hab
        by_cases ha : a = 0
        · subst ha
          have hb : b = 0 := by simpa using hab
          subst hb
          simp only [rZ, Iso.trans_hom, CochainComplex.singleFunctor,
            CategoryTheory.Functor.id_obj,
            CategoryTheory.Functor.id_map,
            HomologicalComplex.id_f, tensorHom_id, HomologicalComplex.comp_f, Category.assoc,
            HomologicalComplex.ι_tensorHom, HomologicalComplex.ι_ι_associator_hom,
            CategoryTheory.Functor.ι_mapBifunctorSingleRowZeroNatIso_hom_app_f,
            HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
            HomologicalComplex.single_map_f_self]
          show (ιTensorObj (K M) (K N) 0 0 0 hab ▷ (K P).X 0) ≫ _ =
            (ιTensorObj (K M) (K N) 0 0 0 hab ▷ (K P).X 0) ≫
              ((K M ⊗ K N).ιTensorObj (K P) 0 0 0 hpq) ≫ _
          rw [reassoc_of% (HomologicalComplex.ι_ι_associator_hom (K M) (K N) (K P)
            0 0 0 0 0 0 rfl rfl rfl rfl)]
          simp [-MonoidalCategory.associator_naturality_left,
            -MonoidalCategory.associator_naturality_middle,
            -MonoidalCategory.associator_naturality_right,
            -MonoidalCategory.associator_naturality,
            ← MonoidalCategory.comp_whiskerRight_assoc, -Category.assoc,
            HomologicalComplex.ι_whiskerRight,
            CategoryTheory.Functor.ι_mapBifunctorSingleRowZeroNatIso_hom_app_f,
            HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
            HomologicalComplex.single_map_f_self,
            CategoryTheory.MonoidalCategory.curriedTensor_map_app,
            HomologicalComplex.single_obj_X_self]
          try rw [reassoc_of% (MonoidalCategory.associator_naturality
            (singleObjXSelf (ComplexShape.up ℤ) 0 M).hom
            (singleObjXSelf (ComplexShape.up ℤ) 0 N).hom
            (singleObjXSelf (ComplexShape.up ℤ) 0 P).hom)]
          simp [K, CochainComplex.singleFunctor, HomologicalComplex.ιTensorObj]
          simp only [← MonoidalCategory.comp_whiskerRight_assoc,
            ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
            CategoryTheory.Functor.ι_mapBifunctorSingleRowZeroNatIso_hom_app_f,
            CategoryTheory.Functor.ι_mapBifunctorSingleRowZeroNatIso_hom_app_f_assoc,
            CategoryTheory.MonoidalCategory.curriedTensor_map_app,
            CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc,
            MonoidalCategory.associator_naturality, MonoidalCategory.associator_naturality_left,
            MonoidalCategory.associator_naturality_middle,
            MonoidalCategory.associator_naturality_right]
          simp only [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
            eqToHomTensorHomEqToHomAux, eqToHom_trans, Category.assoc]
          simp [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
            eqToHomTensorHomEqToHomAux]
          rw [show ((single (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ) 0).obj M).X 0 ◁
                𝟙 (((single (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ) 0).obj (N ⊗ P)).X 0) =
              𝟙 _ from MonoidalCategory.whiskerLeft_id _ _]
          erw [Category.id_comp, Category.comp_id]
        · exact (hzTens (hzTens (hzK M a ha))).eq_of_src _ _
      · have hzTp : Limits.IsZero ((HomologicalComplex.tensorObj (K M) (K N)).X p) := by
          apply (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
            (M ⊗ N) p hp).of_iso
          exact CategoryTheory.asIso ((rZ M N).hom.f p)
        exact (hzTens hzTp).eq_of_src _ _
    · exact (HomologicalComplex.isZero_single_obj_X _ 0 (M ⊗ (N ⊗ P)) i hi).eq_of_tgt _ _
  have hRing := ringedSiteDerivedFlatTensorIso_assoc_coherence R
    (hKf M hM) (hKf N hN) (hKf P hP) hKM hMP
  have ht1 := ringedSiteDerivedFlatTensorIso_naturality R (rZ M N).hom (𝟙 (K P))
    hKM (hKf P hP) (hKf (M ⊗ N) hMN) (hKf P hP)
  have ht2 := ringedSiteDerivedFlatTensorIso_naturality R (𝟙 (K M)) (rZ N P).hom
    (hKf M hM) hMP (hKf M hM) (hKf (N ⊗ P) hNP)
  rw [show (DerivedCategory.Q (C := (SheafOfModules.{u} (ringCatSheaf R)))).map (𝟙 (K P)) = 𝟙 _ from
      CategoryTheory.Functor.map_id _ _] at ht1
  rw [show (DerivedCategory.Q (C := (SheafOfModules.{u} (ringCatSheaf R)))).map (𝟙 (K M)) = 𝟙 _ from
      CategoryTheory.Functor.map_id _ _] at ht2
  have heMN : (ringedSiteDerivedSingleTensorIso R M N 0 hM hN).hom =
      (ringedSiteDerivedFlatTensorIso R (K M) (K N)
        (ringedSiteSingleIsFlatKFlat R M 0 hM) (ringedSiteSingleIsFlatKFlat R N 0 hN)).hom ≫
        DerivedCategory.Q.map (rZ M N).hom := by
    delta ringedSiteDerivedSingleTensorIso ringedSiteDerivedFlatTensorIso
    rfl
  have heMNP : (ringedSiteDerivedSingleTensorIso R (M ⊗ N) P 0 hMN hP).hom =
      (ringedSiteDerivedFlatTensorIso R (K (M ⊗ N)) (K P)
        (ringedSiteSingleIsFlatKFlat R (M ⊗ N) 0 hMN)
        (ringedSiteSingleIsFlatKFlat R P 0 hP)).hom ≫
        DerivedCategory.Q.map (rZ (M ⊗ N) P).hom := by
    delta ringedSiteDerivedSingleTensorIso ringedSiteDerivedFlatTensorIso
    rfl
  have heNP : (ringedSiteDerivedSingleTensorIso R N P 0 hN hP).hom =
      (ringedSiteDerivedFlatTensorIso R (K N) (K P)
        (ringedSiteSingleIsFlatKFlat R N 0 hN) (ringedSiteSingleIsFlatKFlat R P 0 hP)).hom ≫
        DerivedCategory.Q.map (rZ N P).hom := by
    delta ringedSiteDerivedSingleTensorIso ringedSiteDerivedFlatTensorIso
    rfl
  have heMNP' : (ringedSiteDerivedSingleTensorIso R M (N ⊗ P) 0 hM hNP).hom =
      (ringedSiteDerivedFlatTensorIso R (K M) (K (N ⊗ P))
        (ringedSiteSingleIsFlatKFlat R M 0 hM)
        (ringedSiteSingleIsFlatKFlat R (N ⊗ P) 0 hNP)).hom ≫
        DerivedCategory.Q.map (rZ M (N ⊗ P)).hom := by
    delta ringedSiteDerivedSingleTensorIso ringedSiteDerivedFlatTensorIso
    rfl
  rw [heMN, heMNP, heNP, heMNP']
  rw [show (DerivedCategory.singleFunctor _ 0).map (α_ M N P).hom =
      DerivedCategory.Q.map ((CochainComplex.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map
        (α_ M N P).hom) from rfl]
  have hsplitL : (((ringedSiteDerivedFlatTensorIso R (K M) (K N)
          (ringedSiteSingleIsFlatKFlat R M 0 hM) (ringedSiteSingleIsFlatKFlat R N 0 hN)).hom ≫
        DerivedCategory.Q.map (rZ M N).hom) ⊗ₘ
        (𝟙 ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj P) ≫
          𝟙 ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj P))) =
      ((ringedSiteDerivedFlatTensorIso R (K M) (K N)
          (ringedSiteSingleIsFlatKFlat R M 0 hM) (ringedSiteSingleIsFlatKFlat R N 0 hN)).hom ⊗ₘ
        𝟙 ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj P)) ≫
        (DerivedCategory.Q.map (rZ M N).hom ⊗ₘ
          𝟙 ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj P)) :=
    (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm
  have hsplitR : ((𝟙 ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj M) ≫
        𝟙 ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj M)) ⊗ₘ
        ((ringedSiteDerivedFlatTensorIso R (K N) (K P)
          (ringedSiteSingleIsFlatKFlat R N 0 hN) (ringedSiteSingleIsFlatKFlat R P 0 hP)).hom ≫
          DerivedCategory.Q.map (rZ N P).hom)) =
      (𝟙 ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj M) ⊗ₘ
        (ringedSiteDerivedFlatTensorIso R (K N) (K P)
          (ringedSiteSingleIsFlatKFlat R N 0 hN) (ringedSiteSingleIsFlatKFlat R P 0 hP)).hom) ≫
        (𝟙 ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj M) ⊗ₘ
          DerivedCategory.Q.map (rZ N P).hom) :=
    (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm
  rw [← Category.comp_id (𝟙 ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj P)),
    hsplitL,
    ← Category.comp_id (𝟙 ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj M)),
    hsplitR]
  show (((ringedSiteDerivedFlatTensorIso R (K M) (K N)
          (ringedSiteSingleIsFlatKFlat R M 0 hM) (ringedSiteSingleIsFlatKFlat R N 0 hN)).hom ⊗ₘ
          𝟙 (DerivedCategory.Q.obj (K P))) ≫
        (DerivedCategory.Q.map (rZ M N).hom ⊗ₘ 𝟙 (DerivedCategory.Q.obj (K P)))) ≫
      ((ringedSiteDerivedFlatTensorIso R (K (M ⊗ N)) (K P)
          (ringedSiteSingleIsFlatKFlat R (M ⊗ N) 0 hMN)
          (ringedSiteSingleIsFlatKFlat R P 0 hP)).hom ≫
        DerivedCategory.Q.map (rZ (M ⊗ N) P).hom) ≫
        DerivedCategory.Q.map ((CochainComplex.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map
          (α_ M N P).hom) =
    (α_ (DerivedCategory.Q.obj (K M)) (DerivedCategory.Q.obj (K N))
        (DerivedCategory.Q.obj (K P))).hom ≫
      ((𝟙 (DerivedCategory.Q.obj (K M)) ⊗ₘ
          (ringedSiteDerivedFlatTensorIso R (K N) (K P)
            (ringedSiteSingleIsFlatKFlat R N 0 hN)
            (ringedSiteSingleIsFlatKFlat R P 0 hP)).hom) ≫
        (𝟙 (DerivedCategory.Q.obj (K M)) ⊗ₘ
          DerivedCategory.Q.map (rZ N P).hom)) ≫
      (ringedSiteDerivedFlatTensorIso R (K M) (K (N ⊗ P))
        (ringedSiteSingleIsFlatKFlat R M 0 hM)
        (ringedSiteSingleIsFlatKFlat R (N ⊗ P) 0 hNP)).hom ≫
      DerivedCategory.Q.map (rZ M (N ⊗ P)).hom
  simp only [Category.assoc]
  rw [reassoc_of% ht1, reassoc_of% ht2]
  simp only [← Functor.map_comp, Category.assoc]
  erw [hC]
  simp only [Functor.map_comp, Category.assoc]
  erw [reassoc_of% hRing]

set_option synthInstance.maxSize 512 in
/-- Left unitor coherence for the single-complex tensor comparison in degree zero. -/
theorem ringedSiteDerivedSingleTensorIso_leftUnitor_coherence {C : Type u}
    [SmallCategory C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    {M : (SheafOfModules.{u} (ringCatSheaf R))} (hM : _root_.Flat R M)
    (hO : _root_.Flat R (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) :
    letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
      derived_monoidal_structure R
    letI : MonoidalCategory (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) := HomologicalComplex.monoidalCategory (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)
    letI : (SchemeFlatCochain.sourceData R).flatKFlat.IsMonoidal :=
      flat_kflat_monoidal_closure R
    letI : (((SchemeFlatCochain.sourceData R).flatKFlat).ι ⋙
        DerivedCategory.Q (C := (SheafOfModules.{u} (ringCatSheaf R)))).Monoidal :=
      SchemeFlatCochain.quotientMonoidal R
    ((ringedSiteDerivedTensorUnitIso R).hom ⊗ₘ
        𝟙 ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj M)) ≫
        (ringedSiteDerivedSingleTensorIso R (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) M 0 hO hM).hom ≫
        (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map (λ_ M).hom =
      (λ_ ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj M)).hom := by
  letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) := derived_monoidal_structure R
  letI : MonoidalCategory (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) := HomologicalComplex.monoidalCategory (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)
  letI : (SchemeFlatCochain.sourceData R).flatKFlat.IsMonoidal :=
    flat_kflat_monoidal_closure R
  letI : (((SchemeFlatCochain.sourceData R).flatKFlat).ι ⋙
      DerivedCategory.Q (C := (SheafOfModules.{u} (ringCatSheaf R)))).Monoidal :=
    SchemeFlatCochain.quotientMonoidal R
  let K (A' : (SheafOfModules.{u} (ringCatSheaf R))) : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ :=
    (CochainComplex.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj A'
  let rZ (A' B : (SheafOfModules.{u} (ringCatSheaf R))) :
      HomologicalComplex.tensorObj (K A') (K B) ≅ K (A' ⊗ B) :=
    ((curriedTensor (SheafOfModules.{u} (ringCatSheaf R))).mapBifunctorSingleRowZeroNatIso A').app (K B) ≪≫
      (HomologicalComplex.singleMapHomologicalComplex (tensorLeft A')
        (ComplexShape.up ℤ) 0).app B
  have hKf (A' : (SheafOfModules.{u} (ringCatSheaf R))) (hA : _root_.Flat R A') :
      CochainComplex.IsKFlat (K A') ∧ ∀ i, _root_.Flat R ((K A').X i) :=
    ringedSiteSingleIsFlatKFlat R A' 0 hA
  have h1K : CochainComplex.IsKFlat (HomologicalComplex.tensorUnit
        ((SheafOfModules.{u} (ringCatSheaf R)))
        (ComplexShape.up ℤ)) ∧
      ∀ i, _root_.Flat R ((HomologicalComplex.tensorUnit
        ((SheafOfModules.{u} (ringCatSheaf R)))
        (ComplexShape.up ℤ)).X i) :=
    ⟨(hKf (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) hO).1, unit_flat_terms R⟩
  have h1 : CochainComplex.IsKFlat (HomologicalComplex.tensorObj
        (HomologicalComplex.tensorUnit
          ((SheafOfModules.{u} (ringCatSheaf R)))
          (ComplexShape.up ℤ)) (K M)) ∧
      ∀ i, _root_.Flat R ((HomologicalComplex.tensorObj
        (HomologicalComplex.tensorUnit
          ((SheafOfModules.{u} (ringCatSheaf R)))
          (ComplexShape.up ℤ)) (K M)).X i) :=
    ⟨tensor_kflat R _ _ (hKf (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) hO).1 (hKf M hM).1,
      fun i => tensor_flat_terms R _ _ (hKf (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) hO).2 (hKf M hM).2 i⟩
  have hzK (A' : (SheafOfModules.{u} (ringCatSheaf R))) (i : ℤ) (hi : i ≠ 0) : Limits.IsZero ((K A').X i) :=
    HomologicalComplex.isZero_single_obj_X _ 0 A' i hi
  have hzTens : ∀ {A' B : (SheafOfModules.{u} (ringCatSheaf R))}, Limits.IsZero A' → Limits.IsZero (A' ⊗ B) := by
    intro A' B hA
    rw [Limits.IsZero.iff_id_eq_zero] at hA ⊢
    calc 𝟙 (A' ⊗ B) = 𝟙 A' ⊗ₘ 𝟙 B := by rw [id_tensorHom_id]
      _ = 0 := by rw [hA]; simp
  have hC1 : (λ_ (K M)).hom = (rZ (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) M).hom ≫
      (CochainComplex.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map (λ_ M).hom := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi : i = 0
    · subst hi
      apply CategoryTheory.Functor.map_tensorObj_hom_ext (𝟭 _)
      intro p q hpq
      by_cases hp : p = 0
      · subst hp
        have hq : q = 0 := by simpa using hpq
        subst hq
        simp only [rZ, Iso.trans_hom, CochainComplex.singleFunctor,
          HomologicalComplex.tensorUnit,
          CategoryTheory.Functor.id_obj,
          CategoryTheory.Functor.id_map,
          HomologicalComplex.id_f, HomologicalComplex.comp_f, Category.assoc,
          HomologicalComplex.ι_tensorHom, HomologicalComplex.ι_leftUnitor_hom_f]
        show _ = ιTensorObj ((HomologicalComplex.single (SheafOfModules.{u} (ringCatSheaf R))
            (ComplexShape.up ℤ) 0).obj (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) (K M) 0 0 0 hpq ≫ _ ≫ _ ≫ _
        simp [-MonoidalCategory.id_whiskerLeft, -MonoidalCategory.whiskerLeft_comp,
          HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
          HomologicalComplex.single_map_f_self,
          ← MonoidalCategory.leftUnitor_naturality]
        rfl
      · exact (hzTens (hzK (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) p hp)).eq_of_src _ _
    · exact (HomologicalComplex.isZero_single_obj_X _ 0 M i hi).eq_of_tgt _ _
  have hRing1 := ringedSiteDerivedFlatTensorIso_leftUnitor_coherence R
    (hKf M hM) h1K h1
  have hε := ringedSiteDerivedTensorUnitIso_hom_eq R
  have he : (ringedSiteDerivedSingleTensorIso R (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) M 0 hO hM).hom =
      (ringedSiteDerivedFlatTensorIso R (K (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) (K M)
        (ringedSiteSingleIsFlatKFlat R (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) 0 hO)
        (ringedSiteSingleIsFlatKFlat R M 0 hM)).hom ≫
        DerivedCategory.Q.map (rZ (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) M).hom := by
    delta ringedSiteDerivedSingleTensorIso ringedSiteDerivedFlatTensorIso
    rfl
  letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
    derived_monoidal_structure R
  rw [he]
  rw [show (DerivedCategory.singleFunctor _ 0).map (λ_ M).hom =
      DerivedCategory.Q.map ((CochainComplex.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map
        (λ_ M).hom) from rfl]
  show ((ringedSiteDerivedTensorUnitIso R).hom ⊗ₘ
        𝟙 (DerivedCategory.Q.obj (K M))) ≫
      (((ringedSiteDerivedFlatTensorIso R (K (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) (K M)
        (ringedSiteSingleIsFlatKFlat R (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) 0 hO)
        (ringedSiteSingleIsFlatKFlat R M 0 hM)).hom ≫
      DerivedCategory.Q.map (rZ (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) M).hom) ≫
      DerivedCategory.Q.map ((CochainComplex.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map
        (λ_ M).hom)) =
    (λ_ (DerivedCategory.Q.obj (K M))).hom
  simp only [hε, tensorHom_id, Category.assoc, ← Functor.map_comp,
    ← congrArg DerivedCategory.Q.map hC1]
  exact hRing1.symm

set_option synthInstance.maxSize 512 in
/-- Right unitor coherence for the single-complex tensor comparison in degree zero. -/
theorem ringedSiteDerivedSingleTensorIso_rightUnitor_coherence {C : Type u}
    [SmallCategory C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    {M : (SheafOfModules.{u} (ringCatSheaf R))} (hM : _root_.Flat R M)
    (hO : _root_.Flat R (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) :
    letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
      derived_monoidal_structure R
    letI : MonoidalCategory (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) := HomologicalComplex.monoidalCategory (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)
    letI : (SchemeFlatCochain.sourceData R).flatKFlat.IsMonoidal :=
      flat_kflat_monoidal_closure R
    letI : (((SchemeFlatCochain.sourceData R).flatKFlat).ι ⋙
        DerivedCategory.Q (C := (SheafOfModules.{u} (ringCatSheaf R)))).Monoidal :=
      SchemeFlatCochain.quotientMonoidal R
    (𝟙 ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj M) ⊗ₘ
        (ringedSiteDerivedTensorUnitIso R).hom) ≫
        (ringedSiteDerivedSingleTensorIso R M (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) 0 hM hO).hom ≫
        (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map (ρ_ M).hom =
      (ρ_ ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj M)).hom := by
  letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) := derived_monoidal_structure R
  letI : MonoidalCategory (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) := HomologicalComplex.monoidalCategory (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)
  letI : (SchemeFlatCochain.sourceData R).flatKFlat.IsMonoidal :=
    flat_kflat_monoidal_closure R
  letI : (((SchemeFlatCochain.sourceData R).flatKFlat).ι ⋙
      DerivedCategory.Q (C := (SheafOfModules.{u} (ringCatSheaf R)))).Monoidal :=
    SchemeFlatCochain.quotientMonoidal R
  let K (A' : (SheafOfModules.{u} (ringCatSheaf R))) : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ :=
    (CochainComplex.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj A'
  let rZ (A' B : (SheafOfModules.{u} (ringCatSheaf R))) :
      HomologicalComplex.tensorObj (K A') (K B) ≅ K (A' ⊗ B) :=
    ((curriedTensor (SheafOfModules.{u} (ringCatSheaf R))).mapBifunctorSingleRowZeroNatIso A').app (K B) ≪≫
      (HomologicalComplex.singleMapHomologicalComplex (tensorLeft A')
        (ComplexShape.up ℤ) 0).app B
  have hKf (A' : (SheafOfModules.{u} (ringCatSheaf R))) (hA : _root_.Flat R A') :
      CochainComplex.IsKFlat (K A') ∧ ∀ i, _root_.Flat R ((K A').X i) :=
    ringedSiteSingleIsFlatKFlat R A' 0 hA
  have h1K : CochainComplex.IsKFlat (HomologicalComplex.tensorUnit
        ((SheafOfModules.{u} (ringCatSheaf R)))
        (ComplexShape.up ℤ)) ∧
      ∀ i, _root_.Flat R ((HomologicalComplex.tensorUnit
        ((SheafOfModules.{u} (ringCatSheaf R)))
        (ComplexShape.up ℤ)).X i) :=
    ⟨(hKf (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) hO).1, unit_flat_terms R⟩
  have hK1 : CochainComplex.IsKFlat (HomologicalComplex.tensorObj (K M)
        (HomologicalComplex.tensorUnit
          ((SheafOfModules.{u} (ringCatSheaf R)))
          (ComplexShape.up ℤ))) ∧
      ∀ i, _root_.Flat R ((HomologicalComplex.tensorObj (K M)
        (HomologicalComplex.tensorUnit
          ((SheafOfModules.{u} (ringCatSheaf R)))
          (ComplexShape.up ℤ))).X i) :=
    ⟨tensor_kflat R _ _ (hKf M hM).1 (hKf (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) hO).1,
      fun i => tensor_flat_terms R _ _ (hKf M hM).2 (hKf (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) hO).2 i⟩
  have hzK (A' : (SheafOfModules.{u} (ringCatSheaf R))) (i : ℤ) (hi : i ≠ 0) : Limits.IsZero ((K A').X i) :=
    HomologicalComplex.isZero_single_obj_X _ 0 A' i hi
  have hzTens : ∀ {A' B : (SheafOfModules.{u} (ringCatSheaf R))}, Limits.IsZero A' → Limits.IsZero (A' ⊗ B) := by
    intro A' B hA
    rw [Limits.IsZero.iff_id_eq_zero] at hA ⊢
    calc 𝟙 (A' ⊗ B) = 𝟙 A' ⊗ₘ 𝟙 B := by rw [id_tensorHom_id]
      _ = 0 := by rw [hA]; simp
  have hzTensR : ∀ {A' B : (SheafOfModules.{u} (ringCatSheaf R))}, Limits.IsZero B → Limits.IsZero (A' ⊗ B) := by
    intro A' B hB
    rw [Limits.IsZero.iff_id_eq_zero] at hB ⊢
    calc 𝟙 (A' ⊗ B) = 𝟙 A' ⊗ₘ 𝟙 B := by rw [id_tensorHom_id]
      _ = 0 := by rw [hB]; simp
  have hC2 : (ρ_ (K M)).hom = (rZ M (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).hom ≫
      (CochainComplex.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map (ρ_ M).hom := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi : i = 0
    · subst hi
      apply CategoryTheory.Functor.map_tensorObj_hom_ext (𝟭 _)
      intro p q hpq
      by_cases hq : q = 0
      · subst hq
        have hp : p = 0 := by simpa using hpq
        subst hp
        simp only [rZ, Iso.trans_hom, CochainComplex.singleFunctor,
          HomologicalComplex.tensorUnit,
          CategoryTheory.Functor.id_obj,
          CategoryTheory.Functor.id_map,
          HomologicalComplex.id_f, HomologicalComplex.comp_f, Category.assoc,
          HomologicalComplex.ι_tensorHom, HomologicalComplex.ι_rightUnitor_hom_f]
        show _ = ιTensorObj (K M) ((HomologicalComplex.single (SheafOfModules.{u} (ringCatSheaf R))
            (ComplexShape.up ℤ) 0).obj (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) 0 0 0 hpq ≫
          (((curriedTensor (SheafOfModules.{u} (ringCatSheaf R))).mapBifunctorSingleRowZeroNatIso M).hom.app
            ((HomologicalComplex.single (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ) 0).obj
              (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))))).f 0 ≫
          ((HomologicalComplex.singleMapHomologicalComplex (tensorLeft M)
            (ComplexShape.up ℤ) 0).hom.app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).f 0 ≫ _ ≫ _ ≫ _
        simp only [CategoryTheory.Functor.ι_mapBifunctorSingleRowZeroNatIso_hom_app_f_assoc,
          HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
          HomologicalComplex.single_map_f_self]
        rw [show (tensorLeft M).map
            (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).hom =
          𝟙 M ⊗ₘ (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).hom from by simp]
        simp only [CategoryTheory.MonoidalCategory.curriedTensor_map_app,
          ← tensorHom_id, CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc,
          Iso.inv_hom_id, Category.comp_id, Category.id_comp, Category.assoc]
        rw [← MonoidalCategory.rightUnitor_naturality]
        simp only [tensorHom_comp_tensorHom, Iso.hom_inv_id, id_tensorHom,
          id_whiskerLeft, Category.comp_id]
        simp only [K, CochainComplex.singleFunctor, HomologicalComplex.ιTensorObj, Category.assoc,
          CategoryTheory.Functor.ι_mapBifunctorSingleRowZeroNatIso_hom_app_f_assoc,
          CategoryTheory.MonoidalCategory.curriedTensor_map_app,
          HomologicalComplex.single_obj_X_self, ← tensorHom_id,
          CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc,
          ← id_tensorHom, Iso.inv_hom_id, Iso.hom_inv_id, Category.id_comp, Category.comp_id]
        simp only [HomologicalComplex.single_obj_X_self, Category.id_comp, Category.comp_id,
          eqToHom_refl, Iso.inv_hom_id, Iso.hom_inv_id]
        simp only [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
          eqToHomTensorHomEqToHomAux, eqToHom_trans,
          id_tensorHom_id, Category.id_comp, Category.comp_id, Category.assoc,
          ← eqToHom_refl]
        simp
        rfl
      · exact (hzTensR (hzK (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) q hq)).eq_of_src _ _
    · exact (HomologicalComplex.isZero_single_obj_X _ 0 M i hi).eq_of_tgt _ _
  have hRing2 := ringedSiteDerivedFlatTensorIso_rightUnitor_coherence R
    (hKf M hM) h1K hK1
  have hε := ringedSiteDerivedTensorUnitIso_hom_eq R
  have he : (ringedSiteDerivedSingleTensorIso R M (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) 0 hM hO).hom =
      (ringedSiteDerivedFlatTensorIso R (K M) (K (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))))
        (ringedSiteSingleIsFlatKFlat R M 0 hM)
        (ringedSiteSingleIsFlatKFlat R (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) 0 hO)).hom ≫
        DerivedCategory.Q.map (rZ M (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).hom := by
    delta ringedSiteDerivedSingleTensorIso ringedSiteDerivedFlatTensorIso
    rfl
  letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
    derived_monoidal_structure R
  rw [he]
  rw [show (DerivedCategory.singleFunctor _ 0).map (ρ_ M).hom =
      DerivedCategory.Q.map ((CochainComplex.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map
        (ρ_ M).hom) from rfl]
  show (𝟙 (DerivedCategory.Q.obj (K M)) ⊗ₘ
        (ringedSiteDerivedTensorUnitIso R).hom) ≫
      (((ringedSiteDerivedFlatTensorIso R (K M) (K (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))))
        (ringedSiteSingleIsFlatKFlat R M 0 hM)
        (ringedSiteSingleIsFlatKFlat R (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) 0 hO)).hom ≫
      DerivedCategory.Q.map (rZ M (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).hom) ≫
      DerivedCategory.Q.map ((CochainComplex.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map
        (ρ_ M).hom)) =
    (ρ_ (DerivedCategory.Q.obj (K M))).hom
  simp only [hε, id_tensorHom, Category.assoc, ← Functor.map_comp,
    ← congrArg DerivedCategory.Q.map hC2]
  exact hRing2.symm


set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxSize 512 in
/-- The duality comparison is invertible and its coevaluation is induced by
the ordinary coevaluation. This also characterizes the coevaluation if the
derived pairing is chosen independently with the same evaluation. -/
theorem ringedSiteDerivedSingle_coevaluation {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasPullbacks C]
    [∀ X, (J.over X).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X Y, HasSheafify ((J.over X).over Y) AddCommGrpCat.{u}]
    [∀ X Y, ((J.over X).over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (V : (SheafOfModules.{u} (ringCatSheaf R)))
    (hV : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) V)
    (hVf : _root_.Flat R V) (hD : _root_.Flat R ((ihom V).obj (𝟙_ _))) :
    letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
      derived_monoidal_structure R
    letI : MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
      derivedSheafMonoidalClosedData R
    let A := SheafOfModules.{u} (ringCatSheaf R)
    let S := DerivedCategory.singleFunctor A 0
    let D := (ihom V).obj (𝟙_ A)
    IsIso (ringedSiteDerivedSingleDual R V hVf hD) ∧
    ∃ p : ExactPairing D V, @ExactPairing.evaluation _ _ _ D V p = (ihom.ev V).app (𝟙_ A) ∧
      ∀ q : ExactPairing (S.obj D) (S.obj V),
        @ExactPairing.evaluation _ _ _ _ _ q =
          MonoidalClosed.uncurry (ringedSiteDerivedSingleDual R V hVf hD) →
        @ExactPairing.coevaluation _ _ _ _ _ q ≫
          (ringedSiteDerivedSingleTensorIso R D V 0 hD hVf).hom =
          (ringedSiteDerivedTensorUnitIso R).hom ≫ S.map (@ExactPairing.coevaluation _ _ _ D V p) := by
  letI : MonoidalCategory (DerivedCategory
      ((SheafOfModules.{u} (ringCatSheaf R)))) :=
    derived_monoidal_structure R
  letI : MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
    derivedSheafMonoidalClosedData R
  letI : MonoidalCategory (CochainComplex
      ((SheafOfModules.{u} (ringCatSheaf R))) ℤ) :=
    HomologicalComplex.monoidalCategory (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)
  letI : (SchemeFlatCochain.sourceData R).flatKFlat.IsMonoidal :=
    flat_kflat_monoidal_closure R
  letI : (((SchemeFlatCochain.sourceData R).flatKFlat).ι ⋙
      DerivedCategory.Q (C := SheafOfModules
        (ringCatSheaf R))).Monoidal :=
    SchemeFlatCochain.quotientMonoidal R
  have hDf : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R)
      (SheafOfModules.dual V) := by
    letI := hV.1
    letI := hV.2
    exact SheafOfModules.isFiniteLocallyFree_ihom_unit (R := R) V
  have hDf' : _root_.Flat R (SheafOfModules.dual V) :=
    isFiniteLocallyFree_flat R (SheafOfModules.dual V) hDf
  have hOf : _root_.Flat R (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) := by
    change exactFunctor (SheafOfModules.{u} (ringCatSheaf R)) (SheafOfModules.{u} (ringCatSheaf R))
      (tensorLeft (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))))
    apply (exactFunctor _ _).prop_of_iso
      (MonoidalCategory.leftUnitorNatIso (SheafOfModules.{u} (ringCatSheaf R))).symm
    exact (CategoryTheory.exactFunctor_iff
      (C := (SheafOfModules.{u} (ringCatSheaf R))) (D := (SheafOfModules.{u} (ringCatSheaf R)))
      (𝟭 _)).2 ⟨inferInstance, inferInstance⟩
  have flat_tensor : ∀ {W B : (SheafOfModules.{u} (ringCatSheaf R))},
      _root_.Flat R W → _root_.Flat R B → _root_.Flat R (W ⊗ B) := by
    intro W B hA hB
    have hA' : PreservesFiniteLimits (tensorLeft W) := hA.1
    have hA'' : PreservesFiniteColimits (tensorLeft W) := hA.2
    have hB' : PreservesFiniteLimits (tensorLeft B) := hB.1
    have hB'' : PreservesFiniteColimits (tensorLeft B) := hB.2
    have hT : exactFunctor _ _ (tensorLeft B ⋙ tensorLeft W) := by
      rw [exactFunctor_iff]
      exact ⟨by infer_instance, by infer_instance⟩
    exact (exactFunctor _ _).prop_of_iso (MonoidalCategory.tensorLeftTensor W B).symm hT
  have hVDf : _root_.Flat R (V ⊗ SheafOfModules.dual V) :=
    flat_tensor hVf hDf'
  have hDVf : _root_.Flat R (SheafOfModules.dual V ⊗ V) :=
    flat_tensor hDf' hVf
  letI := hV.1
  letI := hV.2
  haveI : IsIso (TauCeti.dualTensorIhom V) :=
    HodgeAtoms.isIso_dualTensorIhom_of_isFiniteLocallyFree R V hV
  haveI : IsIso ((TauCeti.dualTensorIhom V).app V) := inferInstance
  letI p : ExactPairing (SheafOfModules.dual V) V :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := V)
  let ηs : 𝟙_ (SheafOfModules.{u} (ringCatSheaf R)) ⟶
      SheafOfModules.dual V ⊗ V :=
    @ExactPairing.coevaluation _ _ _ (SheafOfModules.dual V) V p
  let εs : V ⊗ SheafOfModules.dual V ⟶ 𝟙_ (SheafOfModules.{u} (ringCatSheaf R)) :=
    @ExactPairing.evaluation _ _ _ (SheafOfModules.dual V) V p
  have hεs : εs = (ihom.ev V).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom_evaluation
  let εd : (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V ⊗ (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (SheafOfModules.dual V) ⟶
      𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
    (ringedSiteDerivedSingleTensorIso R V (SheafOfModules.dual V) 0 hVf hDf').hom ≫
      (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map εs ≫ (ringedSiteDerivedTensorUnitIso R).inv
  let ηd : 𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) ⟶
      (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (SheafOfModules.dual V) ⊗ (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V :=
    (ringedSiteDerivedTensorUnitIso R).hom ≫ (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map ηs ≫
      (ringedSiteDerivedSingleTensorIso R (SheafOfModules.dual V) V 0 hDf' hVf).inv
  have hassoc1 := ringedSiteDerivedSingleTensorIso_assoc_coherence R hVf hDf' hVf hVDf hDVf
  have hassoc2 := ringedSiteDerivedSingleTensorIso_assoc_coherence R hDf' hVf hDf'
    hDVf hVDf
  have hU1V := ringedSiteDerivedSingleTensorIso_leftUnitor_coherence R hVf hOf
  have hU2V := ringedSiteDerivedSingleTensorIso_rightUnitor_coherence R hVf hOf
  have hU1D := ringedSiteDerivedSingleTensorIso_leftUnitor_coherence R hDf' hOf
  have hU2D := ringedSiteDerivedSingleTensorIso_rightUnitor_coherence R hDf' hOf
  have hU1inv : (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map (λ_ V).inv ≫
        ((ringedSiteDerivedSingleTensorIso R (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) V
          0 hOf hVf).inv ≫
          ((ringedSiteDerivedTensorUnitIso R).inv ⊗ₘ 𝟙 ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V))) =
      (λ_ ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V)).inv := by
    apply Eq.symm
    rw [← CategoryTheory.IsIso.Iso.inv_hom]
    apply IsIso.inv_eq_of_hom_inv_id
    rw [← hU1V]
    simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id,
      Category.comp_id, Category.id_comp,
      CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc, id_tensorHom_id]
    simp
  have hU2inv : (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map (ρ_ (SheafOfModules.dual V)).inv ≫
        ((ringedSiteDerivedSingleTensorIso R (SheafOfModules.dual V)
          (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))
          0 hDf' hOf).inv ≫
          (𝟙 ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (SheafOfModules.dual V)) ⊗ₘ
            (ringedSiteDerivedTensorUnitIso R).inv)) =
      (ρ_ ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (SheafOfModules.dual V))).inv := by
    apply Eq.symm
    rw [← CategoryTheory.IsIso.Iso.inv_hom]
    apply IsIso.inv_eq_of_hom_inv_id
    rw [← hU2D]
    simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id,
      Category.comp_id, Category.id_comp,
      CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom_assoc, id_tensorHom_id]
    simp
  have hmid1 : (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V ◁
        (ringedSiteDerivedSingleTensorIso R (SheafOfModules.dual V) V 0 hDf' hVf).inv ≫
        (α_ ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V) ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (SheafOfModules.dual V))
          ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V)).inv ≫
        ((ringedSiteDerivedSingleTensorIso R V (SheafOfModules.dual V) 0 hVf hDf').hom ▷
          (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V) =
      (ringedSiteDerivedSingleTensorIso R V (SheafOfModules.dual V ⊗ V) 0 hVf hDVf).hom ≫
        (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map (α_ V (SheafOfModules.dual V) V).inv ≫
        (ringedSiteDerivedSingleTensorIso R (V ⊗ SheafOfModules.dual V) V 0
          hVDf hVf).inv := by
    have hinv : inv ((α_ ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V) ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (SheafOfModules.dual V))
          ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V)).hom ≫
        (𝟙 _ ⊗ₘ (ringedSiteDerivedSingleTensorIso R (SheafOfModules.dual V) V 0 hDf' hVf).hom) ≫
          (ringedSiteDerivedSingleTensorIso R V (SheafOfModules.dual V ⊗ V) 0 hVf hDVf).hom) =
      inv (((ringedSiteDerivedSingleTensorIso R V (SheafOfModules.dual V) 0 hVf hDf').hom ⊗ₘ 𝟙 _) ≫
        (ringedSiteDerivedSingleTensorIso R (V ⊗ SheafOfModules.dual V) V 0 hVDf hVf).hom ≫
          (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map (α_ V (SheafOfModules.dual V) V).hom) := by
      simp only [← hassoc1]
    simp only [IsIso.inv_comp, CategoryTheory.IsIso.Iso.inv_hom,
      ← CategoryTheory.Functor.map_inv] at hinv
    simp only [tensorHom_id, id_tensorHom] at hinv
    rw [← cancel_epi
      (ringedSiteDerivedSingleTensorIso R V (SheafOfModules.dual V ⊗ V) 0 hVf hDVf).inv,
      ← cancel_mono ((ringedSiteDerivedSingleTensorIso R V (SheafOfModules.dual V)
        0 hVf hDf').inv ▷ (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V)]
    simp only [Category.assoc, Iso.inv_hom_id, Iso.hom_inv_id, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id_assoc, Category.comp_id, Category.id_comp, ← comp_whiskerRight,
      id_whiskerRight]
    convert hinv using 1 <;> simp [MonoidalCategory.inv_whiskerLeft,
      MonoidalCategory.inv_whiskerRight, ← CategoryTheory.Functor.map_inv]
  have hnat1 : (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V ◁ (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map ηs ≫
        (ringedSiteDerivedSingleTensorIso R V (SheafOfModules.dual V ⊗ V) 0 hVf hDVf).hom =
      (ringedSiteDerivedSingleTensorIso R V (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))
        0 hVf hOf).hom ≫
        (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map (V ◁ ηs) := by
    simp only [← id_tensorHom]
    have h := ringedSiteDerivedSingleTensorIso_naturality R 0 (𝟙 V) ηs hVf hOf hVf hDVf
    rw [CategoryTheory.Functor.map_id] at h
    exact h
  have hnat2 : (ringedSiteDerivedSingleTensorIso R (V ⊗ SheafOfModules.dual V) V 0
        hVDf hVf).inv ≫ ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map εs ▷ (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V) =
      (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map (εs ▷ V) ≫
        (ringedSiteDerivedSingleTensorIso R (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) V
          0 hOf hVf).inv := by
    rw [← cancel_epi (ringedSiteDerivedSingleTensorIso R (V ⊗ SheafOfModules.dual V) V 0
        hVDf hVf).hom,
      ← cancel_mono (ringedSiteDerivedSingleTensorIso R (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))
        V 0 hOf hVf).hom]
    simp only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id_assoc, Category.comp_id, Category.id_comp, ← tensorHom_id,
      ← Functor.map_id]
    simpa using ringedSiteDerivedSingleTensorIso_naturality R 0 εs (𝟙 V) hVDf hVf hOf hVf
  have hT1 : (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V ◁ ηd ≫ (α_ _ _ _).inv ≫ εd ▷ (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V =
      (ρ_ ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V)).hom ≫ (λ_ ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V)).inv := by
    show (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V ◁ ((ringedSiteDerivedTensorUnitIso R).hom ≫
        (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map ηs ≫
        (ringedSiteDerivedSingleTensorIso R (SheafOfModules.dual V) V 0 hDf' hVf).inv) ≫
        (α_ _ _ _).inv ≫
        (((ringedSiteDerivedSingleTensorIso R V (SheafOfModules.dual V) 0 hVf hDf').hom ≫
          (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map εs ≫ (ringedSiteDerivedTensorUnitIso R).inv) ▷
          (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V) = _
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    simp only [reassoc_of% hmid1, reassoc_of% hnat1, reassoc_of% hnat2]
    simp only [← Functor.map_comp_assoc]
    rw [ExactPairing.coevaluation_evaluation, Functor.map_comp]
    simp only [Category.assoc]
    rw [← id_tensorHom, reassoc_of% hU2V, ← tensorHom_id, hU1inv]
  have hmid2 : (ringedSiteDerivedSingleTensorIso R (SheafOfModules.dual V) V 0
        hDf' hVf).inv ▷ (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (SheafOfModules.dual V) ≫
        (α_ ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (SheafOfModules.dual V)) ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V)
          ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (SheafOfModules.dual V))).hom ≫
        (𝟙 ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (SheafOfModules.dual V)) ⊗ₘ
          (ringedSiteDerivedSingleTensorIso R V (SheafOfModules.dual V) 0 hVf hDf').hom) =
      (ringedSiteDerivedSingleTensorIso R (SheafOfModules.dual V ⊗ V)
          (SheafOfModules.dual V) 0 hDVf hDf').hom ≫
        (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map (α_ (SheafOfModules.dual V) V (SheafOfModules.dual V)).hom ≫
        (ringedSiteDerivedSingleTensorIso R (SheafOfModules.dual V)
          (V ⊗ SheafOfModules.dual V) 0 hDf' hVDf).inv := by
    simp only [tensorHom_id] at hassoc2
    rw [← cancel_epi ((ringedSiteDerivedSingleTensorIso R
        (SheafOfModules.dual V) V 0 hDf' hVf).hom ▷
        (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (SheafOfModules.dual V)),
      ← cancel_mono (ringedSiteDerivedSingleTensorIso R (SheafOfModules.dual V)
        (V ⊗ SheafOfModules.dual V) 0 hDf' hVDf).hom]
    simp only [Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, Iso.hom_inv_id,
      Category.comp_id, Category.id_comp, id_whiskerRight, whiskerRight_id]
    simpa using hassoc2.symm
  have hnat3 : (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map ηs ▷ (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (SheafOfModules.dual V) ≫
        (ringedSiteDerivedSingleTensorIso R (SheafOfModules.dual V ⊗ V)
          (SheafOfModules.dual V) 0 hDVf hDf').hom =
      (ringedSiteDerivedSingleTensorIso R (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))
        (SheafOfModules.dual V)
        0 hOf hDf').hom ≫ (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map (ηs ▷ SheafOfModules.dual V) := by
    have h := ringedSiteDerivedSingleTensorIso_naturality R 0 ηs
      (𝟙 (SheafOfModules.dual V)) hOf hDf' hDVf hDf'
    simpa using h
  have hnat4 : (ringedSiteDerivedSingleTensorIso R (SheafOfModules.dual V)
        (V ⊗ SheafOfModules.dual V) 0 hDf' hVDf).inv ≫
        (𝟙 ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (SheafOfModules.dual V)) ⊗ₘ (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map εs) =
      (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map (𝟙 (SheafOfModules.dual V) ⊗ₘ εs) ≫
        (ringedSiteDerivedSingleTensorIso R (SheafOfModules.dual V)
          (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))
          0 hDf' hOf).inv := by
    rw [← cancel_epi (ringedSiteDerivedSingleTensorIso R (SheafOfModules.dual V)
        (V ⊗ SheafOfModules.dual V) 0 hDf' hVDf).hom,
      ← cancel_mono (ringedSiteDerivedSingleTensorIso R (SheafOfModules.dual V)
        (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) 0 hDf' hOf).hom]
    simp only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id_assoc, Category.comp_id, Category.id_comp, ← Functor.map_id]
    simpa using ringedSiteDerivedSingleTensorIso_naturality R 0
      (𝟙 (SheafOfModules.dual V)) εs hDf' hVDf hDf' hOf
  have hT2 : ηd ▷ (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (SheafOfModules.dual V) ≫ (α_ _ _ _).hom ≫
        (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (SheafOfModules.dual V) ◁ εd =
      (λ_ ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (SheafOfModules.dual V))).hom ≫
        (ρ_ ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (SheafOfModules.dual V))).inv := by
    show (((ringedSiteDerivedTensorUnitIso R).hom ≫ (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map ηs ≫
        (ringedSiteDerivedSingleTensorIso R (SheafOfModules.dual V) V 0 hDf' hVf).inv) ▷
        (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (SheafOfModules.dual V)) ≫ (α_ _ _ _).hom ≫
        ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (SheafOfModules.dual V) ◁
          ((ringedSiteDerivedSingleTensorIso R V (SheafOfModules.dual V) 0 hVf hDf').hom ≫
            (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map εs ≫ (ringedSiteDerivedTensorUnitIso R).inv)) = _
    rw [comp_whiskerRight, comp_whiskerRight, whiskerLeft_comp, whiskerLeft_comp,
      ← id_tensorHom, ← id_tensorHom]
    simp only [Category.assoc]
    erw [reassoc_of% hmid2, reassoc_of% hnat3, reassoc_of% hnat4]
    simp only [← CategoryTheory.Functor.map_comp_assoc]
    rw [id_tensorHom, ExactPairing.evaluation_coevaluation, CategoryTheory.Functor.map_comp]
    try simp only [Category.assoc]
    rw [← tensorHom_id, reassoc_of% hU1D, ← id_tensorHom, hU2inv]
  letI q₀ : ExactPairing ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (SheafOfModules.dual V)) ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V) :=
    { coevaluation' := ηd, evaluation' := εd,
      coevaluation_evaluation' := hT1, evaluation_coevaluation' := hT2 }
  have hEq : ringedSiteDerivedSingleDual R V hVf hD =
      (TauCeti.ihomUnitIso ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj (SheafOfModules.dual V))
        ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj V)).inv := by
    apply MonoidalClosed.uncurry_injective
    rw [TauCeti.ihomUnitIso_inv, MonoidalClosed.uncurry_curry]
    show MonoidalClosed.uncurry (ringedSiteDerivedSingleDual R V hVf hD) = εd
    have hdef : ringedSiteDerivedSingleDual R V hVf hD =
        MonoidalClosed.curry
          ((ringedSiteDerivedSingleTensorIso R V (SheafOfModules.dual V) 0 hVf hDf').hom ≫
            (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).map ((ihom.ev V).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) ≫
              (ringedSiteDerivedTensorUnitIso R).inv) := rfl
    rw [hdef, MonoidalClosed.uncurry_curry, ← hεs]
  refine ⟨by rw [hEq]; infer_instance, p, hεs, ?_⟩
  intro q hq
  have he : @ExactPairing.evaluation _ _ _ _ _ q = εd := by
    rw [hq, hEq, TauCeti.ihomUnitIso_inv, MonoidalClosed.uncurry_curry]
    rfl
  have hη : ηd = @ExactPairing.coevaluation _ _ _ _ _ q := by
    let T := (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj
      (SheafOfModules.dual V)
    refine (@tensorRightHomEquiv _ _ _ (𝟙_ _) T _ T q).symm.injective ?_
    have h2 := @tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight _ _ _ T _ T q (𝟙 T)
    rw [MonoidalCategory.id_whiskerRight, Category.comp_id, Category.comp_id] at h2
    refine Eq.trans ?_ h2.symm
    change ηd ▷ T ≫ (α_ _ _ _).hom ≫ T ◁ @ExactPairing.evaluation _ _ _ _ _ q ≫ (ρ_ T).hom = _
    erw [he, reassoc_of% hT2]
    erw [Iso.inv_hom_id, Category.comp_id]
  rw [← hη]
  dsimp only [ηd]
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  try rfl

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxSize 512 in
/-- For a finite locally free sheaf on a ringed site, the comparison from its sheaf dual in
degree zero to the derived internal dual is an isomorphism. -/
theorem ringedSiteDerivedSingleDual_isIso {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasPullbacks C]
    [∀ X, (J.over X).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X Y, HasSheafify ((J.over X).over Y) AddCommGrpCat.{u}]
    [∀ X Y, ((J.over X).over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (V : (SheafOfModules.{u} (ringCatSheaf R)))
    (hV : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) V)
    (hVf : _root_.Flat R V) (hD : _root_.Flat R ((ihom V).obj (𝟙_ _))) :
    letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
      derived_monoidal_structure R
    letI : MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
      derivedSheafMonoidalClosedData R
    IsIso (ringedSiteDerivedSingleDual R V hVf hD) := by
  exact (ringedSiteDerivedSingle_coevaluation R V hV hVf hD).1

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift
public import StacksFrontier.AlgebraicGeometry.Modules.DerivedMonoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import Mathlib.Algebra.Homology.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import StacksFrontier.AlgebraicGeometry.Perfect.PerfectApproximation.DerivedSectionsTensorPseudoCoherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.sourceData
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import Mathlib.Algebra.Category.Ring.Limits
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorComparison
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
public import StacksFrontier.Homology.DerivedCategory.LocallySmall
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.monoidal.api
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.ExistenceOnARingedSite
import StacksFrontier.CategoryTheory.Sites.Cohomology.KFlat.KFlatComplexesDefinition
import StacksFrontier.Homology.KFlat.BifunctorTransportEquivalence

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
  Stacks.SheafOfModules.Tensor.sheafTensor_additive
  Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive
  TauCeti.SheafOfModules.monoidalPreadditive
  schemeULiftModuleEquiv_functor_additive

variable (T : Scheme.{u})

private lemma schemeULiftModuleTensorIso_whiskerRight
    {a a' : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)}
    (f : a ⟶ a')
    (b : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) :
    (schemeULiftModuleEquiv T).functor.map (((curriedTensor _).map f).app b) ≫
        (schemeULiftModuleTensorIso T a' b).hom =
      (schemeULiftModuleTensorIso T a b).hom ≫
        ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
          (schemeULift T).sheaf).map ((schemeULiftModuleEquiv T).functor.map f)).app
          ((schemeULiftModuleEquiv T).functor.obj b) := by
  have h := schemeULiftModuleTensorIso_naturality T f (𝟙 b)
  rw [MonoidalCategory.tensorHom_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

private lemma schemeULiftModuleTensorIso_whiskerLeft
    (a : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1))
    {b b' : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)}
    (g : b ⟶ b') :
    (schemeULiftModuleEquiv T).functor.map (((curriedTensor _).obj a).map g) ≫
        (schemeULiftModuleTensorIso T a b').hom =
      (schemeULiftModuleTensorIso T a b).hom ≫
        ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
          (schemeULift T).sheaf).obj ((schemeULiftModuleEquiv T).functor.obj a)).map
          ((schemeULiftModuleEquiv T).functor.map g) := by
  have h := schemeULiftModuleTensorIso_naturality T (𝟙 a) g
  rw [MonoidalCategory.id_tensorHom, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  exact h

/-- The universe lift carries the total tensor complex to the total sheaf tensor complex. -/
def zariskiULiftTotalIso
    (K M : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) ℤ) :
    letI := schemeULiftModuleEquiv_functor_additive T
    letI := Stacks.SheafOfModules.Tensor.sheafTensor_additive (schemeULift T).sheaf
    letI := fun N => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive (schemeULift T).sheaf N
    ((schemeULiftModuleEquiv T).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K ⊗ M) ≅
      HomologicalComplex.mapBifunctor
        (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)
        (Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
          (schemeULift T).sheaf) (ComplexShape.up ℤ) :=
  letI := schemeULiftModuleEquiv_functor_additive T
  letI := Stacks.SheafOfModules.Tensor.sheafTensor_additive
    (schemeULift T).sheaf
  letI := fun N => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive (schemeULift T).sheaf N
  Stacks.CochainComplex.KFlatBifunctor.transportComplexIso
    (curriedTensor (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)))
    (Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
      (schemeULift T).sheaf)
    (schemeULiftModuleEquiv T).functor (schemeULiftModuleEquiv T).functor
    (schemeULiftModuleEquiv T).functor
    (fun a b => schemeULiftModuleTensorIso T a b)
    (schemeULiftModuleTensorIso_whiskerRight T)
    (schemeULiftModuleTensorIso_whiskerLeft T)
    K M

/-- `zariskiULiftTotalIso` on the summands of the total complex. -/
theorem ι_zariskiULiftTotalIso_inv
    (K M : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) ℤ)
    (p q n : ℤ) (h : p + q = n) :
    letI := Stacks.SheafOfModules.Tensor.sheafTensor_additive.{u + 1, u + 1, u + 1, u + 1, u + 1}
      (schemeULift T).sheaf
    letI := fun N => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive.{u + 1, u + 1, u + 1,
      u + 1, u + 1} (schemeULift T).sheaf N
    HomologicalComplex.ιMapBifunctor
        (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)
        (Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
          (schemeULift T).sheaf) (ComplexShape.up ℤ) p q n h ≫
      (zariskiULiftTotalIso T K M).inv.f n =
    (schemeULiftModuleTensorIso T (K.X p) (M.X q)).inv ≫
      (schemeULiftModuleEquiv T).functor.map (HomologicalComplex.ιTensorObj K M p q n h) := by
  letI := schemeULiftModuleEquiv_functor_additive T
  letI := Stacks.SheafOfModules.Tensor.sheafTensor_additive.{u + 1, u + 1, u + 1, u + 1, u + 1}
    (schemeULift T).sheaf
  letI := fun N => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive.{u + 1, u + 1, u + 1,
    u + 1, u + 1} (schemeULift T).sheaf N
  exact Stacks.CategoryTheory.Functor.ι_mapBifunctorTotalIso_inv
    (curriedTensor (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)))
    (Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
      (schemeULift T).sheaf)
    (schemeULiftModuleEquiv T).functor (schemeULiftModuleEquiv T).functor
    (schemeULiftModuleEquiv T).functor
    (fun a b => schemeULiftModuleTensorIso T a b)
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    (schemeULiftModuleTensorIso_whiskerRight T)
    (schemeULiftModuleTensorIso_whiskerLeft T)
    K M p q n h

private lemma zariskiULiftTotalIso_naturality
    {K K' M M' : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) ℤ}
    (f : K ⟶ K') (g : M ⟶ M') :
    letI := schemeULiftModuleEquiv_functor_additive T
    letI := Stacks.SheafOfModules.Tensor.sheafTensor_additive
      (schemeULift T).sheaf
    letI := fun N => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive (schemeULift T).sheaf N
    ((schemeULiftModuleEquiv T).functor.mapHomologicalComplex (ComplexShape.up ℤ)).map (f ⊗ₘ g) ≫
        (zariskiULiftTotalIso T K' M').hom =
      (zariskiULiftTotalIso T K M).hom ≫
        HomologicalComplex.mapBifunctorMap
          (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
          (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex (ComplexShape.up ℤ)).map g)
          (Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
            (schemeULift T).sheaf) (ComplexShape.up ℤ) := by
  let e := schemeULiftModuleEquiv T
  let G := Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
    (schemeULift T).sheaf
  let c := ComplexShape.up ℤ
  letI : e.functor.Additive := schemeULiftModuleEquiv_functor_additive T
  letI : G.Additive := Stacks.SheafOfModules.Tensor.sheafTensor_additive (schemeULift T).sheaf
  letI : ∀ N, (G.obj N).Additive :=
    fun N => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive (schemeULift T).sheaf N
  have hsrc : f ⊗ₘ g = (f ⊗ₘ 𝟙 M) ≫ (𝟙 K' ⊗ₘ g) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  have htgt : HomologicalComplex.mapBifunctorMap
        ((e.functor.mapHomologicalComplex c).map f) ((e.functor.mapHomologicalComplex c).map g) G c =
      HomologicalComplex.mapBifunctorMap ((e.functor.mapHomologicalComplex c).map f) (𝟙 _) G c ≫
        HomologicalComplex.mapBifunctorMap (𝟙 _) ((e.functor.mapHomologicalComplex c).map g) G c := by
    refine HomologicalComplex.hom_ext _ _ fun j => ?_
    refine HomologicalComplex.mapBifunctor.hom_ext fun i₁ i₂ h => ?_
    simp only [HomologicalComplex.comp_f, HomologicalComplex.ι_mapBifunctorMap,
      HomologicalComplex.ι_mapBifunctorMap_assoc, HomologicalComplex.id_f, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp, Category.assoc]
  have hl : (e.functor.mapHomologicalComplex c).map (f ⊗ₘ 𝟙 M) ≫
        (zariskiULiftTotalIso T K' M).hom =
      (zariskiULiftTotalIso T K M).hom ≫
        HomologicalComplex.mapBifunctorMap ((e.functor.mapHomologicalComplex c).map f) (𝟙 _) G c :=
    Stacks.CochainComplex.KFlatBifunctor.transportComplexIso_naturality_left
      (curriedTensor _) G e.functor e.functor e.functor
      (fun a b => schemeULiftModuleTensorIso T a b)
      (schemeULiftModuleTensorIso_whiskerRight T) (schemeULiftModuleTensorIso_whiskerLeft T) f M
  have hr : (e.functor.mapHomologicalComplex c).map (𝟙 K' ⊗ₘ g) ≫
        (zariskiULiftTotalIso T K' M').hom =
      (zariskiULiftTotalIso T K' M).hom ≫
        HomologicalComplex.mapBifunctorMap (𝟙 _) ((e.functor.mapHomologicalComplex c).map g) G c :=
    Stacks.CochainComplex.KFlatBifunctor.transportComplexIso_naturality_right
      (curriedTensor _) G e.functor e.functor e.functor
      (fun a b => schemeULiftModuleTensorIso T a b)
      (schemeULiftModuleTensorIso_whiskerRight T) (schemeULiftModuleTensorIso_whiskerLeft T) K' g
  rw [hsrc, Functor.map_comp, Category.assoc, hr, ← Category.assoc, hl, Category.assoc, htgt]

/-- The derived tensor product of the universe lifts of two flat-term K-flat complexes is the
universe lift of their total tensor product. -/
def zariskiULiftTensorObjIso
    (K M : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) ℤ)
    (hK : K.IsKFlat)
    (hKf : ∀ n, _root_.Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (K.X n))
    (hM : M.IsKFlat)
    (hMf : ∀ n, _root_.Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (M.X n)) :
    letI := Stacks.AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal (schemeULift T)
    (DerivedCategory.Q.obj (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) ⊗
        DerivedCategory.Q.obj (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj M) : DerivedCategory (schemeULift T).Modules) ≅
      DerivedCategory.Q.obj (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (K ⊗ M)) :=
  letI : HasDerivedCategory.{u + 1}
      (Stacks.DerivedTensor.RingedSite.Modules (schemeULift T).sheaf) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift T)
  letI : ∀ (K L : CochainComplex
        (Stacks.DerivedTensor.RingedSite.Modules (schemeULift T).sheaf) ℤ),
      HomologicalComplex.HasMapBifunctor K L
        (Stacks.SheafOfModules.Tensor.sheafTensor (schemeULift T).sheaf) (ComplexShape.up ℤ) :=
    fun K L => Stacks.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor (schemeULift T).sheaf K L
  (Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct (schemeULift T).sheaf).comparison
      (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)
      ((Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor (schemeULift T).sheaf _).2
        (kFlatComplex_schemeULiftModuleEquiv K hK hKf))
      ((Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor (schemeULift T).sheaf _).2
        (kFlatComplex_schemeULiftModuleEquiv M hM hMf)) ≪≫
    DerivedCategory.Q.mapIso (zariskiULiftTotalIso T K M).symm

/-- The defining formula of `zariskiULiftTensorObjIso`. -/
theorem zariskiULiftTensorObjIso_hom
    (K M : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) ℤ)
    (hK : K.IsKFlat)
    (hKf : ∀ n, _root_.Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (K.X n))
    (hM : M.IsKFlat)
    (hMf : ∀ n, _root_.Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (M.X n)) :
    letI : HasDerivedCategory.{u + 1}
        (Stacks.DerivedTensor.RingedSite.Modules (schemeULift T).sheaf) :=
      Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift T)
    letI : ∀ (K L : CochainComplex
          (Stacks.DerivedTensor.RingedSite.Modules (schemeULift T).sheaf) ℤ),
        HomologicalComplex.HasMapBifunctor K L
          (Stacks.SheafOfModules.Tensor.sheafTensor (schemeULift T).sheaf) (ComplexShape.up ℤ) :=
      fun K L => Stacks.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor (schemeULift T).sheaf K L
    (zariskiULiftTensorObjIso T K M hK hKf hM hMf).hom =
      ((Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct (schemeULift T).sheaf).comparison
          (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
          (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)
          ((Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor (schemeULift T).sheaf _).2
            (kFlatComplex_schemeULiftModuleEquiv K hK hKf))
          ((Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor (schemeULift T).sheaf _).2
            (kFlatComplex_schemeULiftModuleEquiv M hM hMf))).hom ≫
        DerivedCategory.Q.map (zariskiULiftTotalIso T K M).inv := by
  rfl

/-- `zariskiULiftTensorObjIso` is natural in both complexes. -/
theorem zariskiULiftTensorObjIso_naturality
    {K K' M M' : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) ℤ}
    (hK : K.IsKFlat)
    (hKf : ∀ n, _root_.Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (K.X n))
    (hK' : K'.IsKFlat)
    (hKf' : ∀ n, _root_.Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (K'.X n))
    (hM : M.IsKFlat)
    (hMf : ∀ n, _root_.Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (M.X n))
    (hM' : M'.IsKFlat)
    (hMf' : ∀ n, _root_.Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (M'.X n))
    (f : K ⟶ K') (g : M ⟶ M') :
    letI := Stacks.AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal (schemeULift T)
    (DerivedCategory.Q.map (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex
          (ComplexShape.up ℤ)).map f) ⊗ₘ
        DerivedCategory.Q.map (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex
          (ComplexShape.up ℤ)).map g)) ≫
      (zariskiULiftTensorObjIso T K' M' hK' hKf' hM' hMf').hom =
    (zariskiULiftTensorObjIso T K M hK hKf hM hMf).hom ≫
      DerivedCategory.Q.map (((schemeULiftModuleEquiv T).functor.mapHomologicalComplex
        (ComplexShape.up ℤ)).map (f ⊗ₘ g)) := by
  letI := Stacks.AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal (schemeULift T)
  letI : HasDerivedCategory.{u + 1}
      (Stacks.DerivedTensor.RingedSite.Modules (schemeULift T).sheaf) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift T)
  letI : ∀ (K L : CochainComplex
        (Stacks.DerivedTensor.RingedSite.Modules (schemeULift T).sheaf) ℤ),
      HomologicalComplex.HasMapBifunctor K L
        (Stacks.SheafOfModules.Tensor.sheafTensor (schemeULift T).sheaf) (ComplexShape.up ℤ) :=
    fun K L => Stacks.SheafOfModules.Tensor.hasMapBifunctor_sheafTensor (schemeULift T).sheaf K L
  let eC := (schemeULiftModuleEquiv T).functor.mapHomologicalComplex (ComplexShape.up ℤ)
  letI : (Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
      (schemeULift T).sheaf).Additive :=
    Stacks.SheafOfModules.Tensor.sheafTensor_additive (schemeULift T).sheaf
  letI : ∀ N, ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
      (schemeULift T).sheaf).obj N).Additive :=
    fun N => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive (schemeULift T).sheaf N
  have hbif := (Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
      (schemeULift T).sheaf).comparison_naturality (eC.map f) (eC.map g)
    ((Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor (schemeULift T).sheaf _).2
      (kFlatComplex_schemeULiftModuleEquiv K hK hKf))
    ((Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor (schemeULift T).sheaf _).2
      (kFlatComplex_schemeULiftModuleEquiv K' hK' hKf'))
    ((Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor (schemeULift T).sheaf _).2
      (kFlatComplex_schemeULiftModuleEquiv M hM hMf))
    ((Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor (schemeULift T).sheaf _).2
      (kFlatComplex_schemeULiftModuleEquiv M' hM' hMf'))
  have htot := zariskiULiftTotalIso_naturality T f g
  have hinv : HomologicalComplex.mapBifunctorMap (eC.map f) (eC.map g)
          (Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
            (schemeULift T).sheaf) (ComplexShape.up ℤ) ≫ (zariskiULiftTotalIso T K' M').inv =
        (zariskiULiftTotalIso T K M).inv ≫ eC.map (f ⊗ₘ g) := by
    rw [Iso.comp_inv_eq, Category.assoc, htot, Iso.inv_hom_id_assoc]
  rw [zariskiULiftTensorObjIso_hom, zariskiULiftTensorObjIso_hom]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun z => z ≫ DerivedCategory.Q.map (zariskiULiftTotalIso T K' M').inv)
    ((Category.assoc _ _ _).trans hbif)).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (fun z => _ ≫ z) ?_
  refine (DerivedCategory.Q.map_comp _ _).symm.trans
    (Eq.trans (congrArg DerivedCategory.Q.map hinv) (DerivedCategory.Q.map_comp _ _))

end HodgeAtoms.SchemeEtaleZariski

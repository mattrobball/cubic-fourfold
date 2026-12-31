module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Hom
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_tensor_kflat_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions.exists.child1.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.bounded_above_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure.api
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import StacksFrontier.Homology.TensorComplex.Monoidal

import StacksFrontier.CategoryTheory.Sites.DerivedTensorModuleSheaf.TopDegree
import TauCeti.Algebra.Homology.Monoidal.KFlat.Shift
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import StacksFrontier.Algebra.Homology.TotalSingleRowNaturality
public section

namespace HodgeAtoms

open CategoryTheory MonoidalCategory Limits
open TauCeti.SheafOfModules (ringCatSheaf)

universe u w

open Stacks.CochainComplex.KFlatBifunctor

/-- A bifunctor right exact in the first variable computes top cohomology
termwise when the second input is concentrated in degree zero. -/
theorem topHomology_singleRight {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Abelian A] [Abelian B] [Abelian D] (T : A ⥤ B ⥤ D) [T.Additive]
    [∀ X, (T.obj X).Additive]
    [∀ (K : CochainComplex A ℤ) (L : CochainComplex B ℤ),
      HomologicalComplex.HasMapBifunctor K L T (ComplexShape.up ℤ)]
    [∀ N, PreservesFiniteColimits (T.flip.obj N)]
    (K : CochainComplex A ℤ) (n : ℤ) [K.IsStrictlyLE n] :
    Nonempty (CochainComplex.singleFunctor B 0 ⋙ T.map₂CochainComplex.obj K ⋙
      HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n ≅ T.obj (K.homology n)) := by
  let e : CochainComplex.singleFunctor B 0 ⋙ T.map₂CochainComplex.obj K ≅ rowFunctor T K :=
    NatIso.ofComponents (totalSingleIso T K)
      (fun {_ _} g => totalSingleIso_hom_naturality_right T K g)
  exact ⟨Functor.isoWhiskerRight e (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n) ≪≫
    rowHomologyIsoOpcycles T K n ≪≫
    T.mapIso (K.isoHomologyι n (n + 1) (by simp)
      ((K.isZero_of_isStrictlyLE n (n + 1) (by omega)).eq_of_tgt _ _)).symm⟩

/-- Top cohomology of derived tensor with a module, naturally in the module. -/
theorem derivedTensor_top_single
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (E : DerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))) (n : ℤ) [E.IsLE n] :
    letI := derived_monoidal_structure R
    Nonempty ((tensorLeft E).CommShift ℤ) ∧
    (∀ X, ((tensorLeft E).obj ((DerivedCategory.singleFunctor _ 0).obj X)).IsLE n) ∧
    Nonempty (DerivedCategory.singleFunctor _ 0 ⋙ tensorLeft E ⋙
      DerivedCategory.homologyFunctor _ n ≅ tensorLeft ((DerivedCategory.homologyFunctor _ n).obj E)) := by
  let := derived_monoidal_structure R
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let Q := DerivedCategory.Q (C := A)
  let H := DerivedCategory.homologyFunctor A n
  let T := curriedTensor A
  let K := Q.objPreimage E
  let eK := Q.objObjPreimageIso E
  have : K.IsLE n := (DerivedCategory.isLE_Q_obj_iff K n).1
    (DerivedCategory.TStructure.t.isLE_of_iso eK.symm n)
  obtain ⟨P, p, hBound, hFlat, -, hp⟩ :=
    boundedAboveFlatResolution R (K.truncLE n) n
      (fun i hi => (K.truncLE n).isZero_of_isStrictlyLE n i hi)
  have : P.IsKFlat := FlatKResolution.bounded_above_flat R P n hBound hFlat
  have : P.IsStrictlyLE n := (CochainComplex.isStrictlyLE_iff _ _).2 hBound
  let eP : Q.obj P ≅ E := asIso (Q.map p) ≪≫ asIso (Q.map (K.ιTruncLE n)) ≪≫ eK
  let m : tensorLeft E ≅ P.kFlatTensor :=
    (curriedTensor _).mapIso eP.symm ≪≫ (derivedTensorKFlatModel R P hFlat).some
  let : ∀ N, PreservesFiniteColimits (T.flip.obj N) := fun N =>
    inferInstanceAs (PreservesFiniteColimits (tensorRight N))
  let S := CochainComplex.singleFunctor A 0
  let e : DerivedCategory.singleFunctor A 0 ⋙ tensorLeft E ≅
      S ⋙ T.map₂CochainComplex.obj P ⋙ Q :=
    Functor.isoWhiskerRight (DerivedCategory.singleFunctorIsoCompQ A 0) (tensorLeft E) ≪≫
      Functor.isoWhiskerLeft S (Functor.isoWhiskerLeft Q m ≪≫ P.kFlatTensorModelIso)
  refine ⟨⟨Functor.CommShift.ofIso m.symm ℤ⟩, ?_, ?_⟩
  · intro X
    have hz : (S.obj X).IsStrictlyLE 0 := by
      apply (CochainComplex.isStrictlyLE_iff _ _).2
      exact fun i hi => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 X i (by omega)
    have ht : CochainComplex.IsStrictlyLE (HomologicalComplex.tensorObj P (S.obj X)) n := by
      simpa only [add_zero] using Stacks.TotalTensorComplex.tensor_isStrictlyLE P (S.obj X) n 0
    have hb : (Q.obj (HomologicalComplex.tensorObj P (S.obj X))).IsLE n :=
      (DerivedCategory.isLE_Q_obj_iff _ _).2 (by infer_instance)
    have hb' : DerivedCategory.TStructure.t.IsLE ((S ⋙ T.map₂CochainComplex.obj P ⋙ Q).obj X) n := hb
    exact DerivedCategory.TStructure.t.isLE_of_iso (e.app X).symm n
  obtain ⟨u⟩ := topHomology_singleRight T P n
  exact ⟨Functor.isoWhiskerRight e H ≪≫
    Functor.isoWhiskerLeft (S ⋙ T.map₂CochainComplex.obj P)
      (DerivedCategory.homologyFunctorFactors A n) ≪≫ u ≪≫
    T.mapIso (((DerivedCategory.homologyFunctorFactors A n).app P).symm ≪≫ H.mapIso eP)⟩

end HodgeAtoms

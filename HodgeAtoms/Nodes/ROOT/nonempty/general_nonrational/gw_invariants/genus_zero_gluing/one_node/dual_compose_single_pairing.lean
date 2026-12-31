module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.ringedSiteDerivedSingleDual_isIso.api

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "S[" X "]" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0

/-- The tensor product of two flat sheaves of modules on the small étale site of a stack is
flat. -/
theorem flat_tensor_of_flat {Y : StackInGroupoids.{0}} {M N : DifferentialStackModules Y}
    (hM : Flat.{1} Ret[Y] M) (hN : Flat.{1} Ret[Y] N) : Flat.{1} Ret[Y] (M ⊗ N) := by
  haveI : Limits.PreservesFiniteLimits (tensorLeft M) := ((exactFunctor_iff _).mp hM).1
  haveI : Limits.PreservesFiniteColimits (tensorLeft M) := ((exactFunctor_iff _).mp hM).2
  haveI : Limits.PreservesFiniteLimits (tensorLeft N) := ((exactFunctor_iff _).mp hN).1
  haveI : Limits.PreservesFiniteColimits (tensorLeft N) := ((exactFunctor_iff _).mp hN).2
  change exactFunctor _ _ (tensorLeft (M ⊗ N))
  apply (exactFunctor _ _).prop_of_iso (MonoidalCategory.tensorLeftTensor M N).symm
  exact (exactFunctor_iff _).mpr ⟨inferInstance, inferInstance⟩

set_option synthInstance.maxSize 512 in
/-- The coevaluation for the pairing of a finite locally free sheaf `T` with its dual, in the
derived category: the unit comparison, the single complex of the abelian coevaluation, and
the inverse tensor comparison. -/
noncomputable def singleDualCoevaluation {Y : StackInGroupoids.{0}}
    (T : DifferentialStackModules Y)
    (hT : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf Ret[Y]) T)
    (hTf : Flat.{1} Ret[Y] T)
    (hDf : Flat.{1} Ret[Y] ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) :
    letI := derivedSheafMonoidalClosedData Ret[Y]
    𝟙_ D[Y] ⟶ ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) ⊗ ((S[Y]).obj T) :=
  letI : MonoidalClosed D[Y] := derivedSheafMonoidalClosedData Ret[Y]
  haveI : Limits.HasPullbacks (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  haveI : T.IsLocallyFree := hT.1
  haveI : T.IsFinitePresentation := hT.2
  haveI : IsIso ((TauCeti.dualTensorIhom T).app T) := inferInstance
  (ringedSiteDerivedTensorUnitIso Ret[Y]).hom ≫
    (S[Y]).map (@ExactPairing.coevaluation _ _ _
      ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T
      TauCeti.exactPairingOfIsIsoDualTensorIhom) ≫
    (ringedSiteDerivedSingleTensorIso Ret[Y] ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T
      0 hDf hTf).inv

set_option synthInstance.maxSize 512 in
/-- The evaluation for the pairing of a finite locally free sheaf `T` with its dual, in the
derived category: the tensor comparison, the single complex of the abelian evaluation, and
the inverse unit comparison. -/
noncomputable def singleDualEvaluation {Y : StackInGroupoids.{0}}
    (T : DifferentialStackModules Y)
    (hT : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf Ret[Y]) T)
    (hTf : Flat.{1} Ret[Y] T)
    (hDf : Flat.{1} Ret[Y] ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) :
    letI := derivedSheafMonoidalClosedData Ret[Y]
    ((S[Y]).obj T) ⊗ ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) ⟶ 𝟙_ D[Y] :=
  letI : MonoidalClosed D[Y] := derivedSheafMonoidalClosedData Ret[Y]
  haveI : Limits.HasPullbacks (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  haveI : T.IsLocallyFree := hT.1
  haveI : T.IsFinitePresentation := hT.2
  haveI : IsIso ((TauCeti.dualTensorIhom T).app T) := inferInstance
  (ringedSiteDerivedSingleTensorIso Ret[Y] T ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))
      0 hTf hDf).hom ≫
    (S[Y]).map (@ExactPairing.evaluation _ _ _
      ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T
      TauCeti.exactPairingOfIsIsoDualTensorIhom) ≫
    (ringedSiteDerivedTensorUnitIso Ret[Y]).inv

set_option synthInstance.maxSize 512 in
/-- The first triangle identity for the pairing of a finite locally free sheaf with its
dual, in the derived category. -/
theorem singleDual_coevaluation_evaluation {Y : StackInGroupoids.{0}}
    (T : DifferentialStackModules Y)
    (hT : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf Ret[Y]) T)
    (hTf : Flat.{1} Ret[Y] T)
    (hDf : Flat.{1} Ret[Y] ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) :
    letI := derivedSheafMonoidalClosedData Ret[Y]
    ((S[Y]).obj T) ◁ (singleDualCoevaluation T hT hTf hDf) ≫
      (α_ ((S[Y]).obj T) ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y))))
        ((S[Y]).obj T)).inv ≫
      (singleDualEvaluation T hT hTf hDf) ▷ ((S[Y]).obj T) =
    (ρ_ ((S[Y]).obj T)).hom ≫ (λ_ ((S[Y]).obj T)).inv := by
  letI : MonoidalClosed D[Y] := derivedSheafMonoidalClosedData Ret[Y]
  haveI : Limits.HasPullbacks (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  haveI : T.IsLocallyFree := hT.1
  haveI : T.IsFinitePresentation := hT.2
  haveI : IsIso ((TauCeti.dualTensorIhom T).app T) := inferInstance
  have hO : Flat.{1} Ret[Y] (𝟙_ (DifferentialStackModules Y)) := by
    change exactFunctor (DifferentialStackModules Y) (DifferentialStackModules Y)
      (tensorUnitLeft (DifferentialStackModules Y))
    apply (exactFunctor (DifferentialStackModules Y) (DifferentialStackModules Y)).prop_of_iso
      (MonoidalCategory.leftUnitorNatIso (DifferentialStackModules Y)).symm
    exact (CategoryTheory.exactFunctor_iff (C := DifferentialStackModules Y)
      (D := DifferentialStackModules Y) (𝟭 (DifferentialStackModules Y))).2
      ⟨by infer_instance, by infer_instance⟩
  have hTfDf : Flat.{1} Ret[Y] (T ⊗ (ihom T).obj (𝟙_ (DifferentialStackModules Y))) :=
    flat_tensor_of_flat hTf hDf
  have hTdTf : Flat.{1} Ret[Y] (((ihom T).obj (𝟙_ (DifferentialStackModules Y))) ⊗ T) :=
    flat_tensor_of_flat hDf hTf
  let p : ExactPairing ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom
  haveI : ExactPairing ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T := p
  have hAC1 := ringedSiteDerivedSingleTensorIso_assoc_coherence Ret[Y] hTf hDf hTf hTfDf hTdTf
  have key1 : (𝟙 ((S[Y]).obj T) ⊗ₘ
        (ringedSiteDerivedSingleTensorIso Ret[Y] ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T
          0 hDf hTf).inv) ≫
      (α_ ((S[Y]).obj T) ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y))))
        ((S[Y]).obj T)).inv ≫
      ((ringedSiteDerivedSingleTensorIso Ret[Y] T ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))
          0 hTf hDf).hom ⊗ₘ 𝟙 ((S[Y]).obj T)) =
    (ringedSiteDerivedSingleTensorIso Ret[Y] T
        (((ihom T).obj (𝟙_ (DifferentialStackModules Y))) ⊗ T) 0 hTf hTdTf).hom ≫
      (S[Y]).map (α_ T ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T).inv ≫
      (ringedSiteDerivedSingleTensorIso Ret[Y]
        (T ⊗ ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) T 0 hTfDf hTf).inv := by
    have hpost : ((𝟙 ((S[Y]).obj T) ⊗ₘ
          (ringedSiteDerivedSingleTensorIso Ret[Y] ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T
            0 hDf hTf).inv) ≫
        (α_ ((S[Y]).obj T) ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y))))
          ((S[Y]).obj T)).inv ≫
        ((ringedSiteDerivedSingleTensorIso Ret[Y] T ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))
            0 hTf hDf).hom ⊗ₘ 𝟙 ((S[Y]).obj T))) ≫
        ((ringedSiteDerivedSingleTensorIso Ret[Y]
          (T ⊗ ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) T 0 hTfDf hTf).hom ≫
        (S[Y]).map (α_ T ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T).hom) =
      ((ringedSiteDerivedSingleTensorIso Ret[Y] T
          (((ihom T).obj (𝟙_ (DifferentialStackModules Y))) ⊗ T) 0 hTf hTdTf).hom ≫
        (S[Y]).map (α_ T ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T).inv ≫
        (ringedSiteDerivedSingleTensorIso Ret[Y]
          (T ⊗ ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) T 0 hTfDf hTf).inv) ≫
        ((ringedSiteDerivedSingleTensorIso Ret[Y]
          (T ⊗ ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) T 0 hTfDf hTf).hom ≫
        (S[Y]).map (α_ T ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T).hom) := by
      simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Iso.hom_inv_id,
        Functor.map_id, Category.comp_id, Category.id_comp]
      rw [hAC1]
      simp [Category.assoc, ← MonoidalCategory.tensorHom_comp_tensorHom]
    exact (cancel_mono _).mp hpost
  have hnatε : (ringedSiteDerivedSingleTensorIso Ret[Y]
        (T ⊗ ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) T 0 hTfDf hTf).inv ≫
      ((S[Y]).map (@ExactPairing.evaluation _ _ _ ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T p) ⊗ₘ
        𝟙 ((S[Y]).obj T)) =
    (S[Y]).map ((@ExactPairing.evaluation _ _ _ ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T p) ⊗ₘ
        (𝟙 T)) ≫
      (ringedSiteDerivedSingleTensorIso Ret[Y] (𝟙_ (DifferentialStackModules Y)) T 0 hO hTf).inv := by
    apply (cancel_epi (ringedSiteDerivedSingleTensorIso Ret[Y]
      (T ⊗ ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) T 0 hTfDf hTf).hom).mp
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id]
    rw [← Category.assoc, ← ringedSiteDerivedSingleTensorIso_naturality Ret[Y] 0
      (@ExactPairing.evaluation _ _ _ ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T p) (𝟙 T)
      hTfDf hTf hO hTf]
    simp [Category.assoc]
  have hUC_R := ringedSiteDerivedSingleTensorIso_rightUnitor_coherence Ret[Y] hTf hO
  have hUC_L := ringedSiteDerivedSingleTensorIso_leftUnitor_coherence Ret[Y] hTf hO
  have hlam : (S[Y]).map (λ_ T).inv ≫
      (ringedSiteDerivedSingleTensorIso Ret[Y]
        (𝟙_ (DifferentialStackModules Y)) T 0 hO hTf).inv =
    (λ_ ((S[Y]).obj T)).inv ≫
      ((ringedSiteDerivedTensorUnitIso Ret[Y]).hom ⊗ₘ 𝟙 ((S[Y]).obj T)) := by
    apply (cancel_epi (λ_ ((S[Y]).obj T)).hom).mp
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id]
    rw [← hUC_L]
    simp [Category.assoc, ← Functor.map_comp]
  show ((S[Y]).obj T) ◁ ((ringedSiteDerivedTensorUnitIso Ret[Y]).hom ≫
      (S[Y]).map (@ExactPairing.coevaluation _ _ _
        ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T p) ≫
      (ringedSiteDerivedSingleTensorIso Ret[Y] ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T
        0 hDf hTf).inv) ≫
    (α_ ((S[Y]).obj T) ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y))))
      ((S[Y]).obj T)).inv ≫
    (((ringedSiteDerivedSingleTensorIso Ret[Y] T ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))
        0 hTf hDf).hom ≫
      (S[Y]).map (@ExactPairing.evaluation _ _ _
        ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T p) ≫
      (ringedSiteDerivedTensorUnitIso Ret[Y]).inv) ▷ ((S[Y]).obj T)) =
    (ρ_ ((S[Y]).obj T)).hom ≫ (λ_ ((S[Y]).obj T)).inv
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
    Category.assoc]
  simp only [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom]
  slice_lhs 3 5 => rw [key1]
  slice_lhs 2 3 =>
    rw [← (S[Y]).map_id T,
      ringedSiteDerivedSingleTensorIso_naturality Ret[Y] 0 (𝟙 T)
        (@ExactPairing.coevaluation _ _ _ ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T p)
        hTf hO hTf hTdTf]
  slice_lhs 5 6 => rw [hnatε]
  simp only [Category.assoc]
  slice_lhs 3 5 => rw [← Functor.map_comp, ← Functor.map_comp]
  rw [show ((𝟙 T) ⊗ₘ (@ExactPairing.coevaluation _ _ _
        ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T p)) ≫
        (α_ T ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T).inv ≫
        ((@ExactPairing.evaluation _ _ _ ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T p) ⊗ₘ
          (𝟙 T)) =
      (ρ_ T).hom ≫ (λ_ T).inv from by
        simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
        exact @ExactPairing.coevaluation_evaluation _ _ _ ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T p]
  rw [Functor.map_comp]
  simp only [Category.assoc]
  slice_lhs 1 3 => rw [hUC_R]
  simp only [Category.assoc]
  slice_lhs 2 3 => rw [hlam]
  simp only [Category.assoc]
  slice_lhs 3 4 => simp [← MonoidalCategory.tensorHom_comp_tensorHom]
  simp

set_option synthInstance.maxSize 512 in
/-- The second triangle identity for the pairing of a finite locally free sheaf with its
dual, in the derived category. -/
theorem singleDual_evaluation_coevaluation {Y : StackInGroupoids.{0}}
    (T : DifferentialStackModules Y)
    (hT : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf Ret[Y]) T)
    (hTf : Flat.{1} Ret[Y] T)
    (hDf : Flat.{1} Ret[Y] ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) :
    letI := derivedSheafMonoidalClosedData Ret[Y]
    (singleDualCoevaluation T hT hTf hDf) ▷
        ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) ≫
      (α_ ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) ((S[Y]).obj T)
        ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y))))).hom ≫
      ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) ◁
        (singleDualEvaluation T hT hTf hDf) =
    (λ_ ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y))))).hom ≫
      (ρ_ ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y))))).inv := by
  letI : MonoidalClosed D[Y] := derivedSheafMonoidalClosedData Ret[Y]
  haveI : Limits.HasPullbacks (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  haveI : T.IsLocallyFree := hT.1
  haveI : T.IsFinitePresentation := hT.2
  haveI : IsIso ((TauCeti.dualTensorIhom T).app T) := inferInstance
  have hO : Flat.{1} Ret[Y] (𝟙_ (DifferentialStackModules Y)) := by
    change exactFunctor (DifferentialStackModules Y) (DifferentialStackModules Y)
      (tensorUnitLeft (DifferentialStackModules Y))
    apply (exactFunctor (DifferentialStackModules Y) (DifferentialStackModules Y)).prop_of_iso
      (MonoidalCategory.leftUnitorNatIso (DifferentialStackModules Y)).symm
    exact (CategoryTheory.exactFunctor_iff (C := DifferentialStackModules Y)
      (D := DifferentialStackModules Y) (𝟭 (DifferentialStackModules Y))).2
      ⟨by infer_instance, by infer_instance⟩
  have hTfDf : Flat.{1} Ret[Y] (T ⊗ (ihom T).obj (𝟙_ (DifferentialStackModules Y))) :=
    flat_tensor_of_flat hTf hDf
  have hTdTf : Flat.{1} Ret[Y] (((ihom T).obj (𝟙_ (DifferentialStackModules Y))) ⊗ T) :=
    flat_tensor_of_flat hDf hTf
  let p : ExactPairing ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom
  haveI : ExactPairing ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T := p
  have hAC2 := ringedSiteDerivedSingleTensorIso_assoc_coherence Ret[Y] hDf hTf hDf hTdTf hTfDf
  have key2 : ((ringedSiteDerivedSingleTensorIso Ret[Y] ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T
          0 hDf hTf).inv ⊗ₘ 𝟙 ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y))))) ≫
      (α_ ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) ((S[Y]).obj T)
        ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y))))).hom ≫
      (𝟙 ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) ⊗ₘ
        (ringedSiteDerivedSingleTensorIso Ret[Y] T ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))
          0 hTf hDf).hom) =
    (ringedSiteDerivedSingleTensorIso Ret[Y]
        (((ihom T).obj (𝟙_ (DifferentialStackModules Y))) ⊗ T)
        ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) 0 hTdTf hDf).hom ≫
      (S[Y]).map (α_ ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T
        ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))).hom ≫
      (ringedSiteDerivedSingleTensorIso Ret[Y] ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))
        (T ⊗ ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) 0 hDf hTfDf).inv := by
    have hpost : (((ringedSiteDerivedSingleTensorIso Ret[Y] ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T
            0 hDf hTf).inv ⊗ₘ 𝟙 ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y))))) ≫
        (α_ ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) ((S[Y]).obj T)
          ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y))))).hom ≫
        (𝟙 ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) ⊗ₘ
          (ringedSiteDerivedSingleTensorIso Ret[Y] T ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))
            0 hTf hDf).hom)) ≫
        (ringedSiteDerivedSingleTensorIso Ret[Y] ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))
          (T ⊗ ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) 0 hDf hTfDf).hom =
      ((ringedSiteDerivedSingleTensorIso Ret[Y]
          (((ihom T).obj (𝟙_ (DifferentialStackModules Y))) ⊗ T)
          ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) 0 hTdTf hDf).hom ≫
        (S[Y]).map (α_ ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T
          ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))).hom ≫
        (ringedSiteDerivedSingleTensorIso Ret[Y] ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))
          (T ⊗ ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) 0 hDf hTfDf).inv) ≫
        (ringedSiteDerivedSingleTensorIso Ret[Y] ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))
          (T ⊗ ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) 0 hDf hTfDf).hom := by
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← hAC2]
      simp [Category.assoc, ← MonoidalCategory.tensorHom_comp_tensorHom]
    exact (cancel_mono _).mp hpost
  have hnatε2 : (ringedSiteDerivedSingleTensorIso Ret[Y] ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))
        (T ⊗ ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) 0 hDf hTfDf).inv ≫
      (𝟙 ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) ⊗ₘ
        (S[Y]).map (@ExactPairing.evaluation _ _ _ ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T p)) =
    (S[Y]).map ((𝟙 ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) ⊗ₘ
        (@ExactPairing.evaluation _ _ _ ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T p)) ≫
      (ringedSiteDerivedSingleTensorIso Ret[Y] ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))
        (𝟙_ (DifferentialStackModules Y)) 0 hDf hO).inv := by
    apply (cancel_epi (ringedSiteDerivedSingleTensorIso Ret[Y] ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))
      (T ⊗ ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) 0 hDf hTfDf).hom).mp
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id]
    rw [← Category.assoc, ← ringedSiteDerivedSingleTensorIso_naturality Ret[Y] 0
      (𝟙 ((ihom T).obj (𝟙_ (DifferentialStackModules Y))))
      (@ExactPairing.evaluation _ _ _ ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T p)
      hDf hTfDf hDf hO]
    simp [Category.assoc]
  have hUC_Ld := ringedSiteDerivedSingleTensorIso_leftUnitor_coherence Ret[Y] hDf hO
  have hUC_Rd := ringedSiteDerivedSingleTensorIso_rightUnitor_coherence Ret[Y] hDf hO
  have hρ : (S[Y]).map (ρ_ ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))).inv ≫
      (ringedSiteDerivedSingleTensorIso Ret[Y] ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))
        (𝟙_ (DifferentialStackModules Y)) 0 hDf hO).inv =
    (ρ_ ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y))))).inv ≫
      (𝟙 ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) ⊗ₘ
        (ringedSiteDerivedTensorUnitIso Ret[Y]).hom) := by
    apply (cancel_epi (ρ_ ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y))))).hom).mp
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id]
    rw [← hUC_Rd]
    simp [Category.assoc, ← Functor.map_comp]
  show ((ringedSiteDerivedTensorUnitIso Ret[Y]).hom ≫
      (S[Y]).map (@ExactPairing.coevaluation _ _ _
        ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T p) ≫
      (ringedSiteDerivedSingleTensorIso Ret[Y] ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T
        0 hDf hTf).inv) ▷ ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) ≫
    (α_ ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) ((S[Y]).obj T)
      ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y))))).hom ≫
    ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) ◁
      ((ringedSiteDerivedSingleTensorIso Ret[Y] T ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))
          0 hTf hDf).hom ≫
        (S[Y]).map (@ExactPairing.evaluation _ _ _
          ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T p) ≫
        (ringedSiteDerivedTensorUnitIso Ret[Y]).inv) =
    (λ_ ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y))))).hom ≫
      (ρ_ ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y))))).inv
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
    Category.assoc]
  simp only [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom]
  slice_lhs 3 5 => rw [key2]
  slice_lhs 2 3 =>
    rw [← (S[Y]).map_id ((ihom T).obj (𝟙_ (DifferentialStackModules Y))),
      ringedSiteDerivedSingleTensorIso_naturality Ret[Y] 0
        (@ExactPairing.coevaluation _ _ _ ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T p)
        (𝟙 ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) hO hDf hTdTf hDf]
  slice_lhs 5 6 => rw [hnatε2]
  simp only [Category.assoc]
  slice_lhs 3 5 => rw [← Functor.map_comp, ← Functor.map_comp]
  rw [show ((@ExactPairing.coevaluation _ _ _
        ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T p) ⊗ₘ
        (𝟙 ((ihom T).obj (𝟙_ (DifferentialStackModules Y))))) ≫
        (α_ ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T
          ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))).hom ≫
        ((𝟙 ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) ⊗ₘ
          (@ExactPairing.evaluation _ _ _ ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T p)) =
      (λ_ ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))).hom ≫
        (ρ_ ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))).inv from by
      simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
      exact @ExactPairing.evaluation_coevaluation _ _ _
        ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) T p]
  rw [Functor.map_comp]
  simp only [Category.assoc]
  slice_lhs 1 3 => rw [hUC_Ld]
  simp only [Category.assoc]
  slice_lhs 2 3 => rw [hρ]
  simp only [Category.assoc]
  slice_lhs 3 4 => simp [← MonoidalCategory.tensorHom_comp_tensorHom]
  simp

set_option synthInstance.maxSize 512 in
/-- For a finite locally free sheaf `T` over a Deligne--Mumford stack, the single complex of
its dual sheaf is an exact pairing with the single complex of `T` in the derived category. -/
noncomputable def exactPairing_singleDual_of_isFiniteLocallyFree {Y : StackInGroupoids.{0}}
    (T : DifferentialStackModules Y)
    (hT : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf Ret[Y]) T)
    (hTf : Flat.{1} Ret[Y] T)
    (hDf : Flat.{1} Ret[Y] ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) :
    letI := derivedSheafMonoidalClosedData Ret[Y]
    ExactPairing ((S[Y]).obj ((ihom T).obj (𝟙_ (DifferentialStackModules Y))))
      ((S[Y]).obj T) :=
  letI : MonoidalClosed D[Y] := derivedSheafMonoidalClosedData Ret[Y]
  { coevaluation' := singleDualCoevaluation T hT hTf hDf
    evaluation' := singleDualEvaluation T hT hTf hDf
    coevaluation_evaluation' := singleDual_coevaluation_evaluation T hT hTf hDf
    evaluation_coevaluation' := singleDual_evaluation_coevaluation T hT hTf hDf }

end HodgeAtoms.Stack

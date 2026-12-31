module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual.api
import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
import TauCeti.CategoryTheory.Monoidal.Preadditive

public noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

/-- The signed termwise evaluation gives a chain map from the tensor product of any cochain
complex and its signed dual to the unit complex. On the `(i, -i)` summand the component is
`(-1)^i` times the canonical internal-Hom evaluation `K.X i ⊗ [(K.X i) → O] → O`, namely
`CategoryTheory.ihom.ev (K.X i)` at `𝟙_ A`, in that tensor order. -/
@[blueprint "bounded_cochain_dual_evaluation_map"]
theorem boundedCochainDual_evaluationMap
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    let D := (sheafCochainDual R).obj (op K)
    let I := HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)
    let unit₀ := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ A)
    let dual := (MonoidalClosed.internalHom.flip).obj (𝟙_ A)
    let dIso : ∀ i, D.X (-i) ≅ dual.obj (op (K.X i)) := fun i ↦
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i) ≪≫
        (dual.mapIso (eqToIso (congrArg K.X (Int.neg_neg i))).op).symm
    ∃ (eval : HomologicalComplex.tensorObj K D ⟶ I),
      ∀ i,
        ιTensorObj K D i (-i) 0 (add_neg_cancel i) ≫ eval.f 0 ≫ unit₀.hom =
          ((-1 : ℤ) ^ i.natAbs) •
            ((𝟙 (K.X i) ⊗ₘ (dIso i).hom) ≫
            (CategoryTheory.ihom.ev (K.X i)).app (𝟙_ A)) := by
  intro A D I unit₀ dual dIso
  let e (i : ℤ) : K.X i ⊗ D.X (-i) ⟶ 𝟙_ A :=
    ((-1 : ℤ) ^ i.natAbs) •
      ((𝟙 (K.X i) ⊗ₘ (dIso i).hom) ≫ (ihom.ev (K.X i)).app (𝟙_ A))
  let g (i j : ℤ) (h : i + j = 0) : K.X i ⊗ D.X j ⟶ 𝟙_ A :=
    (K.X i ◁ eqToHom (congrArg D.X (show j = -i by omega))) ≫ e i
  let f : (tensorObj K D).X 0 ⟶ 𝟙_ A :=
    mapBifunctorDesc (K₁ := K) (K₂ := D) (F := curriedTensor A)
      (c := ComplexShape.up ℤ) (j := 0) g
  have hf (i : ℤ) : ιTensorObj K D i (-i) 0 (add_neg_cancel i) ≫ f = e i := by
    dsimp only [ιTensorObj, f]
    rw [ι_mapBifunctorDesc]
    simp [g]
  have hd : (tensorObj K D).d (-1) 0 ≫ f = 0 := by
    apply mapBifunctor.hom_ext
    intro i j hij
    change i + j = -1 at hij
    obtain rfl : j = -(i + 1) := by omega
    change ιTensorObj K D i (-(i + 1)) (-1) hij ≫ _ ≫ f = _
    rw [comp_zero, ← Category.assoc, ιTensorObj_d_of_rel K D hij
      (ComplexShape.up_mk i (i + 1) rfl)
      (ComplexShape.up_mk (-(i + 1)) (-i) (by omega)) (add_neg_cancel _),
      ComplexShape.ε_up_ℤ, Preadditive.add_comp, Units.smul_def,
      Preadditive.zsmul_comp, Category.assoc, Category.assoc, hf, hf]
    -- The tensor sign cancels the sign on the dual differential.
    have hD : D.d (-(i + 1)) (-i) ≫ (dIso i).hom =
        ((-i).negOnePow : ℤ) • ((dIso (i + 1)).hom ≫
          (MonoidalClosed.pre (K.d i (i + 1))).app (𝟙_ A)) := by
      have h := sheafCochainDual_d R K i (i + 1)
      dsimp only at h
      rw [show -(i + 1) + 1 = -i by omega] at h
      exact h
    have hsign : (i.negOnePow : ℤ) * ((-i).negOnePow : ℤ) = 1 := by
      rw [← Units.val_mul, ← Int.negOnePow_add, add_neg_cancel, Int.negOnePow_zero, Units.val_one]
    have hs : (-1 : ℤ) ^ (i + 1).natAbs = -((-1 : ℤ) ^ i.natAbs) := by
      by_cases hi : 0 ≤ i
      · rw [show (i + 1).natAbs = i.natAbs + 1 by omega, pow_succ, mul_neg_one]
      · rw [show i.natAbs = (i + 1).natAbs + 1 by omega, pow_succ, mul_neg_one, neg_neg]
    -- Naturality of evaluation leaves the two opposite degree signs.
    simp only [e, id_tensorHom, Preadditive.comp_zsmul]
    erw [← whiskerLeft_comp_assoc, hD, whiskerLeft_zsmul, Preadditive.zsmul_comp,
      whiskerLeft_comp_assoc (K.X i) (dIso (i + 1)).hom
        ((MonoidalClosed.pre (K.d i (i + 1))).app (𝟙_ A)),
      id_tensor_pre_app_comp_ev (K.d i (i + 1)) (𝟙_ A),
      whisker_exchange_assoc (K.d i (i + 1)) (dIso (i + 1)).hom,
      smul_comm ((-1 : ℤ) ^ i.natAbs) ((-i).negOnePow : ℤ), smul_smul, hsign,
      one_smul, hs, neg_smul, neg_add_cancel]
  refine ⟨mkHomToSingle (K := tensorObj K D) (j := 0) f ?_, ?_⟩
  · intro i hi
    change i + 1 = 0 at hi
    obtain rfl : i = -1 := by omega
    exact hd
  · intro i
    rw [mkHomToSingle_f, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hf i

end HodgeAtoms

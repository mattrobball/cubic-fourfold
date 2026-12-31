module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Data.Int.Interval
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual
import TauCeti.Algebra.Homology.CochainComplex.ScaleDifferential
import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
import TauCeti.CategoryTheory.Monoidal.Preadditive
import Mathlib.Algebra.Homology.DifferentialObject

public noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

/-- Transported differential for the signed dual (helper). -/
private theorem coevaluationMap_transport
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (a b : ℤ)
    (hdual : ∀ i, a ≤ i → i ≤ b → IsIso (TauCeti.dualTensorIhom (K.X i))) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    let D := (sheafCochainDual R).obj (op K)
    let I := HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)
    let unit₀ := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ A)
    let dual := (MonoidalClosed.internalHom.flip).obj (𝟙_ A)
    let dIso : ∀ i, D.X (-i) ≅ dual.obj (op (K.X i)) := fun i ↦
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i) ≪≫
        (dual.mapIso (eqToIso (congrArg K.X (Int.neg_neg i))).op).symm
    let hterm : ∀ i, a ≤ i → i ≤ b → ExactPairing (dual.obj (op (K.X i))) (K.X i) :=
      fun i hi hib ↦
        have := hdual i hi hib
        TauCeti.exactPairingOfIsIsoDualTensorIhom
    ∀ i : ℤ, (dIso (i + 1)).inv ≫ D.d (-(i + 1)) (-i) =
      (((-(i + 1) + 1).negOnePow : ℤˣ) : ℤ) •
        (dual.map ((K.d i (i + 1)).op) ≫ (dIso i).inv) := by
  intro A D I unit₀ dual dIso hterm i
  let Uexp : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ :=
    (((MonoidalClosed.internalHom.flip.obj
        (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj
      ((CochainComplex.opEquivalence (SheafOfModules.{u} (ringCatSheaf R))).functor.obj (op K)))
  have hU : ∀ p q : ℤ, Uexp.d p q =
      (MonoidalClosed.internalHom.flip.obj
        (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).map ((K.d (-q) (-p)).op) := by
    intro p q
    simp [Uexp, CochainComplex.opEquivalence, ChainComplex.cochainComplexEquivalence]
  have hD : ∀ p q : ℤ, D.d p q = (((p + 1).negOnePow : ℤˣ) : ℤ) •
      ((CochainComplex.scaleDifferentialXIso Uexp (fun j => (j + 1).negOnePow) p).hom ≫
      Uexp.d p q ≫
      (CochainComplex.scaleDifferentialXIso Uexp (fun j => (j + 1).negOnePow) q).inv) := by
    intro p q
    exact CochainComplex.scaleDifferential_d_eq Uexp _ p q
  have hX : ∀ j : ℤ, (dIso j).hom =
      (CochainComplex.scaleDifferentialXIso Uexp (fun j => (j + 1).negOnePow) (-j)).hom ≫
        (dual.mapIso ((eqToIso (congrArg K.X (Int.neg_neg j))).op)).inv := by
    intro j
    show ((CochainComplex.scaleDifferentialXIso Uexp (fun j => (j + 1).negOnePow) (-j)) ≪≫
      (dual.mapIso ((eqToIso (congrArg K.X (Int.neg_neg j))).op)).symm).hom = _
    rw [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
  have HD' : ∀ i : ℤ, D.d (-(i + 1)) (-i) ≫ (dIso i).hom =
      (((-(i + 1) + 1).negOnePow : ℤˣ) : ℤ) •
        ((dIso (i + 1)).hom ≫ dual.map ((K.d i (i + 1)).op)) := by
    intro i
    have h1 := CochainComplex.scaleDifferential_d Uexp
      (fun j => (j + 1).negOnePow) (-(i + 1)) (-i)
    rw [hU] at h1
    show (Uexp.scaleDifferential (fun j => (j + 1).negOnePow)).d (-(i + 1)) (-i) ≫
        (dIso i).hom = _
    rw [hX, ← Category.assoc, h1, Preadditive.zsmul_comp, hX]
    congr 1
    rw [Category.assoc (CochainComplex.scaleDifferentialXIso Uexp
        (fun j => (j + 1).negOnePow) (-(i + 1))).hom]
    have key : (MonoidalClosed.internalHom.flip.obj
          (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).map
        ((K.d (- -i) (- -(i + 1))).op) ≫
        (dual.mapIso ((eqToIso (congrArg K.X (Int.neg_neg i))).op)).inv =
      (dual.mapIso ((eqToIso (congrArg K.X (Int.neg_neg (i + 1)))).op)).inv ≫
        dual.map ((K.d i (i + 1)).op) := by
      show (MonoidalClosed.internalHom.flip.obj
            (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).map
          ((K.d (- -i) (- -(i + 1))).op) ≫
          ((MonoidalClosed.internalHom.flip.obj
            (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).mapIso
            ((eqToIso (congrArg K.X (Int.neg_neg i))).op)).inv =
        ((MonoidalClosed.internalHom.flip.obj
            (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).mapIso
            ((eqToIso (congrArg K.X (Int.neg_neg (i + 1)))).op)).inv ≫
          (MonoidalClosed.internalHom.flip.obj
            (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).map ((K.d i (i + 1)).op)
      simp only [Functor.mapIso_inv, Iso.op_inv, eqToIso.inv, ← Functor.map_comp, ← op_comp]
      congr 2
      simp
    rw [key]
    exact (Category.assoc _ _ _).symm
  have HD2 : ∀ i : ℤ, (dIso (i + 1)).inv ≫ D.d (-(i + 1)) (-i) =
      (((-(i + 1) + 1).negOnePow : ℤˣ) : ℤ) •
        (dual.map ((K.d i (i + 1)).op) ≫ (dIso i).inv) := by
    intro i
    have h := congrArg (· ≫ (dIso i).inv) (HD' i)
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Preadditive.zsmul_comp] at h
    calc (dIso (i + 1)).inv ≫ D.d (-(i + 1)) (-i)
        = (dIso (i + 1)).inv ≫
            ((((-(i + 1) + 1).negOnePow : ℤˣ) : ℤ) •
              ((dIso (i + 1)).hom ≫ dual.map ((K.d i (i + 1)).op) ≫
                (dIso i).inv)) := by
          rw [h]
      _ = (((-(i + 1) + 1).negOnePow : ℤˣ) : ℤ) •
            (dual.map ((K.d i (i + 1)).op) ≫ (dIso i).inv) := by
          rw [Preadditive.comp_zsmul, ← Category.assoc, Iso.inv_hom_id,
            Category.id_comp]
  exact HD2 i

/-- Coevaluation mate identity (helper). -/
private theorem coevaluationMap_mate
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (a b : ℤ)
    (hdual : ∀ i, a ≤ i → i ≤ b → IsIso (TauCeti.dualTensorIhom (K.X i))) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    let D := (sheafCochainDual R).obj (op K)
    let I := HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)
    let unit₀ := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ A)
    let dual := (MonoidalClosed.internalHom.flip).obj (𝟙_ A)
    let dIso : ∀ i, D.X (-i) ≅ dual.obj (op (K.X i)) := fun i ↦
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i) ≪≫
        (dual.mapIso (eqToIso (congrArg K.X (Int.neg_neg i))).op).symm
    let hterm : ∀ i, a ≤ i → i ≤ b → ExactPairing (dual.obj (op (K.X i))) (K.X i) :=
      fun i hi hib ↦
        have := hdual i hi hib
        TauCeti.exactPairingOfIsIsoDualTensorIhom
    ∀ i : ℤ, ∀ hi : a ≤ i, ∀ hib : i ≤ b, ∀ hi1 : i + 1 ≤ b,
      (@ExactPairing.coevaluation A _ _ (dual.obj (op (K.X (i + 1)))) (K.X (i + 1))
        (hterm (i + 1) (by omega) hi1)) ≫
          (dual.map ((K.d i (i + 1)).op) ▷ K.X (i + 1)) =
        (@ExactPairing.coevaluation A _ _ (dual.obj (op (K.X i))) (K.X i)
          (hterm i hi hib)) ≫ (dual.obj (op (K.X i)) ◁ K.d i (i + 1)) := by
  intro A D I unit₀ dual dIso hterm i hi hib hi1
  haveI : IsIso (TauCeti.dualTensorIhom (K.X i)) := hdual i hi hib
  haveI : IsIso (TauCeti.dualTensorIhom (K.X (i + 1))) := hdual (i + 1) (by omega) hi1
  have key : ExactPairing.leftMate (hterm i hi hib)
      (hterm (i + 1) (by omega) hi1) (K.d i (i + 1)) =
    dual.map ((K.d i (i + 1)).op) := by
    apply @ExactPairing.leftDualHom_ext A _ _ _ _ _ (hterm i hi hib)
    rw [ExactPairing.leftMate_comp_evaluation]
    have hev1 : @ExactPairing.evaluation A _ _ _ _ (hterm (i + 1) (by omega) hi1) =
        (ihom.ev (K.X (i + 1))).app (𝟙_ A) :=
      TauCeti.exactPairingOfIsIsoDualTensorIhom_evaluation
    have hev0 : @ExactPairing.evaluation A _ _ _ _ (hterm i hi hib) =
        (ihom.ev (K.X i)).app (𝟙_ A) :=
      TauCeti.exactPairingOfIsIsoDualTensorIhom_evaluation
    have hpre : dual.map ((K.d i (i + 1)).op) =
        (MonoidalClosed.pre (K.d i (i + 1))).app (𝟙_ A) := by
      simp [dual]
    rw [hev0, hev1, hpre]
    exact (MonoidalClosed.id_tensor_pre_app_comp_ev (K.d i (i + 1)) (𝟙_ A)).symm
  rw [← key]
  exact ExactPairing.coevaluation_comp_leftMate _ _ _

/-- Degree-one split of a summand (helper). -/
private theorem coevaluationMap_split
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (a b : ℤ)
    (hdual : ∀ i, a ≤ i → i ≤ b → IsIso (TauCeti.dualTensorIhom (K.X i))) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    let D := (sheafCochainDual R).obj (op K)
    let I := HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)
    let unit₀ := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ A)
    let dual := (MonoidalClosed.internalHom.flip).obj (𝟙_ A)
    let dIso : ∀ i, D.X (-i) ≅ dual.obj (op (K.X i)) := fun i ↦
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i) ≪≫
        (dual.mapIso (eqToIso (congrArg K.X (Int.neg_neg i))).op).symm
    let hterm : ∀ i, a ≤ i → i ≤ b → ExactPairing (dual.obj (op (K.X i))) (K.X i) :=
      fun i hi hib ↦
        have := hdual i hi hib
        TauCeti.exactPairingOfIsIsoDualTensorIhom
    let coev : ∀ i : ℤ, a ≤ i → i ≤ b → (𝟙_ A ⟶ (dual.obj (op (K.X i))) ⊗ (K.X i)) :=
      fun i hi hib => @ExactPairing.coevaluation A _ _ _ _ (hterm i hi hib)
    let AA : ℤ → (𝟙_ A ⟶ (HomologicalComplex.tensorObj D K).X 1) := fun i =>
      if h : a ≤ i ∧ i ≤ b then
        ((-1 : ℤ) ^ i.natAbs) • (coev i h.1 h.2 ≫ ((dIso i).inv ⊗ₘ 𝟙 (K.X i)) ≫
          ((D.d (-i) (-i + 1) ▷ K.X i) ≫
            ιTensorObj D K (-i + 1) i 1 (by omega)))
      else 0
    let BB : ℤ → (𝟙_ A ⟶ (HomologicalComplex.tensorObj D K).X 1) := fun i =>
      if h : a ≤ i ∧ i ≤ b then
        ((-1 : ℤ) ^ i.natAbs) • (((-i).negOnePow) •
          (coev i h.1 h.2 ≫ ((dIso i).inv ⊗ₘ 𝟙 (K.X i)) ≫
            ((D.X (-i) ◁ K.d i (i + 1)) ≫
              ιTensorObj D K (-i) (i + 1) 1 (by omega))))
      else 0
    ∀ i : ℤ, ∀ hi : a ≤ i, ∀ hib : i ≤ b,
      (((-1 : ℤ) ^ i.natAbs) • (coev i hi hib ≫ ((dIso i).inv ⊗ₘ 𝟙 (K.X i)) ≫
        ιTensorObj D K (-i) i 0 (neg_add_cancel i))) ≫
          (HomologicalComplex.tensorObj D K).d 0 1 = AA i + BB i := by
  intro A D I unit₀ dual dIso hterm coev AA BB i hi hib
  show (((-1 : ℤ) ^ i.natAbs) • (coev i hi hib ≫ ((dIso i).inv ⊗ₘ 𝟙 (K.X i)) ≫
      ιTensorObj D K (-i) i 0 (neg_add_cancel i))) ≫
        (HomologicalComplex.tensorObj D K).d 0 (0 + 1) = AA i + BB i
  simp only [AA, BB, coev, dif_pos (show a ≤ i ∧ i ≤ b from ⟨hi, hib⟩)]
  have hι := HomologicalComplex.ιTensorObj_d D K (-i) i 0 (neg_add_cancel i)
  calc (((-1 : ℤ) ^ i.natAbs) • (coev i hi hib ≫ ((dIso i).inv ⊗ₘ 𝟙 (K.X i)) ≫
          ιTensorObj D K (-i) i 0 (neg_add_cancel i))) ≫
        (HomologicalComplex.tensorObj D K).d 0 (0 + 1)
      = ((-1 : ℤ) ^ i.natAbs) • ((coev i hi hib ≫ ((dIso i).inv ⊗ₘ 𝟙 (K.X i))) ≫
          (ιTensorObj D K (-i) i 0 (neg_add_cancel i) ≫
            (HomologicalComplex.tensorObj D K).d 0 (0 + 1))) := by
        simp [Preadditive.zsmul_comp]
    _ = ((-1 : ℤ) ^ i.natAbs) • ((coev i hi hib ≫ ((dIso i).inv ⊗ₘ 𝟙 (K.X i))) ≫
          ((D.d (-i) (-i + 1) ▷ K.X i) ≫ ιTensorObj D K (-i + 1) i (0 + 1) (by omega) +
            ((-i).negOnePow) • ((D.X (-i) ◁ K.d i (i + 1)) ≫
              ιTensorObj D K (-i) (i + 1) (0 + 1) (by omega)))) := by
        rw [hι]
    _ = ((-1 : ℤ) ^ i.natAbs) • (coev i hi hib ≫ ((dIso i).inv ⊗ₘ 𝟙 (K.X i)) ≫
          ((D.d (-i) (-i + 1) ▷ K.X i) ≫ ιTensorObj D K (-i + 1) i 1 (by omega))) +
        ((-1 : ℤ) ^ i.natAbs) • (((-i).negOnePow) •
          (coev i hi hib ≫ ((dIso i).inv ⊗ₘ 𝟙 (K.X i)) ≫
            ((D.X (-i) ◁ K.d i (i + 1)) ≫ ιTensorObj D K (-i) (i + 1) 1 (by omega)))) := by
        simp [Preadditive.zsmul_comp, Preadditive.comp_zsmul]


/-- Consecutive summands cancel (helper). -/
private theorem coevaluationMap_cancel
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (a b : ℤ)
    (hdual : ∀ i, a ≤ i → i ≤ b → IsIso (TauCeti.dualTensorIhom (K.X i))) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    let D := (sheafCochainDual R).obj (op K)
    let I := HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)
    let unit₀ := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ A)
    let dual := (MonoidalClosed.internalHom.flip).obj (𝟙_ A)
    let dIso : ∀ i, D.X (-i) ≅ dual.obj (op (K.X i)) := fun i ↦
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i) ≪≫
        (dual.mapIso (eqToIso (congrArg K.X (Int.neg_neg i))).op).symm
    let hterm : ∀ i, a ≤ i → i ≤ b → ExactPairing (dual.obj (op (K.X i))) (K.X i) :=
      fun i hi hib ↦
        have := hdual i hi hib
        TauCeti.exactPairingOfIsIsoDualTensorIhom
    let coev : ∀ i : ℤ, a ≤ i → i ≤ b → (𝟙_ A ⟶ (dual.obj (op (K.X i))) ⊗ (K.X i)) :=
      fun i hi hib => @ExactPairing.coevaluation A _ _ _ _ (hterm i hi hib)
    let AA : ℤ → (𝟙_ A ⟶ (HomologicalComplex.tensorObj D K).X 1) := fun i =>
      if h : a ≤ i ∧ i ≤ b then
        ((-1 : ℤ) ^ i.natAbs) • (coev i h.1 h.2 ≫ ((dIso i).inv ⊗ₘ 𝟙 (K.X i)) ≫
          ((D.d (-i) (-i + 1) ▷ K.X i) ≫
            ιTensorObj D K (-i + 1) i 1 (by omega)))
      else 0
    let BB : ℤ → (𝟙_ A ⟶ (HomologicalComplex.tensorObj D K).X 1) := fun i =>
      if h : a ≤ i ∧ i ≤ b then
        ((-1 : ℤ) ^ i.natAbs) • (((-i).negOnePow) •
          (coev i h.1 h.2 ≫ ((dIso i).inv ⊗ₘ 𝟙 (K.X i)) ≫
            ((D.X (-i) ◁ K.d i (i + 1)) ≫
              ιTensorObj D K (-i) (i + 1) 1 (by omega))))
      else 0
    ∀ i : ℤ, a ≤ i → i + 1 ≤ b → BB i + AA (i + 1) = 0 := by
  intro A D I unit₀ dual dIso hterm coev AA BB i hi hi1
  have hs : ∀ i : ℤ, ((-1 : ℤ) ^ (i + 1).natAbs) = - ((-1 : ℤ) ^ i.natAbs) := by
    intro i
    by_cases hi : 0 ≤ i
    · have e1 : (i + 1).natAbs = i.natAbs + 1 := by
        omega
      rw [e1, pow_succ]
      ring
    · have e2 : i.natAbs = (i + 1).natAbs + 1 := by
        omega
      rw [e2, pow_succ]
      ring
  have HD2 : ∀ i : ℤ, (dIso (i + 1)).inv ≫ D.d (-(i + 1)) (-i) =
      (((-(i + 1) + 1).negOnePow : ℤˣ) : ℤ) •
        (dual.map ((K.d i (i + 1)).op) ≫ (dIso i).inv) :=
    coevaluationMap_transport R K a b hdual
  have HM : ∀ i : ℤ, ∀ hi : a ≤ i, ∀ hib : i ≤ b, ∀ hi1 : i + 1 ≤ b,
      (@ExactPairing.coevaluation A _ _ (dual.obj (op (K.X (i + 1)))) (K.X (i + 1))
        (hterm (i + 1) (by omega) hi1)) ≫
          (dual.map ((K.d i (i + 1)).op) ▷ K.X (i + 1)) =
        (@ExactPairing.coevaluation A _ _ (dual.obj (op (K.X i))) (K.X i)
          (hterm i hi hib)) ≫ (dual.obj (op (K.X i)) ◁ K.d i (i + 1)) :=
    coevaluationMap_mate R K a b hdual
  have hmid : ((dIso (i + 1)).inv ⊗ₘ 𝟙 (K.X (i + 1))) ≫
        (D.d (-(i + 1)) (-i) ▷ K.X (i + 1)) =
      (((-(i + 1) + 1).negOnePow : ℤˣ) : ℤ) • ((dual.map ((K.d i (i + 1)).op) ▷ K.X (i + 1)) ≫
        ((dIso i).inv ⊗ₘ 𝟙 (K.X (i + 1)))) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, HD2 i]
    simp only [← tensorHom_id, CategoryTheory.zsmul_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id]
  have hBB : BB i = (((-1 : ℤ) ^ i.natAbs) * (((-i).negOnePow : ℤˣ) : ℤ)) •
      (coev i hi (by omega) ≫ (dual.obj (op (K.X i)) ◁ K.d i (i + 1)) ≫
        ((dIso i).inv ⊗ₘ 𝟙 (K.X (i + 1))) ≫ ιTensorObj D K (-i) (i + 1) 1 (by omega)) := by
    simp only [BB, dif_pos (show a ≤ i ∧ i ≤ b from ⟨hi, by omega⟩)]
    simp [← whisker_exchange, ← whisker_exchange_assoc, Units.smul_def,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
      tensorHom_comp_tensorHom]
  have hσ : (((-(i + 1) + 1).negOnePow : ℤˣ) : ℤ) = (((-i).negOnePow : ℤˣ) : ℤ) := by
    congr 2
    ring
  have hAA : AA (i + 1) = (-(((-1 : ℤ) ^ i.natAbs) * (((-i).negOnePow : ℤˣ) : ℤ))) •
      (coev i hi (by omega) ≫ (dual.obj (op (K.X i)) ◁ K.d i (i + 1)) ≫
        ((dIso i).inv ⊗ₘ 𝟙 (K.X (i + 1))) ≫ ιTensorObj D K (-i) (i + 1) 1 (by omega)) := by
    calc AA (i + 1) = ((-1 : ℤ) ^ (i + 1).natAbs) •
          (coev (i + 1) (by omega) hi1 ≫
            (((dIso (i + 1)).inv ⊗ₘ 𝟙 (K.X (i + 1))) ≫
              (D.d (-(i + 1)) (-i) ▷ K.X (i + 1))) ≫
            ιTensorObj D K (-i) (i + 1) 1 (by omega)) := by
          simp only [AA, dif_pos (show a ≤ i + 1 ∧ i + 1 ≤ b from ⟨by omega, hi1⟩), coev,
            Category.assoc]
          congr <;> try ring
          all_goals try infer_instance
          all_goals simp
      _ = ((-1 : ℤ) ^ (i + 1).natAbs) •
            (coev (i + 1) (by omega) hi1 ≫
              (((((-(i + 1) + 1).negOnePow : ℤˣ) : ℤ) • ((dual.map ((K.d i (i + 1)).op) ▷ K.X (i + 1)) ≫
                ((dIso i).inv ⊗ₘ 𝟙 (K.X (i + 1))))) ≫
              ιTensorObj D K (-i) (i + 1) 1 (by omega))) := by
          rw [hmid]
      _ = (-(((-1 : ℤ) ^ i.natAbs) * (((-i).negOnePow : ℤˣ) : ℤ))) •
            (coev i hi (by omega) ≫ (dual.obj (op (K.X i)) ◁ K.d i (i + 1)) ≫
              ((dIso i).inv ⊗ₘ 𝟙 (K.X (i + 1))) ≫
              ιTensorObj D K (-i) (i + 1) 1 (by omega)) := by
          rw [hs i, hσ]
          simp only [coev, Preadditive.comp_zsmul, ← Category.assoc]
          rw [HM i hi (by omega) hi1]
          simp [smul_smul]
  rw [hBB, hAA, neg_smul, add_neg_cancel]

/-- Left boundary summand vanishes (helper). -/
private theorem coevaluationMap_boundary_left
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (a b : ℤ)
    (hK : ∀ i, (i < a ∨ b < i) → IsZero (K.X i))
    (hdual : ∀ i, a ≤ i → i ≤ b → IsIso (TauCeti.dualTensorIhom (K.X i))) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    let D := (sheafCochainDual R).obj (op K)
    let I := HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)
    let unit₀ := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ A)
    let dual := (MonoidalClosed.internalHom.flip).obj (𝟙_ A)
    let dIso : ∀ i, D.X (-i) ≅ dual.obj (op (K.X i)) := fun i ↦
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i) ≪≫
        (dual.mapIso (eqToIso (congrArg K.X (Int.neg_neg i))).op).symm
    let hterm : ∀ i, a ≤ i → i ≤ b → ExactPairing (dual.obj (op (K.X i))) (K.X i) :=
      fun i hi hib ↦
        have := hdual i hi hib
        TauCeti.exactPairingOfIsIsoDualTensorIhom
    let coev : ∀ i : ℤ, a ≤ i → i ≤ b → (𝟙_ A ⟶ (dual.obj (op (K.X i))) ⊗ (K.X i)) :=
      fun i hi hib => @ExactPairing.coevaluation A _ _ _ _ (hterm i hi hib)
    let AA : ℤ → (𝟙_ A ⟶ (HomologicalComplex.tensorObj D K).X 1) := fun i =>
      if h : a ≤ i ∧ i ≤ b then
        ((-1 : ℤ) ^ i.natAbs) • (coev i h.1 h.2 ≫ ((dIso i).inv ⊗ₘ 𝟙 (K.X i)) ≫
          ((D.d (-i) (-i + 1) ▷ K.X i) ≫
            ιTensorObj D K (-i + 1) i 1 (by omega)))
      else 0
    let BB : ℤ → (𝟙_ A ⟶ (HomologicalComplex.tensorObj D K).X 1) := fun i =>
      if h : a ≤ i ∧ i ≤ b then
        ((-1 : ℤ) ^ i.natAbs) • (((-i).negOnePow) •
          (coev i h.1 h.2 ≫ ((dIso i).inv ⊗ₘ 𝟙 (K.X i)) ≫
            ((D.X (-i) ◁ K.d i (i + 1)) ≫
              ιTensorObj D K (-i) (i + 1) 1 (by omega))))
      else 0
    a ≤ b → AA a = 0 := by
  intro A D I unit₀ dual dIso hterm coev AA BB hab
  have HD2 : ∀ i : ℤ, (dIso (i + 1)).inv ≫ D.d (-(i + 1)) (-i) =
      (((-(i + 1) + 1).negOnePow : ℤˣ) : ℤ) •
        (dual.map ((K.d i (i + 1)).op) ≫ (dIso i).inv) :=
    coevaluationMap_transport R K a b hdual
  have hd0 : K.d (a - 1) a = 0 := (hK (a - 1) (Or.inl (by omega))).eq_of_src _ 0
  haveI : dual.PreservesZeroMorphisms := ⟨fun X Y => by
    change (MonoidalClosed.pre (0 : Y.unop ⟶ X.unop)).app (𝟙_ A) = 0
    apply MonoidalClosed.uncurry_injective
    simp [MonoidalClosed.pre]⟩
  have HD2a : (dIso a).inv ≫ D.d (-a) (-(a - 1)) =
      (((-a + 1).negOnePow : ℤˣ) : ℤ) •
        (dual.map ((K.d (a - 1) a).op) ≫ (dIso (a - 1)).inv) := by
    convert HD2 (a - 1) using 2 <;> first | ring | (congr <;> ring) | simp
  have key : (dIso a).inv ≫ D.d (-a) (-a + 1) = 0 := by
    have h0 : (dIso a).inv ≫ D.d (-a) (-(a - 1)) = 0 := by rw [HD2a, hd0]; simp
    have hcast : D.d (-a) (-a + 1) = D.d (-a) (-(a - 1)) ≫
        eqToHom (congrArg D.X (show (-(a - 1) : ℤ) = -a + 1 by ring)) :=
      (HomologicalComplex.d_eqToHom 1 A D (show (-(a - 1) : ℤ) = -a + 1 by ring)).symm
    rw [hcast, ← Category.assoc, h0]
    simp
  have hmid : ((dIso a).inv ⊗ₘ 𝟙 (K.X a)) ≫ (D.d (-a) (-a + 1) ▷ K.X a) = 0 := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, key]
    simp
  calc AA a = ((-1 : ℤ) ^ a.natAbs) •
        (coev a (le_refl a) hab ≫ ((dIso a).inv ⊗ₘ 𝟙 (K.X a)) ≫
          ((D.d (-a) (-a + 1) ▷ K.X a) ≫ ιTensorObj D K (-a + 1) a 1 (by omega))) := by
        simp only [AA, dif_pos (show a ≤ a ∧ a ≤ b from ⟨le_refl a, hab⟩)]
    _ = ((-1 : ℤ) ^ a.natAbs) •
          (coev a (le_refl a) hab ≫
            (((dIso a).inv ⊗ₘ 𝟙 (K.X a)) ≫ (D.d (-a) (-a + 1) ▷ K.X a)) ≫
            ιTensorObj D K (-a + 1) a 1 (by omega)) := by
        simp only [Category.assoc]
    _ = 0 := by rw [hmid]; simp

/-- Right boundary summand vanishes (helper). -/
private theorem coevaluationMap_boundary_right
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (a b : ℤ)
    (hK : ∀ i, (i < a ∨ b < i) → IsZero (K.X i))
    (hdual : ∀ i, a ≤ i → i ≤ b → IsIso (TauCeti.dualTensorIhom (K.X i))) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    let D := (sheafCochainDual R).obj (op K)
    let I := HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)
    let unit₀ := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ A)
    let dual := (MonoidalClosed.internalHom.flip).obj (𝟙_ A)
    let dIso : ∀ i, D.X (-i) ≅ dual.obj (op (K.X i)) := fun i ↦
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i) ≪≫
        (dual.mapIso (eqToIso (congrArg K.X (Int.neg_neg i))).op).symm
    let hterm : ∀ i, a ≤ i → i ≤ b → ExactPairing (dual.obj (op (K.X i))) (K.X i) :=
      fun i hi hib ↦
        have := hdual i hi hib
        TauCeti.exactPairingOfIsIsoDualTensorIhom
    let coev : ∀ i : ℤ, a ≤ i → i ≤ b → (𝟙_ A ⟶ (dual.obj (op (K.X i))) ⊗ (K.X i)) :=
      fun i hi hib => @ExactPairing.coevaluation A _ _ _ _ (hterm i hi hib)
    let AA : ℤ → (𝟙_ A ⟶ (HomologicalComplex.tensorObj D K).X 1) := fun i =>
      if h : a ≤ i ∧ i ≤ b then
        ((-1 : ℤ) ^ i.natAbs) • (coev i h.1 h.2 ≫ ((dIso i).inv ⊗ₘ 𝟙 (K.X i)) ≫
          ((D.d (-i) (-i + 1) ▷ K.X i) ≫
            ιTensorObj D K (-i + 1) i 1 (by omega)))
      else 0
    let BB : ℤ → (𝟙_ A ⟶ (HomologicalComplex.tensorObj D K).X 1) := fun i =>
      if h : a ≤ i ∧ i ≤ b then
        ((-1 : ℤ) ^ i.natAbs) • (((-i).negOnePow) •
          (coev i h.1 h.2 ≫ ((dIso i).inv ⊗ₘ 𝟙 (K.X i)) ≫
            ((D.X (-i) ◁ K.d i (i + 1)) ≫
              ιTensorObj D K (-i) (i + 1) 1 (by omega))))
      else 0
    a ≤ b → BB b = 0 := by
  intro A D I unit₀ dual dIso hterm coev AA BB hab
  have hd0 : K.d b (b + 1) = 0 := (hK (b + 1) (Or.inr (by omega))).eq_of_tgt _ 0
  simp only [BB, dif_pos (show a ≤ b ∧ b ≤ b from ⟨hab, le_refl b⟩), hd0]
  simp

/-- The signed termwise coevaluations give a chain map from the unit complex to the tensor
product of the signed dual and a bounded cochain complex. -/
@[blueprint "bounded_cochain_dual_coevaluation_map"]
theorem boundedCochainDual_coevaluationMap
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (a b : ℤ)
    (hK : ∀ i, (i < a ∨ b < i) → IsZero (K.X i))
    (hdual : ∀ i, a ≤ i → i ≤ b → IsIso (TauCeti.dualTensorIhom (K.X i))) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    let D := (sheafCochainDual R).obj (op K)
    let I := HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)
    let unit₀ := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ A)
    let dual := (MonoidalClosed.internalHom.flip).obj (𝟙_ A)
    let dIso : ∀ i, D.X (-i) ≅ dual.obj (op (K.X i)) := fun i ↦
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i) ≪≫
        (dual.mapIso (eqToIso (congrArg K.X (Int.neg_neg i))).op).symm
    let hterm : ∀ i, a ≤ i → i ≤ b → ExactPairing (dual.obj (op (K.X i))) (K.X i) :=
      fun i hi hib ↦
        have := hdual i hi hib
        TauCeti.exactPairingOfIsIsoDualTensorIhom
    ∃ (coeval : I ⟶ HomologicalComplex.tensorObj D K),
      unit₀.inv ≫ coeval.f 0 =
        ∑ i ∈ (Finset.Icc a b).attach,
          ((-1 : ℤ) ^ i.1.natAbs) •
          (@ExactPairing.coevaluation A _ _
            (dual.obj (op (K.X i.1)))
            (K.X i.1)
            (hterm i.1
              (by have hi := Finset.mem_Icc.mp i.2; omega)
              (by have hi := Finset.mem_Icc.mp i.2; omega)) ≫
            ((dIso i.1).inv ⊗ₘ 𝟙 (K.X i.1)) ≫
            ιTensorObj D K (-i.1) i.1 0 (neg_add_cancel i.1)) := by
  intro A D I unit₀ dual dIso hterm
  let S : 𝟙_ A ⟶ (HomologicalComplex.tensorObj D K).X 0 :=
    ∑ i ∈ (Finset.Icc a b).attach,
      ((-1 : ℤ) ^ i.1.natAbs) •
      (@ExactPairing.coevaluation A _ _
        (dual.obj (op (K.X i.1)))
        (K.X i.1)
        (hterm i.1
          (by have hi := Finset.mem_Icc.mp i.2; omega)
          (by have hi := Finset.mem_Icc.mp i.2; omega)) ≫
        ((dIso i.1).inv ⊗ₘ 𝟙 (K.X i.1)) ≫
        ιTensorObj D K (-i.1) i.1 0 (neg_add_cancel i.1))
  let coev : ∀ i : ℤ, a ≤ i → i ≤ b → (𝟙_ A ⟶ (dual.obj (op (K.X i))) ⊗ (K.X i)) :=
    fun i hi hib => @ExactPairing.coevaluation A _ _ _ _ (hterm i hi hib)
  let AA : ℤ → (𝟙_ A ⟶ (HomologicalComplex.tensorObj D K).X 1) := fun i =>
    if h : a ≤ i ∧ i ≤ b then
      ((-1 : ℤ) ^ i.natAbs) • (coev i h.1 h.2 ≫ ((dIso i).inv ⊗ₘ 𝟙 (K.X i)) ≫
        ((D.d (-i) (-i + 1) ▷ K.X i) ≫
          ιTensorObj D K (-i + 1) i 1 (by omega)))
    else 0
  let BB : ℤ → (𝟙_ A ⟶ (HomologicalComplex.tensorObj D K).X 1) := fun i =>
    if h : a ≤ i ∧ i ≤ b then
      ((-1 : ℤ) ^ i.natAbs) • (((-i).negOnePow) •
        (coev i h.1 h.2 ≫ ((dIso i).inv ⊗ₘ 𝟙 (K.X i)) ≫
          ((D.X (-i) ◁ K.d i (i + 1)) ≫
            ιTensorObj D K (-i) (i + 1) 1 (by omega))))
    else 0
  have hsplit : ∀ i : ℤ, ∀ hi : a ≤ i, ∀ hib : i ≤ b,
      (((-1 : ℤ) ^ i.natAbs) • (coev i hi hib ≫ ((dIso i).inv ⊗ₘ 𝟙 (K.X i)) ≫
        ιTensorObj D K (-i) i 0 (neg_add_cancel i))) ≫
          (HomologicalComplex.tensorObj D K).d 0 1 = AA i + BB i :=
    coevaluationMap_split R K a b hdual
  have K1 : ∀ i : ℤ, a ≤ i → i + 1 ≤ b → BB i + AA (i + 1) = 0 :=
    coevaluationMap_cancel R K a b hdual
  have K2 : a ≤ b → AA a = 0 :=
    coevaluationMap_boundary_left R K a b hK hdual
  have K3 : a ≤ b → BB b = 0 :=
    coevaluationMap_boundary_right R K a b hK hdual
  have hS : ∀ k, (ComplexShape.up ℤ).Rel 0 k →
      S ≫ (HomologicalComplex.tensorObj D K).d 0 k = 0 := by
    intro k hk
    have hk1 : k = 1 := by
      have h : (0 : ℤ) + 1 = k := hk
      omega
    subst hk1
    by_cases hab : a ≤ b
    · have hsum : S ≫ (HomologicalComplex.tensorObj D K).d 0 1 =
          (∑ i ∈ Finset.Icc a b, AA i) + ∑ i ∈ Finset.Icc a b, BB i := by
        calc S ≫ (HomologicalComplex.tensorObj D K).d 0 1
            = ∑ i ∈ (Finset.Icc a b).attach,
                (((-1 : ℤ) ^ i.1.natAbs) • (coev i.1
                    (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 ≫
                  ((dIso i.1).inv ⊗ₘ 𝟙 (K.X i.1)) ≫
                  ιTensorObj D K (-i.1) i.1 0 (neg_add_cancel i.1))) ≫
                  (HomologicalComplex.tensorObj D K).d 0 1 := by
              simp only [S, coev, Preadditive.sum_comp]
          _ = ∑ i ∈ (Finset.Icc a b).attach, (AA i.1 + BB i.1) :=
              Finset.sum_congr rfl fun i _ =>
                hsplit i.1 (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2
          _ = ∑ i ∈ Finset.Icc a b, (AA i + BB i) :=
              Finset.sum_attach (Finset.Icc a b) (fun i => AA i + BB i)
          _ = (∑ i ∈ Finset.Icc a b, AA i) + ∑ i ∈ Finset.Icc a b, BB i :=
              Finset.sum_add_distrib
      have hIcc1 : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have ha1 : a ∉ Finset.Icc (a + 1) b := by
        simp only [Finset.mem_Icc]
        omega
      have himage : (Finset.Icc a (b - 1)).image (· + 1) = Finset.Icc (a + 1) b := by
        ext x
        simp only [Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
          omega
        · intro h
          exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
      have hAA_split : ∑ i ∈ Finset.Icc a b, AA i =
          AA a + ∑ i ∈ Finset.Icc a (b - 1), AA (i + 1) := by
        rw [hIcc1, Finset.sum_insert ha1, ← himage,
          Finset.sum_image (fun x _ y _ hxy => by omega)]
      have hIcc2 : Finset.Icc a b = insert b (Finset.Icc a (b - 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hb1 : b ∉ Finset.Icc a (b - 1) := by
        simp only [Finset.mem_Icc]
        omega
      have hBB_split : ∑ i ∈ Finset.Icc a b, BB i =
          BB b + ∑ i ∈ Finset.Icc a (b - 1), BB i := by
        rw [hIcc2, Finset.sum_insert hb1]
      have hpair : (∑ i ∈ Finset.Icc a (b - 1), AA (i + 1)) +
          (∑ i ∈ Finset.Icc a (b - 1), BB i) = 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro i hi
        have hi' := Finset.mem_Icc.mp hi
        rw [add_comm]
        exact K1 i hi'.1 (by omega)
      rw [hsum, hAA_split, hBB_split, K2 hab, K3 hab]
      simp only [zero_add]
      exact hpair
    · have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
      have hS0 : (Finset.Icc a b).attach = ∅ := by rw [hempty]; exact Finset.attach_empty
      simp only [S, hS0, Finset.sum_empty, zero_comp]
  refine ⟨HomologicalComplex.mkHomFromSingle S hS, ?_⟩
  have hf0 : (HomologicalComplex.mkHomFromSingle S hS).f 0 = unit₀.hom ≫ S :=
    HomologicalComplex.mkHomFromSingle_f S hS
  rw [hf0, Iso.inv_hom_id_assoc]


end HodgeAtoms

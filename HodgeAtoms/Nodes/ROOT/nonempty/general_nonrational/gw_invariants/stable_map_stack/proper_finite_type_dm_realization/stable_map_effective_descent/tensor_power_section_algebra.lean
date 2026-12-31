module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible
public import StacksFrontier.AlgebraicGeometry.TensorPowerCoherence.BraidingSelf
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Basic
public import TauCeti.CategoryTheory.GradedObject.MonObj
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated

public section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

variable {C S : Scheme.{0}}

theorem braiding_self_eq_id (L : InvertibleSheaf C) :
    (β_ L.obj L.obj).hom = 𝟙 (L.obj ⊗ L.obj) := by
  haveI : Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.property L.obj :=
    HodgeAtoms.BlowupCoefficientRings.invertibleSheafStacksIsInvertible L
  exact Stacks.SheafOfModules.Invertible.braiding_self_hom_eq_id C.presheaf
    C.ringCatSheaf.property L.obj

noncomputable def tensorMul (L : C.Modules) (i j : ℕ) :
    TauCeti.tensorPow L i ⊗ TauCeti.tensorPow L j ⟶ TauCeti.tensorPow L (i + j) :=
  (TauCeti.tensorPowAddIso L i j).hom ≫
    eqToHom (congrArg (TauCeti.tensorPow L) (Nat.add_comm j i))

theorem tensorMul_assoc (L : C.Modules) (i j k : ℕ) :
    (tensorMul L i j ▷ TauCeti.tensorPow L k) ≫ tensorMul L (i + j) k =
      (α_ (TauCeti.tensorPow L i) (TauCeti.tensorPow L j) (TauCeti.tensorPow L k)).hom ≫
        (TauCeti.tensorPow L i ◁ tensorMul L j k) ≫ tensorMul L i (j + k) ≫
          eqToHom (congrArg (TauCeti.tensorPow L) (Nat.add_assoc i j k).symm) := by
  calc (tensorMul L i j ▷ TauCeti.tensorPow L k) ≫ tensorMul L (i + j) k
      = ((TauCeti.tensorPowAddIso L i j).hom ▷ TauCeti.tensorPow L k ≫
          eqToHom (congrArg (TauCeti.tensorPow L) (Nat.add_comm j i)) ▷ TauCeti.tensorPow L k) ≫
        ((TauCeti.tensorPowAddIso L (i + j) k).hom ≫
          eqToHom (congrArg (TauCeti.tensorPow L) (Nat.add_comm k (i + j)))) := by
        simp [tensorMul, comp_whiskerRight]
    _ = (TauCeti.tensorPowAddIso L i j).hom ▷ TauCeti.tensorPow L k ≫
          (TauCeti.tensorPowAddIso L (j + i) k).hom ≫
          eqToHom (congrArg (fun t => TauCeti.tensorPow L (k + t)) (Nat.add_comm j i)) ≫
          eqToHom (congrArg (TauCeti.tensorPow L) (Nat.add_comm k (i + j))) := by
        rw [Category.assoc ((TauCeti.tensorPowAddIso L i j).hom ▷ TauCeti.tensorPow L k)
          (eqToHom (congrArg (TauCeti.tensorPow L) (Nat.add_comm j i)) ▷
            TauCeti.tensorPow L k)
          ((TauCeti.tensorPowAddIso L (i + j) k).hom ≫
            eqToHom (congrArg (TauCeti.tensorPow L) (Nat.add_comm k (i + j))))]
        rw [TauCeti.eqToHom_whiskerRight_tensorPowAddIso_hom_assoc L (Nat.add_comm j i) k]
    _ = (α_ (TauCeti.tensorPow L i) (TauCeti.tensorPow L j) (TauCeti.tensorPow L k)).hom ≫
          TauCeti.tensorPow L i ◁ (TauCeti.tensorPowAddIso L j k).hom ≫
          (TauCeti.tensorPowAddIso L i (k + j)).hom ≫
          eqToHom (congrArg (TauCeti.tensorPow L) (Nat.add_assoc k j i)) ≫
          eqToHom (congrArg (fun t => TauCeti.tensorPow L (k + t)) (Nat.add_comm j i)) ≫
          eqToHom (congrArg (TauCeti.tensorPow L) (Nat.add_comm k (i + j))) := by
        rw [← Category.assoc, TauCeti.tensorPowAddIso_assoc]
        simp only [Category.assoc]
    _ = (α_ (TauCeti.tensorPow L i) (TauCeti.tensorPow L j) (TauCeti.tensorPow L k)).hom ≫
          (TauCeti.tensorPow L i ◁ tensorMul L j k) ≫ tensorMul L i (j + k) ≫
          eqToHom (congrArg (TauCeti.tensorPow L) (Nat.add_assoc i j k).symm) := by
        simp only [tensorMul, whiskerLeft_comp, Category.assoc]
        rw [← Category.assoc (TauCeti.tensorPow L i ◁
            eqToHom (congrArg (TauCeti.tensorPow L) (Nat.add_comm k j)))
          ((TauCeti.tensorPowAddIso L i (j + k)).hom)
          (eqToHom (congrArg (TauCeti.tensorPow L) (Nat.add_comm (j + k) i)) ≫
            eqToHom (congrArg (TauCeti.tensorPow L) (Nat.add_assoc i j k).symm))]
        rw [TauCeti.whiskerLeft_eqToHom_tensorPowAddIso_hom L i (Nat.add_comm k j)]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

theorem tensorPowAddIso_succ_right_hom (L : C.Modules) (m n : ℕ) :
    (TauCeti.tensorPowAddIso L m (n + 1)).hom =
      (TauCeti.tensorPow L m ◁ (TauCeti.tensorPowAddIso L 1 n).inv) ≫
        (α_ (TauCeti.tensorPow L m) (TauCeti.tensorPow L 1) (TauCeti.tensorPow L n)).inv ≫
        ((TauCeti.tensorPowAddIso L m 1).hom ▷ TauCeti.tensorPow L n) ≫
        (TauCeti.tensorPowAddIso L (1 + m) n).hom ≫
        eqToHom (congrArg (TauCeti.tensorPow L) (Nat.add_assoc n 1 m).symm) := by
  have h := TauCeti.tensorPowAddIso_assoc L m 1 n
  apply (cancel_mono (eqToHom (congrArg (TauCeti.tensorPow L) (Nat.add_assoc n 1 m)))).mp
  apply (cancel_epi ((α_ (TauCeti.tensorPow L m) (TauCeti.tensorPow L 1)
    (TauCeti.tensorPow L n)).hom ≫
    TauCeti.tensorPow L m ◁ (TauCeti.tensorPowAddIso L 1 n).hom)).mp
  simp only [Category.assoc]
  rw [← h]
  simp only [Category.assoc, ← whiskerLeftIso_hom, ← whiskerLeftIso_inv,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, eqToHom_trans_assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp, Category.comp_id]

theorem core_one (L : InvertibleSheaf C) (j : ℕ) :
    (β_ (TauCeti.tensorPow L.obj 1) (TauCeti.tensorPow L.obj j)).hom ≫
        (TauCeti.tensorPowAddIso L.obj j 1).hom =
      (TauCeti.tensorPowAddIso L.obj 1 j).hom ≫
        eqToHom (congrArg (TauCeti.tensorPow L.obj) (Nat.add_comm j 1)) := by
  induction j with
  | zero =>
    simp [TauCeti.tensorPowAddIso_zero, TauCeti.tensorPowAddIso_zero_right_hom,
      CategoryTheory.braiding_tensorUnit_right]
  | succ j ih =>
    rw [CategoryTheory.BraidedCategory.braiding_tensor_right_hom,
      TauCeti.tensorPowAddIso_succ_hom,
      CategoryTheory.BraidedCategory.braiding_tensor_left_hom L.obj (𝟙_ C.Modules) L.obj,
      braiding_self_eq_id L, CategoryTheory.braiding_tensorUnit_left]
    simp only [Category.assoc]
    rw [Iso.inv_hom_id_assoc (α_ L.obj (TauCeti.tensorPow L.obj j) (TauCeti.tensorPow L.obj 1)),
      ← MonoidalCategory.whiskerLeft_comp, ih]
    simp only [MonoidalCategory.whiskerLeft_comp, TauCeti.tensorPowAddIso_one_hom,
      MonoidalCategory.whiskerLeft_eqToHom, eqToHom_trans_assoc, eqToHom_trans,
      Category.assoc]
    monoidal

theorem braiding_pow_right (L : InvertibleSheaf C) (j : ℕ) :
    (β_ L.obj (TauCeti.tensorPow L.obj j)).hom =
      (ρ_ L.obj).inv ▷ TauCeti.tensorPow L.obj j ≫
        (β_ (TauCeti.tensorPow L.obj 1) (TauCeti.tensorPow L.obj j)).hom ≫
        TauCeti.tensorPow L.obj j ◁ (ρ_ L.obj).hom := by
  have hnat : (ρ_ L.obj).hom ▷ TauCeti.tensorPow L.obj j ≫
        (β_ L.obj (TauCeti.tensorPow L.obj j)).hom =
      (β_ (TauCeti.tensorPow L.obj 1) (TauCeti.tensorPow L.obj j)).hom ≫
        TauCeti.tensorPow L.obj j ◁ (ρ_ L.obj).hom := by
    have h := CategoryTheory.BraidedCategory.braiding_naturality (ρ_ L.obj).hom
      (𝟙 (TauCeti.tensorPow L.obj j))
    simp only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] at h
    exact h
  calc (β_ L.obj (TauCeti.tensorPow L.obj j)).hom
      = ((ρ_ L.obj).inv ▷ TauCeti.tensorPow L.obj j) ≫
          (((ρ_ L.obj).hom ▷ TauCeti.tensorPow L.obj j) ≫
            (β_ L.obj (TauCeti.tensorPow L.obj j)).hom) := by
        rw [← Category.assoc ((ρ_ L.obj).inv ▷ TauCeti.tensorPow L.obj j)
          ((ρ_ L.obj).hom ▷ TauCeti.tensorPow L.obj j)
          (β_ L.obj (TauCeti.tensorPow L.obj j)).hom]
        simp [← comp_whiskerRight]
    _ = _ := by rw [hnat]

theorem core (L : InvertibleSheaf C) (i j : ℕ) :
    (β_ (TauCeti.tensorPow L.obj i) (TauCeti.tensorPow L.obj j)).hom ≫
        (TauCeti.tensorPowAddIso L.obj j i).hom =
      (TauCeti.tensorPowAddIso L.obj i j).hom ≫
        eqToHom (congrArg (TauCeti.tensorPow L.obj) (Nat.add_comm j i)) := by
  induction i generalizing j with
  | zero =>
    simp [TauCeti.tensorPowAddIso_zero, TauCeti.tensorPowAddIso_zero_right_hom,
      CategoryTheory.braiding_tensorUnit_left]
  | succ i ih =>
    have h1j : (TauCeti.tensorPowAddIso L.obj (1 + j) i).hom =
        eqToHom (congrArg (TauCeti.tensorPow L.obj) (Nat.add_comm 1 j)) ▷
            TauCeti.tensorPow L.obj i ≫
          (TauCeti.tensorPowAddIso L.obj (j + 1) i).hom ≫
          eqToHom (congrArg (fun k => TauCeti.tensorPow L.obj (i + k)) (Nat.add_comm 1 j).symm) := by
      have h := TauCeti.eqToHom_whiskerRight_tensorPowAddIso_hom L.obj (Nat.add_comm 1 j) i
      calc (TauCeti.tensorPowAddIso L.obj (1 + j) i).hom
          = ((TauCeti.tensorPowAddIso L.obj (1 + j) i).hom ≫
              eqToHom (congrArg (fun k => TauCeti.tensorPow L.obj (i + k)) (Nat.add_comm 1 j))) ≫
            eqToHom (congrArg (fun k => TauCeti.tensorPow L.obj (i + k)) (Nat.add_comm 1 j).symm) := by
            simp
        _ = _ := by
            simp only [← Category.assoc]
            rw [← h]
    have hM : ((TauCeti.tensorPow L.obj j ◁ (ρ_ L.obj).hom) ▷ TauCeti.tensorPow L.obj i) ≫
        (α_ (TauCeti.tensorPow L.obj j) L.obj (TauCeti.tensorPow L.obj i)).hom ≫
        (TauCeti.tensorPow L.obj j ◁ (TauCeti.tensorPowAddIso L.obj 1 i).inv) ≫
        (α_ (TauCeti.tensorPow L.obj j) (TauCeti.tensorPow L.obj 1)
          (TauCeti.tensorPow L.obj i)).inv =
      𝟙 ((TauCeti.tensorPow L.obj j ⊗ TauCeti.tensorPow L.obj 1) ⊗
        TauCeti.tensorPow L.obj i) := by
      rw [TauCeti.tensorPowAddIso_one_inv]
      monoidal
    have hhex : (β_ (TauCeti.tensorPow L.obj (i + 1)) (TauCeti.tensorPow L.obj j)).hom =
        (α_ L.obj (TauCeti.tensorPow L.obj i) (TauCeti.tensorPow L.obj j)).hom ≫
        L.obj ◁ (β_ (TauCeti.tensorPow L.obj i) (TauCeti.tensorPow L.obj j)).hom ≫
        (α_ L.obj (TauCeti.tensorPow L.obj j) (TauCeti.tensorPow L.obj i)).inv ≫
        (β_ L.obj (TauCeti.tensorPow L.obj j)).hom ▷ TauCeti.tensorPow L.obj i ≫
        (α_ (TauCeti.tensorPow L.obj j) L.obj (TauCeti.tensorPow L.obj i)).hom :=
      CategoryTheory.BraidedCategory.braiding_tensor_left_hom _ _ _
    rw [hhex]
    rw [TauCeti.tensorPowAddIso_succ_hom, tensorPowAddIso_succ_right_hom L.obj j i, h1j,
      TauCeti.tensorPowAddIso_succ_hom, braiding_pow_right L j]
    simp only [comp_whiskerRight, Category.assoc]
    have hM' : ∀ {Z : C.Modules}
        (h : (TauCeti.tensorPow L.obj j ⊗ TauCeti.tensorPow L.obj 1) ⊗
          TauCeti.tensorPow L.obj i ⟶ Z),
        ((TauCeti.tensorPow L.obj j ◁ (ρ_ L.obj).hom) ▷ TauCeti.tensorPow L.obj i) ≫
          (α_ (TauCeti.tensorPow L.obj j) L.obj (TauCeti.tensorPow L.obj i)).hom ≫
          (TauCeti.tensorPow L.obj j ◁ (TauCeti.tensorPowAddIso L.obj 1 i).inv) ≫
          (α_ (TauCeti.tensorPow L.obj j) (TauCeti.tensorPow L.obj 1)
            (TauCeti.tensorPow L.obj i)).inv ≫ h = h := by
      intro Z h
      rw [show ((TauCeti.tensorPow L.obj j ◁ (ρ_ L.obj).hom) ▷ TauCeti.tensorPow L.obj i) ≫
            (α_ (TauCeti.tensorPow L.obj j) L.obj (TauCeti.tensorPow L.obj i)).hom ≫
            (TauCeti.tensorPow L.obj j ◁ (TauCeti.tensorPowAddIso L.obj 1 i).inv) ≫
            (α_ (TauCeti.tensorPow L.obj j) (TauCeti.tensorPow L.obj 1)
              (TauCeti.tensorPow L.obj i)).inv ≫ h =
          (((TauCeti.tensorPow L.obj j ◁ (ρ_ L.obj).hom) ▷ TauCeti.tensorPow L.obj i) ≫
            (α_ (TauCeti.tensorPow L.obj j) L.obj (TauCeti.tensorPow L.obj i)).hom ≫
            (TauCeti.tensorPow L.obj j ◁ (TauCeti.tensorPowAddIso L.obj 1 i).inv) ≫
            (α_ (TauCeti.tensorPow L.obj j) (TauCeti.tensorPow L.obj 1)
              (TauCeti.tensorPow L.obj i)).inv) ≫ h from by simp only [← Category.assoc],
        hM, Category.id_comp]
    rw [hM']
    simp only [Category.id_comp, ← MonoidalCategory.comp_whiskerRight_assoc]
    rw [← Category.assoc ((ρ_ L.obj).inv ▷ TauCeti.tensorPow L.obj j)
        (β_ (TauCeti.tensorPow L.obj 1) (TauCeti.tensorPow L.obj j)).hom
        ((TauCeti.tensorPowAddIso L.obj j 1).hom ≫
          eqToHom (congrArg (TauCeti.tensorPow L.obj) (Nat.add_comm 1 j))),
      ← Category.assoc (((ρ_ L.obj).inv ▷ TauCeti.tensorPow L.obj j) ≫
          (β_ (TauCeti.tensorPow L.obj 1) (TauCeti.tensorPow L.obj j)).hom)
        (TauCeti.tensorPowAddIso L.obj j 1).hom
        (eqToHom (congrArg (TauCeti.tensorPow L.obj) (Nat.add_comm 1 j))),
      Category.assoc ((ρ_ L.obj).inv ▷ TauCeti.tensorPow L.obj j)
        (β_ (TauCeti.tensorPow L.obj 1) (TauCeti.tensorPow L.obj j)).hom
        (TauCeti.tensorPowAddIso L.obj j 1).hom, core_one L j]
    simp only [TauCeti.tensorPowAddIso_one_hom, ← MonoidalCategory.comp_whiskerRight_assoc,
      ← comp_whiskerRight, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight,
      eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ih j,
      MonoidalCategory.whiskerLeft_comp, CategoryTheory.MonoidalCategory.whiskerLeft_eqToHom,
      Category.assoc]
theorem tensorMul_one_mul (L : C.Modules) (n : ℕ) :
    ((𝟙 _) ▷ TauCeti.tensorPow L n) ≫ tensorMul L 0 n =
      (λ_ (TauCeti.tensorPow L n)).hom ≫
        eqToHom (congrArg (TauCeti.tensorPow L) (Nat.zero_add n).symm) := by
  simp [tensorMul, TauCeti.tensorPowAddIso_zero]

theorem tensorMul_mul_one (L : C.Modules) (n : ℕ) :
    (TauCeti.tensorPow L n ◁ (𝟙 _)) ≫ tensorMul L n 0 =
      (ρ_ (TauCeti.tensorPow L n)).hom ≫
        eqToHom (congrArg (TauCeti.tensorPow L) (Nat.add_zero n).symm) := by
  simp [tensorMul, TauCeti.tensorPowAddIso_zero_right_hom]

theorem tensorMul_comm (L : InvertibleSheaf C) (i j : ℕ) :
    (β_ (TauCeti.tensorPow L.obj i) (TauCeti.tensorPow L.obj j)).hom ≫
        tensorMul L.obj j i =
      tensorMul L.obj i j ≫
        eqToHom (congrArg (TauCeti.tensorPow L.obj) (Nat.add_comm i j)) := by
  simp only [tensorMul]
  rw [← Category.assoc, core L i j]

theorem tensorPow_isQuasicoherent (L : InvertibleSheaf C) (n : ℕ) :
    (TauCeti.tensorPow L.obj n).IsQuasicoherent := by
  induction n with
  | zero => exact inferInstanceAs (𝟙_ C.Modules).IsQuasicoherent
  | succ n ih =>
    rw [TauCeti.tensorPow_succ]
    infer_instance

noncomputable abbrev sectionGraded (π : C ⟶ S) (L : InvertibleSheaf C) :
    GradedObject ℕ S.Modules :=
  fun n => (Scheme.Modules.pushforward π).obj (TauCeti.tensorPow L.obj n)

noncomputable def sectionMul (π : C ⟶ S) (L : InvertibleSheaf C) (i j : ℕ) :
    sectionGraded π L i ⊗ sectionGraded π L j ⟶ sectionGraded π L (i + j) :=
  Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π) _ _ ≫
    (Scheme.Modules.pushforward π).map (tensorMul L.obj i j)

noncomputable def sectionOne (π : C ⟶ S) (L : InvertibleSheaf C) :
    𝟙_ S.Modules ⟶ sectionGraded π L 0 :=
  Functor.LaxMonoidal.ε (Scheme.Modules.pushforward π) ≫
    (Scheme.Modules.pushforward π).map (𝟙 _)

theorem sectionMul_hmul (π : C ⟶ S) (L : InvertibleSheaf C) (i j : ℕ) :
    sectionMul π L i j =
      ((Iso.refl (sectionGraded π L i)).hom ⊗ₘ (Iso.refl (sectionGraded π L j)).hom) ≫
        Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π) _ _ ≫
        (Scheme.Modules.pushforward π).map (tensorMul L.obj i j) ≫
        (Iso.refl (sectionGraded π L (i + j))).inv := by
  simp [sectionMul, sectionGraded, Category.comp_id]

theorem sectionOne_hone (π : C ⟶ S) (L : InvertibleSheaf C) :
    sectionOne π L =
      Functor.LaxMonoidal.ε (Scheme.Modules.pushforward π) ≫
        (Scheme.Modules.pushforward π).map (𝟙 _) ≫
        (Iso.refl (sectionGraded π L 0)).inv := by
  simp [sectionOne, sectionGraded, Category.comp_id]

theorem sectionMul_one_mul (π : C ⟶ S) [QuasiCompact π] [QuasiSeparated π] (L : InvertibleSheaf C) (n : ℕ) :
    (sectionOne π L ▷ sectionGraded π L n) ≫ sectionMul π L 0 n =
      (λ_ (sectionGraded π L n)).hom ≫
        eqToHom (congrArg (sectionGraded π L) (Nat.zero_add n).symm) :=
  GradedObject.one_mul_of_laxMonoidal (tensorMul L.obj) (sectionMul π L)
    (sectionMul_hmul π L) (𝟙 _) (sectionOne π L) (sectionOne_hone π L)
    (tensorMul_one_mul L.obj) n

theorem sectionMul_mul_one (π : C ⟶ S) [QuasiCompact π] [QuasiSeparated π] (L : InvertibleSheaf C) (n : ℕ) :
    (sectionGraded π L n ◁ sectionOne π L) ≫ sectionMul π L n 0 =
      (ρ_ (sectionGraded π L n)).hom ≫
        eqToHom (congrArg (sectionGraded π L) (Nat.add_zero n).symm) :=
  GradedObject.mul_one_of_laxMonoidal (tensorMul L.obj) (sectionMul π L)
    (sectionMul_hmul π L) (𝟙 _) (sectionOne π L) (sectionOne_hone π L)
    (tensorMul_mul_one L.obj) n

theorem sectionMul_assoc (π : C ⟶ S) [QuasiCompact π] [QuasiSeparated π] (L : InvertibleSheaf C) (i j k : ℕ) :
    (sectionMul π L i j ▷ sectionGraded π L k) ≫ sectionMul π L (i + j) k =
      (α_ (sectionGraded π L i) (sectionGraded π L j) (sectionGraded π L k)).hom ≫
        (sectionGraded π L i ◁ sectionMul π L j k) ≫
        sectionMul π L i (j + k) ≫
        eqToHom (congrArg (sectionGraded π L) (Nat.add_assoc i j k).symm) :=
  GradedObject.mul_assoc_of_laxMonoidal (tensorMul L.obj) (sectionMul π L)
    (sectionMul_hmul π L) (tensorMul_assoc L.obj) i j k

theorem sectionMul_comm (π : C ⟶ S) [QuasiCompact π] [QuasiSeparated π] (L : InvertibleSheaf C) (i j : ℕ) :
    (β_ (sectionGraded π L i) (sectionGraded π L j)).hom ≫ sectionMul π L j i =
      sectionMul π L i j ≫
        eqToHom (congrArg (sectionGraded π L) (Nat.add_comm i j)) :=
  GradedObject.mul_comm_of_laxBraided (tensorMul L.obj) (sectionMul π L)
    (sectionMul_hmul π L) (tensorMul_comm L) i j

noncomputable def sectionCommMon (π : C ⟶ S) [QuasiCompact π] [QuasiSeparated π] (L : InvertibleSheaf C) :
    CommMon (GradedObject ℕ S.Modules) :=
  letI : MonObj (sectionGraded π L) :=
    GradedObject.monObjOfHomogeneous (sectionGraded π L) (sectionOne π L) (sectionMul π L)
      (sectionMul_one_mul π L) (sectionMul_mul_one π L) (sectionMul_assoc π L)
  letI : IsCommMonObj (sectionGraded π L) :=
    GradedObject.isCommMonObj_monObjOfHomogeneous (sectionGraded π L) (sectionOne π L)
      (sectionMul π L) (sectionMul_one_mul π L) (sectionMul_mul_one π L)
      (sectionMul_assoc π L) (sectionMul_comm π L)
  CommMon.mk (sectionGraded π L)

noncomputable def sectionAlg (π : C ⟶ S) [QuasiCompact π] [QuasiSeparated π] (L : InvertibleSheaf C) :
    GradedQuasicoherentAlgebra S :=
  ⟨sectionCommMon π L, (isGradedQuasicoherentAlgebra_iff _).mpr (fun n => by
    haveI : (TauCeti.tensorPow L.obj n).IsQuasicoherent := tensorPow_isQuasicoherent L n
    exact inferInstanceAs
      ((Scheme.Modules.pushforward π).obj (TauCeti.tensorPow L.obj n)).IsQuasicoherent)⟩

-- sectionAlgebra property for sectionAlg, in the node's form
theorem sectionAlg_sectionAlgebra (π : C ⟶ S) [QuasiCompact π] [QuasiSeparated π] (L : InvertibleSheaf C) :
    ∃ e : ∀ m, (sectionAlg π L).obj.X m ≅
        (Scheme.Modules.pushforward π).obj (TauCeti.tensorPow L.obj m),
      (sectionAlg π L).obj.toMon.one ≫ (e 0).hom =
        Functor.LaxMonoidal.ε (Scheme.Modules.pushforward π) ∧
      ∀ i j, (sectionAlg π L).obj.toMon.mul i j ≫ (e (i + j)).hom =
        ((e i).hom ⊗ₘ (e j).hom) ≫
          Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π) _ _ ≫
          (Scheme.Modules.pushforward π).map ((TauCeti.tensorPowAddIso L.obj i j).hom ≫
            eqToHom (congrArg (TauCeti.tensorPow L.obj) (Nat.add_comm j i))) := by
  refine ⟨fun m => Iso.refl _, ?_, ?_⟩
  · have hone : (sectionAlg π L).obj.toMon.one = sectionOne π L :=
      Mon.one_mk_monObjOfHomogeneous (sectionGraded π L) (sectionOne π L) (sectionMul π L)
        (sectionMul_one_mul π L) (sectionMul_mul_one π L) (sectionMul_assoc π L)
    exact (congrArg (·≫(Iso.refl _).hom) hone).trans ((Category.comp_id _).trans (by
      rw [show sectionOne π L = Functor.LaxMonoidal.ε (Scheme.Modules.pushforward π) ≫
          (Scheme.Modules.pushforward π).map (𝟙 (𝟙_ C.Modules)) from rfl,
        CategoryTheory.Functor.map_id]
      exact Category.comp_id _))
  · intro i j
    have hmul : (sectionAlg π L).obj.toMon.mul i j = sectionMul π L i j :=
      Mon.mul_mk_monObjOfHomogeneous (sectionGraded π L) (sectionOne π L) (sectionMul π L)
        (sectionMul_one_mul π L) (sectionMul_mul_one π L) (sectionMul_assoc π L) i j
    exact (congrArg (·≫(Iso.refl _).hom) hmul).trans ((Category.comp_id _).trans (by
      simp only [sectionMul_hmul π L i j, tensorMul, Iso.refl_hom, Iso.refl_inv,
        Category.comp_id, Category.id_comp]
      rfl))

theorem tensorMul_def (L : C.Modules) (i j : ℕ) :
    tensorMul L i j = (TauCeti.tensorPowAddIso L i j).hom ≫
      eqToHom (congrArg (TauCeti.tensorPow L) (Nat.add_comm j i)) := by
  simp [tensorMul]

theorem sectionMul_def (π : C ⟶ S) (L : InvertibleSheaf C) (i j : ℕ) :
    sectionMul π L i j =
      Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π) _ _ ≫
        (Scheme.Modules.pushforward π).map (tensorMul L.obj i j) := by
  simp [sectionMul]

theorem sectionOne_def (π : C ⟶ S) (L : InvertibleSheaf C) :
    sectionOne π L =
      Functor.LaxMonoidal.ε (Scheme.Modules.pushforward π) ≫
        (Scheme.Modules.pushforward π).map (𝟙 _) := by
  simp [sectionOne]

end HodgeAtoms.HilbertGraph

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ringed_space_module_symmetric_power.tensor_sheaf_components.n_fold_sheaf_tensor_power
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Basic

public section

open CategoryTheory MonoidalCategory Opposite

namespace HodgeAtoms.Stack

universe u v

/-- Pure-tensor frame of an iterated sheaf tensor power: if `frame` trivializes `E`
(a unit isomorphism `unit ≅ E`), then the pure tensor of the frame section trivializes
every tensor power, with the frame isomorphism sending `1` to that pure tensor. -/
@[blueprint "nfold_pure_tensor_frame"]
theorem nFoldSheafTensorPower_frame_of_unitIso
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (E : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R))
    (frame : SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R) ≅ E) (n : ℕ) :
    ∃ iso : SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R) ≅
        (TauCeti.SheafOfModules.nFoldSheafTensorPower R E n).1,
      ∀ U : Cᵒᵖ, iso.hom.val.app U
          (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf R).obj.obj U)) =
        (TauCeti.SheafOfModules.nFoldSheafTensorPower R E n).2 U
          (fun _ => frame.hom.val.app U
            (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf R).obj.obj U))) := by
  have hnat : ∀ {P Q : PresheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R).obj}
      (φ : P ⟶ Q) {U : Cᵒᵖ} (x : P.obj U),
      (((PresheafOfModules.sheafification (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).map φ).val.app U)
          ((((PresheafOfModules.sheafificationAdjunction
              (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app P).app U) x) =
        (((PresheafOfModules.sheafificationAdjunction
              (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app Q).app U)
          ((φ.app U) x) := by
    intro P Q φ U x
    have h := (PresheafOfModules.sheafificationAdjunction
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.naturality φ
    have h2 := congrArg (fun f => (f.app U).hom x) h
    exact h2.symm
  have hcancel : ∀ {A B : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)}
      (i : A ≅ B) {U : Cᵒᵖ} (x : A.val.obj U),
      i.inv.val.app U (i.hom.val.app U x) = x := by
    intro A B i U x
    have h : i.hom ≫ i.inv = 𝟙 A := Iso.hom_inv_id i
    have h2 := congrArg (fun f : A ⟶ A => (f.val.app U).hom x) h
    exact h2
  have hcancel' : ∀ {A B : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)}
      (i : A ≅ B) {U : Cᵒᵖ} (x : B.val.obj U),
      i.hom.val.app U (i.inv.val.app U x) = x := by
    intro A B i U x
    have h : i.inv ≫ i.hom = 𝟙 B := Iso.inv_hom_id i
    have h2 := congrArg (fun f : B ⟶ B => (f.val.app U).hom x) h
    exact h2
  have hInv : ∀ {M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)}
      {U : Cᵒᵖ} (x : M.val.obj U),
      (TauCeti.SheafOfModules.sheafificationIso (TauCeti.SheafOfModules.ringCatSheaf R) M).inv.val.app U x =
        (((PresheafOfModules.sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app M.val).app U) x := by
    intro M U x
    have hc : (TauCeti.SheafOfModules.sheafificationIso
          (TauCeti.SheafOfModules.ringCatSheaf R) M).hom.val.app U
        ((((PresheafOfModules.sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app M.val).app U) x) = x := by
      rw [TauCeti.SheafOfModules.sheafificationIso_hom]
      have h := (PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).right_triangle_components M
      have h2 := congrArg (fun f => (f.app U).hom x) h
      exact h2
    have h2 := hcancel (TauCeti.SheafOfModules.sheafificationIso
        (TauCeti.SheafOfModules.ringCatSheaf R) M)
      (x := (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app M.val).app U) x)
    rw [hc] at h2
    exact h2
  have hCongr : ∀ {M M' N N' : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R)}
      (e : M ≅ M') (f : N ≅ N') {U : Cᵒᵖ}
      (m : M.val.obj U) (n : N.val.obj U),
      ((TauCeti.SheafOfModules.tensorProductCongrLeft R e ≪≫
          TauCeti.SheafOfModules.tensorProductCongrRight R f).hom.val.app U)
        ((TauCeti.SheafOfModules.tensorProductIso R M N).inv.val.app U
          (((PresheafOfModules.sheafificationAdjunction
              (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app (M.val ⊗ N.val)).app U
            (TensorProduct.tmul (↑(R.obj.obj U)) m n))) =
      (TauCeti.SheafOfModules.tensorProductIso R M' N').inv.val.app U
        (((PresheafOfModules.sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app (M'.val ⊗ N'.val)).app U
          (TensorProduct.tmul (↑(R.obj.obj U)) (e.hom.val.app U m) (f.hom.val.app U n))) := by
    intro M M' N N' e f U m n
    simp only [TauCeti.SheafOfModules.tensorProductCongrLeft_hom,
      TauCeti.SheafOfModules.tensorProductCongrRight_hom, Iso.trans_hom,
      SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply]
    rw [hcancel']
    rw [hcancel' (TauCeti.SheafOfModules.tensorProductIso R M N)
      (x := (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app (M.val ⊗ N.val)).app U
        (TensorProduct.tmul (↑(R.obj.obj U)) m n)))]
    rw [hnat (e.hom.val ▷ N.val) (x := TensorProduct.tmul (↑(R.obj.obj U)) m n)]
    rw [hnat (M'.val ◁ f.hom.val)
      (x := ((e.hom.val ▷ N.val).app U) (TensorProduct.tmul (↑(R.obj.obj U)) m n))]
    have hwR : ∀ {A A' : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)}
        (g : A ≅ A') {U : Cᵒᵖ} (a : A.val.obj U) (b : N.val.obj U),
        ((g.hom.val ▷ N.val).app U) (TensorProduct.tmul (↑(R.obj.obj U)) a b) =
          TensorProduct.tmul (↑(R.obj.obj U)) (g.hom.val.app U a) b := by
      intro A A' g U a b
      rfl
    have hwL : ∀ {B B' : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)}
        (g : B ≅ B') {U : Cᵒᵖ} (a : M'.val.obj U) (b : B.val.obj U),
        ((M'.val ◁ g.hom.val).app U) (TensorProduct.tmul (↑(R.obj.obj U)) a b) =
          TensorProduct.tmul (↑(R.obj.obj U)) a (g.hom.val.app U b) := by
      intro A A' g U a b
      rfl
    rw [hwR e m n, hwL f (e.hom.val.app U m) n]
  have hUnitEval : ∀ {U : Cᵒᵖ},
      (((TauCeti.SheafOfModules.sheafificationIso (TauCeti.SheafOfModules.ringCatSheaf R)
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).symm ≪≫
          (PresheafOfModules.sheafification
              (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).mapIso
            (λ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)).val).symm ≪≫
          (TauCeti.SheafOfModules.tensorProductIso R
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).symm).hom.val.app U)
        (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf R).obj.obj U)) =
      (TauCeti.SheafOfModules.tensorProductIso R
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).inv.val.app U
        (((PresheafOfModules.sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
          ((SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)).val ⊗
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)).val)).app U
          (TensorProduct.tmul (↑(R.obj.obj U))
            (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf R).obj.obj U))
            (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf R).obj.obj U)))) := by
    intro U
    have hlam : ∀ {U : Cᵒᵖ},
        (((λ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)).val).inv).app U)
            (1 : ↑(R.obj.obj U)) =
          TensorProduct.tmul (↑(R.obj.obj U))
            (1 : ↑(R.obj.obj U))
            (1 : ↑(R.obj.obj U)) := by
      intro U
      letI : CommRing ↑((TauCeti.SheafOfModules.ringCatSheaf R).obj.obj U) :=
        inferInstanceAs (CommRing ↑(R.obj.obj U))
      exact ModuleCat.MonoidalCategory.leftUnitor_inv_apply _
    have step : ∀ x : (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)).val.obj U,
        ((((TauCeti.SheafOfModules.sheafificationIso (TauCeti.SheafOfModules.ringCatSheaf R)
              (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).symm ≪≫
            (PresheafOfModules.sheafification
                (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).mapIso
              (λ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)).val).symm ≪≫
            (TauCeti.SheafOfModules.tensorProductIso R
              (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))
              (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).symm).hom.val.app U) x) =
          (TauCeti.SheafOfModules.tensorProductIso R
              (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))
              (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).inv.val.app U
            ((((PresheafOfModules.sheafification
                (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).map
              (λ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)).val).inv).val.app U)
              ((TauCeti.SheafOfModules.sheafificationIso (TauCeti.SheafOfModules.ringCatSheaf R)
                  (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).inv.val.app U x)) := by
      intro x
      rfl
    rw [step (x := (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf R).obj.obj U))), hInv (M := SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) (x := (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf R).obj.obj U))), hnat ((λ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)).val).inv)
      (x := (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf R).obj.obj U)))]
    exact congrArg (fun z => (TauCeti.SheafOfModules.tensorProductIso R
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).inv.val.app U
        ((((PresheafOfModules.sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
          ((SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)).val ⊗
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)).val)).app U) z)) hlam
  have hChar : ∀ (n : ℕ) {U : Cᵒᵖ} (tuple : Fin (n + 2) → E.val.obj U),
      (TauCeti.SheafOfModules.nFoldSheafTensorPower R E (n + 2)).2 U tuple =
        (TauCeti.SheafOfModules.tensorProductIso R E
            (TauCeti.SheafOfModules.nFoldSheafTensorPower R E (n + 1)).1).inv.val.app U
          (((PresheafOfModules.sheafificationAdjunction
              (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
            (E.val ⊗ (TauCeti.SheafOfModules.nFoldSheafTensorPower R E (n + 1)).1.val)).app U
            (TensorProduct.tmul (↑(R.obj.obj U)) (tuple 0)
              ((TauCeti.SheafOfModules.nFoldSheafTensorPower R E (n + 1)).2 U
                fun i => tuple i.succ))) := by
    intro n U tuple
    rfl

  induction n using Nat.twoStepInduction with
  | zero =>
      refine ⟨Iso.refl _, fun U => ?_⟩
      rfl
  | one =>
      refine ⟨frame, fun U => ?_⟩
      rfl
  | more n _ih_n ih_succ =>
      obtain ⟨iPrev, hiPrev⟩ := ih_succ
      refine ⟨((TauCeti.SheafOfModules.sheafificationIso (TauCeti.SheafOfModules.ringCatSheaf R)
              (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).symm ≪≫
            (PresheafOfModules.sheafification
                (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).mapIso
              (λ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)).val).symm ≪≫
            (TauCeti.SheafOfModules.tensorProductIso R
              (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))
              (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).symm) ≪≫
          TauCeti.SheafOfModules.tensorProductCongrLeft R frame ≪≫
          TauCeti.SheafOfModules.tensorProductCongrRight R iPrev, fun U => ?_⟩
      show ((TauCeti.SheafOfModules.tensorProductCongrLeft R frame ≪≫
            TauCeti.SheafOfModules.tensorProductCongrRight R iPrev).hom.val.app U)
          ((((TauCeti.SheafOfModules.sheafificationIso (TauCeti.SheafOfModules.ringCatSheaf R)
              (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).symm ≪≫
            (PresheafOfModules.sheafification
                (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).mapIso
              (λ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)).val).symm ≪≫
            (TauCeti.SheafOfModules.tensorProductIso R
              (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))
              (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).symm).hom.val.app U)
          (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf R).obj.obj U))) =
        (TauCeti.SheafOfModules.nFoldSheafTensorPower R E (n + 2)).2 U
          (fun _ => frame.hom.val.app U
            (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf R).obj.obj U)))
      rw [hUnitEval, hCongr frame iPrev
        (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf R).obj.obj U))
        (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf R).obj.obj U)), hiPrev U]
      exact (hChar n (fun _ => frame.hom.val.app U
        (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf R).obj.obj U)))).symm

end HodgeAtoms.Stack

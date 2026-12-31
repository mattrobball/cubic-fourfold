module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.nfold_pure_tensor_frame

public section

open CategoryTheory MonoidalCategory Opposite

namespace HodgeAtoms.Stack

universe u

/-- Pure-tensor frame over a slice: if `frame` trivializes `E` over `W`, then the pure
tensor of the frame section trivializes every tensor power of `E` over `W`, with the
frame isomorphism sending `1` over each `T → W` to the pure tensor of the frame section
at `T`. -/
@[blueprint "nfold_pure_tensor_frame_over"]
theorem nFoldSheafTensorPower_frame_over_of_unitIso
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ Y : C, (J.over Y).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [∀ Y : C, HasWeakSheafify (J.over Y) AddCommGrpCat.{u}]
    [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (E : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R)) (W : C)
    (frame : SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf (R.over W)) ≅
      E.over W) (n : ℕ) :
    ∃ iso : SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf (R.over W)) ≅
        ((TauCeti.SheafOfModules.nFoldSheafTensorPower R E (n + 1)).1).over W,
      ∀ V : (Over W)ᵒᵖ, iso.hom.val.app V
          (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj V)) =
        (TauCeti.SheafOfModules.nFoldSheafTensorPower R E (n + 1)).2
          ((Over.forget W).op.obj V)
          (fun _ => frame.hom.val.app V
            (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj V))) := by
  have hcancel' : ∀ {A B : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)}
      (i : A ≅ B) {U : Cᵒᵖ} (x : B.val.obj U),
      i.hom.val.app U (i.inv.val.app U x) = x := by
    intro A B i U x
    have h : i.inv ≫ i.hom = 𝟙 B := Iso.inv_hom_id i
    have h2 := congrArg (fun f : B ⟶ B => (f.val.app U).hom x) h
    exact h2
  have hnatS : ∀ {S : Sheaf (J.over W) RingCat.{u}} {P Q : PresheafOfModules S.obj}
      (φ : P ⟶ Q) {V : (Over W)ᵒᵖ} (x : P.obj V),
      (((PresheafOfModules.sheafification (𝟙 S.obj)).map φ).val.app V)
          ((((PresheafOfModules.sheafificationAdjunction
              (𝟙 S.obj)).unit.app P).app V) x) =
        (((PresheafOfModules.sheafificationAdjunction
              (𝟙 S.obj)).unit.app Q).app V)
          ((φ.app V) x) := by
    intro S P Q φ V x
    have h := (PresheafOfModules.sheafificationAdjunction
      (𝟙 S.obj)).unit.naturality φ
    have h2 := congrArg (fun f => (f.app V).hom x) h
    exact h2.symm
  have hcancelS : ∀ {S : Sheaf (J.over W) RingCat.{u}} {A B : SheafOfModules.{u} S}
      (i : A ≅ B) {V : (Over W)ᵒᵖ} (x : A.val.obj V),
      i.inv.val.app V (i.hom.val.app V x) = x := by
    intro S A B i V x
    have h : i.hom ≫ i.inv = 𝟙 A := Iso.hom_inv_id i
    have h2 := congrArg (fun f : A ⟶ A => (f.val.app V).hom x) h
    exact h2
  have hcancel'S : ∀ {S : Sheaf (J.over W) RingCat.{u}} {A B : SheafOfModules.{u} S}
      (i : A ≅ B) {V : (Over W)ᵒᵖ} (x : B.val.obj V),
      i.hom.val.app V (i.inv.val.app V x) = x := by
    intro S A B i V x
    have h : i.inv ≫ i.hom = 𝟙 B := Iso.inv_hom_id i
    have h2 := congrArg (fun f : B ⟶ B => (f.val.app V).hom x) h
    exact h2
  have hcS : ∀ {S : Sheaf (J.over W) RingCat.{u}} {M : SheafOfModules.{u} S}
      {V : (Over W)ᵒᵖ} (x : M.val.obj V),
      (TauCeti.SheafOfModules.sheafificationIso S M).hom.val.app V
        ((((PresheafOfModules.sheafificationAdjunction
            (𝟙 S.obj)).unit.app M.val).app V) x) = x := by
    intro S M V x
    rw [TauCeti.SheafOfModules.sheafificationIso_hom]
    have h := (PresheafOfModules.sheafificationAdjunction
      (𝟙 S.obj)).right_triangle_components M
    have h2 := congrArg (fun f => (f.app V).hom x) h
    exact h2
  have hPushToSheafify : ∀ {P : PresheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R).obj}
      {V : (Over W)ᵒᵖ} (x : P.obj ((Over.forget W).op.obj V)),
      (TauCeti.SheafOfModules.pushforwardToSheafify (J := J.over W) (K := J) (Over.forget W)
          (TauCeti.SheafOfModules.ringCatSheaf R) P).app V x =
        (((PresheafOfModules.sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app P).app
          ((Over.forget W).op.obj V)) x := by
    intro P V x
    have h := congrArg (fun f => (f.app V) x)
      (TauCeti.SheafOfModules.toPresheaf_map_pushforwardToSheafify (J := J.over W) (K := J)
        (Over.forget W) (TauCeti.SheafOfModules.ringCatSheaf R) P)
    exact h
  have hPushIsoInv : ∀ {P : PresheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R).obj}
      {V : (Over W)ᵒᵖ} (x : P.obj ((Over.forget W).op.obj V)),
      (TauCeti.SheafOfModules.pushforwardSheafificationIso (J := J.over W) (K := J)
          (Over.forget W) (TauCeti.SheafOfModules.ringCatSheaf R) P).inv.val.app V
        ((((PresheafOfModules.sheafificationAdjunction
            (𝟙 (((Over.forget W).sheafPushforwardContinuous RingCat.{u} (J.over W) J).obj (TauCeti.SheafOfModules.ringCatSheaf R)).obj)).unit.app
          ((PresheafOfModules.pushforward (F := Over.forget W)
              (TauCeti.SheafOfModules.pushforwardRingIso (J := J.over W) (K := J)
                (Over.forget W) (TauCeti.SheafOfModules.ringCatSheaf R)).inv).obj P)).app V) x) =
        (((PresheafOfModules.sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app P).app
          ((Over.forget W).op.obj V)) x := by
    intro P V x
    have step : ∀ y, (TauCeti.SheafOfModules.pushforwardSheafificationIso (J := J.over W) (K := J)
            (Over.forget W) (TauCeti.SheafOfModules.ringCatSheaf R) P).inv.val.app V y =
        (TauCeti.SheafOfModules.sheafificationIso (((Over.forget W).sheafPushforwardContinuous RingCat.{u} (J.over W) J).obj (TauCeti.SheafOfModules.ringCatSheaf R))
            ((SheafOfModules.pushforward (J := J.over W) (K := J) (F := Over.forget W) (𝟙 _)).obj
              ((PresheafOfModules.sheafification
                  (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).obj P))).hom.val.app V
          (((PresheafOfModules.sheafification (𝟙 (((Over.forget W).sheafPushforwardContinuous RingCat.{u} (J.over W) J).obj (TauCeti.SheafOfModules.ringCatSheaf R)).obj)).map
              (TauCeti.SheafOfModules.pushforwardToSheafify (J := J.over W) (K := J)
                (Over.forget W) (TauCeti.SheafOfModules.ringCatSheaf R) P)).val.app V y) := by
      intro y
      rw [TauCeti.SheafOfModules.pushforwardSheafificationIso_inv]
      rfl
    rw [step (((((PresheafOfModules.sheafificationAdjunction (𝟙 (((Over.forget W).sheafPushforwardContinuous RingCat.{u} (J.over W) J).obj (TauCeti.SheafOfModules.ringCatSheaf R)).obj)).unit.app ((PresheafOfModules.pushforward (F := Over.forget W) (TauCeti.SheafOfModules.pushforwardRingIso (J := J.over W) (K := J) (Over.forget W) (TauCeti.SheafOfModules.ringCatSheaf R)).inv).obj P)).app V) x)), hnatS (S := (((Over.forget W).sheafPushforwardContinuous RingCat.{u} (J.over W) J).obj (TauCeti.SheafOfModules.ringCatSheaf R)))
      (TauCeti.SheafOfModules.pushforwardToSheafify (J := J.over W) (K := J) (Over.forget W)
        (TauCeti.SheafOfModules.ringCatSheaf R) P) (x := x), hPushToSheafify]
    exact hcS (S := (((Over.forget W).sheafPushforwardContinuous RingCat.{u} (J.over W) J).obj (TauCeti.SheafOfModules.ringCatSheaf R))) (M := ((SheafOfModules.pushforward (J := J.over W) (K := J) (F := Over.forget W) (𝟙 _)).obj ((PresheafOfModules.sheafification (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).obj P))) (x := (((PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app P).app
      ((Over.forget W).op.obj V)) x)


  have hPushIsoHom : ∀ {P : PresheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R).obj}
      {V : (Over W)ᵒᵖ} (x : P.obj ((Over.forget W).op.obj V)),
      (TauCeti.SheafOfModules.pushforwardSheafificationIso (J := J.over W) (K := J)
          (Over.forget W) (TauCeti.SheafOfModules.ringCatSheaf R) P).hom.val.app V
        ((((PresheafOfModules.sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app P).app
          ((Over.forget W).op.obj V)) x) =
        ((((PresheafOfModules.sheafificationAdjunction
            (𝟙 (((Over.forget W).sheafPushforwardContinuous RingCat.{u} (J.over W) J).obj (TauCeti.SheafOfModules.ringCatSheaf R)).obj)).unit.app
          ((PresheafOfModules.pushforward (F := Over.forget W)
              (TauCeti.SheafOfModules.pushforwardRingIso (J := J.over W) (K := J)
                (Over.forget W) (TauCeti.SheafOfModules.ringCatSheaf R)).inv).obj P)).app V) x) := by
    intro P V x
    have h := hcancel'S (S := (((Over.forget W).sheafPushforwardContinuous RingCat.{u} (J.over W) J).obj (TauCeti.SheafOfModules.ringCatSheaf R)))
      (TauCeti.SheafOfModules.pushforwardSheafificationIso (J := J.over W) (K := J)
        (Over.forget W) (TauCeti.SheafOfModules.ringCatSheaf R) P)
      (x := ((((PresheafOfModules.sheafificationAdjunction
          (𝟙 (((Over.forget W).sheafPushforwardContinuous RingCat.{u} (J.over W) J).obj (TauCeti.SheafOfModules.ringCatSheaf R)).obj)).unit.app
        ((PresheafOfModules.pushforward (F := Over.forget W)
            (TauCeti.SheafOfModules.pushforwardRingIso (J := J.over W) (K := J)
              (Over.forget W) (TauCeti.SheafOfModules.ringCatSheaf R)).inv).obj P)).app V) x))
    rw [hPushIsoInv (x := x)] at h
    exact h
  have hOverPure : ∀ {M N : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R)}
      {V : (Over W)ᵒᵖ}
      (m : M.val.obj ((Over.forget W).op.obj V)) (n : N.val.obj ((Over.forget W).op.obj V)),
      (TauCeti.SheafOfModules.overTensorProductIso R M N W).hom.val.app V
        ((TauCeti.SheafOfModules.tensorProductIso R M N).inv.val.app ((Over.forget W).op.obj V)
          (((PresheafOfModules.sheafificationAdjunction
              (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app (M.val ⊗ N.val)).app
            ((Over.forget W).op.obj V)
            (TensorProduct.tmul (↑(R.obj.obj ((Over.forget W).op.obj V))) m n))) =
      (TauCeti.SheafOfModules.tensorProductIso (R.over W) (M.over W) (N.over W)).inv.val.app V
        (((PresheafOfModules.sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj)).unit.app
          ((M.over W).val ⊗ (N.over W).val)).app V
          (TensorProduct.tmul (↑((R.over W).obj.obj V)) m n)) := by
    intro M N V m n
    have step : ∀ y, (TauCeti.SheafOfModules.overTensorProductIso R M N W).hom.val.app V y =
        (TauCeti.SheafOfModules.tensorProductIso (R.over W) (M.over W) (N.over W)).inv.val.app V
          ((((PresheafOfModules.sheafification
                (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj)).map
              (Functor.Monoidal.μIso
                (PresheafOfModules.pushforward₀OfCommRingCat (Over.forget W) R.obj)
                M.val N.val).inv).val.app V
            ((TauCeti.SheafOfModules.pushforwardSheafificationIso (J := J.over W) (K := J)
                (Over.forget W) (TauCeti.SheafOfModules.ringCatSheaf R) (M.val ⊗ N.val)).hom.val.app V
              (((TauCeti.SheafOfModules.pushforwardModule (J := J.over W) (K := J)
                    (Over.forget W) R).map
                  (TauCeti.SheafOfModules.tensorProductIso R M N).hom).val.app V y)))) := by
      intro y
      rw [TauCeti.SheafOfModules.overTensorProductIso_hom]
      rfl
    have h1 : (((TauCeti.SheafOfModules.pushforwardModule (J := J.over W) (K := J)
            (Over.forget W) R).map
          (TauCeti.SheafOfModules.tensorProductIso R M N).hom).val.app V
        ((TauCeti.SheafOfModules.tensorProductIso R M N).inv.val.app ((Over.forget W).op.obj V)
          (((PresheafOfModules.sheafificationAdjunction
              (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app (M.val ⊗ N.val)).app
            ((Over.forget W).op.obj V)
            (TensorProduct.tmul (↑(R.obj.obj ((Over.forget W).op.obj V))) m n)))) =
        (TauCeti.SheafOfModules.tensorProductIso R M N).hom.val.app ((Over.forget W).op.obj V)
          ((TauCeti.SheafOfModules.tensorProductIso R M N).inv.val.app ((Over.forget W).op.obj V)
            (((PresheafOfModules.sheafificationAdjunction
                (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app (M.val ⊗ N.val)).app
              ((Over.forget W).op.obj V)
              (TensorProduct.tmul (↑(R.obj.obj ((Over.forget W).op.obj V))) m n))) := rfl
    rw [step (y := ((TauCeti.SheafOfModules.tensorProductIso R M N).inv.val.app
        ((Over.forget W).op.obj V)
        (((PresheafOfModules.sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app (M.val ⊗ N.val)).app
          ((Over.forget W).op.obj V)
          (TensorProduct.tmul (↑(R.obj.obj ((Over.forget W).op.obj V))) m n)))), h1,
      hcancel' (TauCeti.SheafOfModules.tensorProductIso R M N)
      (x := (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app (M.val ⊗ N.val)).app
        ((Over.forget W).op.obj V)
        (TensorProduct.tmul (↑(R.obj.obj ((Over.forget W).op.obj V))) m n))),
      hPushIsoHom (P := M.val ⊗ N.val) (x := TensorProduct.tmul (↑(R.obj.obj ((Over.forget W).op.obj V))) m n)]
    have hn := hnatS (S := TauCeti.SheafOfModules.ringCatSheaf (R.over W))
        ((Functor.Monoidal.μIso
            (PresheafOfModules.pushforward₀OfCommRingCat (Over.forget W) R.obj)
            M.val N.val).inv)
        (x := TensorProduct.tmul (↑(R.obj.obj ((Over.forget W).op.obj V))) m n)
    exact congrArg (fun z => (TauCeti.SheafOfModules.tensorProductIso (R.over W) (M.over W)
      (N.over W)).inv.val.app V z) hn

  have hCongrOverR : ∀ {M N N' : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf (R.over W))}
      (f : N ≅ N') {V : (Over W)ᵒᵖ} (m : M.val.obj V) (n : N.val.obj V),
      (TauCeti.SheafOfModules.tensorProductCongrRight (R.over W) f).hom.val.app V
        ((TauCeti.SheafOfModules.tensorProductIso (R.over W) M N).inv.val.app V
          (((PresheafOfModules.sheafificationAdjunction
              (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj)).unit.app (M.val ⊗ N.val)).app V
            (TensorProduct.tmul (↑((R.over W).obj.obj V)) m n))) =
      (TauCeti.SheafOfModules.tensorProductIso (R.over W) M N').inv.val.app V
        (((PresheafOfModules.sheafificationAdjunction
            (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj)).unit.app (M.val ⊗ N'.val)).app V
          (TensorProduct.tmul (↑((R.over W).obj.obj V)) m (f.hom.val.app V n))) := by
    intro M N N' f V m n
    simp only [TauCeti.SheafOfModules.tensorProductCongrRight_hom,
      SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply]
    rw [hcancel'S (S := TauCeti.SheafOfModules.ringCatSheaf (R.over W))
      (TauCeti.SheafOfModules.tensorProductIso (R.over W) M N)
      (x := (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj)).unit.app (M.val ⊗ N.val)).app V
        (TensorProduct.tmul (↑((R.over W).obj.obj V)) m n)))]
    rw [hnatS (S := TauCeti.SheafOfModules.ringCatSheaf (R.over W)) (M.val ◁ f.hom.val)
      (x := TensorProduct.tmul (↑((R.over W).obj.obj V)) m n)]
    rfl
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

  have hCharOver : ∀ (n : ℕ) {V : (Over W)ᵒᵖ} (tuple : Fin (n + 2) → (E.over W).val.obj V),
      (TauCeti.SheafOfModules.nFoldSheafTensorPower (R.over W) (E.over W) (n + 2)).2 V tuple =
        (TauCeti.SheafOfModules.tensorProductIso (R.over W) (E.over W)
            (TauCeti.SheafOfModules.nFoldSheafTensorPower (R.over W) (E.over W) (n + 1)).1).inv.val.app V
          (((PresheafOfModules.sheafificationAdjunction
              (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj)).unit.app
            ((E.over W).val ⊗ (TauCeti.SheafOfModules.nFoldSheafTensorPower (R.over W) (E.over W) (n + 1)).1.val)).app V
            (TensorProduct.tmul (↑((R.over W).obj.obj V)) (tuple 0)
              ((TauCeti.SheafOfModules.nFoldSheafTensorPower (R.over W) (E.over W) (n + 1)).2 V
                fun i => tuple i.succ))) := by
    intro n V tuple
    rfl

  have hTransport : ∀ n : ℕ, ∃ iso : ((TauCeti.SheafOfModules.nFoldSheafTensorPower R E (n + 1)).1).over W ≅
        (TauCeti.SheafOfModules.nFoldSheafTensorPower (R.over W) (E.over W) (n + 1)).1,
      ∀ (V : (Over W)ᵒᵖ) (tuple : Fin (n + 1) → E.val.obj ((Over.forget W).op.obj V)),
        iso.hom.val.app V ((TauCeti.SheafOfModules.nFoldSheafTensorPower R E (n + 1)).2
            ((Over.forget W).op.obj V) tuple) =
          (TauCeti.SheafOfModules.nFoldSheafTensorPower (R.over W) (E.over W) (n + 1)).2 V
            (fun i => tuple i) := by
    intro n
    induction n with
    | zero =>
        exact ⟨Iso.refl _, fun V tuple => rfl⟩
    | succ n ih_succ =>
        obtain ⟨iPrev, hiPrev⟩ := ih_succ
        refine ⟨TauCeti.SheafOfModules.overTensorProductIso R E
              (TauCeti.SheafOfModules.nFoldSheafTensorPower R E (n + 1)).1 W ≪≫
            TauCeti.SheafOfModules.tensorProductCongrRight (R.over W) iPrev, fun V tuple => ?_⟩
        show (TauCeti.SheafOfModules.tensorProductCongrRight (R.over W) iPrev).hom.val.app V
            ((TauCeti.SheafOfModules.overTensorProductIso R E
                (TauCeti.SheafOfModules.nFoldSheafTensorPower R E (n + 1)).1 W).hom.val.app V
              ((TauCeti.SheafOfModules.nFoldSheafTensorPower R E (n + 2)).2
                ((Over.forget W).op.obj V) tuple)) =
          (TauCeti.SheafOfModules.nFoldSheafTensorPower (R.over W) (E.over W) (n + 2)).2 V
            (fun i => tuple i)
        rw [hChar n tuple, hOverPure]
        rw [hCongrOverR (M := E.over W) iPrev (tuple 0)
          ((TauCeti.SheafOfModules.nFoldSheafTensorPower R E (n + 1)).2
            ((Over.forget W).op.obj V) (fun i => tuple i.succ))]
        refine Eq.trans ?_ (hCharOver n (fun i => tuple i)).symm
        exact congrArg (fun z => (TauCeti.SheafOfModules.tensorProductIso (R.over W) (E.over W)
            (TauCeti.SheafOfModules.nFoldSheafTensorPower (R.over W) (E.over W) (n + 1)).1).inv.val.app V
          (((PresheafOfModules.sheafificationAdjunction
              (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj)).unit.app
            ((E.over W).val ⊗
              (TauCeti.SheafOfModules.nFoldSheafTensorPower (R.over W) (E.over W) (n + 1)).1.val)).app V
            (TensorProduct.tmul (↑((R.over W).obj.obj V)) (tuple 0) z)))
          (hiPrev V (fun i => tuple i.succ))
  obtain ⟨isoPow, hPow⟩ := hTransport n
  obtain ⟨isoOver, hIsoOver⟩ :=
    nFoldSheafTensorPower_frame_of_unitIso (R.over W) (E.over W) frame (n + 1)
  refine ⟨isoOver ≪≫ isoPow.symm, fun V => ?_⟩
  show isoPow.inv.val.app V (isoOver.hom.val.app V
      (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj V))) =
    (TauCeti.SheafOfModules.nFoldSheafTensorPower R E (n + 1)).2 ((Over.forget W).op.obj V)
      (fun _ => frame.hom.val.app V
        (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj V)))
  rw [hIsoOver V]
  have key := hcancelS (S := TauCeti.SheafOfModules.ringCatSheaf (R.over W)) isoPow
    (x := (TauCeti.SheafOfModules.nFoldSheafTensorPower R E (n + 1)).2 ((Over.forget W).op.obj V)
      (fun _ => frame.hom.val.app V
        (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj V))))
  exact (congrArg (isoPow.inv.val.app V) (hPow V (fun _ => frame.hom.val.app V
      (1 : ↑((TauCeti.SheafOfModules.ringCatSheaf (R.over W)).obj.obj V))))).symm.trans key

end HodgeAtoms.Stack

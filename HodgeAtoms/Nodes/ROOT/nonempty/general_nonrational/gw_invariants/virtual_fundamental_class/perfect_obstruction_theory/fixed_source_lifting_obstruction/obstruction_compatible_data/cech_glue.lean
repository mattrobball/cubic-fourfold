module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_etale_class
import Mathlib.CategoryTheory.Sites.CoversTop.Basic

public section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.Stack

universe w v u

set_option quotPrecheck false

/-- If the image under `S.g` of a Čech zero-cochain `t` on a cover has coboundary equal to the
image under `S.f` of the section-difference cocycle of local sections `s`, then the images of
`t` in the quotient sheaf `S.X₃` glue to a global section `qΓ`. -/
theorem exists_glue_of_cech_lift
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasFiniteProducts (WithTerminal C)]
    [HasSheafify J AddCommGrpCat.{max u v w}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{max u v w})}
    {ι : Type (max u v w)} (U : ι → C) (hU : J.CoversTop U)
    (P : HodgeAtoms.PseudoTorsor ((abelianSheafToGrpSheaf J).obj S.X₁))
    (s : ∀ i, P.sheaf.obj.obj (op (U i)))
    (t : ((cechComplexFunctor (WithTerminal.incl.obj ∘ U)).obj
        (HodgeAtoms.siteCechPresheaf.obj S.X₂)).X 0)
    (ht : ((cechComplexFunctor (WithTerminal.incl.obj ∘ U)).obj
        (HodgeAtoms.siteCechPresheaf.obj S.X₂)).d 0 1 t =
      ((cechComplexFunctor (WithTerminal.incl.obj ∘ U)).map
          (HodgeAtoms.siteCechPresheaf.map S.f)).f 1
        ((P.withTerminal S.X₁).sectionDifferenceCechCochain
          (WithTerminal.incl.obj ∘ U) s)) :
    let U' := WithTerminal.incl.obj ∘ U
    let A : Sheaf J AddCommGrpCat.{max u v w} ⥤ (WithTerminal C)ᵒᵖ ⥤ AddCommGrpCat.{max u v w} :=
      HodgeAtoms.siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w})
    let tg : ((cechComplexFunctor U').obj (A.obj S.X₃)).X 0 :=
      ((cechComplexFunctor U').map (A.map S.g)).f 0 t
    ∃ qΓ : (Sheaf.Γ J AddCommGrpCat.{max u v w}).obj S.X₃,
      ∀ i, S.X₃.ΓRes (op (U i)) qΓ =
        (A.obj S.X₃).map
          (Pi.lift (fun _ : Fin 1 => 𝟙 (WithTerminal.incl.obj (U i)))).op
          (Pi.π (fun b : Fin 1 → ι =>
            (A.obj S.X₃).obj (op (∏ᶜ fun j : Fin 1 =>
              WithTerminal.incl.obj (U (b j)))))
            (fun _ => i) tg) := by
  let U' := WithTerminal.incl.obj ∘ U
  let A : Sheaf J AddCommGrpCat.{max u v w} ⥤ (WithTerminal C)ᵒᵖ ⥤ AddCommGrpCat.{max u v w} :=
    HodgeAtoms.siteCechPresheaf (J := J) (D := AddCommGrpCat.{max u v w})
  let tg : ((cechComplexFunctor U').obj (A.obj S.X₃)).X 0 :=
    ((cechComplexFunctor U').map (A.map S.g)).f 0 t
  let x : ∀ i, (S.X₃.obj ⋙ forget AddCommGrpCat.{max u v w}).obj (op (U i)) := fun i =>
    show (S.X₃.obj ⋙ forget AddCommGrpCat.{max u v w}).obj (op (U i)) from
      (A.obj S.X₃).map
        (Pi.lift (fun _ : Fin 1 => 𝟙 (WithTerminal.incl.obj (U i)))).op
        (Pi.π (fun b : Fin 1 → ι =>
          (A.obj S.X₃).obj (op (∏ᶜ fun j : Fin 1 =>
            WithTerminal.incl.obj (U (b j)))))
          (fun _ => i) tg)
  have fin1_restrict_A :
      ∀ (g : Fin 1 → ι) {W : WithTerminal C} (L : W ⟶ ∏ᶜ (U' ∘ g)),
        (A.obj S.X₃).map L.op
            (Pi.π (fun t : Fin 1 → ι =>
              (A.obj S.X₃).obj (op (∏ᶜ fun j => U' (t j)))) g tg) =
          (A.obj S.X₃).map
              (L ≫ Pi.π (U' ∘ g) 0 ≫ Pi.lift (fun _ : Fin 1 => 𝟙 (U' (g 0)))).op
            (Pi.π (fun t : Fin 1 → ι =>
              (A.obj S.X₃).obj (op (∏ᶜ fun j => U' (t j)))) (fun _ => g 0) tg) := by
    intro g W L
    obtain ⟨i, rfl⟩ : ∃ i, g = fun _ => i := ⟨g 0, funext fun j => by rw [Subsingleton.elim j 0]⟩
    have hL : L ≫ Pi.π (U' ∘ fun _ : Fin 1 => i) 0 ≫ Pi.lift (fun _ : Fin 1 => 𝟙 (U' i)) = L :=
      Pi.hom_ext _ _ fun j => by rw [Subsingleton.elim j 0]; simp; rfl
    rw [hL]
  have fin1_restrict'_A :
      ∀ (g : Fin 1 → ι) {W : WithTerminal C} (L : W ⟶ ∏ᶜ (U' ∘ g))
        (p : W ⟶ U' (g 0)),
        L ≫ Pi.π (U' ∘ g) 0 = p →
        (A.obj S.X₃).map L.op
            (Pi.π (fun t : Fin 1 → ι =>
              (A.obj S.X₃).obj (op (∏ᶜ fun j => U' (t j)))) g tg) =
          (A.obj S.X₃).map p.op
            ((A.obj S.X₃).map (Pi.lift (fun _ : Fin 1 => 𝟙 (U' (g 0)))).op
              (Pi.π (fun t : Fin 1 → ι =>
                (A.obj S.X₃).obj (op (∏ᶜ fun j => U' (t j)))) (fun _ => g 0) tg)) := by
    intro g W L p hp
    rw [fin1_restrict_A g L, ← hp, ← Functor.map_comp_apply, ← op_comp, Category.assoc]
    rfl
  have hA0 : A.map (0 : S.X₁ ⟶ S.X₃) = 0 := by
    apply NatTrans.ext
    funext W
    obtain ⟨W⟩ := W
    cases W <;> simp [A, HodgeAtoms.siteCechPresheaf]
    all_goals rfl
  have hfg : A.map S.f ≫ A.map S.g = 0 := by
    rw [← A.map_comp, S.zero, hA0]
  have hcomp0 : ∀ (W : (WithTerminal C)ᵒᵖ) (y : (A.obj S.X₁).obj W),
      (A.map S.g).app W ((A.map S.f).app W y) = 0 := by
    intro W y
    have h := congrArg (fun (φ : A.obj S.X₁ ⟶ A.obj S.X₃) => φ.app W) hfg
    simp only [NatTrans.comp_app, NatTrans.app_zero] at h
    have h2 := congrArg (fun (f : (A.obj S.X₁).obj W ⟶ (A.obj S.X₃).obj W) =>
      (ConcreteCategory.hom f) y) h
    simpa [CategoryTheory.ConcreteCategory.comp_apply] using h2
  have hcompat : Presheaf.FamilyOfElementsOnObjects.IsCompatible
      (F := S.X₃.obj ⋙ forget AddCommGrpCat.{max u v w}) (Y := U) x := by
    intro Z i j f g
    change (ConcreteCategory.hom (S.X₃.obj.map f.op)) (x i) =
      (ConcreteCategory.hom (S.X₃.obj.map g.op)) (x j)
    let a : Fin 2 → ι := Fin.cons i (fun _ : Fin 1 => j)
    let δ := (P.withTerminal S.X₁).sectionDifferenceCechCochain U' s
    let K2 := (cechComplexFunctor U').obj (A.obj S.X₂)
    let K3 := (cechComplexFunctor U').obj (A.obj S.X₃)
    have hchain : K3.d 0 1 tg =
        ((cechComplexFunctor U').map (A.map S.g)).f 1
          (((cechComplexFunctor U').map (A.map S.f)).f 1 δ) := by
      have hcomm := ((cechComplexFunctor U').map (A.map S.g)).comm 0 1
      have hc := congrArg (fun (φ : K2.X 0 ⟶ K3.X 1) =>
          (ConcreteCategory.hom φ) t) hcomm
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hc
      change K3.d 0 1 tg = _
      rw [hc, ht]
    let W : (WithTerminal C)ᵒᵖ := op (∏ᶜ fun m : Fin 2 => U' (a m))
    have hzero : (ConcreteCategory.hom (Pi.π (fun t : Fin 2 → ι =>
        (A.obj S.X₃).obj (op (∏ᶜ fun m => U' (t m)))) a)) (K3.d 0 1 tg) = 0 := by
      rw [hchain]
      have e_g := congrArg (fun (φ : ((cechComplexFunctor U').obj (A.obj S.X₂)).X 1 ⟶
          (A.obj S.X₃).obj W) =>
            (ConcreteCategory.hom φ)
              ((ConcreteCategory.hom (((cechComplexFunctor U').map (A.map S.f)).f 1)) δ))
        (TauCeti.CategoryTheory.cechComplexFunctor_map_f_π U' (A.obj S.X₂) (A.map S.g) 1 a)
      erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e_g
      have e_f := congrArg (fun (φ : ((cechComplexFunctor U').obj (A.obj S.X₁)).X 1 ⟶
          (A.obj S.X₂).obj W) =>
            (ConcreteCategory.hom φ) δ)
        (TauCeti.CategoryTheory.cechComplexFunctor_map_f_π U' (A.obj S.X₁) (A.map S.f) 1 a)
      erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e_f
      calc
        (ConcreteCategory.hom (Pi.π (fun t : Fin 2 → ι =>
            (A.obj S.X₃).obj (op (∏ᶜ fun m => U' (t m)))) a))
          ((ConcreteCategory.hom (((cechComplexFunctor U').map (A.map S.g)).f 1))
            ((ConcreteCategory.hom (((cechComplexFunctor U').map (A.map S.f)).f 1)) δ))
            = (A.map S.g).app W ((ConcreteCategory.hom (Pi.π (fun t : Fin 2 → ι =>
                (A.obj S.X₂).obj (op (∏ᶜ fun m => U' (t m)))) a))
                ((ConcreteCategory.hom (((cechComplexFunctor U').map (A.map S.f)).f 1)) δ)) := e_g
        _ = (A.map S.g).app W ((A.map S.f).app W ((ConcreteCategory.hom (Pi.π (fun t : Fin 2 → ι =>
                (A.obj S.X₁).obj (op (∏ᶜ fun m => U' (t m)))) a)) δ)) := by erw [e_f]; rfl
        _ = 0 := hcomp0 W _
    have key := ConcreteCategory.congr_hom
      (TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_cechXIso_hom_π U' (A.obj S.X₃) 0 a) tg
    rw [Fin.sum_univ_two] at key
    have hci : ∀ (b : Fin 1 → ι),
        (TauCeti.CategoryTheory.cechXIso U' (A.obj S.X₃) 0).hom ≫
          Pi.π (fun a : Fin 1 → ι =>
            (A.obj S.X₃).obj (op (∏ᶜ fun j => U' (a j)))) b =
        Pi.π (fun a : Fin 1 → ι =>
            (A.obj S.X₃).obj (op (∏ᶜ fun j => U' (a j)))) b := by
      intro b
      exact TauCeti.CategoryTheory.cechXIso_hom_π (U := U') (P := A.obj S.X₃) (n := 0) b
    have hci1 : ∀ (b : Fin 2 → ι),
        (TauCeti.CategoryTheory.cechXIso U' (A.obj S.X₃) (0 + 1)).hom ≫
          Pi.π (fun a : Fin 2 → ι =>
            (A.obj S.X₃).obj (op (∏ᶜ fun j => U' (a j)))) b =
        Pi.π (fun a : Fin 2 → ι =>
            (A.obj S.X₃).obj (op (∏ᶜ fun j => U' (a j)))) b := by
      intro b
      exact TauCeti.CategoryTheory.cechXIso_hom_π (U := U') (P := A.obj S.X₃) (n := 1) b
    rw [hci1 a] at key
    simp only [← Category.assoc] at key
    rw [hci (a ∘ Fin.succAbove (0 : Fin 2)),
      hci (a ∘ Fin.succAbove (1 : Fin 2))] at key
    have hsum := key.symm.trans hzero
    have hz : ∀ (n : ℤ) {A B : AddCommGrpCat.{max u v w}} (f : A ⟶ B) (x : A),
        (n • f) x = n • f x := by
      intro n A B f x
      suffices h : (n • f).hom x = n • f.hom x by exact h
      rw [AddCommGrpCat.hom_zsmul, AddMonoidHom.zsmul_apply]
    erw [AddCommGrpCat.hom_add_apply, hz, hz] at hsum
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul] at hsum
    have hsub : (ConcreteCategory.hom (Pi.π (fun t : Fin 1 → ι =>
          (A.obj S.X₃).obj (op (∏ᶜ fun m => U' (t m)))) (a ∘ Fin.succAbove (0 : Fin 2)) ≫
        (A.obj S.X₃).map (Pi.lift fun x : Fin 1 =>
          Pi.π (fun m : Fin 2 => U' (a m)) (Fin.succAbove (0 : Fin 2) x)).op)) tg -
        (ConcreteCategory.hom (Pi.π (fun t : Fin 1 → ι =>
          (A.obj S.X₃).obj (op (∏ᶜ fun m => U' (t m)))) (a ∘ Fin.succAbove (1 : Fin 2)) ≫
        (A.obj S.X₃).map (Pi.lift fun x : Fin 1 =>
          Pi.π (fun m : Fin 2 => U' (a m)) (Fin.succAbove (1 : Fin 2) x)).op)) tg = 0 := by
      rw [sub_eq_add_neg]
      convert hsum using 1
    let qj : (∏ᶜ fun m : Fin 2 => U' (a m)) ⟶ U' j :=
      Pi.π (fun m : Fin 2 => U' (a m)) 1
    let qi : (∏ᶜ fun m : Fin 2 => U' (a m)) ⟶ U' i :=
      Pi.π (fun m : Fin 2 => U' (a m)) 0
    have hm0 : (ConcreteCategory.hom (Pi.π (fun t : Fin 1 → ι =>
        (A.obj S.X₃).obj (op (∏ᶜ fun m => U' (t m)))) (a ∘ Fin.succAbove (0 : Fin 2)) ≫
        (A.obj S.X₃).map (Pi.lift fun x : Fin 1 =>
          Pi.π (fun m : Fin 2 => U' (a m)) (Fin.succAbove (0 : Fin 2) x)).op)) tg =
        (A.obj S.X₃).map qj.op (x j) := by
      erw [CategoryTheory.ConcreteCategory.comp_apply]
      exact fin1_restrict'_A (a ∘ Fin.succAbove (0 : Fin 2))
        (Pi.lift fun x : Fin 1 =>
          Pi.π (fun m : Fin 2 => U' (a m)) (Fin.succAbove (0 : Fin 2) x))
        qj (by erw [Pi.lift_comp_π]; rfl)
    have hm1 : (ConcreteCategory.hom (Pi.π (fun t : Fin 1 → ι =>
        (A.obj S.X₃).obj (op (∏ᶜ fun m => U' (t m)))) (a ∘ Fin.succAbove (1 : Fin 2)) ≫
        (A.obj S.X₃).map (Pi.lift fun x : Fin 1 =>
          Pi.π (fun m : Fin 2 => U' (a m)) (Fin.succAbove (1 : Fin 2) x)).op)) tg =
        (A.obj S.X₃).map qi.op (x i) := by
      erw [CategoryTheory.ConcreteCategory.comp_apply]
      exact fin1_restrict'_A (a ∘ Fin.succAbove (1 : Fin 2))
        (Pi.lift fun x : Fin 1 =>
          Pi.π (fun m : Fin 2 => U' (a m)) (Fin.succAbove (1 : Fin 2) x))
        qi (by erw [Pi.lift_comp_π]; rfl)
    rw [hm0, hm1] at hsub
    have heq : (A.obj S.X₃).map qj.op (x j) = (A.obj S.X₃).map qi.op (x i) :=
      sub_eq_zero.mp hsub
    let legs : ∀ m : Fin 2, WithTerminal.incl.obj Z ⟶ U' (a m) :=
      Fin.cons (WithTerminal.incl.map f) (Fin.cons (WithTerminal.incl.map g) (fun k => k.elim0))
    let h : WithTerminal.incl.obj Z ⟶ ∏ᶜ fun m : Fin 2 => U' (a m) := Pi.lift legs
    have hqj : h ≫ qj = WithTerminal.incl.map g := by
      change (Pi.lift legs) ≫ Pi.π (fun m : Fin 2 => U' (a m)) 1 = WithTerminal.incl.map g
      erw [Pi.lift_comp_π]
      rfl
    have hqi : h ≫ qi = WithTerminal.incl.map f := by
      change (Pi.lift legs) ≫ Pi.π (fun m : Fin 2 => U' (a m)) 0 = WithTerminal.incl.map f
      erw [Pi.lift_comp_π]
      rfl
    have happly := congrArg (fun y => (A.obj S.X₃).map h.op y) heq
    have hlhs : (A.obj S.X₃).map h.op ((A.obj S.X₃).map qj.op (x j)) =
        S.X₃.obj.map g.op (x j) := by
      rw [← CategoryTheory.ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hqj]
      rfl
    have hrhs : (A.obj S.X₃).map h.op ((A.obj S.X₃).map qi.op (x i)) =
        S.X₃.obj.map f.op (x i) := by
      rw [← CategoryTheory.ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hqi]
      rfl
    exact (hlhs.symm.trans (happly.trans hrhs)).symm
  have hSheafType : Presheaf.IsSheaf J (S.X₃.obj ⋙ forget AddCommGrpCat.{max u v w}) :=
    CategoryTheory.GrothendieckTopology.HasSheafCompose.isSheaf
      (F := forget AddCommGrpCat.{max u v w}) S.X₃.obj S.X₃.property
  let sec := hcompat.section_ hU hSheafType
  let cone : Cone S.X₃.obj :=
    { pt := AddCommGrpCat.of (ULift.{max u v w, 0} ℤ)
      π :=
        { app := fun W =>
            (AddCommGrpCat.uliftZMultiplesAddEquiv (S.X₃.obj.obj W)).symm (sec.val W)
          naturality := by
            intro W W' f
            apply ConcreteCategory.hom_ext
            intro x
            rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
            rw [Functor.const_obj_map]
            change (AddCommGrpCat.uliftZMultiplesAddEquiv (S.X₃.obj.obj W')).symm (sec.val W') x =
              (ConcreteCategory.hom (S.X₃.obj.map f))
                ((AddCommGrpCat.uliftZMultiplesAddEquiv (S.X₃.obj.obj W)).symm (sec.val W) x)
            rw [AddCommGrpCat.uliftZMultiplesAddEquiv_symm_apply_hom_apply,
              AddCommGrpCat.uliftZMultiplesAddEquiv_symm_apply_hom_apply, map_zsmul]
            congr 1
            simpa using (sec.property f).symm } }
  let lift := (Sheaf.isLimitConeΓ S.X₃).lift cone
  let qΓ : (Sheaf.Γ J AddCommGrpCat.{max u v w}).obj S.X₃ :=
    (AddCommGrpCat.uliftZMultiplesAddEquiv _) lift
  refine ⟨qΓ, ?_⟩
  intro i
  change S.X₃.ΓRes (op (U i)) qΓ = x i
  have hfac := (Sheaf.isLimitConeΓ S.X₃).fac cone (op (U i))
  have h := congrArg (fun (φ : AddCommGrpCat.of (ULift.{max u v w, 0} ℤ) ⟶
      S.X₃.obj.obj (op (U i))) => (ConcreteCategory.hom φ) (ULift.up 1)) hfac
  rw [ConcreteCategory.comp_apply] at h
  dsimp only [qΓ, lift] at h
  rw [AddCommGrpCat.uliftZMultiplesAddEquiv_symm_apply_one] at h
  have hx := hcompat.section_apply hU hSheafType i
  rw [← hx]
  exact h

end HodgeAtoms.Stack

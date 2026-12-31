module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.cech_cochain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.section_difference_laws
import TauCeti.Algebra.Category.Grp.ForgetCorepresentable

@[expose] public section

open CategoryTheory Limits Opposite TauCeti.CategoryTheory

namespace HodgeAtoms.PseudoTorsor

universe w v u

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {J : GrothendieckTopology C}
  {F : Sheaf J AddCommGrpCat.{w}} {ι : Type w}

/-- Additive form of the section difference. -/
private noncomputable def addDiff (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F)) {W : Cᵒᵖ}
    (p q : P.sheaf.obj.obj W) : F.obj.obj W :=
  ((abelianSheafToGrpSheafObjEquiv F W).symm (P.sectionDifference p q)).toAdd

omit [HasFiniteProducts C] in
private lemma addDiff_trans (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F)) {W : Cᵒᵖ}
    (p q r : P.sheaf.obj.obj W) : P.addDiff p q + P.addDiff q r = P.addDiff p r := by
  have h := (sectionDifference_laws P).2.1 p q r
  unfold addDiff
  rw [← h, map_mul, toAdd_mul]

omit [HasFiniteProducts C] in
private lemma addDiff_map (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F)) {W W' : Cᵒᵖ}
    (k : W ⟶ W') (p q : P.sheaf.obj.obj W) :
    F.obj.map k (P.addDiff p q) = P.addDiff (P.sheaf.obj.map k p) (P.sheaf.obj.map k q) := by
  have h := (sectionDifference_laws P).2.2.1 k p q
  unfold addDiff
  rw [← h]
  generalize P.sectionDifference p q = x
  obtain ⟨y, rfl⟩ := (abelianSheafToGrpSheafObjEquiv F W).surjective x
  rw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv, MulEquiv.symm_apply_apply,
    MulEquiv.symm_apply_apply, toAdd_ofAdd]

omit [HasFiniteProducts C] in
private lemma addDiff_smul (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F)) {W : Cᵒᵖ}
    (p q : P.sheaf.obj.obj W) (a b : F.obj.obj W) :
    P.addDiff (abelianSheafToGrpSheafObjEquiv F W (.ofAdd a) • p)
        (abelianSheafToGrpSheafObjEquiv F W (.ofAdd b) • q) =
      a + P.addDiff p q - b := by
  have h := (sectionDifference_laws P).2.2.2 p q (abelianSheafToGrpSheafObjEquiv F W (.ofAdd a))
    (abelianSheafToGrpSheafObjEquiv F W (.ofAdd b))
  unfold addDiff
  rw [h, MulEquiv.map_mul, MulEquiv.map_mul, MulEquiv.map_inv, MulEquiv.symm_apply_apply,
    MulEquiv.symm_apply_apply, toAdd_mul, toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd]
  abel

private lemma pi_elem_ext {β : Type w} (G : β → AddCommGrpCat.{w}) {x y : ↑(∏ᶜ G)}
    (h : ∀ b, Pi.π G b x = Pi.π G b y) : x = y := by
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm.injective
  refine Pi.hom_ext _ _ fun b => ?_
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
  rw [AddCommGrpCat.uliftZMultiplesAddEquiv_comp, AddCommGrpCat.uliftZMultiplesAddEquiv_comp,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, h]

private lemma π_cochain (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F))
    (U : ι → C) (s : ∀ i, P.sheaf.obj.obj (op (U i))) (t : Fin 2 → ι) :
    Pi.π (fun t : Fin 2 → ι => F.obj.obj (op (∏ᶜ fun j => U (t j)))) t
        (P.sectionDifferenceCechCochain U s) =
      P.addDiff (P.sheaf.obj.map (Pi.π (U ∘ t) 0).op (s (t 0)))
        (P.sheaf.obj.map (Pi.π (U ∘ t) 1).op (s (t 1))) := by
  unfold sectionDifferenceCechCochain
  erw [← AddCommGrpCat.uliftZMultiplesAddEquiv_comp]
  erw [Pi.lift_comp_π]
  erw [AddEquiv.apply_symm_apply]
  rfl

private lemma cochain_refine (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F))
    (U : ι → C) (s : ∀ i, P.sheaf.obj.obj (op (U i))) {κ : Type w} (V : κ → C)
    (r : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U) :
    (cechComplexMap F.obj r).f 1 (P.sectionDifferenceCechCochain U s) =
      P.sectionDifferenceCechCochain V (fun k => P.sheaf.obj.map (r.φ k).op (s (r.f k))) := by
  apply pi_elem_ext (fun a : Fin 2 → κ => F.obj.obj (op (∏ᶜ fun j => V (a j))))
  intro a
  rw [π_cochain]
  erw [← ConcreteCategory.comp_apply, cechComplexMap_f_π F.obj r 1 a, ConcreteCategory.comp_apply,
    π_cochain, addDiff_map]
  congr 1
  · rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    erw [Pi.map_π]
    rfl
  · rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    erw [Pi.map_π]
    rfl

private lemma π_restrict (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F))
    (U : ι → C) (s : ∀ i, P.sheaf.obj.obj (op (U i))) {N : ℕ} (k : Fin N → ι)
    (σ : Fin 2 → Fin N) :
    F.obj.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) (σ x)).op
        (Pi.π (fun t : Fin 2 → ι => F.obj.obj (op (∏ᶜ fun j => U (t j)))) (k ∘ σ)
          (P.sectionDifferenceCechCochain U s)) =
      P.addDiff (P.sheaf.obj.map (Pi.π (fun j ↦ U (k j)) (σ 0)).op (s (k (σ 0))))
        (P.sheaf.obj.map (Pi.π (fun j ↦ U (k j)) (σ 1)).op (s (k (σ 1)))) := by
  rw [π_cochain, addDiff_map]
  congr 1
  · rw [← Functor.map_comp_apply, ← op_comp]
    erw [Pi.lift_comp_π]
    rfl
  · rw [← Functor.map_comp_apply, ← op_comp]
    erw [Pi.lift_comp_π]
    rfl

private lemma cochain_cocycle (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F))
    (U : ι → C) (s : ∀ i, P.sheaf.obj.obj (op (U i))) :
    ((cechComplexFunctor U).obj F.obj).d 1 2 (P.sectionDifferenceCechCochain U s) = 0 := by
  apply pi_elem_ext (fun k : Fin 3 → ι => F.obj.obj (op (∏ᶜ fun j => U (k j))))
  intro k
  have key := ConcreteCategory.congr_hom (cechComplexFunctor_obj_d_comp_π U F.obj 1 k)
    (P.sectionDifferenceCechCochain U s)
  rw [Fin.sum_univ_three] at key
  have hz : ∀ (n : ℤ) {A B : AddCommGrpCat.{w}} (f : A ⟶ B) (x : A), (n • f) x = n • f x := by
    intro n A B f x
    suffices h : (n • f).hom x = n • f.hom x by exact h
    rw [AddCommGrpCat.hom_zsmul, AddMonoidHom.zsmul_apply]
  refine key.trans ?_
  erw [map_zero, AddCommGrpCat.hom_add_apply, AddCommGrpCat.hom_add_apply, hz,
    hz, hz, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, π_restrict, π_restrict, π_restrict]
  let x : Fin 3 → P.sheaf.obj.obj (op (∏ᶜ fun j => U (k j))) := fun i =>
    P.sheaf.obj.map (Pi.π (fun j => U (k j)) i).op (s (k i))
  change (-1 : ℤ) ^ ((0 : Fin 3) : ℕ) • P.addDiff (x 1) (x 2) +
    (-1 : ℤ) ^ ((1 : Fin 3) : ℕ) • P.addDiff (x 0) (x 2) +
    (-1 : ℤ) ^ ((2 : Fin 3) : ℕ) • P.addDiff (x 0) (x 1) = 0
  rw [← addDiff_trans P (x 0) (x 1) (x 2)]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
    even_two, Even.neg_pow, one_pow]
  abel

private lemma fin1_restrict (U : ι → C) (a : ((cechComplexFunctor U).obj F.obj).X 0)
    (g : Fin 1 → ι)
    {W : C} (L : W ⟶ ∏ᶜ (U ∘ g)) :
    F.obj.map L.op (Pi.π (fun t : Fin 1 → ι => F.obj.obj (op (∏ᶜ (U ∘ t)))) g a) =
      F.obj.map (L ≫ Pi.π (U ∘ g) 0 ≫ Pi.lift (fun _ : Fin 1 => 𝟙 (U (g 0)))).op
        (Pi.π (fun t : Fin 1 → ι => F.obj.obj (op (∏ᶜ (U ∘ t)))) (fun _ => g 0) a) := by
  obtain ⟨i, rfl⟩ : ∃ i, g = fun _ => i := ⟨g 0, funext fun j => by rw [Subsingleton.elim j 0]⟩
  have : L ≫ Pi.π (U ∘ fun _ : Fin 1 => i) 0 ≫ Pi.lift (fun _ : Fin 1 => 𝟙 (U i)) = L :=
    Pi.hom_ext _ _ fun j => by rw [Subsingleton.elim j 0]; simp; rfl
  rw [this]

private lemma fin1_restrict' (U : ι → C) (a : ((cechComplexFunctor U).obj F.obj).X 0)
    (g : Fin 1 → ι)
    {W : C} (L : W ⟶ ∏ᶜ (U ∘ g)) (p : W ⟶ U (g 0)) (hp : L ≫ Pi.π (U ∘ g) 0 = p) :
    F.obj.map L.op (Pi.π (fun t : Fin 1 → ι => F.obj.obj (op (∏ᶜ (U ∘ t)))) g a) =
      F.obj.map p.op (F.obj.map (Pi.lift (fun _ : Fin 1 => 𝟙 (U (g 0)))).op
        (Pi.π (fun t : Fin 1 → ι => F.obj.obj (op (∏ᶜ (U ∘ t)))) (fun _ => g 0) a)) := by
  rw [fin1_restrict, ← hp, ← Functor.map_comp_apply, ← op_comp, Category.assoc]
  rfl

omit [HasFiniteProducts C] in
private lemma G_map_e {W W' : Cᵒᵖ} (f : W ⟶ W') (D : F.obj.obj W) :
    ((abelianSheafToGrpSheaf J).obj F).obj.map f (abelianSheafToGrpSheafObjEquiv F W (.ofAdd D)) =
      abelianSheafToGrpSheafObjEquiv F W' (.ofAdd (F.obj.map f D)) :=
  abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv F f (.ofAdd D)

private lemma cochain_translate (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F))
    (U : ι → C) (s : ∀ i, P.sheaf.obj.obj (op (U i))) (a : ((cechComplexFunctor U).obj F.obj).X 0) :
    P.sectionDifferenceCechCochain U (fun i =>
        let t : Fin 1 → ι := fun _ => i
        let D := F.obj.map (Pi.lift (fun _ : Fin 1 => 𝟙 (U i))).op
          (Pi.π (fun t : Fin 1 → ι => F.obj.obj (op (∏ᶜ (U ∘ t)))) t a)
        abelianSheafToGrpSheafObjEquiv F _ (.ofAdd D) • s i) =
      P.sectionDifferenceCechCochain U s - ((cechComplexFunctor U).obj F.obj).d 0 1 a := by
  apply pi_elem_ext (fun t : Fin 2 → ι => F.obj.obj (op (∏ᶜ fun j => U (t j))))
  intro t
  have key := ConcreteCategory.congr_hom (cechComplexFunctor_obj_d_comp_π U F.obj 0 t) a
  rw [Fin.sum_univ_two] at key
  have h0 := fin1_restrict' U a (t ∘ Fin.succAbove 0)
    (Pi.lift fun x => Pi.π (fun j => U (t j)) (Fin.succAbove 0 x)) (Pi.π (fun j => U (t j)) 1)
    (by erw [Pi.lift_comp_π]; rfl)
  have h1 := fin1_restrict' U a (t ∘ Fin.succAbove 1)
    (Pi.lift fun x => Pi.π (fun j => U (t j)) (Fin.succAbove 1 x)) (Pi.π (fun j => U (t j)) 0)
    (by erw [Pi.lift_comp_π]; rfl)
  have hz : ∀ (n : ℤ) {A B : AddCommGrpCat.{w}} (f : A ⟶ B) (x : A), (n • f) x = n • f x := by
    intro n A B f x
    suffices h : (n • f).hom x = n • f.hom x by exact h
    rw [AddCommGrpCat.hom_zsmul, AddMonoidHom.zsmul_apply]
  erw [AddCommGrpCat.hom_add_apply, hz, hz, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, h0, h1] at key
  have e := ConcreteCategory.comp_apply (((cechComplexFunctor U).obj F.obj).d 0 1)
    (Pi.π (fun t : Fin 2 → ι => F.obj.obj (op (∏ᶜ fun j => U (t j)))) t) a
  have key2 := e.symm.trans key
  erw [map_sub, key2, π_cochain, π_cochain, P.map_smul, P.map_smul, G_map_e, G_map_e, addDiff_smul]
  let b : Fin 2 → F.obj.obj (op (∏ᶜ (U ∘ t))) := fun m =>
    F.obj.map (Pi.π (U ∘ t) m).op (F.obj.map (Pi.lift (fun _ : Fin 1 => 𝟙 (U (t m)))).op
      (Pi.π (fun t : Fin 1 → ι => F.obj.obj (op (∏ᶜ (U ∘ t)))) (fun _ => t m) a))
  let X := P.addDiff (P.sheaf.obj.map (Pi.π (U ∘ t) 0).op (s (t 0)))
    (P.sheaf.obj.map (Pi.π (U ∘ t) 1).op (s (t 1)))
  have : b 0 + X - b 1 = X - ((-1 : ℤ) ^ ((0 : Fin 2) : ℕ) • b 1 +
      (-1 : ℤ) ^ ((1 : Fin 2) : ℕ) • b 0) := by
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
    abel
  exact this

/-- Local section differences form a Čech cocycle. Translating the sections subtracts the
coboundary of the translating zero-cochain. The cochain of the restricted sections on a
refinement is the pullback of the original cochain. -/
@[blueprint "pseudo_torsor_cech_cochain_laws"]
theorem sectionDifferenceCechCochain_laws
    (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F))
    (U : ι → C) (s : ∀ i, P.sheaf.obj.obj (op (U i))) :
    let K := (cechComplexFunctor U).obj F.obj
    let δ := P.sectionDifferenceCechCochain U s
    K.d 1 2 δ = 0 ∧
    (∀ a : K.X 0,
      P.sectionDifferenceCechCochain U (fun i =>
        let t : Fin 1 → ι := fun _ => i
        let D := F.obj.map (Pi.lift (fun _ : Fin 1 => 𝟙 (U i))).op
          (Pi.π (fun t : Fin 1 → ι => F.obj.obj (op (∏ᶜ (U ∘ t)))) t a)
        abelianSheafToGrpSheafObjEquiv F _ (.ofAdd D) • s i) = δ - K.d 0 1 a) ∧
    (∀ {κ : Type w} (V : κ → C) (r : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U),
      (cechComplexMap F.obj r).f 1 δ =
        P.sectionDifferenceCechCochain V (fun k => P.sheaf.obj.map (r.φ k).op (s (r.f k)))) :=
  ⟨cochain_cocycle P U s, fun a => cochain_translate P U s a, fun V r => cochain_refine P U s V r⟩

end HodgeAtoms.PseudoTorsor

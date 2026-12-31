module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.InternalHomComplex.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.CategoryTheory.Triangulated.Opposite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open CochainComplex CochainComplex.HomComplex TauCeti
open CategoryTheory.Pretriangulated.Opposite

universe v u

namespace HodgeAtoms

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalClosed C] [HasCountableProducts C]

/-- The cochain component of a composite `g ≫ φ` into the internal Hom complex. -/
lemma internalHomComplexHomEquiv_comp_v {K L : CochainComplex C ℤ} {T' T : C} {n : ℤ}
    (g : T' ⟶ T) (φ : T ⟶ (internalHomComplex K L).X n) (p q : ℤ) (hpq : p + n = q) :
    (internalHomComplexHomEquiv K L T' n (g ≫ φ)).v p q hpq =
      (K.X p ◁ g) ≫ (internalHomComplexHomEquiv K L T n φ).v p q hpq := by
  rw [internalHomComplexHomEquiv_v, internalHomComplexHomEquiv_v, Category.assoc,
    uncurry_natural_left]

/-- Changing the degree of the internal Hom complex by an equality does not change the
components of the corresponding cochain. -/
lemma internalHomComplexHomEquiv_XIsoOfEq_v {K L : CochainComplex C ℤ} {T : C} {a b : ℤ}
    (h : a = b) (φ : T ⟶ (internalHomComplex K L).X a) (p q : ℤ) (hpq : p + b = q) :
    (internalHomComplexHomEquiv K L T b
        (φ ≫ ((internalHomComplex K L).XIsoOfEq h).hom)).v p q hpq =
      (internalHomComplexHomEquiv K L T a φ).v p q (by omega) := by
  subst h
  rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]

/-- A component of a cochain out of `K ⊗ T` may be computed at any equal source degree. -/
lemma cochain_whiskerRight_XIsoOfEq_v {K L : CochainComplex C ℤ} {T : C} {n : ℤ}
    (z : Cochain (((tensorRight T).mapHomologicalComplex _).obj K) L n) (a b q : ℤ)
    (h : a = b) (hq : b + n = q) :
    ((K.XIsoOfEq h).hom ▷ T) ≫ z.v b q hq = z.v a q (by omega) := by
  subst h
  rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, id_whiskerRight]
  exact Category.id_comp _

/-- The degree-`m` term of `Hom•(K⟦-n⟧, I)` is the degree-`m + n` term of `Hom•(K, I)`, with the
sign `(-1)^(-n m + n (n + 1) / 2)` on every factor. -/
def internalHomComplexSourceShiftXIso (K I : CochainComplex C ℤ) (n m : ℤ) :
    (internalHomComplex (K⟦-n⟧) I).X m ≅ (internalHomComplex K I).X (m + n) where
  hom := (internalHomComplexHomEquiv K I _ (m + n)).symm (Cochain.mk fun p q hpq ↦
    (-n * m + n * (n + 1) / 2).negOnePow •
      (((K.XIsoOfEq (show p = p + n + -n by omega)).hom ▷ _) ≫
        (internalHomComplexHomEquiv (K⟦-n⟧) I _ m (𝟙 _)).v (p + n) q (by omega)))
  inv := (internalHomComplexHomEquiv (K⟦-n⟧) I _ m).symm (Cochain.mk fun p q hpq ↦
    (-n * m + n * (n + 1) / 2).negOnePow •
      (internalHomComplexHomEquiv K I _ (m + n) (𝟙 _)).v (p + -n) q (by omega))
  hom_inv_id := by
    refine internalHomComplex_hom_ext' ?_
    rw [Category.id_comp, Category.id_comp]
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    set f := (internalHomComplexHomEquiv K I _ (m + n)).symm (Cochain.mk fun p q hpq ↦
      (-n * m + n * (n + 1) / 2).negOnePow •
        (((K.XIsoOfEq (show p = p + n + -n by omega)).hom ▷ _) ≫
          (internalHomComplexHomEquiv (K⟦-n⟧) I _ m (𝟙 _)).v (p + n) q (by omega))) with hf
    set g := (internalHomComplexHomEquiv (K⟦-n⟧) I _ m).symm (Cochain.mk fun p q hpq ↦
      (-n * m + n * (n + 1) / 2).negOnePow •
        (internalHomComplexHomEquiv K I _ (m + n) (𝟙 _)).v (p + -n) q (by omega)) with hg
    have h₁ := internalHomComplexHomEquiv_comp_v (K := K⟦-n⟧) (L := I) f g p q hpq
    have h₂ := internalHomComplexHomEquiv_comp_v (K := K) (L := I) f (𝟙 _) (p + -n) q
      (show p + -n + (m + n) = q by omega)
    rw [Category.comp_id] at h₂
    rw [h₁, hg]
    erw [AddEquiv.apply_symm_apply, Cochain.mk_v, Linear.comp_units_smul, ← h₂]
    rw [hf]
    erw [AddEquiv.apply_symm_apply, Cochain.mk_v]
    rw [smul_smul, Int.units_mul_self, one_smul]
    exact cochain_whiskerRight_XIsoOfEq_v (K := K⟦-n⟧) _ p (p + -n + n) q (by omega) (by omega)
  inv_hom_id := by
    refine internalHomComplex_hom_ext' ?_
    rw [Category.id_comp, Category.id_comp]
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    set f := (internalHomComplexHomEquiv K I _ (m + n)).symm (Cochain.mk fun p q hpq ↦
      (-n * m + n * (n + 1) / 2).negOnePow •
        (((K.XIsoOfEq (show p = p + n + -n by omega)).hom ▷ _) ≫
          (internalHomComplexHomEquiv (K⟦-n⟧) I _ m (𝟙 _)).v (p + n) q (by omega))) with hf
    set g := (internalHomComplexHomEquiv (K⟦-n⟧) I _ m).symm (Cochain.mk fun p q hpq ↦
      (-n * m + n * (n + 1) / 2).negOnePow •
        (internalHomComplexHomEquiv K I _ (m + n) (𝟙 _)).v (p + -n) q (by omega)) with hg
    have h₁ := internalHomComplexHomEquiv_comp_v (K := K) (L := I) g f p q hpq
    have h₂ := internalHomComplexHomEquiv_comp_v (K := K⟦-n⟧) (L := I) g (𝟙 _) (p + n) q
      (show p + n + m = q by omega)
    rw [Category.comp_id] at h₂
    rw [h₁, hf]
    erw [AddEquiv.apply_symm_apply, Cochain.mk_v, Linear.comp_units_smul,
      whisker_exchange_assoc, ← h₂]
    rw [hg]
    erw [AddEquiv.apply_symm_apply, Cochain.mk_v, Linear.comp_units_smul]
    rw [smul_smul, Int.units_mul_self, one_smul]
    exact cochain_whiskerRight_XIsoOfEq_v (K := K) _ p (p + n + -n) q (by omega) (by omega)

/-- The defining formula of `internalHomComplexSourceShiftXIso` on morphisms into the term. -/
lemma internalHomComplexSourceShiftXIso_hom_v (K I : CochainComplex C ℤ) (n m : ℤ) {T : C}
    (φ : T ⟶ (internalHomComplex (K⟦-n⟧) I).X m) (p q : ℤ) (hpq : p + (m + n) = q) :
    (internalHomComplexHomEquiv K I T (m + n)
        (φ ≫ (internalHomComplexSourceShiftXIso K I n m).hom)).v p q hpq =
      (-n * m + n * (n + 1) / 2).negOnePow •
        (((K.XIsoOfEq (show p = p + n + -n by omega)).hom ▷ T) ≫
          (internalHomComplexHomEquiv (K⟦-n⟧) I T m φ).v (p + n) q (by omega)) := by
  have h₂ := internalHomComplexHomEquiv_comp_v (K := K⟦-n⟧) (L := I) φ (𝟙 _) (p + n) q
    (show p + n + m = q by omega)
  rw [Category.comp_id] at h₂
  rw [internalHomComplexHomEquiv_comp_v, internalHomComplexSourceShiftXIso]
  erw [AddEquiv.apply_symm_apply, Cochain.mk_v, Linear.comp_units_smul,
    whisker_exchange_assoc, ← h₂]

/-- The source-shift isomorphism `Hom•(K⟦-n⟧, I) ≅ Hom•(K, I)⟦n⟧`. -/
def internalHomComplexSourceShiftIso (K I : CochainComplex C ℤ) (n : ℤ) :
    internalHomComplex (K⟦-n⟧) I ≅ (internalHomComplex K I)⟦n⟧ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun m ↦ internalHomComplexSourceShiftXIso K I n m) (fun i j hij ↦ by
      have hij' : i + 1 = j := hij
      change (internalHomComplexSourceShiftXIso K I n i).hom ≫
          (n.negOnePow • (internalHomComplex K I).d (i + n) (j + n)) =
        (internalHomComplex (K⟦-n⟧) I).d i j ≫ (internalHomComplexSourceShiftXIso K I n j).hom
      refine internalHomComplex_hom_ext (T := (internalHomComplex (K⟦-n⟧) I).X i)
        (K := K) (L := I) (n := j + n) ?_
      rw [Linear.comp_units_smul, Units.smul_def, map_zsmul, ← Units.smul_def,
        internalHomComplexHomEquiv_comp_d]
      refine Cochain.ext _ _ fun p q hpq ↦ ?_
      have hd := internalHomComplexHomEquiv_comp_d
        (𝟙 ((internalHomComplex (K⟦-n⟧) I).X i)) j
      rw [Category.id_comp] at hd
      rw [Cochain.units_smul_v, internalHomComplexSourceShiftXIso_hom_v, hd,
        δ_v (i + n) (j + n) (by omega) _ p q hpq (q - 1) (p + 1) rfl rfl,
        δ_v i j hij' _ (p + n) q (by omega) (q - 1) (p + 1 + n) rfl (by omega)]
      have h₀ := internalHomComplexSourceShiftXIso_hom_v K I n i (𝟙 _) p (q - 1) (by omega)
      have h₁ := internalHomComplexSourceShiftXIso_hom_v K I n i (𝟙 _) (p + 1) q (by omega)
      rw [Category.id_comp] at h₀ h₁
      rw [h₀, h₁]
      set T := (internalHomComplex (K⟦-n⟧) I).X i
      have hK : ((K.XIsoOfEq (show p = p + n + -n by omega)).hom ▷
            (internalHomComplex (K⟦-n⟧) I).X i) ≫
          (((tensorRight ((internalHomComplex (K⟦-n⟧) I).X i)).mapHomologicalComplex _).obj
            (K⟦-n⟧)).d (p + n) (p + 1 + n) =
          n.negOnePow • ((((tensorRight ((internalHomComplex (K⟦-n⟧) I).X i)).mapHomologicalComplex _).obj
            K).d p (p + 1) ≫
            ((K.XIsoOfEq (show p + 1 = p + 1 + n + -n by omega)).hom ▷
              (internalHomComplex (K⟦-n⟧) I).X i)) := by
        change ((K.XIsoOfEq (show p = p + n + -n by omega)).hom ▷ T) ≫
            (((-n).negOnePow • K.d (p + n + -n) (p + 1 + n + -n)) ▷ T) =
          n.negOnePow • ((K.d p (p + 1) ▷ T) ≫
            ((K.XIsoOfEq (show p + 1 = p + 1 + n + -n by omega)).hom ▷ T))
        rw [← comp_whiskerRight, ← comp_whiskerRight, Linear.comp_units_smul,
          HomologicalComplex.XIsoOfEq_hom_comp_d, HomologicalComplex.d_comp_XIsoOfEq_hom,
          Int.negOnePow_neg, Units.smul_def, Units.smul_def]
        exact (tensorRight T).map_zsmul
      have hs : (-n * j + n * (n + 1) / 2).negOnePow =
          (-n * i + n * (n + 1) / 2).negOnePow * n.negOnePow := by
        rw [← Int.negOnePow_sub]
        congr 1
        rw [← hij']
        ring
      rw [Preadditive.comp_add, Linear.comp_units_smul (r := j.negOnePow)]
      simp only [← Category.assoc]
      rw [hK]
      simp only [hs, Int.negOnePow_add j n]
      simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_add, smul_smul,
        Category.assoc]
      generalize n.negOnePow = a
      generalize j.negOnePow = b
      generalize (-n * i + n * (n + 1) / 2).negOnePow = c
      congr 1
      · congr 1
        exact mul_comm _ _
      · congr 1
        have h : a * a = 1 := Int.units_mul_self a
        calc a * (b * a * c) = (a * a) * (b * c) := by ac_rfl
          _ = (a * a) * (c * b) := by rw [mul_comm b c]
          _ = c * a * (b * a) := by rw [h, one_mul, show c * a * (b * a) = (a * a) * (c * b) by
                  ac_rfl, h, one_mul])

lemma internalHomComplexSourceShiftIso_hom_f (K I : CochainComplex C ℤ) (n m : ℤ) :
    (internalHomComplexSourceShiftIso K I n).hom.f m =
      (internalHomComplexSourceShiftXIso K I n m).hom :=
  (rfl)

/-- The internal Hom complex into a fixed complex commutes with the shifts, as a functor from the
opposite category of cochain complexes. -/
@[instance_reducible]
def internalHomComplexFlipCommShift (I : CochainComplex C ℤ) :
    ((internalHomComplexFunctor C).flip.obj I).CommShift ℤ where
  commShiftIso n := NatIso.ofComponents
    (fun K ↦ internalHomComplexSourceShiftIso K.unop I n)
    (fun {K K'} f ↦ by
      have h : ((CategoryTheory.shiftFunctor (CochainComplex C ℤ)ᵒᵖ n).map f).unop =
          (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-n)).map f.unop := rfl
      change internalHomComplexPrecomp
            ((CategoryTheory.shiftFunctor (CochainComplex C ℤ)ᵒᵖ n).map f).unop I ≫
          (internalHomComplexSourceShiftIso K'.unop I n).hom =
        (internalHomComplexSourceShiftIso K.unop I n).hom ≫
          (internalHomComplexPrecomp f.unop I)⟦n⟧'
      rw [h]
      ext m : 1
      change (internalHomComplexPrecomp
            ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-n)).map f.unop) I).f m ≫
          (internalHomComplexSourceShiftXIso K'.unop I n m).hom =
        (internalHomComplexSourceShiftXIso K.unop I n m).hom ≫
          (internalHomComplexPrecomp f.unop I).f (m + n)
      refine internalHomComplex_hom_ext
        (T := (internalHomComplex ((K.unop)⟦-n⟧) I).X m) (K := K'.unop) (L := I) (n := m + n) ?_
      refine Cochain.ext _ _ fun p q hpq ↦ ?_
      have h₀ := internalHomComplexSourceShiftXIso_hom_v K.unop I n m (𝟙 _) p q hpq
      rw [Category.id_comp] at h₀
      have h₁ := internalHomComplexHomEquiv_comp_precomp_f
        ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-n)).map f.unop) (L := I)
        (𝟙 ((internalHomComplex ((K.unop)⟦-n⟧) I).X m))
      rw [Category.id_comp] at h₁
      rw [internalHomComplexSourceShiftXIso_hom_v, h₁,
        internalHomComplexHomEquiv_comp_precomp_f, Cochain.zero_cochain_comp_v,
        Cochain.zero_cochain_comp_v, h₀, Cochain.ofHom_v, Cochain.ofHom_v, Linear.comp_units_smul]
      congr 1
      change ((K'.unop.XIsoOfEq (show p = p + n + -n by omega)).hom ▷ _) ≫
          (f.unop.f (p + n + -n) ▷ _) ≫ _ =
        (f.unop.f p ▷ _) ≫ ((K.unop.XIsoOfEq (show p = p + n + -n by omega)).hom ▷ _) ≫ _
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        HomologicalComplex.XIsoOfEq_hom_naturality])
  commShiftIso_zero := by
    refine Iso.ext (NatTrans.ext (funext fun K ↦ ?_))
    rw [Functor.CommShift.isoZero_hom_app]
    have h : ((CategoryTheory.shiftFunctorZero (CochainComplex C ℤ)ᵒᵖ ℤ).hom.app K).unop =
        (CategoryTheory.shiftFunctorZero (CochainComplex C ℤ) ℤ).inv.app K.unop := by
      rw [CategoryTheory.Pretriangulated.shiftFunctorZero_op_hom_app]
      dsimp only [CategoryTheory.unop_comp, Quiver.Hom.unop_op]
      have hIso :
          ((CategoryTheory.Pretriangulated.shiftFunctorOpIso (CochainComplex C ℤ) 0 0
              (zero_add 0)).hom.app K).unop = 𝟙 _ := rfl
      simp only [hIso]
      exact Category.comp_id _
    change (internalHomComplexSourceShiftIso K.unop I 0).hom =
      internalHomComplexPrecomp ((CategoryTheory.shiftFunctorZero
          (CochainComplex C ℤ)ᵒᵖ ℤ).hom.app K).unop I ≫
        (CategoryTheory.shiftFunctorZero (CochainComplex C ℤ) ℤ).inv.app
          (internalHomComplex K.unop I)
    rw [h]
    ext m : 1
    change (internalHomComplexSourceShiftXIso K.unop I 0 m).hom =
      (internalHomComplexPrecomp
          ((CategoryTheory.shiftFunctorZero (CochainComplex C ℤ) ℤ).inv.app K.unop) I).f m ≫
        ((internalHomComplex K.unop I).XIsoOfEq (show m = m + 0 by omega)).hom
    refine internalHomComplex_hom_ext
      (T := (internalHomComplex ((K.unop)⟦-(0 : ℤ)⟧) I).X m) (K := K.unop) (L := I)
      (n := m + 0) ?_
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    have h₀ := internalHomComplexSourceShiftXIso_hom_v K.unop I 0 m (𝟙 _) p q hpq
    rw [Category.id_comp] at h₀
    have h₁ := internalHomComplexHomEquiv_comp_precomp_f
      ((CategoryTheory.shiftFunctorZero (CochainComplex C ℤ) ℤ).inv.app K.unop) (L := I)
      (𝟙 ((internalHomComplex ((K.unop)⟦-(0 : ℤ)⟧) I).X m))
    rw [Category.id_comp] at h₁
    simp only [Functor.id_obj] at h₁
    have hs : (-0 * m + 0 * (0 + 1) / 2 : ℤ) = 0 := by simp
    rw [h₀, internalHomComplexHomEquiv_XIsoOfEq_v, h₁, Cochain.zero_cochain_comp_v,
      Cochain.ofHom_v, hs, Int.negOnePow_zero, one_smul]
    rw [← cochain_whiskerRight_XIsoOfEq_v (K := (K.unop)⟦-(0 : ℤ)⟧) _ p (p + 0) q
      (by omega) (by omega)]
    change _ = ((K.unop.XIsoOfEq (show p = p + 0 by omega)).hom ▷ _) ≫
      ((K.unop.XIsoOfEq (show p + -0 = p + 0 + -0 by omega)).hom ▷ _) ≫ _
    rw [← comp_whiskerRight_assoc, HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom]
    rfl
  commShiftIso_add a b := by
    refine Iso.ext (NatTrans.ext (funext fun K ↦ ?_))
    rw [Functor.CommShift.isoAdd_hom_app]
    have h : ((CategoryTheory.shiftFunctorAdd (CochainComplex C ℤ)ᵒᵖ a b).hom.app K).unop =
        (CategoryTheory.shiftFunctorAdd' (CochainComplex C ℤ) (-a) (-b) (-(a + b))
          (by omega)).inv.app K.unop := by
      have hIsoHom : ∀ (n : ℤ) (h : n + (-n) = 0) (X : (CochainComplex C ℤ)ᵒᵖ),
          ((CategoryTheory.Pretriangulated.shiftFunctorOpIso (CochainComplex C ℤ) n (-n) h).hom.app X).unop =
            𝟙 ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-n)).obj (Opposite.unop X)) :=
        fun _ _ _ => rfl
      have hIsoInv : ∀ (n : ℤ) (h : n + (-n) = 0) (X : (CochainComplex C ℤ)ᵒᵖ),
          ((CategoryTheory.Pretriangulated.shiftFunctorOpIso (CochainComplex C ℤ) n (-n) h).inv.app X).unop =
            𝟙 ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-n)).obj (Opposite.unop X)) :=
        fun _ _ _ => rfl
      have hmap : ∀ (n : ℤ) {K L : (CochainComplex C ℤ)ᵒᵖ} (f : K ⟶ L),
          ((CategoryTheory.shiftFunctor (CochainComplex C ℤ)ᵒᵖ n).map f).unop =
            (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-n)).map f.unop :=
        fun _ _ _ _ => rfl
      rw [← CategoryTheory.shiftFunctorAdd'_eq_shiftFunctorAdd,
        CategoryTheory.Pretriangulated.shiftFunctorAdd'_op_hom_app K a b (a + b) rfl (-a) (-b)
          (-(a + b)) (by omega) (by omega) (by omega)]
      dsimp only [CategoryTheory.unop_comp, Quiver.Hom.unop_op]
      simp [hmap, hIsoHom, hIsoInv]
      have hmid : (𝟙 ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-a)).obj
            (Opposite.unop K)))⟦-b⟧' =
          𝟙 (((CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-a)).obj
            (Opposite.unop K))⟦-b⟧) :=
        CategoryTheory.Functor.map_id (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-b)) _
      erw [hmid]
      repeat first | erw [Category.comp_id] | erw [Category.id_comp]
    change (internalHomComplexSourceShiftIso K.unop I (a + b)).hom =
      internalHomComplexPrecomp ((CategoryTheory.shiftFunctorAdd
          (CochainComplex C ℤ)ᵒᵖ a b).hom.app K).unop I ≫
        (internalHomComplexSourceShiftIso ((K.unop)⟦-a⟧) I b).hom ≫
        (internalHomComplexSourceShiftIso K.unop I a).hom⟦b⟧' ≫
        (CategoryTheory.shiftFunctorAdd (CochainComplex C ℤ) a b).inv.app
          (internalHomComplex K.unop I)
    rw [h]
    ext m : 1
    change (internalHomComplexSourceShiftXIso K.unop I (a + b) m).hom =
      (internalHomComplexPrecomp ((CategoryTheory.shiftFunctorAdd' (CochainComplex C ℤ) (-a) (-b)
          (-(a + b)) (by omega)).inv.app K.unop) I).f m ≫
        (internalHomComplexSourceShiftXIso ((K.unop)⟦-a⟧) I b m).hom ≫
        (internalHomComplexSourceShiftXIso K.unop I a (m + b)).hom ≫
        ((internalHomComplex K.unop I).XIsoOfEq
          (show m + b + a = m + (a + b) by omega)).hom
    refine internalHomComplex_hom_ext
      (T := (internalHomComplex ((K.unop)⟦-(a + b)⟧) I).X m) (K := K.unop) (L := I)
      (n := m + (a + b)) ?_
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    have h₀ := internalHomComplexSourceShiftXIso_hom_v K.unop I (a + b) m (𝟙 _) p q hpq
    rw [Category.id_comp] at h₀
    have h₁ := internalHomComplexHomEquiv_comp_precomp_f
      ((CategoryTheory.shiftFunctorAdd' (CochainComplex C ℤ) (-a) (-b) (-(a + b))
        (by omega)).inv.app K.unop) (L := I)
      (𝟙 ((internalHomComplex ((K.unop)⟦-(a + b)⟧) I).X m))
    rw [Category.id_comp] at h₁
    simp only [Functor.comp_obj] at h₁
    have hs : (-(a + b) * m + (a + b) * (a + b + 1) / 2).negOnePow =
        (-a * (m + b) + a * (a + 1) / 2).negOnePow * (-b * m + b * (b + 1) / 2).negOnePow := by
      rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
      have h2 : ∀ t : ℤ, t * (t + 1) / 2 * 2 = t * (t + 1) := fun t ↦
        Int.ediv_mul_cancel (Int.even_mul_succ_self t).two_dvd
      refine ⟨a * b, ?_⟩
      refine mul_right_cancel₀ (b := (2 : ℤ)) two_ne_zero ?_
      linear_combination h2 (a + b) - h2 a - h2 b
    rw [h₀, ← Category.assoc, ← Category.assoc, internalHomComplexHomEquiv_XIsoOfEq_v,
      internalHomComplexSourceShiftXIso_hom_v, internalHomComplexSourceShiftXIso_hom_v, h₁,
      Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Linear.comp_units_smul, smul_smul, hs]
    congr 1
    rw [← cochain_whiskerRight_XIsoOfEq_v (K := (K.unop)⟦-(a + b)⟧) _ (p + a + b) (p + (a + b)) q
      (by omega) (by omega)]
    have htr : ∀ (T : C) {X Y : C} (f : X ⟶ Y), (tensorRight T).map f = f ▷ T :=
      fun _ _ _ _ => rfl
    simp only [Functor.mapHomologicalComplex_map_f, CochainComplex.shiftFunctorAdd'_inv_app_f',
      CochainComplex.XIsoOfEq_shift, htr]
    simp only [← comp_whiskerRight_assoc, HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom]

lemma internalHomComplexFlipCommShift_hom_app (I K : CochainComplex C ℤ) (n : ℤ) :
    letI := internalHomComplexFlipCommShift (C := C) I
    (((internalHomComplexFunctor C).flip.obj I).commShiftIso n).hom.app (op K) =
      (internalHomComplexSourceShiftIso K I n).hom :=
  (rfl)

end HodgeAtoms

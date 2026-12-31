module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Algebra.Category.Ring.Limits

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.Stack

universe v

/-- On a small site with a sheaf of rings `R` and a terminal object `T`: the presheaf of abelian
groups underlying the free presheaf of modules on a constant presheaf of types (equivalently, the
presheaf underlying the pullback of the constant presheaf of modules on the free module
`I →₀ R(T)`), separates at every object and glues at `T` for every covering sieve of `T` which
contains a finite covering family. -/
@[blueprint "HodgeAtoms.Stack.assocSheaf_freeObj_presheaf_sep_glue"]
theorem assocSheaf_freeObj_presheaf_sep_glue
    {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{v}) {T : C} (hT : IsTerminal T)
    (I : Type v) (P : Cᵒᵖ ⥤ Ab.{v})
    (e : P ≅ (PresheafOfModules.freeObj (R := R.obj) ((Functor.const Cᵒᵖ).obj I)).presheaf) :
    (∀ (W : C) (S : Sieve W), S ∈ J W → ∀ x y : P.obj (op W),
      (∀ (W' : C) (g : W' ⟶ W), S g → P.map g.op x = P.map g.op y) → x = y) ∧
    (∀ (S : Sieve T), S ∈ J T →
      (∃ (n : ℕ) (W' : Fin n → C) (j : ∀ k, W' k ⟶ T),
        Sieve.ofArrows W' j ∈ J T ∧ ∀ k, S (j k)) →
      ∀ (fam : ∀ (W' : C) (g : W' ⟶ T), S g → P.obj (op W')),
      (∀ (W₁ W₂ Z : C) (g₁ : W₁ ⟶ T) (g₂ : W₂ ⟶ T) (h₁ : S g₁) (h₂ : S g₂)
        (k₁ : Z ⟶ W₁) (k₂ : Z ⟶ W₂), k₁ ≫ g₁ = k₂ ≫ g₂ →
        P.map k₁.op (fam W₁ g₁ h₁) = P.map k₂.op (fam W₂ g₂ h₂)) →
      ∃ x : P.obj (op T), ∀ (W' : C) (g : W' ⟶ T) (hg : S g), P.map g.op x = fam W' g hg) := by
  -- The type-valued presheaf underlying `R` is a sheaf.
  have hRty : Presieve.IsSheaf J (R.obj ⋙ CategoryTheory.forget RingCat.{v}) := by
    have h := (isSheaf_iff_isSheaf_of_type J (R.obj ⋙ CategoryTheory.forget RingCat.{v})).1
      (Presheaf.isSheaf_comp_of_isSheaf J R.obj (CategoryTheory.forget RingCat.{v}) R.property)
    exact h
  -- Gluing and separation for the coefficient presheaf `R`, over a covering sieve.
  have hRglue : ∀ {W : C} {S : Sieve W} (hS : S ∈ J W)
      (fam : ∀ ⦃W' : C⦄ (g : W' ⟶ W), S g → R.obj.obj (op W'))
      (hcomp : ∀ {W₁ W₂ Z : C} (g₁ : W₁ ⟶ W) (g₂ : W₂ ⟶ W) (h₁ : S g₁) (h₂ : S g₂)
        (k₁ : Z ⟶ W₁) (k₂ : Z ⟶ W₂), k₁ ≫ g₁ = k₂ ≫ g₂ →
        (R.obj.map k₁.op) (fam g₁ h₁) = (R.obj.map k₂.op) (fam g₂ h₂)),
      ∃! t : R.obj.obj (op W), ∀ ⦃W' : C⦄ (g : W' ⟶ W) (hg : S g),
        (R.obj.map g.op) t = fam g hg := by
    intro W S hS fam hcomp
    have hcompat : Presieve.FamilyOfElements.Compatible (P := R.obj ⋙ forget RingCat.{v})
        (R := (S : Presieve W)) fam := by
      intro Y₁ Y₂ Z k₁ k₂ f₁ f₂ hf₁ hf₂ heq
      exact hcomp f₁ f₂ hf₁ hf₂ k₁ k₂ heq
    obtain ⟨t, ht, huniq⟩ := hRty S hS fam hcompat
    exact ⟨t, fun W' g hg => ht g hg, fun t' ht' => huniq t' (fun W' g hg => ht' g hg)⟩
  have hRsep : ∀ {W : C} {S : Sieve W} (hS : S ∈ J W) {a b : R.obj.obj (op W)},
      (∀ (W' : C) (g : W' ⟶ W), S g → (R.obj.map g.op) a = (R.obj.map g.op) b) → a = b := by
    intro W S hS a b hab
    obtain ⟨t, ht, huniq⟩ := hRglue hS (fun {W'} g _ => (R.obj.map g.op) a) (by
      intro W₁ W₂ Z g₁ g₂ h₁ h₂ k₁ k₂ heq
      have e1 : (R.obj.map k₁.op) ((R.obj.map g₁.op) a) = (R.obj.map (k₁ ≫ g₁).op) a := by
        rw [← ConcreteCategory.comp_apply, ← R.obj.map_comp]
        rfl
      have e2 : (R.obj.map k₂.op) ((R.obj.map g₂.op) a) = (R.obj.map (k₂ ≫ g₂).op) a := by
        rw [← ConcreteCategory.comp_apply, ← R.obj.map_comp]
        rfl
      rw [e1, e2, heq])
    have ha : ∀ ⦃W' : C⦄ (g : W' ⟶ W) (hg : S g), (R.obj.map g.op) a =
        (R.obj.map g.op) a := by
      intro W' g hg; rfl
    have hb : ∀ ⦃W' : C⦄ (g : W' ⟶ W) (hg : S g), (R.obj.map g.op) b =
        (R.obj.map g.op) a := by
      intro W' g hg; exact (hab W' g hg).symm
    exact (huniq a ha).trans (huniq b hb).symm
  -- Coefficients of a section of `P`, transported to the free presheaf.
  let coeff : ∀ (W : C), P.obj (op W) → (I →₀ R.obj.obj (op W)) :=
    fun W x => e.hom.app (op W) x
  have hmap : ∀ {W W' : C} (g : W' ⟶ W) (y : I →₀ R.obj.obj (op W)),
      (((PresheafOfModules.freeObj (R := R.obj)
        ((Functor.const Cᵒᵖ).obj I)).map g.op y) : I →₀ R.obj.obj (op W')) =
        y.mapRange (R.obj.map g.op) (map_zero _) := by
    intro W W' g y
    have hfreeMk : ∀ a : I,
        ((PresheafOfModules.freeObj (R := R.obj)
          ((Functor.const Cᵒᵖ).obj I)).map g.op) (ModuleCat.freeMk a) =
          ModuleCat.freeMk a := by
      intro a
      rw [PresheafOfModules.freeObj_map]
      exact (ModuleCat.freeDesc_apply _ _).trans (TypeCat.ofHom_apply _ _)
    have hsingle : ∀ (a : I) (b : R.obj.obj (op W)),
        (((PresheafOfModules.freeObj (R := R.obj)
          ((Functor.const Cᵒᵖ).obj I)).map g.op
          (Finsupp.single a b : (PresheafOfModules.freeObj (R := R.obj)
            ((Functor.const Cᵒᵖ).obj I)).obj (op W))) : I →₀ R.obj.obj (op W')) =
          Finsupp.single a ((R.obj.map g.op) b) := by
      intro a b
      have h : (Finsupp.single a b : (PresheafOfModules.freeObj (R := R.obj)
            ((Functor.const Cᵒᵖ).obj I)).obj (op W)) =
          b • ModuleCat.freeMk a :=
        ((Finsupp.smul_single b a 1).trans (by rw [smul_eq_mul, mul_one])).symm
      have h' : ((PresheafOfModules.freeObj (R := R.obj)
            ((Functor.const Cᵒᵖ).obj I)).map g.op) (ModuleCat.freeMk a) =
          ModuleCat.freeMk a := hfreeMk a
      refine (congrArg ((PresheafOfModules.freeObj (R := R.obj)
        ((Functor.const Cᵒᵖ).obj I)).map g.op) h).trans
        ((PresheafOfModules.map_smul _ g.op b _).trans ?_)
      rw [h']
      exact (Finsupp.smul_single _ _ _).trans (by rw [smul_eq_mul, mul_one])
    induction y using Finsupp.induction with
    | zero =>
      have hz : (((PresheafOfModules.freeObj (R := R.obj)
          ((Functor.const Cᵒᵖ).obj I)).map g.op (0 : I →₀ R.obj.obj (op W))) :
          I →₀ R.obj.obj (op W')) = 0 := map_zero _
      rw [hz]
      exact Finsupp.mapRange_zero.symm
    | single_add a b y _ _ ih =>
      have hadd : (((PresheafOfModules.freeObj (R := R.obj)
            ((Functor.const Cᵒᵖ).obj I)).map g.op (Finsupp.single a b + y)) :
            I →₀ R.obj.obj (op W')) =
          (((PresheafOfModules.freeObj (R := R.obj)
            ((Functor.const Cᵒᵖ).obj I)).map g.op (Finsupp.single a b)) :
            I →₀ R.obj.obj (op W')) +
            (((PresheafOfModules.freeObj (R := R.obj)
              ((Functor.const Cᵒᵖ).obj I)).map g.op y) : I →₀ R.obj.obj (op W')) :=
        map_add _ _ _
      rw [hadd, hsingle a b, ih, Finsupp.mapRange_add (fun x y => map_add _ _ _),
        Finsupp.mapRange_single]
      rfl
  have hcoeff_map : ∀ {W W' : C} (g : W' ⟶ W) (x : P.obj (op W)) (i : I),
      coeff W' (P.map g.op x) i = (R.obj.map g.op) (coeff W x i) := by
    intro W W' g x i
    have hnat := ConcreteCategory.congr_hom (e.hom.naturality g.op) x
    simp only [ConcreteCategory.comp_apply] at hnat
    have h1 : coeff W' (P.map g.op x) =
        (coeff W x).mapRange (R.obj.map g.op) (map_zero _) := by
      show e.hom.app (op W') (P.map g.op x) =
        (coeff W x).mapRange (R.obj.map g.op) (map_zero _)
      rw [hnat]
      exact hmap g (coeff W x)
    rw [h1]
    simp [Finsupp.mapRange_apply]
  have hcoeff_inj : ∀ {W : C} {x y : P.obj (op W)},
      (∀ i : I, coeff W x i = coeff W y i) → x = y := by
    intro W x y h
    have hxy : e.hom.app (op W) x = e.hom.app (op W) y := Finsupp.ext h
    calc x = e.inv.app (op W) (e.hom.app (op W) x) :=
          (CategoryTheory.Iso.hom_inv_id_apply (e.app (op W)) x).symm
      _ = e.inv.app (op W) (e.hom.app (op W) y) := by rw [hxy]
      _ = y := CategoryTheory.Iso.hom_inv_id_apply (e.app (op W)) y
  refine ⟨?_, ?_⟩
  · intro W S hS x y hxy
    apply hcoeff_inj
    intro i
    apply hRsep hS
    intro W' g hg
    rw [← hcoeff_map g x i, ← hcoeff_map g y i, hxy W' g hg]
  · intro S hS hfin fam hcompat
    obtain ⟨n, W', j, hjcov, hjS⟩ := hfin
    have ht : ∀ i : I, ∃! t : R.obj.obj (op T), ∀ ⦃W'' : C⦄ (g : W'' ⟶ T) (hg : S g),
        (R.obj.map g.op) t = coeff W'' (fam W'' g hg) i := by
      intro i
      apply hRglue hS (fun {W''} g hg => coeff W'' (fam W'' g hg) i)
      intro W₁ W₂ Z g₁ g₂ h₁ h₂ k₁ k₂ heq
      rw [← hcoeff_map k₁ (fam W₁ g₁ h₁) i, ← hcoeff_map k₂ (fam W₂ g₂ h₂) i,
        hcompat W₁ W₂ Z g₁ g₂ h₁ h₂ k₁ k₂ heq]
    choose t ht using fun i => (ht i).exists
    have hsupp : (Function.support t).Finite := by
      apply Set.Finite.subset
        (Set.finite_iUnion fun k =>
          Finset.finite_toSet (coeff (W' k) (fam (W' k) (j k) (hjS k))).support)
      intro i hi
      by_contra hmem
      have hmemk : ∀ k, i ∉ (coeff (W' k) (fam (W' k) (j k) (hjS k))).support := by
        intro k hk
        exact hmem (Set.mem_iUnion.mpr ⟨k, Finset.mem_coe.mpr hk⟩)
      have hzero : t i = 0 := hRsep hjcov (a := t i) (b := 0) (by
        intro Z g hg
        obtain ⟨k, f, hf⟩ := (Sieve.mem_ofArrows_iff W' j g).mp hg
        have e1 : (R.obj.map g.op) (t i) =
            (R.obj.map f.op) ((R.obj.map (j k).op) (t i)) := by
          rw [hf, ← ConcreteCategory.comp_apply, ← R.obj.map_comp]
          rfl
        rw [e1, ht i (j k) (hjS k),
          Finsupp.notMem_support_iff.mp (hmemk k)]
        simp)
      exact hi hzero
    let xT : P.obj (op T) :=
      e.inv.app (op T) (Finsupp.ofSupportFinite t hsupp)
    have hcoeff_xT : ∀ i : I, coeff T xT i = t i := by
      intro i
      have h : coeff T xT = Finsupp.ofSupportFinite t hsupp := by
        show e.hom.app (op T) xT = Finsupp.ofSupportFinite t hsupp
        exact CategoryTheory.Iso.inv_hom_id_apply (e.app (op T)) _
      rw [h]
      rfl
    refine ⟨xT, ?_⟩
    intro W'' g hg
    apply hcoeff_inj
    intro i
    rw [hcoeff_map g xT i, hcoeff_xT i]
    exact ht i g hg

end HodgeAtoms.Stack

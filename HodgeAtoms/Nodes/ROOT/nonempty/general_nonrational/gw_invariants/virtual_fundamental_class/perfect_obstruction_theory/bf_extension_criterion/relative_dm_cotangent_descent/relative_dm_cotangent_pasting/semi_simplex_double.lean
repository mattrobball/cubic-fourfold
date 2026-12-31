module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Logic.Equiv.Fin.Basic

/-! # The doubling functor on the semisimplex category

Step 3a of assessment #1115: the functor `[n] ↦ [2n+1]` sending a vertex
map `r` to `2i ↦ 2r(i)`, `2i+1 ↦ 2r(i)+1`, the two inclusions of vertices
`i ↦ 2i` and `i ↦ 2i+1`, and the induced maps between any diagram and its
precomposition with the doubling functor. -/

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Interleave the values of an order embedding with a parity bit: the order
embedding `Fin (2n+2) ↪o Fin (2m+2)` associated to `f`. -/
private def doubleFinEmb {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) :
    Fin (2 * n + 2) ↪o Fin (2 * m + 2) where
  toFun k := ⟨2 * (f ⟨k.val / 2, by have h := k.isLt; omega⟩).val + k.val % 2, by
    have h1 := (f ⟨k.val / 2, by have h := k.isLt; omega⟩).isLt
    have h2 := k.isLt
    omega⟩
  inj' := by
    intro a b hab
    apply Fin.ext
    have h1 : (f ⟨a.val / 2, by have h := a.isLt; omega⟩).val =
        (f ⟨b.val / 2, by have h := b.isLt; omega⟩).val := by
      have hv := congrArg Fin.val hab
      simp only [] at hv
      omega
    have h2 : a.val / 2 = b.val / 2 := by
      have hinj := f.injective (Fin.ext h1)
      exact congrArg Fin.val hinj
    have h3 : a.val % 2 = b.val % 2 := by
      have hv := congrArg Fin.val hab
      simp only [] at hv
      omega
    omega
  map_rel_iff' := by
    intro a b
    have ha : a.val / 2 < n + 1 := by have h := a.isLt; omega
    have hb : b.val / 2 < n + 1 := by have h := b.isLt; omega
    constructor
    · intro h
      by_contra hcon
      have hle : b.val / 2 ≤ a.val / 2 := by omega
      have hf : (f ⟨b.val / 2, hb⟩).val ≤ (f ⟨a.val / 2, ha⟩).val :=
        f.monotone hle
      have hlt : (2 * (f ⟨a.val / 2, ha⟩).val + a.val % 2 : ℕ) ≤
          2 * (f ⟨b.val / 2, hb⟩).val + b.val % 2 := h
      have hlt2 : a.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have hlt3 : b.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
      rcases eq_or_lt_of_le hf with heq | hlt'
      · have hinj := f.injective (Fin.ext heq.symm)
        have hdiv : a.val / 2 = b.val / 2 := congrArg Fin.val hinj
        omega
      · omega
    · intro h
      show (2 * (f ⟨a.val / 2, ha⟩).val + a.val % 2 : ℕ) ≤
        2 * (f ⟨b.val / 2, hb⟩).val + b.val % 2
      have hlt : a.val / 2 ≤ b.val / 2 := by omega
      rcases eq_or_lt_of_le hlt with heq | hlt'
      · have heqF : (⟨a.val / 2, ha⟩ : Fin (n + 1)) = ⟨b.val / 2, hb⟩ := Fin.ext heq
        have heq2 : (f ⟨a.val / 2, ha⟩).val = (f ⟨b.val / 2, hb⟩).val := by
          rw [heqF]
        omega
      · have hf : (f ⟨a.val / 2, ha⟩).val < (f ⟨b.val / 2, hb⟩).val :=
          f.strictMono hlt'
        have hlt2 : a.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
        omega

/-- The value of the interleaved embedding at a vertex. -/
private theorem doubleFinEmb_apply_val {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1))
    (k : Fin (2 * n + 2)) (p : k.val / 2 < n + 1) :
    (doubleFinEmb f k).val = 2 * (f ⟨k.val / 2, p⟩).val + k.val % 2 :=
  Eq.refl _

/-- The doubling functor on the semisimplex category: `[n]` goes to
`[2n+1]`, and a vertex map `r` goes to `2i ↦ 2r(i)`, `2i+1 ↦ 2r(i)+1`. -/
def semiSimplexDoubleFunctor : SemiSimplexCategory ⥤ SemiSimplexCategory where
  obj X := ⟨2 * X.len + 1⟩
  map {X Y} f := SemiSimplexCategory.homEquiv.symm
    (doubleFinEmb (SemiSimplexCategory.homEquiv f))
  map_id X := by
    apply SemiSimplexCategory.hom_ext
    apply DFunLike.ext
    intro k
    apply Fin.ext
    have hk := k.isLt
    have hk' : k.val < 2 * X.len + 1 + 1 := hk
    show (doubleFinEmb (SemiSimplexCategory.homEquiv (𝟙 X)) k).val = k.val
    rw [doubleFinEmb_apply_val _ k (by omega)]
    show 2 * (k.val / 2) + k.val % 2 = k.val
    omega
  map_comp {X Y Z} f g := by
    apply SemiSimplexCategory.hom_ext
    apply DFunLike.ext
    intro k
    apply Fin.ext
    have hk := k.isLt
    have hk' : k.val < 2 * X.len + 1 + 1 := hk
    have hu : ((SemiSimplexCategory.homEquiv f) ⟨k.val / 2, by omega⟩).val < Y.len + 1 :=
      ((SemiSimplexCategory.homEquiv f) ⟨k.val / 2, by omega⟩).isLt
    show (doubleFinEmb (SemiSimplexCategory.homEquiv (f ≫ g)) k).val =
      (doubleFinEmb (SemiSimplexCategory.homEquiv g)
        (doubleFinEmb (SemiSimplexCategory.homEquiv f) k)).val
    rw [doubleFinEmb_apply_val _ k (by omega), doubleFinEmb_apply_val _ _ (by omega)]
    have hmod : k.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hvalf := doubleFinEmb_apply_val (SemiSimplexCategory.homEquiv f) k (by omega)
    have hdiv : ((doubleFinEmb (SemiSimplexCategory.homEquiv f)) k).val / 2 =
      ((SemiSimplexCategory.homEquiv f) ⟨k.val / 2, by omega⟩).val := by omega
    have hmod2 : ((doubleFinEmb (SemiSimplexCategory.homEquiv f)) k).val % 2 =
        k.val % 2 := by omega
    have hfin : ∀ p' : ((doubleFinEmb (SemiSimplexCategory.homEquiv f)) k).val / 2 <
        Y.len + 1,
        (⟨((doubleFinEmb (SemiSimplexCategory.homEquiv f)) k).val / 2, p'⟩ :
          Fin (Y.len + 1)) =
          (SemiSimplexCategory.homEquiv f) ⟨k.val / 2, by omega⟩ :=
      fun p' => Fin.ext hdiv
    rw [hfin, hmod2, SemiSimplexCategory.homEquiv_comp]
    exact Eq.refl _

/-- The first vertex inclusion as an order embedding: `i ↦ 2i`. -/
private def doubleThetaEmb₁ (X : SemiSimplexCategory) :
    Fin (X.len + 1) ↪o Fin ((semiSimplexDoubleFunctor.obj X).len + 1) where
  toFun i := ⟨2 * i.val, by
    have h := i.isLt
    show 2 * i.val < 2 * X.len + 1 + 1
    omega⟩
  inj' := by
    intro a b hab
    apply Fin.ext
    have hv := congrArg Fin.val hab
    simp only [] at hv
    omega
  map_rel_iff' := by
    intro a b
    show (2 * a.val ≤ 2 * b.val) ↔ a.val ≤ b.val
    constructor <;> intro h <;> omega

/-- The value of the first vertex inclusion at a vertex. -/
private theorem doubleThetaEmb₁_apply_val (X : SemiSimplexCategory)
    (i : Fin (X.len + 1)) (_p : 2 * i.val < (semiSimplexDoubleFunctor.obj X).len + 1) :
    (doubleThetaEmb₁ X i).val = 2 * i.val :=
  Eq.refl _

/-- The second vertex inclusion as an order embedding: `i ↦ 2i+1`. -/
private def doubleThetaEmb₂ (X : SemiSimplexCategory) :
    Fin (X.len + 1) ↪o Fin ((semiSimplexDoubleFunctor.obj X).len + 1) where
  toFun i := ⟨2 * i.val + 1, by
    have h := i.isLt
    show 2 * i.val + 1 < 2 * X.len + 1 + 1
    omega⟩
  inj' := by
    intro a b hab
    apply Fin.ext
    have hv := congrArg Fin.val hab
    simp only [] at hv
    omega
  map_rel_iff' := by
    intro a b
    show (2 * a.val + 1 ≤ 2 * b.val + 1) ↔ a.val ≤ b.val
    constructor <;> intro h <;> omega

/-- The value of the second vertex inclusion at a vertex. -/
private theorem doubleThetaEmb₂_apply_val (X : SemiSimplexCategory)
    (i : Fin (X.len + 1)) (_p : 2 * i.val + 1 < (semiSimplexDoubleFunctor.obj X).len + 1) :
    (doubleThetaEmb₂ X i).val = 2 * i.val + 1 :=
  Eq.refl _

/-- The first vertex inclusion into the doubling functor: `i ↦ 2i`. -/
def semiSimplexDoubleTheta₁ : 𝟭 SemiSimplexCategory ⟶ semiSimplexDoubleFunctor where
  app X := SemiSimplexCategory.homEquiv.symm (doubleThetaEmb₁ X)
  naturality {X Y} f := by
    apply SemiSimplexCategory.hom_ext
    apply DFunLike.ext
    intro i
    apply Fin.ext
    have hi := i.isLt
    have hi' : i.val < X.len + 1 := hi
    have hu : ((SemiSimplexCategory.homEquiv f) i).val < Y.len + 1 :=
      ((SemiSimplexCategory.homEquiv f) i).isLt
    have hp1 : 2 * ((SemiSimplexCategory.homEquiv f) i).val <
        (semiSimplexDoubleFunctor.obj Y).len + 1 := by
      show 2 * ((SemiSimplexCategory.homEquiv f) i).val < 2 * Y.len + 1 + 1
      omega
    have hp3 : 2 * i.val < (semiSimplexDoubleFunctor.obj X).len + 1 := by
      show 2 * i.val < 2 * X.len + 1 + 1
      omega
    have hcomp : (doubleFinEmb (SemiSimplexCategory.homEquiv f)
        (doubleThetaEmb₁ X i)).val =
        2 * ((SemiSimplexCategory.homEquiv f) ⟨(2 * i.val) / 2, by omega⟩).val +
          (2 * i.val) % 2 :=
      Eq.refl _
    show (doubleThetaEmb₁ Y ((SemiSimplexCategory.homEquiv f) i)).val =
      (doubleFinEmb (SemiSimplexCategory.homEquiv f) (doubleThetaEmb₁ X i)).val
    rw [doubleThetaEmb₁_apply_val Y _ hp1, hcomp]
    have hfin : (⟨(2 * i.val) / 2, by omega⟩ : Fin (X.len + 1)) = i := by
      apply Fin.ext
      show (2 * i.val) / 2 = i.val
      omega
    rw [hfin]
    have hmod : (2 * i.val) % 2 = 0 := by omega
    rw [hmod]
    omega

/-- The second vertex inclusion into the doubling functor: `i ↦ 2i+1`. -/
def semiSimplexDoubleTheta₂ : 𝟭 SemiSimplexCategory ⟶ semiSimplexDoubleFunctor where
  app X := SemiSimplexCategory.homEquiv.symm (doubleThetaEmb₂ X)
  naturality {X Y} f := by
    apply SemiSimplexCategory.hom_ext
    apply DFunLike.ext
    intro i
    apply Fin.ext
    have hi := i.isLt
    have hi' : i.val < X.len + 1 := hi
    have hu : ((SemiSimplexCategory.homEquiv f) i).val < Y.len + 1 :=
      ((SemiSimplexCategory.homEquiv f) i).isLt
    have hp1 : 2 * ((SemiSimplexCategory.homEquiv f) i).val + 1 <
        (semiSimplexDoubleFunctor.obj Y).len + 1 := by
      show 2 * ((SemiSimplexCategory.homEquiv f) i).val + 1 < 2 * Y.len + 1 + 1
      omega
    have hcomp : (doubleFinEmb (SemiSimplexCategory.homEquiv f)
        (doubleThetaEmb₂ X i)).val =
        2 * ((SemiSimplexCategory.homEquiv f) ⟨(2 * i.val + 1) / 2, by omega⟩).val +
          (2 * i.val + 1) % 2 :=
      Eq.refl _
    show (doubleThetaEmb₂ Y ((SemiSimplexCategory.homEquiv f) i)).val =
      (doubleFinEmb (SemiSimplexCategory.homEquiv f) (doubleThetaEmb₂ X i)).val
    rw [doubleThetaEmb₂_apply_val Y _ hp1, hcomp]
    have hfin : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin (X.len + 1)) = i := by
      apply Fin.ext
      show (2 * i.val + 1) / 2 = i.val
      omega
    rw [hfin]
    have hmod : (2 * i.val + 1) % 2 = 1 := by omega
    rw [hmod]

/-- The map from the doubled diagram to the diagram induced by the first
vertex inclusion. -/
def semiSimplexDoubleMap₁ {C : Type*} [Category C]
    (D : SemiSimplexCategoryᵒᵖ ⥤ C) :
    semiSimplexDoubleFunctor.op ⋙ D ⟶ D where
  app n := D.map (Quiver.Hom.op (semiSimplexDoubleTheta₁.app n.unop))
  naturality n m f := by
    simp only [Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map]
    rw [← D.map_comp, ← D.map_comp]
    exact congrArg D.map (congrArg Quiver.Hom.op
      (semiSimplexDoubleTheta₁.naturality f.unop).symm)

/-- The map from the doubled diagram to the diagram induced by the second
vertex inclusion. -/
def semiSimplexDoubleMap₂ {C : Type*} [Category C]
    (D : SemiSimplexCategoryᵒᵖ ⥤ C) :
    semiSimplexDoubleFunctor.op ⋙ D ⟶ D where
  app n := D.map (Quiver.Hom.op (semiSimplexDoubleTheta₂.app n.unop))
  naturality n m f := by
    simp only [Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map]
    rw [← D.map_comp, ← D.map_comp]
    exact congrArg D.map (congrArg Quiver.Hom.op
      (semiSimplexDoubleTheta₂.naturality f.unop).symm)

/-- The map of the first doubled diagram, level by level. -/
theorem semiSimplexDoubleMap₁_app {C : Type*} [Category C]
    (D : SemiSimplexCategoryᵒᵖ ⥤ C) (n : SemiSimplexCategoryᵒᵖ) :
    (semiSimplexDoubleMap₁ D).app n =
      D.map (Quiver.Hom.op (semiSimplexDoubleTheta₁.app n.unop)) := by
  rfl

/-- The map of the second doubled diagram, level by level. -/
theorem semiSimplexDoubleMap₂_app {C : Type*} [Category C]
    (D : SemiSimplexCategoryᵒᵖ ⥤ C) (n : SemiSimplexCategoryᵒᵖ) :
    (semiSimplexDoubleMap₂ D).app n =
      D.map (Quiver.Hom.op (semiSimplexDoubleTheta₂.app n.unop)) := by
  rfl

/-- The function on vertices of a semisimplex map, in the form in which it
reindexes the relative Čech diagram. It is an abbreviation so that it stays
definitionally the reindexing of that diagram. -/
abbrev semiSimplexVertexMap {X Y : SemiSimplexCategory} (f : X ⟶ Y) :
    Fin (X.len + 1) → Fin (Y.len + 1) :=
  fun i => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map f i

/-- The vertices of the doubled semisimplex are the pairs of a vertex and a
tag: `(i, false)` is `2i` and `(i, true)` is `2i+1`. -/
def semiSimplexDoubleIdx (X : SemiSimplexCategory) :
    Fin (X.len + 1) × Bool ≃ Fin ((semiSimplexDoubleFunctor.obj X).len + 1) :=
  ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv).trans
    (finCongr (show (X.len + 1) * 2 = 2 * X.len + 1 + 1 by omega))

private theorem semiSimplexDoubleIdx_val (X : SemiSimplexCategory) (i : Fin (X.len + 1))
    (b : Bool) : (semiSimplexDoubleIdx X (i, b)).val = 2 * i.val + b.toNat := by
  have h : (finTwoEquiv.symm b).val = b.toNat := by cases b <;> rfl
  change (finProdFinEquiv (i, finTwoEquiv.symm b)).val = _
  rw [finProdFinEquiv_apply_val]
  show (finTwoEquiv.symm b).val + 2 * i.val = _
  omega

private theorem semiSimplexDoubleIdx_map {X Y : SemiSimplexCategory} (f : X ⟶ Y)
    (p : Fin (X.len + 1) × Bool) :
    semiSimplexVertexMap (semiSimplexDoubleFunctor.map f) (semiSimplexDoubleIdx X p) =
      semiSimplexDoubleIdx Y (semiSimplexVertexMap f p.1, p.2) := by
  obtain ⟨i, b⟩ := p
  apply Fin.ext
  have hb := Bool.toNat_lt b
  have hv : (semiSimplexDoubleIdx X (i, b)).val = 2 * i.val + b.toNat :=
    semiSimplexDoubleIdx_val X i b
  have hi := i.isLt
  have h0 : (semiSimplexVertexMap (semiSimplexDoubleFunctor.map f)
      (semiSimplexDoubleIdx X (i, b))).val =
      2 * (SemiSimplexCategory.homEquiv f ⟨(semiSimplexDoubleIdx X (i, b)).val / 2,
        by omega⟩).val + (semiSimplexDoubleIdx X (i, b)).val % 2 := by rfl
  have h1 : (⟨(semiSimplexDoubleIdx X (i, b)).val / 2, by omega⟩ : Fin (X.len + 1)) = i :=
    Fin.ext (by show (semiSimplexDoubleIdx X (i, b)).val / 2 = i.val; omega)
  have h2 : (semiSimplexDoubleIdx Y (semiSimplexVertexMap f i, b)).val =
      2 * (SemiSimplexCategory.homEquiv f i).val + b.toNat :=
    semiSimplexDoubleIdx_val Y _ b
  refine h0.trans (Eq.trans ?_ h2.symm)
  rw [h1]; omega

private theorem semiSimplexDoubleIdx_theta₁ (X : SemiSimplexCategory) (i : Fin (X.len + 1)) :
    semiSimplexVertexMap (semiSimplexDoubleTheta₁.app X) i =
      semiSimplexDoubleIdx X (i, false) :=
  Fin.ext ((show (semiSimplexVertexMap (semiSimplexDoubleTheta₁.app X) i).val = 2 * i.val + 0
    by rfl).trans (semiSimplexDoubleIdx_val X i false).symm)

private theorem semiSimplexDoubleIdx_theta₂ (X : SemiSimplexCategory) (i : Fin (X.len + 1)) :
    semiSimplexVertexMap (semiSimplexDoubleTheta₂.app X) i =
      semiSimplexDoubleIdx X (i, true) :=
  Fin.ext ((show (semiSimplexVertexMap (semiSimplexDoubleTheta₂.app X) i).val = 2 * i.val + 1
    by rfl).trans (semiSimplexDoubleIdx_val X i true).symm)

/-- Taking a vertex of the doubled semisimplex apart commutes with semisimplex maps. -/
theorem semiSimplexDoubleIdx_symm_map {X Y : SemiSimplexCategory} (f : X ⟶ Y) :
    Prod.map (semiSimplexVertexMap f) id ∘ (semiSimplexDoubleIdx X).symm =
      (semiSimplexDoubleIdx Y).symm ∘ semiSimplexVertexMap (semiSimplexDoubleFunctor.map f) := by
  funext j
  obtain ⟨p, rfl⟩ := (semiSimplexDoubleIdx X).surjective j
  rw [Function.comp_apply, Function.comp_apply, semiSimplexDoubleIdx_map,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

/-- The first vertex inclusion picks the vertices tagged `false`. -/
theorem semiSimplexDoubleIdx_symm_theta₁ (X : SemiSimplexCategory) :
    (semiSimplexDoubleIdx X).symm ∘ semiSimplexVertexMap (semiSimplexDoubleTheta₁.app X) =
      fun i => (i, false) :=
  funext fun i => (Equiv.symm_apply_eq _).2 (semiSimplexDoubleIdx_theta₁ X i)

/-- The second vertex inclusion picks the vertices tagged `true`. -/
theorem semiSimplexDoubleIdx_symm_theta₂ (X : SemiSimplexCategory) :
    (semiSimplexDoubleIdx X).symm ∘ semiSimplexVertexMap (semiSimplexDoubleTheta₂.app X) =
      fun i => (i, true) :=
  funext fun i => (Equiv.symm_apply_eq _).2 (semiSimplexDoubleIdx_theta₂ X i)

end HodgeAtoms.Stack

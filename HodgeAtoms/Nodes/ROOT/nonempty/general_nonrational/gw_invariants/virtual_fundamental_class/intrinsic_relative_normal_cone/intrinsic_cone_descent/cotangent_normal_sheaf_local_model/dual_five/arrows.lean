module
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Category.Grp.Abelian
import StacksFrontier.CategoryTheory.Triangulated.TransposeLocus

public section
open CategoryTheory CategoryTheory.Limits Opposite
namespace HodgeAtoms.Stack
open scoped ZeroObject
universe w
variable {A : Type*} [Category* A] [Preadditive A] [HasZeroObject A] [HasBinaryBiproducts A]

/-- A contravariant additive-group valued functor on arrows takes a sequence
split exact in both components to a sequence exact at its middle object. -/
def arrowSplitExact (F : (Arrow A)ᵒᵖ ⥤ AddCommGrpCat.{w}) : Prop :=
  ∀ (L : ShortComplex (Arrow A)), (L.map Arrow.leftFunc).Splitting →
    (L.map Arrow.rightFunc).Splitting →
    ∀ x : F.obj (op L.X₂), F.map L.f.op x = 0 → ∃ y, F.map L.g.op y = x

set_option backward.isDefEq.respectTransparency false in
/-- Five lemma for evaluation on a two-term complex. The outer squares
need no compatibility with shifts. -/
theorem arrowDualFive (F G : (Arrow A)ᵒᵖ ⥤ AddCommGrpCat.{w})
    (hF : arrowSplitExact F) (hG : arrowSplitExact G)
    {M N : A} (d : M ⟶ N)
    (fzero : IsZero (F.obj (op (Arrow.mk (𝟙 N)))))
    (gzero : IsZero (G.obj (op (Arrow.mk (𝟙 M)))))
    (e : ∀ X : Arrow A, F.obj (op X) →+ G.obj (op X))
    (nat : ∀ {X Y : Arrow A} (k : X ⟶ Y) (x : F.obj (op Y)),
      e X (F.map k.op x) = G.map k.op (e Y x))
    (h₁ : Function.Surjective (e (Arrow.mk (0 : N ⟶ 0))))
    (h₂ : Function.Bijective (e (Arrow.mk (0 : M ⟶ 0))))
    (h₄ : Function.Bijective (e (Arrow.mk (0 : 0 ⟶ N))))
    (h₅ : Function.Injective (e (Arrow.mk (0 : 0 ⟶ M)))) :
    Function.Bijective (e (Arrow.mk d)) := by
  let U := Arrow.mk (0 : 0 ⟶ M)
  let V := Arrow.mk (0 : 0 ⟶ N)
  let P := Arrow.mk d
  let W := Arrow.mk (0 : M ⟶ 0)
  let Z := Arrow.mk (0 : N ⟶ 0)
  let a : U ⟶ V := Arrow.homMk 0 d (by simp! [U,V])
  let b : V ⟶ P := Arrow.homMk 0 (𝟙 N) (by simp! [V,P])
  let c : P ⟶ W := Arrow.homMk (𝟙 M) 0 (by simp! [P,W])
  let j : W ⟶ Z := Arrow.homMk d 0 (by simp! [W,Z])
  have mid (D : (Arrow A)ᵒᵖ ⥤ AddCommGrpCat.{w}) (hd : arrowSplitExact D)
      (x : D.obj (op P)) (hx : D.map b.op x = 0) : ∃ y, D.map c.op y = x := by
    let L := ShortComplex.mk b c (by ext <;> simp! [b,c])
    exact hd L ⟨0, 𝟙 M, by simp [L,b,V,P,W], by simp [L,c,V,P,W], by simp [L,c,V,P,W]⟩
      ⟨𝟙 N, 0, by simp [L,b,V,P,W], by simp [L,c,W,V,P], by simp [L,b,V,P,W]⟩ x hx
  refine Stacks.AddMonoidHom.bijective_of_five
    (F.map j.op).hom (F.map c.op).hom (F.map b.op).hom (F.map a.op).hom
    (G.map j.op).hom (G.map c.op).hom (G.map b.op).hom (G.map a.op).hom
    (e Z) (e W) (e P) (e V) (e U)
    (nat j) (nat c) (nat b) (nat a) ?_ (mid F hF) ?_ ?_ (mid G hG) ?_ h₁ h₂ h₄ h₅
  · intro x
    let i : P ⟶ Arrow.mk (𝟙 N) := Arrow.homMk d (𝟙 N) (by simp! [P])
    let p : Arrow.mk (𝟙 N) ⟶ Z := Arrow.homMk (𝟙 N) 0 (by simp! [Z])
    have eq : c ≫ j = i ≫ p := by ext <;> simp [c,j,i,p,P,W,Z]
    have hz : F.map j.op ≫ F.map c.op = 0 := by
      rw [← F.map_comp, ← op_comp, eq, op_comp, F.map_comp, fzero.eq_of_tgt (F.map p.op) 0, zero_comp]
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hz) x
  · intro x hx
    let B := Arrow.mk (biprod.inl : M ⟶ M ⊞ N)
    let i : U ⟶ B := Arrow.homMk 0 (biprod.lift (-𝟙 M) d) (by simp! [U,B])
    let p : B ⟶ P := Arrow.homMk (𝟙 M) (biprod.desc d (𝟙 N)) (by simp! [B,P])
    let r : B ⟶ V := Arrow.homMk 0 biprod.snd (by simp! [B,V])
    let s : V ⟶ B := Arrow.homMk 0 biprod.inr (by simp! [B,V])
    have ir : i ≫ r = a := by ext <;> simp [i,r,a,U,V,B]
    have sp : s ≫ p = b := by ext <;> simp! [s,p,b]
    have sr : s ≫ r = 𝟙 V := by ext <;> simp! [s,r,V]
    let L := ShortComplex.mk i p (by ext <;> simp [i,p,biprod.lift_desc,U,P,B])
    have hl : (L.map Arrow.leftFunc).Splitting :=
      ⟨0, 𝟙 M, by simp [L,i,U,P,B], by simp [L,p,U,P,B], by simp [L,p,U,P,B]⟩
    have hr : (L.map Arrow.rightFunc).Splitting :=
      ⟨-biprod.fst, biprod.inr, by simp [L,i,U,P,B], by simp [L,p,U,P,B], by
        apply biprod.hom_ext <;> simp [L,i,p,Preadditive.add_comp,biprod.desc_eq,U,P,B]⟩
    have h : F.map i.op (F.map r.op x) = 0 := by
      rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp, ir]
      exact hx
    obtain ⟨y, hy⟩ := hF L hl hr _ h
    change F.map p.op y = F.map r.op x at hy
    refine ⟨y, ?_⟩
    change F.map b.op y = x
    rw [← sp, op_comp, F.map_comp, ConcreteCategory.comp_apply, hy,
      ← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp, sr, op_id, F.map_id]
    rfl
  · intro x hx
    let B := Arrow.mk (biprod.snd : M ⊞ N ⟶ N)
    let i : P ⟶ B := Arrow.homMk (biprod.lift (𝟙 M) d) (𝟙 N) (by simp! [P,B])
    let p : B ⟶ Z := Arrow.homMk (biprod.desc d (-𝟙 N)) 0 (by simp! [B,Z])
    let r : B ⟶ W := Arrow.homMk biprod.fst 0 (by simp! [B,W])
    let s : W ⟶ B := Arrow.homMk biprod.inl 0 (by simp! [B,W])
    have ir : i ≫ r = c := by ext <;> simp [i,r,c,P,W,B]
    have sp : s ≫ p = j := by ext <;> simp! [s,p,j]
    have sr : s ≫ r = 𝟙 W := by ext <;> simp! [s,r,W]
    let L := ShortComplex.mk i p (by ext <;> simp [i,p,biprod.lift_desc,P,Z,B])
    have hl : (L.map Arrow.leftFunc).Splitting :=
      ⟨biprod.fst, -biprod.inr, by simp [L,i,P,Z,B], by simp [L,p,P,Z,B], by
        apply biprod.hom_ext <;> simp [L,i,p,Preadditive.add_comp,biprod.desc_eq,P,Z,B]⟩
    have hr : (L.map Arrow.rightFunc).Splitting :=
      ⟨𝟙 N, 0, by simp [L,i,P,Z,B], by simp [L,p,Z,P,B], by simp [L,i,P,Z,B]⟩
    have h : G.map i.op (G.map r.op x) = 0 := by
      rw [← ConcreteCategory.comp_apply, ← G.map_comp, ← op_comp, ir]
      exact hx
    obtain ⟨y, hy⟩ := hG L hl hr _ h
    change G.map p.op y = G.map r.op x at hy
    refine ⟨y, ?_⟩
    change G.map j.op y = x
    rw [← sp, op_comp, G.map_comp, ConcreteCategory.comp_apply, hy,
      ← ConcreteCategory.comp_apply, ← G.map_comp, ← op_comp, sr, op_id, G.map_id]
    rfl
  · intro x
    let i : U ⟶ Arrow.mk (𝟙 M) := Arrow.homMk 0 (𝟙 M) (by simp! [U])
    let p : Arrow.mk (𝟙 M) ⟶ P := Arrow.homMk (𝟙 M) d (by simp! [P])
    have eq : a ≫ b = i ≫ p := by ext <;> simp [a,b,i,p,U,V,P]
    have hz : G.map b.op ≫ G.map a.op = 0 := by
      rw [← G.map_comp, ← op_comp, eq, op_comp, G.map_comp, gzero.eq_of_tgt (G.map p.op) 0, zero_comp]
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hz) x

end HodgeAtoms.Stack

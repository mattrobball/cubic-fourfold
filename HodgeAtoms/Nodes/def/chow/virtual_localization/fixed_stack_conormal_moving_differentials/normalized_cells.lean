module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.etale_square_pasting
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.section_pair_square

/-!
# Normalized 2-isomorphisms over a retraction

Let `t : X ⟶ X'` be a section of `p : X' ⟶ X`, and assume that 2-isomorphisms to `X'` can be lifted
along `p`. A chart `L : K ⟶ X'` with a section `e` of its map `s : K ⟶ Y` can then be compared with `t`
along `e`, compatibly with `p`; and a second 2-isomorphism over `K` can be corrected so that it is
compatible as well.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
local notation "Id(" A ")" => Pseudofunctor.StrongTrans.id (StackInGroupoids.toSchPseudofunctor A)

section Words

variable {C : Type*} [Category C]

private theorem word₁ {a₀ a₁ a₂ a₃ : C} (f : a₀ ⟶ a₁) (g : a₁ ⟶ a₂) (h : a₂ ⟶ a₃) :
    𝟙 a₀ ≫ f ≫ 𝟙 a₁ ≫ g ≫ 𝟙 a₂ ≫ 𝟙 a₂ ≫ h ≫ 𝟙 a₃ = f ≫ g ≫ h := by simp

private theorem word₂ {a₀ a₁ a₂ a₃ a₄ : C} (f : a₀ ⟶ a₁) (g : a₁ ⟶ a₂) (h : a₂ ⟶ a₃) (k : a₃ ⟶ a₄) :
    𝟙 a₀ ≫ f ≫ 𝟙 a₁ ≫ g ≫ 𝟙 a₂ ≫ h ≫ 𝟙 a₃ ≫ k ≫ 𝟙 a₄ = f ≫ g ≫ h ≫ k := by simp

private theorem word₃ {a₀ a₁ a₂ a₃ a₄ a₅ : C} (f : a₀ ⟶ a₁) (g : a₁ ⟶ a₂) (h : a₂ ⟶ a₃)
    (k : a₃ ⟶ a₄) (l : a₄ ⟶ a₅) :
    𝟙 a₀ ≫ f ≫ 𝟙 a₁ ≫ g ≫ 𝟙 a₂ ≫ h ≫ 𝟙 a₃ ≫ k ≫ 𝟙 a₄ ≫ l ≫ 𝟙 a₅ = f ≫ g ≫ h ≫ k ≫ l := by simp

private theorem word₄ {a₀ a₁ a₂ a₃ b₁ b₂ : C} {f : a₀ ⟶ a₁} {g : a₁ ⟶ a₂} {h : a₂ ⟶ a₃} {f' : a₀ ⟶ b₁}
    {g' : b₁ ⟶ b₂} {h' : b₂ ⟶ a₃}
    (e : (𝟙 a₀ ≫ f ≫ 𝟙 a₁ ≫ g ≫ 𝟙 a₂) ≫ h = (𝟙 a₀ ≫ f' ≫ 𝟙 b₁ ≫ g' ≫ 𝟙 b₂) ≫ h') :
    f ≫ g ≫ h = f' ≫ g' ≫ h' := by simpa using e

private theorem cancel₁ {a₀ a₁ a₂ a₃ : C} {x' : a₀ ⟶ a₁} {x : a₁ ⟶ a₀} {y : a₁ ⟶ a₂} {y' : a₂ ⟶ a₁}
    {z' : a₀ ⟶ a₃} {z : a₃ ⟶ a₀} (hx : x' ≫ x = 𝟙 _) (hy : y ≫ y' = 𝟙 _) (hz : z' ≫ z = 𝟙 _)
    {w : a₂ ⟶ a₃} (hw : w = y' ≫ x ≫ z') : x' ≫ y ≫ w ≫ z = 𝟙 _ := by
  subst hw
  simp only [Category.assoc, reassoc_of% hy, reassoc_of% hx, hz]

private theorem cancel₂ {a₀ a₁ a₂ a₃ : C} {b b' : a₀ ⟶ a₀} {bg : a₁ ⟶ a₁} {x : a₀ ⟶ a₁} {y : a₁ ⟶ a₂}
    {z : a₂ ⟶ a₃} {w : a₃ ⟶ a₀} (hb : b' ≫ b = 𝟙 _) (hw : b = x ≫ y ≫ z ≫ w)
    (hn : x ≫ bg = b' ≫ x) : x ≫ (bg ≫ y) ≫ z ≫ w = 𝟙 _ := by
  rw [Category.assoc, reassoc_of% hn, ← hw, hb]

private theorem cancel₃ {a₀ a₁ a₂ a₃ a₄ a₅ : C} {x' : a₀ ⟶ a₁} {x : a₁ ⟶ a₀} {y : a₁ ⟶ a₂}
    {y' : a₂ ⟶ a₁} {f : a₀ ⟶ a₃} {g : a₃ ⟶ a₄} {h : a₄ ⟶ a₅} (hx : x' ≫ x = 𝟙 _)
    (hy : y ≫ y' = 𝟙 _) {w : a₂ ⟶ a₅} (hw : w = y' ≫ x ≫ f ≫ g ≫ h) :
    (f ≫ g) ≫ h = x' ≫ y ≫ w := by
  subst hw
  rw [reassoc_of% hy, reassoc_of% hx, Category.assoc]

end Words

variable {F F' X X' Y YU K K' : StackInGroupoids.{u}}

/-- The two composites of a 2-isomorphism with its inverse are identities at every point. -/
private theorem cell_hom_inv {A B : StackInGroupoids.{u}} {a b : StackInGroupoids.Hom A B}
    (c : Cell(A, B; a, b)) (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : A.toSchPseudofunctor.obj T) :
    (c.hom.as.app T).toNatTrans.app k ≫ (c.inv.as.app T).toNatTrans.app k = 𝟙 _ :=
  congrArg (fun m => (m.as.app T).toNatTrans.app k) c.hom_inv_id

private theorem cell_inv_hom {A B : StackInGroupoids.{u}} {a b : StackInGroupoids.Hom A B}
    (c : Cell(A, B; a, b)) (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : A.toSchPseudofunctor.obj T) :
    (c.inv.as.app T).toNatTrans.app k ≫ (c.hom.as.app T).toNatTrans.app k = 𝟙 _ :=
  congrArg (fun m => (m.as.app T).toNatTrans.app k) c.inv_hom_id

/-- A chart of `X'` and the section `t` of `p` are compared along a section `e` of the chart map, in a
way compatible with `p`. -/
theorem exists_cell_along_section (v : StackInGroupoids.Hom Y X) (e : StackInGroupoids.Hom Y K)
    (s : StackInGroupoids.Hom K Y) (L : StackInGroupoids.Hom K X') (p : StackInGroupoids.Hom X' X)
    (t : StackInGroupoids.Hom X X') (ηp : Cell(X, X; t.vcomp p, Id(X)))
    (c : Cell(K, X; s.vcomp v, L.vcomp p)) (κ : Cell(Y, Y; e.vcomp s, Id(Y)))
    (hlift : ∀ α : Cell(Y, X; (e.vcomp L).vcomp p, (v.vcomp t).vcomp p),
      ∃ ν : Cell(Y, X'; e.vcomp L, v.vcomp t),
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ν p = α) :
    ∃ ν : Cell(Y, X'; e.vcomp L, v.vcomp t), ∀ T (k : Y.toSchPseudofunctor.obj T),
      (v.app T).toFunctor.map ((κ.inv.as.app T).toNatTrans.app k) ≫
        (c.hom.as.app T).toNatTrans.app ((e.app T).toFunctor.obj k) ≫
          (p.app T).toFunctor.map ((ν.hom.as.app T).toNatTrans.app k) ≫
            (ηp.hom.as.app T).toNatTrans.app ((v.app T).toFunctor.obj k) = 𝟙 _ := by
  let α : Cell(Y, X; (e.vcomp L).vcomp p, (v.vcomp t).vcomp p) :=
    Pseudofunctor.StrongTrans.associator e L p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) e c.symm ≪≫
      (Pseudofunctor.StrongTrans.associator e s v).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) κ v ≪≫
      Pseudofunctor.StrongTrans.leftUnitor v ≪≫ (Pseudofunctor.StrongTrans.rightUnitor v).symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) v ηp.symm ≪≫
      (Pseudofunctor.StrongTrans.associator v t p).symm
  obtain ⟨ν, hν⟩ := hlift α
  refine ⟨ν, fun T k => ?_⟩
  have h₁ : (p.app T).toFunctor.map ((ν.hom.as.app T).toNatTrans.app k) =
      (α.hom.as.app T).toNatTrans.app k :=
    congrArg (fun m : Cell(Y, X; (e.vcomp L).vcomp p, (v.vcomp t).vcomp p) =>
      (m.hom.as.app T).toNatTrans.app k) hν
  have h₂ : (α.hom.as.app T).toNatTrans.app k =
      𝟙 _ ≫ (c.inv.as.app T).toNatTrans.app ((e.app T).toFunctor.obj k) ≫ 𝟙 _ ≫
        (v.app T).toFunctor.map ((κ.hom.as.app T).toNatTrans.app k) ≫ 𝟙 _ ≫ 𝟙 _ ≫
          (ηp.inv.as.app T).toNatTrans.app ((v.app T).toFunctor.obj k) ≫ 𝟙 _ := rfl
  exact cancel₁ (((v.app T).toFunctor.map_comp _ _).symm.trans
      ((congrArg (v.app T).toFunctor.map (cell_inv_hom κ T k)).trans ((v.app T).toFunctor.map_id _)))
    (cell_hom_inv c T _) (cell_inv_hom ηp T _) (h₁.trans (h₂.trans (word₁ _ _ _)))

/-- A 2-isomorphism over the chart `L` along a second retraction `a` of `t` can be corrected so that it
is compatible with a given comparison `ν` along the section `e`. -/
theorem exists_normalized_cell (v : StackInGroupoids.Hom Y X) (e : StackInGroupoids.Hom Y K)
    (g : StackInGroupoids.Hom K Y) (L : StackInGroupoids.Hom K X') (a : StackInGroupoids.Hom X' X)
    (t : StackInGroupoids.Hom X X') (ηa : Cell(X, X; t.vcomp a, Id(X)))
    (θ : Cell(K, X; g.vcomp v, L.vcomp a)) (κ : Cell(Y, Y; e.vcomp g, Id(Y)))
    (ν : Cell(Y, X'; e.vcomp L, v.vcomp t)) :
    ∃ θ' : Cell(K, X; g.vcomp v, L.vcomp a), ∀ T (k : Y.toSchPseudofunctor.obj T),
      (v.app T).toFunctor.map ((κ.inv.as.app T).toNatTrans.app k) ≫
        (θ'.hom.as.app T).toNatTrans.app ((e.app T).toFunctor.obj k) ≫
          (a.app T).toFunctor.map ((ν.hom.as.app T).toNatTrans.app k) ≫
            (ηa.hom.as.app T).toNatTrans.app ((v.app T).toFunctor.obj k) = 𝟙 _ := by
  let β : Cell(Y, X; v, v) :=
    (Pseudofunctor.StrongTrans.leftUnitor v).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) κ.symm v ≪≫
      Pseudofunctor.StrongTrans.associator e g v ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) e θ ≪≫
      (Pseudofunctor.StrongTrans.associator e L a).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ν a ≪≫
      Pseudofunctor.StrongTrans.associator v t a ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) v ηa ≪≫
      Pseudofunctor.StrongTrans.rightUnitor v
  refine ⟨Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) g β.symm ≪≫ θ, fun T k => ?_⟩
  have h : (β.hom.as.app T).toNatTrans.app k =
      𝟙 _ ≫ (v.app T).toFunctor.map ((κ.inv.as.app T).toNatTrans.app k) ≫ 𝟙 _ ≫
        (θ.hom.as.app T).toNatTrans.app ((e.app T).toFunctor.obj k) ≫ 𝟙 _ ≫
          (a.app T).toFunctor.map ((ν.hom.as.app T).toNatTrans.app k) ≫ 𝟙 _ ≫
            (ηa.hom.as.app T).toNatTrans.app ((v.app T).toFunctor.obj k) ≫ 𝟙 _ := rfl
  exact cancel₂ (cell_inv_hom β T k) (h.trans (word₂ _ _ _ _))
    ((β.inv.as.app T).toNatTrans.naturality ((κ.inv.as.app T).toNatTrans.app k))

/-- The map of charts over `j : F' ⟶ X'` has a 2-isomorphism for which the two composites around the
square with cell `before` agree. -/
theorem exists_cell_over_square (i : StackInGroupoids.Hom F X) (p : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (j : StackInGroupoids.Hom F' X')
    (before : Cell(F', X; g.vcomp i, j.vcomp p))
    (v : StackInGroupoids.Hom Y X) (vU : StackInGroupoids.Hom YU F) (m : StackInGroupoids.Hom YU Y)
    (sU : StackInGroupoids.Hom K' YU) (gl : StackInGroupoids.Hom K' K) (s : StackInGroupoids.Hom K Y)
    (LF : StackInGroupoids.Hom K' F') (L : StackInGroupoids.Hom K X')
    (σ : Cell(YU, X; m.vcomp v, vU.vcomp i)) (τ : Cell(K', F; sU.vcomp vU, LF.vcomp g))
    (c : Cell(K, X; s.vcomp v, L.vcomp p)) (κ : Cell(K', Y; gl.vcomp s, sU.vcomp m))
    (hlift : ∀ α : Cell(K', X; (gl.vcomp L).vcomp p, (LF.vcomp j).vcomp p),
      ∃ ν : Cell(K', X'; gl.vcomp L, LF.vcomp j),
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ν p = α) :
    ∃ τ' : Cell(K', X'; gl.vcomp L, LF.vcomp j), ∀ T (k : K'.toSchPseudofunctor.obj T),
      ((σ.hom.as.app T).toNatTrans.app ((sU.app T).toFunctor.obj k) ≫
          (i.app T).toFunctor.map ((τ.hom.as.app T).toNatTrans.app k)) ≫
          (before.hom.as.app T).toNatTrans.app ((LF.app T).toFunctor.obj k) =
        (v.app T).toFunctor.map ((κ.inv.as.app T).toNatTrans.app k) ≫
          (c.hom.as.app T).toNatTrans.app ((gl.app T).toFunctor.obj k) ≫
            (p.app T).toFunctor.map ((τ'.hom.as.app T).toNatTrans.app k) := by
  let α : Cell(K', X; (gl.vcomp L).vcomp p, (LF.vcomp j).vcomp p) :=
    Pseudofunctor.StrongTrans.associator gl L p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) gl c.symm ≪≫
      (Pseudofunctor.StrongTrans.associator gl s v).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) κ v ≪≫
      Pseudofunctor.StrongTrans.associator sU m v ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) sU σ ≪≫
      (Pseudofunctor.StrongTrans.associator sU vU i).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) τ i ≪≫
      Pseudofunctor.StrongTrans.associator LF g i ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) LF before ≪≫
      (Pseudofunctor.StrongTrans.associator LF j p).symm
  obtain ⟨ν, hν⟩ := hlift α
  refine ⟨ν, fun T k => ?_⟩
  have h₁ : (p.app T).toFunctor.map ((ν.hom.as.app T).toNatTrans.app k) =
      (α.hom.as.app T).toNatTrans.app k :=
    congrArg (fun m : Cell(K', X; (gl.vcomp L).vcomp p, (LF.vcomp j).vcomp p) =>
      (m.hom.as.app T).toNatTrans.app k) hν
  have h₂ : (α.hom.as.app T).toNatTrans.app k =
      𝟙 _ ≫ (c.inv.as.app T).toNatTrans.app ((gl.app T).toFunctor.obj k) ≫ 𝟙 _ ≫
        (v.app T).toFunctor.map ((κ.hom.as.app T).toNatTrans.app k) ≫ 𝟙 _ ≫
          (σ.hom.as.app T).toNatTrans.app ((sU.app T).toFunctor.obj k) ≫ 𝟙 _ ≫
            (i.app T).toFunctor.map ((τ.hom.as.app T).toNatTrans.app k) ≫ 𝟙 _ ≫
              (before.hom.as.app T).toNatTrans.app ((LF.app T).toFunctor.obj k) ≫ 𝟙 _ := rfl
  exact cancel₃ (((v.app T).toFunctor.map_comp _ _).symm.trans
      ((congrArg (v.app T).toFunctor.map (cell_inv_hom κ T k)).trans ((v.app T).toFunctor.map_id _)))
    (cell_hom_inv c T _) (h₁.trans (h₂.trans (word₃ _ _ _ _ _)))

/-- Two squares whose pastings with the square `cu` agree, agree at every point of the unit. -/
theorem paste_unit_points {i : StackInGroupoids.Hom F X} {p a : StackInGroupoids.Hom X' X}
    {g : StackInGroupoids.Hom F' F} {j : StackInGroupoids.Hom F' X'}
    (before : Cell(F', X; g.vcomp i, j.vcomp p)) (fix : Cell(F', X; g.vcomp i, j.vcomp a))
    {uF : StackInGroupoids.Hom F F'} {uX : StackInGroupoids.Hom X X'}
    (cu : Cell(F, X'; uF.vcomp j, i.vcomp uX)) (ηp : Cell(X, X; uX.vcomp p, Id(X)))
    (ηa : Cell(X, X; uX.vcomp a, Id(X)))
    (h : pasteSquareCells before cu ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i ηp =
      pasteSquareCells fix cu ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i ηa)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : F.toSchPseudofunctor.obj T) :
    (before.hom.as.app T).toNatTrans.app ((uF.app T).toFunctor.obj x) ≫
        (p.app T).toFunctor.map ((cu.hom.as.app T).toNatTrans.app x) ≫
          (ηp.hom.as.app T).toNatTrans.app ((i.app T).toFunctor.obj x) =
      (fix.hom.as.app T).toNatTrans.app ((uF.app T).toFunctor.obj x) ≫
        (a.app T).toFunctor.map ((cu.hom.as.app T).toNatTrans.app x) ≫
          (ηa.hom.as.app T).toNatTrans.app ((i.app T).toFunctor.obj x) :=
  word₄ (congrArg (fun m : Cell(F, X; (uF.vcomp g).vcomp i, i.vcomp Id(X)) =>
    (m.hom.as.app T).toNatTrans.app x) h)

end HodgeAtoms

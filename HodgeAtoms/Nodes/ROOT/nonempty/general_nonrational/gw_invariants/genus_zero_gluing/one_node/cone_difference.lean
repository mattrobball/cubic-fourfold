module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Triangulated.Triangulated

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms

/-- **The iterated cone is the cone of `biprod.desc f g`.** Let `f, g : X ⟶ Y` in a triangulated
category, let `X₁` be a cone of `f`, let `Z` be a cone of `g` followed by `Y ⟶ X₁`, and let `S` be
a cone of `biprod.desc f g : X ⊞ X ⟶ Y`. Then `Z` and `S` are isomorphic.

Proof: the octahedron for `biprod.inl` followed by `biprod.desc f g` (whose composite is `f`)
produces a distinguished triangle `X ⟶ X₁ ⟶ S ⟶ X⟦1⟧` whose first map is `g ≫ x₁`; cone
uniqueness (`isoTriangleOfIso₁₂`) identifies its third object `S` with `Z`. -/
theorem nonempty_iso_cone_of_desc {T : Type*} [Category* T] [Preadditive T] [HasZeroObject T]
    [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [IsTriangulated T]
    {X Y X₁ Z S : T} (f g : X ⟶ Y) {x₁ : Y ⟶ X₁} {w₁ : X₁ ⟶ X⟦(1 : ℤ)⟧}
    (h₁ : Triangle.mk f x₁ w₁ ∈ distTriang T) {x₂ : X₁ ⟶ Z} {w₂ : Z ⟶ X⟦(1 : ℤ)⟧}
    (h₂ : Triangle.mk (g ≫ x₁) x₂ w₂ ∈ distTriang T) {v : Y ⟶ S}
    {w : S ⟶ (X ⊞ X)⟦(1 : ℤ)⟧}
    (hS : Triangle.mk (biprod.desc f g) v w ∈ distTriang T) : Nonempty (Z ≅ S) := by
  let o := Triangulated.someOctahedron (u₁₂ := (biprod.inl : X ⟶ X ⊞ X))
    (u₂₃ := biprod.desc f g) (u₁₃ := f) (comm := biprod.inl_desc f g) (Z₁₂ := X)
    (v₁₂ := biprod.snd) (w₁₂ := (0 : X ⟶ X⟦(1 : ℤ)⟧))
    (h₁₂ := binaryBiproductTriangle_distinguished X X) (Z₂₃ := S) (v₂₃ := v) (w₂₃ := w)
    (h₂₃ := hS) (Z₁₃ := X₁) (v₁₃ := x₁) (w₁₃ := w₁) (h₁₃ := h₁)
  have hm₁ : o.m₁ = g ≫ x₁ := by
    have h := congrArg (fun t : X ⊞ X ⟶ X₁ => biprod.inr ≫ t) o.comm₁
    simpa only [← Category.assoc, biprod.inr_snd, biprod.inr_desc, Category.id_comp] using h
  have ho : Triangle.mk (g ≫ x₁) o.m₃ (w ≫ biprod.snd⟦(1 : ℤ)⟧') ∈ distTriang T := by
    rw [← hm₁]
    exact o.mem
  exact ⟨(Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ ho h₂ (Iso.refl _) (Iso.refl _)
    (by
      show (g ≫ x₁) ≫ 𝟙 X₁ = 𝟙 X ≫ (g ≫ x₁)
      rw [Category.comp_id, Category.id_comp]))).symm⟩

/-- **The cone of two maps in two orders.** Let `a, b : Ω ⟶ E`. Taking the cone `E₁` of `a` and then the
cone `C` of `b` followed by `E ⟶ E₁` gives the same object as taking the cone `G` of `a - b` and then the
cone `F` of `b` followed by `E ⟶ G`.

Proof: let `S` be a cone of `biprod.desc a b`. By `nonempty_iso_cone_of_desc`, `C ≅ S`. The automorphism
of `Ω ⊞ Ω` with matrix `(1, 0; -1, 1)` turns `biprod.desc a b` into `biprod.desc (a - b) b`, so the
same `S` (with transported third map) is a cone of `biprod.desc (a - b) b`; applying the lemma again
gives `F ≅ S`. -/
theorem nonempty_iso_cone_of_difference {T : Type*} [Category* T] [Preadditive T] [HasZeroObject T]
    [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [IsTriangulated T]
    {Ω E E₁ C G F : T} (a b : Ω ⟶ E) {x₁ : E ⟶ E₁} {w₁ : E₁ ⟶ Ω⟦(1 : ℤ)⟧}
    (_ : Triangle.mk a x₁ w₁ ∈ distTriang T) {x₂ : E₁ ⟶ C} {w₂ : C ⟶ Ω⟦(1 : ℤ)⟧}
    (_ : Triangle.mk (b ≫ x₁) x₂ w₂ ∈ distTriang T) {j : E ⟶ G} {δ : G ⟶ Ω⟦(1 : ℤ)⟧}
    (_ : Triangle.mk (a - b) j δ ∈ distTriang T) {x : G ⟶ F} {w : F ⟶ Ω⟦(1 : ℤ)⟧}
    (_ : Triangle.mk (b ≫ j) x w ∈ distTriang T) : Nonempty (C ≅ F) := by
  obtain ⟨S, vS, wS, hS⟩ :=
    Pretriangulated.distinguished_cocone_triangle (biprod.desc a b)
  set e : (Ω ⊞ Ω) ≅ (Ω ⊞ Ω) :=
    { hom := biprod.lift (biprod.desc (𝟙 Ω) 0) (biprod.desc (-𝟙 Ω) (𝟙 Ω))
      inv := biprod.lift (biprod.desc (𝟙 Ω) 0) (biprod.desc (𝟙 Ω) (𝟙 Ω))
      hom_inv_id := by ext <;> simp
      inv_hom_id := by ext <;> simp } with he
  have hdesc : biprod.desc (a - b) b = e.hom ≫ biprod.desc a b := by
    ext <;> simp [he, sub_eq_add_neg]
  have hS' : Triangle.mk (biprod.desc (a - b) b) vS (wS ≫ e.inv⟦(1 : ℤ)⟧') ∈ distTriang T :=
    Pretriangulated.isomorphic_distinguished _ hS _
      (Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _)
        (by
          show biprod.desc (a - b) b ≫ 𝟙 E = e.hom ≫ biprod.desc a b
          rw [Category.comp_id]
          exact hdesc)
        (by
          show vS ≫ 𝟙 S = 𝟙 E ≫ vS
          rw [Category.comp_id, Category.id_comp])
        (by
          show (wS ≫ e.inv⟦(1 : ℤ)⟧') ≫ e.hom⟦(1 : ℤ)⟧' = 𝟙 S ≫ wS
          rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id]
          simp))
  obtain ⟨eC⟩ := nonempty_iso_cone_of_desc a b (x₁ := x₁) (w₁ := w₁) (Z := C) (x₂ := x₂)
    (w₂ := w₂) (S := S) (v := vS) (w := wS) (by assumption) (by assumption) hS
  obtain ⟨eF⟩ := nonempty_iso_cone_of_desc (a - b) b (x₁ := j) (w₁ := δ) (Z := F) (x₂ := x)
    (w₂ := w) (S := S) (v := vS) (w := wS ≫ e.inv⟦(1 : ℤ)⟧') (by assumption) (by assumption) hS'
  exact ⟨eC.trans eF.symm⟩

end HodgeAtoms

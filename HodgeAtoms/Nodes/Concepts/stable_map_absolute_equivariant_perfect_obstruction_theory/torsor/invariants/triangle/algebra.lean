module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EqToHom
public section
open CategoryTheory
namespace HodgeAtoms
/-- Cancel the vertex changes from a triangle of inverse transports. -/
theorem kernelTriangle_cancel {C : Type*} [Category* C]
    {N Y A B J K T W : C}
    (r : N ⟶ Y) (va : N ⟶ A) (vb : N ⟶ B)
    (p : J ⟶ T) (q : K ⟶ W)
    (g : B ⟶ A)
    (h₀ : A = W) (h₁ : B = T) (h₁inv : T = B) (hj : Y = J) (hk : Y = K) (h₂ : J = K)
    (ck : va ≫ eqToHom h₀ = r ≫ eqToHom hk ≫ q)
    (cj : vb ≫ eqToHom h₁ = r ≫ eqToHom hj ≫ p)
    (h : p ≫ eqToHom h₁inv ≫ g ≫ eqToHom h₀ =
      eqToHom h₂ ≫ q) :
    va = vb ≫ g := by
  subst W T J K
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at ck cj h
  rw [ck, cj, ← h]
  simp


/-- Triangle pasting when the two final vertices are identified with a common vertex. -/
theorem kernelTriangle_cells {C : Type*} [Category* C]
    {A B Y J K U V : C} {i : A ≅ B} {j : U ≅ J} {k : V ≅ K}
    {a : A ≅ Y} {b : B ≅ Y} {p : A ≅ V} {q : B ≅ U} {r : Y ≅ K}
    {s : Y ≅ J} {t : J ≅ K}
    (h : i ≪≫ b = a) (hk : p ≪≫ k = a ≪≫ r) (hj : q ≪≫ j = b ≪≫ s)
    (ht : s ≪≫ t = r) :
    i ≪≫ q ≪≫ j ≪≫ t = p ≪≫ k := by
  rw [hk, ← Iso.trans_assoc q, hj, Iso.trans_assoc b, ht, ← Iso.trans_assoc, h]


/-- Compare two transported maps using an indexed cocycle on composable edges. -/
theorem kernelTriangle_transport {I Y : Type*} {C D : Type*} [Category* C] [Category* D]
    (a b : I → Y) (F : Y → C) (V : Y → D)
    (w : ∀ {x y : Y}, x = y → (F x ≅ F y))
    (hw : ∀ {x y z : Y} (p : x = y) (q : y = z), w p ≪≫ w q = w (p.trans q))
    (cell : ∀ i, F (a i) ≅ F (b i)) (path : ∀ i, V (b i) ⟶ V (a i))
    (hc : ∀ (i j k : I) (h₀ : a i = a k) (h₁ : b i = a j) (h₂ : b j = b k),
      cell i ≪≫ w h₁ ≪≫ cell j ≪≫ w h₂ = w h₀ ≪≫ cell k →
      path j ≫ eqToHom (congrArg V h₁.symm) ≫ path i ≫ eqToHom (congrArg V h₀) =
        eqToHom (congrArg V h₂) ≫ path k)
    (i : I) (y : Y) (za : F (a i) ≅ F y) (zb : F (b i) ≅ F y)
    {N : D} (r : N ⟶ V y) (va : N ⟶ V (a i)) (vb : N ⟶ V (b i))
    (h : cell i ≪≫ zb = za)
    (ha : ∃ k, ∃ (p : a i = a k) (q : y = b k), w p ≪≫ cell k = za ≪≫ w q ∧
      va ≫ eqToHom (congrArg V p) = r ≫ eqToHom (congrArg V q) ≫ path k)
    (hb : ∃ j, ∃ (p : b i = a j) (q : y = b j), w p ≪≫ cell j = zb ≪≫ w q ∧
      vb ≫ eqToHom (congrArg V p) = r ≫ eqToHom (congrArg V q) ≫ path j) :
    va = vb ≫ path i := by
  obtain ⟨k,h₀,hk,ck,vk⟩ := ha
  obtain ⟨j,h₁,hj,cj,vj⟩ := hb
  let h₂ := hj.symm.trans hk
  have hh := hc i j k h₀ h₁ h₂ (kernelTriangle_cells h ck cj (hw hj h₂))
  exact kernelTriangle_cancel r va vb (path j) (path k) (path i)
    (congrArg V h₀) (congrArg V h₁) (congrArg V h₁.symm) (congrArg V hj) (congrArg V hk) (congrArg V h₂) vk vj hh


end HodgeAtoms

module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

public section
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
namespace HodgeAtoms

variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory D]

/-- Compute the tensor comparison of a composite from comparisons on representatives,
with a further map on the first tensor target. -/
theorem flatTensorComposite_lax
    (F : A ⥤ B) (G : B ⥤ D) [F.LaxMonoidal] [G.LaxMonoidal]
    {x y z : A} (s : x ⊗ y ⟶ z)
    {a b c u : B} (fa : F.obj x ⟶ a) (fb : F.obj y ⟶ b) (fc : F.obj z ⟶ c)
    (t : a ⊗ b ⟶ u) (m : u ⟶ c)
    {a' b' c' u' : D}
    (ga : G.obj a ⟶ a') (gb : G.obj b ⟶ b') (gc : G.obj c ⟶ c') (gu : G.obj u ⟶ u')
    (r : a' ⊗ b' ⟶ u') (m' : u' ⟶ c')
    (hF : μ F x y ≫ F.map s ≫ fc = (fa ⊗ₘ fb) ≫ t ≫ m)
    (hG : μ G a b ≫ G.map t ≫ gu = (ga ⊗ₘ gb) ≫ r)
    (hm : G.map m ≫ gc = gu ≫ m') :
    μ (F ⋙ G) x y ≫ (F ⋙ G).map s ≫ G.map fc ≫ gc =
      ((G.map fa ≫ ga) ⊗ₘ (G.map fb ≫ gb)) ≫ r ≫ m' := by
  rw [comp_μ, Functor.comp_map, Category.assoc,
    ← G.map_comp_assoc (F.map s) fc, ← G.map_comp_assoc, hF, G.map_comp_assoc, G.map_comp_assoc,
    ← μ_natural_assoc, hm, reassoc_of% hG, tensorHom_comp_tensorHom_assoc]

/-- For a strong first functor, use its oplax comparison to compute the composite
and exhibit the isomorphism at the tensor target. -/
theorem flatTensorComposite_oplax
    (H : A ⥤ B) (J : B ⥤ D) [H.Monoidal] [J.LaxMonoidal]
    {x y z : A} (s : x ⊗ y ⟶ z)
    {d e f v : B} (hd : H.obj x ⟶ d) (he : H.obj y ⟶ e) (hf : H.obj z ⟶ f)
    (w : d ⊗ e ⟶ v) (n : f ⟶ v)
    {d' e' f' v' : D}
    (jd : J.obj d ⟶ d') (je : J.obj e ⟶ e') (jf : J.obj f ⟶ f') (jv : J.obj v ⟶ v')
    (p : d' ⊗ e' ⟶ v') (n' : f' ⟶ v')
    (hδ : Functor.OplaxMonoidal.δ H x y ≫ (hd ⊗ₘ he) ≫ w = H.map s ≫ hf ≫ n)
    (hJ : μ J d e ≫ J.map w ≫ jv = (jd ⊗ₘ je) ≫ p)
    (hn : J.map n ≫ jv = jf ≫ n')
    [IsIso hd] [IsIso he] [IsIso w] [IsIso jv] :
    (μ (H ⋙ J) x y ≫ (H ⋙ J).map s ≫ J.map hf ≫ jf ≫ n' =
      ((J.map hd ≫ jd) ⊗ₘ (J.map he ≫ je)) ≫ p) ∧
    IsIso ((H ⋙ J).map s ≫ J.map hf ≫ jf ≫ n') := by
  have hH : μ H x y ≫ H.map s ≫ hf ≫ n = (hd ⊗ₘ he) ≫ w := by
    rw [← hδ, Functor.Monoidal.μ_δ_assoc]
  have : IsIso (H.map s ≫ hf ≫ n) := by rw [← hδ]; infer_instance
  rw [Functor.comp_map, ← hn, ← J.map_comp_assoc hf n, ← J.map_comp_assoc]
  refine ⟨?_, by infer_instance⟩
  rw [comp_μ, Category.assoc, ← J.map_comp_assoc, hH, J.map_comp_assoc, ← μ_natural_assoc,
    hJ, tensorHom_comp_tensorHom_assoc]

/-- A tensor square on representatives detects the tensor identity for a natural
transformation when the target comparison is invertible. -/
theorem flatTensorComposite_intertwine
    (F G : A ⥤ D) [F.LaxMonoidal] [G.LaxMonoidal] (θ : F ⟶ G)
    {x y z : A} (s : x ⊗ y ⟶ z)
    {a b c d e f v : D} (fa : F.obj x ⟶ a) (fb : F.obj y ⟶ b) (fc : F.obj z ⟶ c)
    (gd : G.obj x ⟶ d) (ge : G.obj y ⟶ e) (gf : G.obj z ⟶ f)
    (r : a ⊗ b ⟶ c) (n : f ⟶ v) (p : d ⊗ e ⟶ v)
    (α : a ⟶ d) (β : b ⟶ e) (γ : c ⟶ f)
    (hF : μ F x y ≫ F.map s ≫ fc = (fa ⊗ₘ fb) ≫ r)
    (hG : (μ G x y ≫ G.map s ≫ gf ≫ n = (gd ⊗ₘ ge) ≫ p) ∧ IsIso (G.map s ≫ gf ≫ n))
    (hx : θ.app x ≫ gd = fa ≫ α)
    (hy : θ.app y ≫ ge = fb ≫ β)
    (hz : θ.app z ≫ gf = fc ≫ γ)
    (h : r ≫ γ ≫ n = (α ⊗ₘ β) ≫ p) :
    μ F x y ≫ θ.app (x ⊗ y) = (θ.app x ⊗ₘ θ.app y) ≫ μ G x y := by
  have := hG.2
  rw [← cancel_mono (G.map s ≫ gf ≫ n), Category.assoc, ← θ.naturality_assoc,
    reassoc_of% hz, reassoc_of% hF, h, Category.assoc, hG.1,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, hx, hy]
end HodgeAtoms

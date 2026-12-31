module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Algebra.Category.Grp.Basic

public section

set_option autoImplicit false

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe v u w

/-- Consider a commutative square of presheaves of abelian groups in which compatible sections lift locally, and
conditions on the sections of the two source presheaves, stable under restriction, which correspond locally under the map
between them. A section
of the first target is locally the image of a section with the first condition exactly when its image is locally
the image of a section with the second condition. -/
theorem local_image_iff_of_square {D : Type u} [Category.{v} D] (J : GrothendieckTopology D)
    {L' L K' K : Dᵒᵖ ⥤ AddCommGrpCat.{w}} (μ : L' ⟶ L) (α' : L' ⟶ K') (α : L ⟶ K) (χ : K' ⟶ K)
    (sq : μ ≫ α = α' ≫ χ) (T' : ∀ W, L'.obj (op W) → Prop) (T : ∀ W, L.obj (op W) → Prop)
    (hT' : ∀ (W' W : D) (g : W' ⟶ W) (m : L'.obj (op W)), T' W m → T' W' (L'.map g.op m))
    (hT : ∀ (W' W : D) (g : W' ⟶ W) (m : L.obj (op W)), T W m → T W' (L.map g.op m))
    (loc : ∀ (W : D) (l : L'.obj (op W)), ∃ R ∈ J W, ∀ ⦃W' : D⦄ (g : W' ⟶ W), R g →
      (T' W' (L'.map g.op l) ↔ T W' (L.map g.op (μ.app (op W) l))))
    (lift : ∀ (W : D) (k : K'.obj (op W)) (b : L.obj (op W)), α.app (op W) b = χ.app (op W) k →
      ∃ R ∈ J W, ∀ ⦃W' : D⦄ (g : W' ⟶ W), R g → ∃ l : L'.obj (op W'),
        α'.app (op W') l = K'.map g.op k ∧ μ.app (op W') l = L.map g.op b)
    (V : D) (s : K'.obj (op V)) :
    (∃ R ∈ J V, ∀ ⦃W : D⦄ (g : W ⟶ V), R g → ∃ u, T' W u ∧ α'.app (op W) u = K'.map g.op s) ↔
      ∃ R ∈ J V, ∀ ⦃W : D⦄ (g : W ⟶ V), R g → ∃ u, T W u ∧ α.app (op W) u = K.map g.op (χ.app (op V) s) := by
  have comp : ∀ (H : Dᵒᵖ ⥤ AddCommGrpCat.{w}) {a b c : D} (α : a ⟶ b) (β : b ⟶ c) (s : H.obj (op c)),
      H.map (α ≫ β).op s = H.map α.op (H.map β.op s) := fun H _ _ _ α β s =>
    ConcreteCategory.congr_hom (H.map_comp β.op α.op) s
  have nat : ∀ {H H' : Dᵒᵖ ⥤ AddCommGrpCat.{w}} (f : H ⟶ H') {a b : D} (α : a ⟶ b) (s : H.obj (op b)),
      f.app (op a) (H.map α.op s) = H'.map α.op (f.app (op b) s) := fun f _ _ α s =>
    ConcreteCategory.congr_hom (f.naturality α.op) s
  have sq' : ∀ (W : D) (u : L'.obj (op W)), α.app (op W) (μ.app (op W) u) = χ.app (op W) (α'.app (op W) u) :=
    fun W u => ConcreteCategory.congr_hom (NatTrans.congr_app sq (op W)) u
  constructor
  · rintro ⟨R, hR, h⟩
    have key : ∀ ⦃W : D⦄ (g : W ⟶ V), R g → ∃ R₁ ∈ J W, ∀ ⦃W' : D⦄ (k : W' ⟶ W), R₁ k →
        ∃ u, T W' u ∧ α.app (op W') u = K.map (k ≫ g).op (χ.app (op V) s) := by
      intro W g hg
      obtain ⟨u, hu, hs⟩ := h g hg
      obtain ⟨R₁, hR₁, h₁⟩ := loc W u
      refine ⟨R₁, hR₁, fun W' k hk => ⟨L.map k.op (μ.app (op W) u), (h₁ k hk).mp (hT' _ _ k u hu), ?_⟩⟩
      rw [nat, sq', hs, nat, comp]
    choose! R₁ hR₁ h₁ using key
    refine ⟨Sieve.bind R.arrows (fun W g _ => R₁ g), J.bind_covering hR (fun W g hg => hR₁ g hg), ?_⟩
    rintro W' _ ⟨W, k, g, hg, hk, rfl⟩
    exact h₁ g hg k hk
  · rintro ⟨R, hR, h⟩
    have key : ∀ ⦃W : D⦄ (g : W ⟶ V), R g → ∃ R₁ ∈ J W, ∀ ⦃W' : D⦄ (k : W' ⟶ W), R₁ k →
        ∃ u, T' W' u ∧ α'.app (op W') u = K'.map (k ≫ g).op s := by
      intro W g hg
      obtain ⟨b, hb, hs⟩ := h g hg
      obtain ⟨R₂, hR₂, h₂⟩ := lift W (K'.map g.op s) b (hs.trans (nat χ g s).symm)
      have key₂ : ∀ ⦃W₁ : D⦄ (k : W₁ ⟶ W), R₂ k → ∃ R₃ ∈ J W₁, ∀ ⦃W' : D⦄ (j : W' ⟶ W₁), R₃ j →
          ∃ u, T' W' u ∧ α'.app (op W') u = K'.map ((j ≫ k) ≫ g).op s := by
        intro W₁ k hk
        obtain ⟨l, hl, hm⟩ := h₂ k hk
        obtain ⟨R₃, hR₃, h₃⟩ := loc W₁ l
        refine ⟨R₃, hR₃, fun W' j hj => ⟨L'.map j.op l, (h₃ j hj).mpr ?_, ?_⟩⟩
        · rw [hm]
          exact hT _ _ j _ (hT _ _ k b hb)
        · rw [nat, hl, comp, comp]
      choose! R₃ hR₃ h₃ using key₂
      refine ⟨Sieve.bind R₂.arrows (fun W₁ k _ => R₃ k), J.bind_covering hR₂ (fun W₁ k hk => hR₃ k hk), ?_⟩
      rintro W' _ ⟨W₁, j, k, hk, hj, rfl⟩
      exact h₃ k hk j hj
    choose! R₁ hR₁ h₁ using key
    refine ⟨Sieve.bind R.arrows (fun W g _ => R₁ g), J.bind_covering hR (fun W g hg => hR₁ g hg), ?_⟩
    rintro W' _ ⟨W, k, g, hg, hk, rfl⟩
    exact h₁ g hg k hk

end HodgeAtoms.Stack

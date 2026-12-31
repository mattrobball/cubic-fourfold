module

public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_cells

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms.Stack

universe vc uc w

variable {C : Type uc} [Category.{vc} C]
  {A A' E E' : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
  (α : A ⟶ E) (α' : A' ⟶ E') (F : E ⟶ E') (D : A ⟶ A') (κ : α ≫ F ≅ D ≫ α')
  {W : Type*} [Category* W] (pr : A'.CoGrothendieck ⥤ W) [pr.Faithful]
  {V : Type*} [Category* V] (b : V ⥤ E'.CoGrothendieck) [b.Faithful]

/-- Naturality of an intertwiner on total categories: two comparisons of points over matching
projections give a commuting square of their actions. -/
theorem totalPaste_natural
    {x' x : A.CoGrothendieck} (g : x' ⟶ x) {y' y : A'.CoGrothendieck} (k : y' ⟶ y)
    (c' : pr.obj ((map D).obj x') ⟶ pr.obj y') (c : pr.obj ((map D).obj x) ⟶ pr.obj y)
    (hsq : pr.map ((map D).map g) ≫ c = c' ≫ pr.map k)
    {a' a : E.CoGrothendieck} (j' : a' ⟶ (map α).obj x') (j : a ⟶ (map α).obj x) (r : a' ⟶ a)
    (hj : r ≫ j = j' ≫ (map α).map g)
    {v₁ v₂ v₃ v₄ : V} (m' : v₁ ⟶ v₂) (l : v₂ ⟶ v₄) (n : v₁ ⟶ v₃) (m : v₃ ⟶ v₄)
    (w' : b.obj v₂ ⟶ (map α').obj y') (w : b.obj v₄ ⟶ (map α').obj y) [Mono w]
    (hl : b.map l ≫ w = w' ≫ (map α').map k)
    (τ' : b.obj v₁ ⟶ (map F).obj a') (τ : b.obj v₃ ⟶ (map F).obj a)
    (hτ : b.map n ≫ τ = τ' ≫ (map F).map r)
    (hc' : ∃ e : (map D).obj x' ≅ y', pr.map e.hom = c' ∧
      b.map m' ≫ w' = τ' ≫ (map F).map j' ≫ (coGrothendieckMapIso κ).hom.app x' ≫
        (map α').map e.hom)
    (hc : ∃ e : (map D).obj x ≅ y, pr.map e.hom = c ∧
      b.map m ≫ w = τ ≫ (map F).map j ≫ (coGrothendieckMapIso κ).hom.app x ≫
        (map α').map e.hom) :
    m' ≫ l = n ≫ m := by
  obtain ⟨e', he', hm'⟩ := hc'
  obtain ⟨e, he, hm⟩ := hc
  have hs : e'.hom ≫ k = (map D).map g ≫ e.hom := by
    apply pr.map_injective
    rw [pr.map_comp, pr.map_comp, he', he, hsq]
  exact intertwinerNaturalPaste (map α') b e'.hom e.hom ((map D).map g) k hs m' l n m w' w τ' τ
    ((map F).map j') ((map F).map j) ((coGrothendieckMapIso κ).hom.app x')
    ((coGrothendieckMapIso κ).hom.app x) ((map F).map r) ((map F).map ((map α).map g))
    hm' hm hl hτ (mapSquare (map F) hj) (coGrothendieckMapIso_naturality_comp α F D α' κ g)

/-- The unit law of an intertwiner on total categories, at a point identified with the canonical
point at the scalar one. -/
theorem totalPaste_unit {W' : Type*} [Category* W'] (pr' : A.CoGrothendieck ⥤ W')
    {x z : A.CoGrothendieck} {y z' : A'.CoGrothendieck}
    (c : pr.obj ((map D).obj x) ⟶ pr.obj y) (cu : pr'.obj x ⟶ pr'.obj z)
    (cv : pr.obj y ⟶ pr.obj z') (s : (map D).obj z ⟶ z')
    (hsq : ∀ u : x ⟶ z, pr'.map u = cu → pr.map ((map D).map u) ≫ pr.map s = c ≫ cv)
    {a₁ a₂ : E.CoGrothendieck} (r : a₁ ⟶ a₂) (j : a₂ ⟶ (map α).obj x)
    {v₁ v₂ v₃ : V} (n : v₁ ⟶ v₂) (m : v₂ ⟶ v₃) (o : v₁ ⟶ v₃)
    (w : b.obj v₃ ⟶ (map α').obj y) [Mono w]
    (t : b.obj v₁ ≅ (map F).obj a₁) (τ : b.obj v₂ ⟶ (map F).obj a₂)
    (hτ : b.map n ≫ τ = t.hom ≫ (map F).map r)
    (η : a₁ ⟶ (map α).obj z) (η' : b.obj v₁ ⟶ (map α').obj z')
    (ηF : (map F).obj a₁ ⟶ (map α').obj ((map D).obj z))
    (hlaw : (map F).map η ≫ (coGrothendieckMapIso κ).hom.app z = ηF)
    (hnat : t.inv ≫ η' = ηF ≫ (map α').map s)
    (hc : ∃ e : (map D).obj x ≅ y, pr.map e.hom = c ∧
      b.map m ≫ w = τ ≫ (map F).map j ≫ (coGrothendieckMapIso κ).hom.app x ≫
        (map α').map e.hom)
    (hu : ∃ u : x ≅ z, pr'.map u.hom = cu ∧ r ≫ j ≫ (map α).map u.hom = η)
    (hv : ∃ v : y ≅ z', pr.map v.hom = cv ∧ b.map o ≫ w ≫ (map α').map v.hom = η') :
    n ≫ m = o := by
  obtain ⟨e, he, hm⟩ := hc
  obtain ⟨u, hu, hua⟩ := hu
  obtain ⟨v, hv, hva⟩ := hv
  have hs : e.hom ≫ v.hom = (map D).map u.hom ≫ s := by
    apply pr.map_injective
    rw [pr.map_comp, pr.map_comp, he, hv, hsq u.hom hu]
  exact intertwinerUnitPaste (map α') b e.hom v.hom ((map D).map u.hom) s hs n m o w t.hom t.inv
    t.hom_inv_id τ ((map F).map r) hτ ((map F).map j) ((coGrothendieckMapIso κ).hom.app x) hm
    ((map F).map ((map α).map u.hom)) ((coGrothendieckMapIso κ).hom.app z)
    (coGrothendieckMapIso_naturality_comp α F D α' κ u.hom)
    ((map F).map η) (mapTriple (map F) hua) η' hva ηF hlaw hnat

/-- The zero law of an intertwiner on total categories, at a point identified with the canonical
point at the scalar zero. -/
theorem totalPaste_zero {W' : Type*} [Category* W'] (pr' : A.CoGrothendieck ⥤ W')
    {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}} (o : X ⟶ E) (o' : X ⟶ E')
    (κ₀ : o ≫ F ≅ o')
    {x z : A.CoGrothendieck} {y z' : A'.CoGrothendieck}
    (c : pr.obj ((map D).obj x) ⟶ pr.obj y) (cu : pr'.obj x ⟶ pr'.obj z)
    (cv : pr.obj y ⟶ pr.obj z') (s : (map D).obj z ⟶ z')
    (hsq : ∀ u : x ⟶ z, pr'.map u = cu → pr.map ((map D).map u) ≫ pr.map s = c ≫ cv)
    {x₄ x₅ y₀ y₁ y₂ : X.CoGrothendieck}
    {v₁ v₂ v₃ v₄ v₅ : V} (n : v₁ ⟶ v₂) (l : v₂ ⟶ v₅) (m : v₁ ⟶ v₃) (q₀ : v₃ ⟶ v₄) (q₁ : v₄ ⟶ v₅)
    (c₅ : b.obj v₅ ⟶ (map o').obj x₅) [Mono c₅] (c₄ : b.obj v₄ ⟶ (map o').obj x₄)
    (θ : x₄ ⟶ x₅) (hx : b.map q₁ ≫ c₅ = c₄ ≫ (map o').map θ)
    (q : x₄ ⟶ y₁) (t : y₁ ⟶ y₀) (r : y₀ ⟶ x₅) (hθ : θ = q ≫ t ≫ r)
    (t' : y₀ ⟶ y₁) (ht : t' ≫ t = 𝟙 _)
    (π : x₅ ⟶ y₂) (i : y₂ ⟶ y₀) (hπ : (π ≫ i) ≫ r = 𝟙 _)
    (w : b.obj v₃ ⟶ (map α').obj y)
    {a₁ a₂ : E.CoGrothendieck} (j : a₁ ⟶ (map α).obj x) (ν : a₁ ⟶ a₂) (c₀ : a₂ ⟶ (map o).obj x₅)
    (τ₁ : b.obj v₁ ⟶ (map F).obj a₁) (τ₂ : b.obj v₂ ⟶ (map F).obj a₂)
    (hτ : b.map n ≫ τ₂ = τ₁ ≫ (map F).map ν)
    (hl : b.map l ≫ c₅ = τ₂ ≫ (map F).map c₀ ≫ (coGrothendieckMapIso κ₀).hom.app x₅)
    (ζ : (map α).obj z ⟶ (map o).obj y₂) (ζ' : (map α').obj z' ⟶ (map o').obj y₁)
    (ζF : (map α').obj ((map D).obj z) ⟶ (map o').obj y₀)
    (hlaw : (map F).map ζ ≫ (coGrothendieckMapIso κ₀).hom.app y₂ ≫ (map o').map i =
      (coGrothendieckMapIso κ).hom.app z ≫ ζF)
    (hnat : (map α').map s ≫ ζ' = ζF ≫ (map o').map t')
    (hc : ∃ e : (map D).obj x ≅ y, pr.map e.hom = c ∧
      b.map m ≫ w = τ₁ ≫ (map F).map j ≫ (coGrothendieckMapIso κ).hom.app x ≫
        (map α').map e.hom)
    (hu : ∃ u : x ≅ z, pr'.map u.hom = cu ∧
      j ≫ (map α).map u.hom ≫ ζ = ν ≫ c₀ ≫ (map o).map π)
    (hv : ∃ v : y ≅ z', pr.map v.hom = cv ∧
      w ≫ (map α').map v.hom ≫ ζ' = b.map q₀ ≫ c₄ ≫ (map o').map q) :
    n ≫ l = m ≫ q₀ ≫ q₁ := by
  obtain ⟨e, he, hm⟩ := hc
  obtain ⟨u, hu, hua⟩ := hu
  obtain ⟨v, hv, hva⟩ := hv
  have hs : e.hom ≫ v.hom = (map D).map u.hom ≫ s := by
    apply pr.map_injective
    rw [pr.map_comp, pr.map_comp, he, hv, hsq u.hom hu]
  exact intertwinerZeroPaste (map α') b (map o') e.hom v.hom ((map D).map u.hom) s hs n l m q₀ q₁
    c₅ c₄ θ hx q t r hθ w ζ' hva τ₁ ((map F).map j) ((coGrothendieckMapIso κ).hom.app x) hm
    ζF t' ht hnat ((map F).map ((map α).map u.hom)) ((coGrothendieckMapIso κ).hom.app z)
    (coGrothendieckMapIso_naturality_comp α F D α' κ u.hom)
    ((map F).map ζ) ((coGrothendieckMapIso κ₀).hom.app y₂ ≫ (map o').map i) hlaw
    ((map F).map ν) ((map F).map c₀) ((map F).map ((map o).map π)) (mapTripleSquare (map F) hua)
    ((coGrothendieckMapIso κ₀).hom.app x₅) (π ≫ i) hπ
    (extendSquare (map o') (coGrothendieckMapIso_naturality_left o F o' κ₀ π) i) τ₂ hτ hl

end HodgeAtoms.Stack

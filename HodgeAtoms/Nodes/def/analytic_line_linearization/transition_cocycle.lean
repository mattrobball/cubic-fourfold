module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- Transition units of a pullback comparison satisfy the cocycle law. Let `a q : X₁ ⟶ Y` and
`m b r : X₂ ⟶ X₁` be scheme morphisms with `m ≫ a = b ≫ a`, `b ≫ q = r ≫ a` and
`m ≫ q = r ≫ q`, let `φ : a^* L ⟶ q^* L` be a morphism of modules satisfying the cocycle
identity of a linearization (the two composites `(m ≫ a)^* L ⟶ (r ≫ q)^* L` built from `φ`
agree), and let `s i ∈ Γ(L, U i)` be sections whose pullbacks along `r ≫ q` cancel scalars.
If `φ` sends the pullback along `a` of `s j` to `c i j` times the pullback along `q` of `s i`
on `q⁻¹ U i ⊓ a⁻¹ U j`, then `m^* c i k = b^* c j k * r^* c i j` on every open `W` where all
three are defined. -/
theorem pullbackComparison_transition_cocycle
    {Y X₁ X₂ : Scheme.{u}} (a q : X₁ ⟶ Y) (m b r : X₂ ⟶ X₁)
    (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q)
    (L : Y.Modules)
    (φ : (Scheme.Modules.pullback a).obj L ⟶ (Scheme.Modules.pullback q).obj L)
    (hcoc : (Scheme.Modules.pullbackComp m a).inv.app L ≫ (Scheme.Modules.pullback m).map φ ≫
        (Scheme.Modules.pullbackComp m q).hom.app L ≫ (Scheme.Modules.pullbackCongr hmq).hom.app L =
      (Scheme.Modules.pullbackCongr hma).hom.app L ≫ (Scheme.Modules.pullbackComp b a).inv.app L ≫
        (Scheme.Modules.pullback b).map φ ≫ (Scheme.Modules.pullbackComp b q).hom.app L ≫
        (Scheme.Modules.pullbackCongr hbq).hom.app L ≫ (Scheme.Modules.pullbackComp r a).inv.app L ≫
        (Scheme.Modules.pullback r).map φ ≫ (Scheme.Modules.pullbackComp r q).hom.app L)
    {I : Type*} (U : I → Y.Opens) (s : ∀ i, Γ(L, U i))
    (hcancel : ∀ i {W : X₂.Opens} (hW : W ≤ (r ≫ q) ⁻¹ᵁ U i) (α β : Γ(X₂, W)),
      α • (r ≫ q).pullbackSectionsLE L (U i) W hW (s i) =
        β • (r ≫ q).pullbackSectionsLE L (U i) W hW (s i) → α = β)
    (c : ∀ i j, Γ(X₁, q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j))
    (hc : ∀ i j, φ.app (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j)
        (a.pullbackSectionsLE L (U j) (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j) inf_le_right (s j)) =
      c i j • q.pullbackSectionsLE L (U i) (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j) inf_le_left (s i))
    (i j k : I) {W : X₂.Opens}
    (hWm : W ≤ m ⁻¹ᵁ (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U k))
    (hWb : W ≤ b ⁻¹ᵁ (q ⁻¹ᵁ U j ⊓ a ⁻¹ᵁ U k))
    (hWr : W ≤ r ⁻¹ᵁ (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j)) :
    m.appLE (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U k) W hWm (c i k) =
      b.appLE (q ⁻¹ᵁ U j ⊓ a ⁻¹ᵁ U k) W hWb (c j k) *
        r.appLE (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j) W hWr (c i j) := by
  -- The open sets and inclusions used along the way.
  have hWσ : W ≤ (m ≫ a) ⁻¹ᵁ U k := hWm.trans (fun x hx => hx.2)
  have hWrq : W ≤ (r ≫ q) ⁻¹ᵁ U i := hWr.trans (fun x hx => hx.1)
  -- The common section: the generator `s k` pulled back along `m ≫ a`.
  have hx := congrArg (fun F => F.app W ((m ≫ a).pullbackSectionsLE L (U k) W hWσ (s k))) hcoc
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hx
  -- Left-hand side.
  have hL1 := Scheme.Hom.pullbackSectionsLE_comp a L (U k) m (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U k)
    inf_le_right hWm (s k)
  have hL2 := Scheme.Hom.pullbackSectionsLE_naturality m ((Scheme.Modules.pullback a).obj L)
    (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U k) W hWm φ
    (a.pullbackSectionsLE L (U k) (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U k) inf_le_right (s k))
  have hL3 := Scheme.Hom.pullbackSectionsLE_comp_hom q L (U i) m (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U k)
    inf_le_left hWm (s i)
  have hL4 := Scheme.Hom.pullbackSectionsLE_congr (m ≫ q) L (U i) W
    (hWm.trans (fun x hx => hx.1)) hmq (s i)
  -- Right-hand side.
  have hR0 := Scheme.Hom.pullbackSectionsLE_congr (m ≫ a) L (U k) W hWσ hma (s k)
  have hR1 := Scheme.Hom.pullbackSectionsLE_comp a L (U k) b (q ⁻¹ᵁ U j ⊓ a ⁻¹ᵁ U k)
    inf_le_right hWb (s k)
  have hR2 := Scheme.Hom.pullbackSectionsLE_naturality b ((Scheme.Modules.pullback a).obj L)
    (q ⁻¹ᵁ U j ⊓ a ⁻¹ᵁ U k) W hWb φ
    (a.pullbackSectionsLE L (U k) (q ⁻¹ᵁ U j ⊓ a ⁻¹ᵁ U k) inf_le_right (s k))
  have hR3 := Scheme.Hom.pullbackSectionsLE_comp_hom q L (U j) b (q ⁻¹ᵁ U j ⊓ a ⁻¹ᵁ U k)
    inf_le_left hWb (s j)
  have hR4 := Scheme.Hom.pullbackSectionsLE_congr (b ≫ q) L (U j) W
    (hWb.trans (fun x hx => hx.1)) hbq (s j)
  have hR5 := Scheme.Hom.pullbackSectionsLE_comp a L (U j) r (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j)
    inf_le_right hWr (s j)
  have hR6 := Scheme.Hom.pullbackSectionsLE_naturality r ((Scheme.Modules.pullback a).obj L)
    (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j) W hWr φ
    (a.pullbackSectionsLE L (U j) (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j) inf_le_right (s j))
  have hR7 := Scheme.Hom.pullbackSectionsLE_comp_hom q L (U i) r (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j)
    inf_le_left hWr (s i)
  rw [hL1, hL2, hc, map_smulₛₗ, Scheme.Modules.Hom.app_smul, hL3,
    Scheme.Modules.Hom.app_smul, hL4] at hx
  rw [hR0, hR1, hR2, hc, map_smulₛₗ, Scheme.Modules.Hom.app_smul, hR3,
    Scheme.Modules.Hom.app_smul, hR4, Scheme.Modules.Hom.app_smul, hR5,
    Scheme.Modules.Hom.app_smul, hR6, hc,
    map_smulₛₗ (r.pullbackSectionsLE ((Scheme.Modules.pullback q).obj L) (q ⁻¹ᵁ U i ⊓ a ⁻¹ᵁ U j) W hWr),
    Scheme.Modules.Hom.app_smul,
    Scheme.Modules.Hom.app_smul, hR7, smul_smul] at hx
  exact hcancel i hWrq _ _ hx

end HodgeAtoms

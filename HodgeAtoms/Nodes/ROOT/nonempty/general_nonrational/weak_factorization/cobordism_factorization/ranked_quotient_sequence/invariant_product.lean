module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Scheme.Modules

universe u

namespace HodgeAtoms

variable {P X Y : Scheme.{u}} {π : X ⟶ Y} {a q : P ⟶ X}

private theorem pullbackCongr_inv_eq_symm_hom {V W : Scheme.{u}} {f g : V ⟶ W} (h : f = g)
    (M : W.Modules) :
    (pullbackCongr h).inv.app M = (pullbackCongr h.symm).hom.app M := by
  subst h
  simp [pullbackCongr]

private theorem pullbackCongr_inv_app_comp_unit {V W : Scheme.{u}} {f g : V ⟶ W} (h : f = g) :
    (pullbackCongr h).inv.app (𝟙_ W.Modules) ≫ (pullbackObjUnitIso f).hom =
      (pullbackObjUnitIso g).hom := by
  subst h
  exact Category.id_comp _

private theorem pullbackComp_inv_app_comp_δ {U V W : Scheme.{u}} (f : U ⟶ V) (g : V ⟶ W)
    (M N : W.Modules) :
    (pullbackComp f g).inv.app (M ⊗ N) ≫
        (pullback f).map (Functor.OplaxMonoidal.δ (pullback g) M N) ≫
        Functor.OplaxMonoidal.δ (pullback f) ((pullback g).obj M) ((pullback g).obj N) =
      Functor.OplaxMonoidal.δ (pullback (f ≫ g)) M N ≫
        ((pullbackComp f g).inv.app M ⊗ₘ (pullbackComp f g).inv.app N) := by
  apply (cancel_epi ((pullbackComp f g).hom.app (M ⊗ N))).mp
  rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp,
    ← Category.assoc ((pullbackComp f g).hom.app (M ⊗ N)),
    TauCeti.AlgebraicGeometry.pullbackComp_hom_app_comp_δ]
  simp only [Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id_app]
  simp

/-- A morphism `g` out of the pullback `π^* F` commutes with the isomorphism `ψ` between the two
pullbacks of its target exactly when the sections of the adjunct of `g` are invariant. -/
private theorem equivariant_iff_invariant_sections (hπ : a ≫ π = q ≫ π)
    {F : Y.Modules} {M : X.Modules} (g : (pullback π).obj F ⟶ M)
    (ψ : (pullback a).obj M ⟶ (pullback q).obj M) :
    (pullbackCongr hπ).inv.app F ≫ (pullbackComp a π).inv.app F ≫ (pullback a).map g ≫ ψ =
        (pullbackComp q π).inv.app F ≫ (pullback q).map g ↔
      ∀ (W : Y.Opens) (x : Γ(F, W)),
        ψ.app (q ⁻¹ᵁ (π ⁻¹ᵁ W))
            (a.pullbackSectionsLE M (π ⁻¹ᵁ W) (q ⁻¹ᵁ (π ⁻¹ᵁ W))
              (le_of_eq (by
                rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hπ]))
              (((pullbackPushforwardAdjunction π).homEquiv F M g).app W x)) =
          q.pullbackSections M (π ⁻¹ᵁ W)
            (((pullbackPushforwardAdjunction π).homEquiv F M g).app W x) := by
  have hadj : ∀ (W : Y.Opens) (x : Γ(F, W)),
      ((pullbackPushforwardAdjunction π).homEquiv F M g).app W x =
        g.app (π ⁻¹ᵁ W) (π.pullbackSections F W x) := by
    intro W x
    rw [Adjunction.homEquiv_unit, Scheme.Hom.pullbackSections_apply]
    rfl
  have hR : ∀ (W : Y.Opens) (x : Γ(F, W)),
      ((pullbackComp q π).inv.app F ≫ (pullback q).map g).app ((q ≫ π) ⁻¹ᵁ W)
          ((q ≫ π).pullbackSections F W x) =
        q.pullbackSections M (π ⁻¹ᵁ W)
          (((pullbackPushforwardAdjunction π).homEquiv F M g).app W x) := by
    intro W x
    rw [hadj]
    exact (congrArg (((pullback q).map g).app (q ⁻¹ᵁ (π ⁻¹ᵁ W)))
      (Scheme.Hom.pullbackSections_comp π F W q x)).trans
        (Scheme.Hom.pullbackSections_naturality q ((pullback π).obj F) (π ⁻¹ᵁ W) g
          (π.pullbackSections F W x))
  have hL : ∀ (W : Y.Opens) (x : Γ(F, W)),
      ((pullbackCongr hπ).inv.app F ≫ (pullbackComp a π).inv.app F ≫
            (pullback a).map g ≫ ψ).app ((q ≫ π) ⁻¹ᵁ W)
          ((q ≫ π).pullbackSections F W x) =
        ψ.app (q ⁻¹ᵁ (π ⁻¹ᵁ W))
          (a.pullbackSectionsLE M (π ⁻¹ᵁ W) (q ⁻¹ᵁ (π ⁻¹ᵁ W))
            (le_of_eq (by
              rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hπ]))
            (((pullbackPushforwardAdjunction π).homEquiv F M g).app W x)) := by
    intro W x
    have hW : q ⁻¹ᵁ (π ⁻¹ᵁ W) ≤ a ⁻¹ᵁ (π ⁻¹ᵁ W) := le_of_eq (by
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hπ])
    have h1 : ((pullbackCongr hπ).inv.app F).app ((q ≫ π) ⁻¹ᵁ W)
          ((q ≫ π).pullbackSections F W x) =
        (a ≫ π).pullbackSectionsLE F W ((q ≫ π) ⁻¹ᵁ W) (le_of_eq (by rw [hπ])) x := by
      rw [pullbackCongr_inv_eq_symm_hom,
        ← Scheme.Hom.pullbackSectionsLE_self (q ≫ π) F W x]
      exact Scheme.Hom.pullbackSectionsLE_congr (q ≫ π) F W ((q ≫ π) ⁻¹ᵁ W) le_rfl hπ.symm x
    have h2 := Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE π F W a
      (π ⁻¹ᵁ W) le_rfl g (W := q ⁻¹ᵁ (π ⁻¹ᵁ W)) hW x
    rw [Scheme.Hom.pullbackSectionsLE_self, ← hadj] at h2
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, h1,
      ← Category.assoc, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    exact congrArg _ h2
  constructor
  · intro h W x
    rw [← hL, ← hR, h]
  · intro h
    refine Scheme.Modules.pullback_hom_ext (g := q ≫ π) (fun W x => ?_)
    exact (hL W x).trans ((h W x).trans (hR W x).symm)

private theorem equivariant_tensor_mul (hπ : a ≫ π = q ≫ π)
    {F₁ F₂ : Y.Modules} {M₁ M₂ M₃ : X.Modules}
    (g₁ : (pullback π).obj F₁ ⟶ M₁) (g₂ : (pullback π).obj F₂ ⟶ M₂)
    (tm : M₁ ⊗ M₂ ⟶ M₃)
    (ψ₁ : (pullback a).obj M₁ ⟶ (pullback q).obj M₁)
    (ψ₂ : (pullback a).obj M₂ ⟶ (pullback q).obj M₂)
    (ψ₃ : (pullback a).obj M₃ ⟶ (pullback q).obj M₃)
    (hc : (pullback a).map tm ≫ ψ₃ =
      Functor.OplaxMonoidal.δ (pullback a) M₁ M₂ ≫ (ψ₁ ⊗ₘ ψ₂) ≫
        inv (Functor.OplaxMonoidal.δ (pullback q) M₁ M₂) ≫ (pullback q).map tm)
    (h₁ : (pullbackCongr hπ).inv.app F₁ ≫ (pullbackComp a π).inv.app F₁ ≫
        (pullback a).map g₁ ≫ ψ₁ = (pullbackComp q π).inv.app F₁ ≫ (pullback q).map g₁)
    (h₂ : (pullbackCongr hπ).inv.app F₂ ≫ (pullbackComp a π).inv.app F₂ ≫
        (pullback a).map g₂ ≫ ψ₂ = (pullbackComp q π).inv.app F₂ ≫ (pullback q).map g₂) :
    (pullbackCongr hπ).inv.app (F₁ ⊗ F₂) ≫ (pullbackComp a π).inv.app (F₁ ⊗ F₂) ≫
        (pullback a).map (Functor.OplaxMonoidal.δ (pullback π) F₁ F₂ ≫ (g₁ ⊗ₘ g₂) ≫ tm) ≫
          ψ₃ =
      (pullbackComp q π).inv.app (F₁ ⊗ F₂) ≫
        (pullback q).map (Functor.OplaxMonoidal.δ (pullback π) F₁ F₂ ≫ (g₁ ⊗ₘ g₂) ≫ tm) := by
  have hA : ((pullbackCongr hπ).inv.app (F₁ ⊗ F₂) ≫ (pullbackComp a π).inv.app (F₁ ⊗ F₂)) ≫
        (pullback a).map (Functor.OplaxMonoidal.δ (pullback π) F₁ F₂ ≫ (g₁ ⊗ₘ g₂)) ≫
          Functor.OplaxMonoidal.δ (pullback a) M₁ M₂ =
      Functor.OplaxMonoidal.δ (pullback (q ≫ π)) F₁ F₂ ≫
        ((((pullbackCongr hπ).inv.app F₁ ≫ (pullbackComp a π).inv.app F₁) ≫
            (pullback a).map g₁) ⊗ₘ
          (((pullbackCongr hπ).inv.app F₂ ≫ (pullbackComp a π).inv.app F₂) ≫
            (pullback a).map g₂)) := by
    have hδ : ((pullbackCongr hπ).inv.app (F₁ ⊗ F₂) ≫ (pullbackComp a π).inv.app (F₁ ⊗ F₂)) ≫
          (pullback a).map (Functor.OplaxMonoidal.δ (pullback π) F₁ F₂) ≫
          Functor.OplaxMonoidal.δ (pullback a) ((pullback π).obj F₁) ((pullback π).obj F₂) =
        Functor.OplaxMonoidal.δ (pullback (q ≫ π)) F₁ F₂ ≫
          (((pullbackCongr hπ).inv.app F₁ ≫ (pullbackComp a π).inv.app F₁) ⊗ₘ
            ((pullbackCongr hπ).inv.app F₂ ≫ (pullbackComp a π).inv.app F₂)) := by
      rw [Category.assoc, pullbackComp_inv_app_comp_δ, ← Category.assoc,
        pullbackCongr_inv_eq_symm_hom,
        AlgebraicGeometry.Scheme.Modules.pullbackCongr_hom_app_comp_δ (q ≫ π) hπ.symm,
        Category.assoc, tensorHom_comp_tensorHom, ← pullbackCongr_inv_eq_symm_hom,
        ← pullbackCongr_inv_eq_symm_hom]
    simp only [Functor.map_comp, Category.assoc]
    simp only [Category.assoc] at hδ
    rw [← Functor.OplaxMonoidal.δ_natural (pullback a) g₁ g₂, reassoc_of% hδ,
      tensorHom_comp_tensorHom]
    simp only [Category.assoc]
  have hB : (pullbackComp q π).inv.app (F₁ ⊗ F₂) ≫
        (pullback q).map (Functor.OplaxMonoidal.δ (pullback π) F₁ F₂ ≫ (g₁ ⊗ₘ g₂)) ≫
          Functor.OplaxMonoidal.δ (pullback q) M₁ M₂ =
      Functor.OplaxMonoidal.δ (pullback (q ≫ π)) F₁ F₂ ≫
        (((pullbackComp q π).inv.app F₁ ≫ (pullback q).map g₁) ⊗ₘ
          ((pullbackComp q π).inv.app F₂ ≫ (pullback q).map g₂)) := by
    rw [Functor.map_comp, Category.assoc,
      ← Functor.OplaxMonoidal.δ_natural (pullback q) g₁ g₂,
      reassoc_of% (pullbackComp_inv_app_comp_δ q π F₁ F₂), tensorHom_comp_tensorHom]
  have hC : (((pullbackCongr hπ).inv.app (F₁ ⊗ F₂) ≫ (pullbackComp a π).inv.app (F₁ ⊗ F₂)) ≫
        (pullback a).map (Functor.OplaxMonoidal.δ (pullback π) F₁ F₂ ≫ (g₁ ⊗ₘ g₂)) ≫
          Functor.OplaxMonoidal.δ (pullback a) M₁ M₂) ≫ (ψ₁ ⊗ₘ ψ₂) =
      (pullbackComp q π).inv.app (F₁ ⊗ F₂) ≫
        (pullback q).map (Functor.OplaxMonoidal.δ (pullback π) F₁ F₂ ≫ (g₁ ⊗ₘ g₂)) ≫
          Functor.OplaxMonoidal.δ (pullback q) M₁ M₂ := by
    rw [hA, hB, Category.assoc, tensorHom_comp_tensorHom]
    simp only [Category.assoc]
    rw [h₁, h₂]
  have hD := congrArg (· ≫ inv (Functor.OplaxMonoidal.δ (pullback q) M₁ M₂) ≫
    (pullback q).map tm) hC
  simp only [Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc] at hD
  simp only [Functor.map_comp, Category.assoc]
  rw [hc]
  exact hD

private theorem equivariant_unit (hπ : a ≫ π = q ≫ π)
    (ψ : (pullback a).obj (𝟙_ X.Modules) ⟶ (pullback q).obj (𝟙_ X.Modules))
    (hψ : ψ ≫ Functor.OplaxMonoidal.η (pullback q) = Functor.OplaxMonoidal.η (pullback a)) :
    (pullbackCongr hπ).inv.app (𝟙_ Y.Modules) ≫ (pullbackComp a π).inv.app (𝟙_ Y.Modules) ≫
        (pullback a).map (Functor.OplaxMonoidal.η (pullback π)) ≫ ψ =
      (pullbackComp q π).inv.app (𝟙_ Y.Modules) ≫
        (pullback q).map (Functor.OplaxMonoidal.η (pullback π)) := by
  rw [pullback_η q, pullback_η a] at hψ
  rw [pullback_η π, ← cancel_mono (pullbackObjUnitIso q).hom]
  simp only [Category.assoc, hψ]
  rw [pullbackObjUnitIso_comp a π, pullbackObjUnitIso_comp q π,
    pullbackCongr_inv_app_comp_unit]

/-- The unit section of the pushforward of the structure sheaf is invariant: if the isomorphism
between the two pullbacks of the structure sheaf is the canonical one, then every section of the
unit map `𝒪_Y → π_* 𝒪_X` is invariant. -/
theorem invariantSections_one (hπ : a ≫ π = q ≫ π)
    (ψ : (pullback a).obj (𝟙_ X.Modules) ⟶ (pullback q).obj (𝟙_ X.Modules))
    (hψ : ψ ≫ Functor.OplaxMonoidal.η (pullback q) = Functor.OplaxMonoidal.η (pullback a))
    (W : Y.Opens) (x : Γ(𝟙_ Y.Modules, W)) :
    ψ.app (q ⁻¹ᵁ (π ⁻¹ᵁ W))
        (a.pullbackSectionsLE (𝟙_ X.Modules) (π ⁻¹ᵁ W) (q ⁻¹ᵁ (π ⁻¹ᵁ W))
          (le_of_eq (by
            rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hπ]))
          ((Functor.LaxMonoidal.ε (Scheme.Modules.pushforward π)).app W x)) =
      q.pullbackSections (𝟙_ X.Modules) (π ⁻¹ᵁ W)
        ((Functor.LaxMonoidal.ε (Scheme.Modules.pushforward π)).app W x) := by
  have hadj : (pullbackPushforwardAdjunction π).homEquiv (𝟙_ Y.Modules) (𝟙_ X.Modules)
      (Functor.OplaxMonoidal.η (pullback π)) =
        Functor.LaxMonoidal.ε (Scheme.Modules.pushforward π) := by
    rw [Adjunction.homEquiv_unit]
    exact (pullbackPushforwardAdjunction π).unit_app_unit_comp_map_η
  have h := (equivariant_iff_invariant_sections hπ
    (Functor.OplaxMonoidal.η (pullback π)) ψ).mp (equivariant_unit hπ ψ hψ) W x
  rw [hadj] at h
  exact h

/-- Products of invariant sections are invariant.  If `i₁ : F₁ → π_* M₁` and `i₂ : F₂ → π_* M₂`
have invariant sections and the multiplication `tm : M₁ ⊗ M₂ → M₃` commutes with the isomorphisms
between the pullbacks, then the sections of the product map `F₁ ⊗ F₂ → π_* M₃` are invariant. -/
theorem invariantSections_mul (hπ : a ≫ π = q ≫ π)
    {F₁ F₂ : Y.Modules} {M₁ M₂ M₃ : X.Modules}
    (i₁ : F₁ ⟶ (Scheme.Modules.pushforward π).obj M₁)
    (i₂ : F₂ ⟶ (Scheme.Modules.pushforward π).obj M₂)
    (tm : M₁ ⊗ M₂ ⟶ M₃)
    (ψ₁ : (pullback a).obj M₁ ⟶ (pullback q).obj M₁)
    (ψ₂ : (pullback a).obj M₂ ⟶ (pullback q).obj M₂)
    (ψ₃ : (pullback a).obj M₃ ⟶ (pullback q).obj M₃)
    (hc : (pullback a).map tm ≫ ψ₃ =
      Functor.OplaxMonoidal.δ (pullback a) M₁ M₂ ≫ (ψ₁ ⊗ₘ ψ₂) ≫
        inv (Functor.OplaxMonoidal.δ (pullback q) M₁ M₂) ≫ (pullback q).map tm)
    (h₁ : ∀ (W : Y.Opens) (x : Γ(F₁, W)),
      ψ₁.app (q ⁻¹ᵁ (π ⁻¹ᵁ W))
          (a.pullbackSectionsLE M₁ (π ⁻¹ᵁ W) (q ⁻¹ᵁ (π ⁻¹ᵁ W))
            (le_of_eq (by
              rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hπ]))
            (i₁.app W x)) =
        q.pullbackSections M₁ (π ⁻¹ᵁ W) (i₁.app W x))
    (h₂ : ∀ (W : Y.Opens) (x : Γ(F₂, W)),
      ψ₂.app (q ⁻¹ᵁ (π ⁻¹ᵁ W))
          (a.pullbackSectionsLE M₂ (π ⁻¹ᵁ W) (q ⁻¹ᵁ (π ⁻¹ᵁ W))
            (le_of_eq (by
              rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hπ]))
            (i₂.app W x)) =
        q.pullbackSections M₂ (π ⁻¹ᵁ W) (i₂.app W x))
    (W : Y.Opens) (x : Γ(F₁ ⊗ F₂, W)) :
    ψ₃.app (q ⁻¹ᵁ (π ⁻¹ᵁ W))
        (a.pullbackSectionsLE M₃ (π ⁻¹ᵁ W) (q ⁻¹ᵁ (π ⁻¹ᵁ W))
          (le_of_eq (by
            rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hπ]))
          (((i₁ ⊗ₘ i₂) ≫ Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π) M₁ M₂ ≫
            (Scheme.Modules.pushforward π).map tm).app W x)) =
      q.pullbackSections M₃ (π ⁻¹ᵁ W)
        (((i₁ ⊗ₘ i₂) ≫ Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π) M₁ M₂ ≫
          (Scheme.Modules.pushforward π).map tm).app W x) := by
  obtain ⟨g₁, rfl⟩ : ∃ g₁, (pullbackPushforwardAdjunction π).homEquiv F₁ M₁ g₁ = i₁ :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  obtain ⟨g₂, rfl⟩ : ∃ g₂, (pullbackPushforwardAdjunction π).homEquiv F₂ M₂ g₂ = i₂ :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  have e₁ := (equivariant_iff_invariant_sections hπ g₁ ψ₁).mpr h₁
  have e₂ := (equivariant_iff_invariant_sections hπ g₂ ψ₂).mpr h₂
  have hadj : (pullbackPushforwardAdjunction π).homEquiv (F₁ ⊗ F₂) M₃
      (Functor.OplaxMonoidal.δ (pullback π) F₁ F₂ ≫ (g₁ ⊗ₘ g₂) ≫ tm) =
        ((pullbackPushforwardAdjunction π).homEquiv F₁ M₁ g₁ ⊗ₘ
            (pullbackPushforwardAdjunction π).homEquiv F₂ M₂ g₂) ≫
          Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π) M₁ M₂ ≫
            (Scheme.Modules.pushforward π).map tm := by
    simp only [Adjunction.homEquiv_unit, Functor.map_comp]
    rw [reassoc_of% ((pullbackPushforwardAdjunction π).unit_app_tensor_comp_map_δ F₁ F₂),
      ← reassoc_of% (Functor.LaxMonoidal.μ_natural (Scheme.Modules.pushforward π) g₁ g₂),
      tensorHom_comp_tensorHom_assoc]
  have h := (equivariant_iff_invariant_sections hπ
    (Functor.OplaxMonoidal.δ (pullback π) F₁ F₂ ≫ (g₁ ⊗ₘ g₂) ≫ tm) ψ₃).mp
    (equivariant_tensor_mul hπ g₁ g₂ tm ψ₁ ψ₂ ψ₃ hc e₁ e₂) W x
  rw [hadj] at h
  exact h

end HodgeAtoms

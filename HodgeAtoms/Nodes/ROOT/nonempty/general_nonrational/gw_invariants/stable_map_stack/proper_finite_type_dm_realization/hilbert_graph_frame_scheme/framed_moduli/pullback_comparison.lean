module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

universe u

/-- The comparison `f^* g^* M ⟶ k^* M` for `f ≫ g = k` on global sections. -/
local notation3 "cmp(" f ", " g ", " h ", " M ")" => fun z =>
  Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr h).hom.app M) ⊤
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp f g).hom.app M) ⊤ z)

/-- The comparison of iterated pullbacks carries a section pulled back twice to the section pulled
back along the composite. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_comparison_section"]
theorem pullback_comparison_section {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    (h : f ≫ g = k) (M : Z.Modules) (s : Γ(M, ⊤)) :
    cmp(f, g, h, M) (f.pullbackSectionsLE ((Scheme.Modules.pullback g).obj M) ⊤ ⊤
        f.preimage_top.ge (g.pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge s)) =
      k.pullbackSectionsLE M ⊤ ⊤ k.preimage_top.ge s := by
  refine (congrArg _ (Scheme.Hom.pullbackSectionsLE_comp_hom g M ⊤ f ⊤ g.preimage_top.ge
    f.preimage_top.ge s)).trans ?_
  exact Scheme.Hom.pullbackSectionsLE_congr (f ≫ g) M ⊤ ⊤ _ h s

/-- The comparison of iterated pullbacks is natural in the module. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_comparison_naturality"]
theorem pullback_comparison_naturality {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    (h : f ≫ g = k) {M N : Z.Modules} (φ : M ⟶ N)
    (z : Γ((Scheme.Modules.pullback g).obj M, ⊤)) :
    cmp(f, g, h, N) (f.pullbackSectionsLE ((Scheme.Modules.pullback g).obj N) ⊤ ⊤
        f.preimage_top.ge (Scheme.Modules.Hom.app ((Scheme.Modules.pullback g).map φ) ⊤ z)) =
      Scheme.Modules.Hom.app ((Scheme.Modules.pullback k).map φ) ⊤
        (cmp(f, g, h, M) (f.pullbackSectionsLE ((Scheme.Modules.pullback g).obj M) ⊤ ⊤
          f.preimage_top.ge z)) := by
  have h1 := Scheme.Hom.pullbackSectionsLE_naturality f ((Scheme.Modules.pullback g).obj M) ⊤ ⊤
    f.preimage_top.ge ((Scheme.Modules.pullback g).map φ) z
  have h2 : (Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map φ) ≫
      (Scheme.Modules.pullbackComp f g).hom.app N ≫ (Scheme.Modules.pullbackCongr h).hom.app N =
      (Scheme.Modules.pullbackComp f g).hom.app M ≫ (Scheme.Modules.pullbackCongr h).hom.app M ≫
        (Scheme.Modules.pullback k).map φ := by
    have h3 := (Scheme.Modules.pullbackComp f g).hom.naturality φ
    have h4 := (Scheme.Modules.pullbackCongr h).hom.naturality φ
    rw [← h4, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) h3
  have h5 := congrArg (fun q => Scheme.Modules.Hom.app q ⊤
    (f.pullbackSectionsLE ((Scheme.Modules.pullback g).obj M) ⊤ ⊤ f.preimage_top.ge z)) h2
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h5
  refine Eq.trans ?_ h5
  exact congrArg (cmp(f, g, h, N)) h1.symm

/-- The comparisons of iterated pullbacks along three maps are compatible: comparing in two steps
through either of the two middle composites gives the same section. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_comparison_assoc"]
theorem pullback_comparison_assoc {X Y Z W : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    (k : Y ⟶ W) (m : X ⟶ Z) (l : X ⟶ W) (hk : g ≫ h = k) (hm : f ≫ g = m) (hl : m ≫ h = l)
    (hl' : f ≫ k = l) (M : W.Modules) (z : Γ((Scheme.Modules.pullback h).obj M, ⊤)) :
    cmp(f, k, hl', M) (f.pullbackSectionsLE ((Scheme.Modules.pullback k).obj M) ⊤ ⊤
        f.preimage_top.ge (cmp(g, h, hk, M)
          (g.pullbackSectionsLE ((Scheme.Modules.pullback h).obj M) ⊤ ⊤ g.preimage_top.ge z))) =
      cmp(m, h, hl, M) (m.pullbackSectionsLE ((Scheme.Modules.pullback h).obj M) ⊤ ⊤
        m.preimage_top.ge z) := by
  subst hk
  subst hm
  subst hl
  have h1 := Scheme.Hom.pullbackSectionsLE_comp_hom g ((Scheme.Modules.pullback h).obj M) ⊤ f ⊤
    g.preimage_top.ge f.preimage_top.ge z
  have h2 := Scheme.Hom.pullbackSectionsLE_naturality f
    ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback h).obj M)) ⊤ ⊤ f.preimage_top.ge
    ((Scheme.Modules.pullbackComp g h).hom.app M)
    (g.pullbackSectionsLE ((Scheme.Modules.pullback h).obj M) ⊤ ⊤ g.preimage_top.ge z)
  have h3 : (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp g h).hom.app M) ≫
      (Scheme.Modules.pullbackComp f (g ≫ h)).hom.app M ≫
        (Scheme.Modules.pullbackCongr hl').hom.app M =
      (Scheme.Modules.pullbackComp f g).hom.app ((Scheme.Modules.pullback h).obj M) ≫
        (Scheme.Modules.pullbackComp (f ≫ g) h).hom.app M := by
    rw [Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc]
    simp [Scheme.Modules.pullbackCongr, eqToHom_app]
  have h4 := congrArg (fun q => Scheme.Modules.Hom.app q ⊤
    (f.pullbackSectionsLE ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback h).obj M))
      ⊤ ⊤ f.preimage_top.ge
      (g.pullbackSectionsLE ((Scheme.Modules.pullback h).obj M) ⊤ ⊤ g.preimage_top.ge z))) h3
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h4
  have h5 : ∀ {A D : Scheme.{u}} (p : A ⟶ D) (e : p = p) (N : D.Modules)
      (y : Γ((Scheme.Modules.pullback p).obj N, ⊤)),
      Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr e).hom.app N) ⊤ y = y := by
    intro A D p e N y
    have h6 : (Scheme.Modules.pullbackCongr e).hom.app N = 𝟙 _ := by
      simp [Scheme.Modules.pullbackCongr]
    rw [h6, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  have h7 := h5 (g ≫ h) rfl M (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp g h).hom.app M)
    ⊤ (g.pullbackSectionsLE ((Scheme.Modules.pullback h).obj M) ⊤ ⊤ g.preimage_top.ge z))
  refine (congrArg (fun y => cmp(f, (g ≫ h), hl', M)
    (f.pullbackSectionsLE ((Scheme.Modules.pullback (g ≫ h)).obj M) ⊤ ⊤ f.preimage_top.ge y))
      h7).trans ?_
  refine (congrArg (cmp(f, (g ≫ h), hl', M)) h2.symm).trans (h4.trans ?_)
  refine (congrArg _ h1).trans ?_
  exact (h5 ((f ≫ g) ≫ h) rfl M _).symm

end HodgeAtoms.HilbertGraph

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeAtoms

/-- Local transitivity of the section maps implies transitivity of the glued
projective-bundle morphisms, at the universe of the schemes. -/
@[blueprint "projective_bundle_map_comp_pullback_chartwise_universe"]
theorem projectiveBundleMap_comp_pullback_chartwise_universe
    {X Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X)
    (E : X.Modules) (F : Y.Modules) (H : Z.Modules)
    [E.IsQuasicoherent] [F.IsQuasicoherent] [H.IsQuasicoherent]
    (φ : (Scheme.Modules.pullback f).obj E ⟶ F)
    (ψ : (Scheme.Modules.pullback g).obj F ⟶ H)
    [Epi φ] [Epi ψ]
    [Epi ((Scheme.Modules.pullbackComp g f).inv.app E ≫
      (Scheme.Modules.pullback g).map φ ≫ ψ)]
    (hsections :
      ∀ (U : X.affineOpens) (V : Y.affineOpens) (W : Z.affineOpens)
        (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens))
        (hWV : (W : Z.Opens) ≤ g ⁻¹ᵁ (V : Y.Opens))
        (hWU : (W : Z.Opens) ≤ (g ≫ f) ⁻¹ᵁ (U : X.Opens))
        (s : Γ(E, (U : X.Opens))),
        (ψ.app (W : Z.Opens))
            (g.pullbackSectionsLE F (V : Y.Opens) (W : Z.Opens) hWV
              ((φ.app (V : Y.Opens))
                (f.pullbackSectionsLE E (U : X.Opens) (V : Y.Opens) hVU s))) =
          (((Scheme.Modules.pullbackComp g f).inv.app E ≫
            (Scheme.Modules.pullback g).map φ ≫ ψ).app (W : Z.Opens))
            ((g ≫ f).pullbackSectionsLE E (U : X.Opens) (W : Z.Opens) hWU s)) :
    Scheme.Modules.projectiveBundleMap g F H ψ ≫
        Scheme.Modules.projectiveBundleMap f E F φ =
      Scheme.Modules.projectiveBundleMap (g ≫ f) E H
        ((Scheme.Modules.pullbackComp g f).inv.app E ≫
          (Scheme.Modules.pullback g).map φ ≫ ψ) := by
  let 𝒰 : Scheme.OpenCover H.projectiveBundle :=
    { I₀ := {p : X.affineOpens × Y.affineOpens × Z.affineOpens //
        (p.2.1 : Y.Opens) ≤ f ⁻¹ᵁ (p.1 : X.Opens) ∧
          (p.2.2 : Z.Opens) ≤ g ⁻¹ᵁ (p.2.1 : Y.Opens)}
      X := fun p => (projectiveBundleFunctor H).obj p.1.2.2
      f := fun p => colimit.ι (projectiveBundleGluingData H).functor p.1.2.2
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun q => ?_, fun p => ?_⟩
        · obtain ⟨U, hU, hfgyU, -⟩ :=
            exists_isAffineOpen_mem_and_subset
              (show f (g (H.projectiveBundleπ q)) ∈ (⊤ : X.Opens) from trivial)
          obtain ⟨V, hV, hgzV, hVU⟩ :=
            exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ U) hfgyU
          obtain ⟨W, hW, hzW, hWV⟩ :=
            exists_isAffineOpen_mem_and_subset (U := g ⁻¹ᵁ V) hgzV
          have hVU' : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens) := fun a ha => hVU ha
          have hWV' : (W : Z.Opens) ≤ g ⁻¹ᵁ (V : Y.Opens) := fun a ha => hWV ha
          refine ⟨⟨(⟨U, hU⟩, ⟨V, hV⟩, ⟨W, hW⟩), hVU', hWV'⟩, ?_⟩
          have hxrange : q ∈ (projectiveBundleGluingData H).toBase ⁻¹'
              Set.range (Z.directedAffineCover.f ⟨W, hW⟩) :=
            ⟨⟨H.projectiveBundleπ q, hzW⟩, rfl⟩
          rwa [(projectiveBundleGluingData H).preimage_toBase_eq_range_ι ⟨W, hW⟩] at hxrange
        · exact (projectiveBundleGluingData H).cover.map_prop p.1.2.2 }
  apply 𝒰.hom_ext
  rintro ⟨⟨U, V, W⟩, hVU, hWV⟩
  show colimit.ι (projectiveBundleGluingData H).functor W ≫
      (Scheme.Modules.projectiveBundleMap g F H ψ ≫
        Scheme.Modules.projectiveBundleMap f E F φ) =
    colimit.ι (projectiveBundleGluingData H).functor W ≫
      Scheme.Modules.projectiveBundleMap (g ≫ f) E H
        ((Scheme.Modules.pullbackComp g f).inv.app E ≫
          (Scheme.Modules.pullback g).map φ ≫ ψ)
  have hWU : (W : Z.Opens) ≤ (g ≫ f) ⁻¹ᵁ (U : X.Opens) :=
    fun a ha => hVU (hWV ha)
  obtain ⟨m_f, hm_f, hs_f, hchart_f⟩ :=
    Scheme.Modules.projectiveBundleMap_chart f E F φ U V hVU
  obtain ⟨m_g, hm_g, hs_g, hchart_g⟩ :=
    Scheme.Modules.projectiveBundleMap_chart g F H ψ V W hWV
  obtain ⟨m_c, hm_c, hs_c, hchart_c⟩ :=
    Scheme.Modules.projectiveBundleMap_chart (g ≫ f) E H
      ((Scheme.Modules.pullbackComp g f).inv.app E ≫
        (Scheme.Modules.pullback g).map φ ≫ ψ) U W hWU
  have hχ : CommRingCat.ofHom
        (((Z.presheaf.map (homOfLE hWU).op).hom.comp
          ((g ≫ f).app (U : X.Opens)).hom)) =
      CommRingCat.ofHom
          (((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom)) ≫
        CommRingCat.ofHom
          (((Z.presheaf.map (homOfLE hWV).op).hom.comp (g.app (V : Y.Opens)).hom)) := by
    ext r
    show ((g ≫ f).appLE (U : X.Opens) (W : Z.Opens) hWU) r =
      g.appLE (V : Y.Opens) (W : Z.Opens) hWV (f.appLE (U : X.Opens) (V : Y.Opens) hVU r)
    rw [Scheme.Hom.comp_appLE]
    simp only [ConcreteCategory.comp_apply, Scheme.Hom.appLE]
    have hnat := ConcreteCategory.congr_hom (g.naturality (homOfLE hVU).op)
      ((f.app (U : X.Opens)).hom r)
    simp only [ConcreteCategory.comp_apply] at hnat
    rw [hnat]
    conv_rhs => rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    congr 2
  have hk : ∀ s, m_c s = m_g (m_f s) := by
    intro s
    rw [hm_c s, hm_g (m_f s), hm_f s]
    exact (hsections U V W hVU hWV hWU s).symm
  have hmap := affineProjectiveBundle.mapHom_eq_comp hχ m_f m_g m_c hk hs_f hs_g hs_c
  conv_lhs =>
    erw [← CategoryTheory.Category.assoc, hchart_g, CategoryTheory.Category.assoc, hchart_f,
      ← CategoryTheory.Category.assoc, ← hmap]
  exact hchart_c.symm

end HodgeAtoms

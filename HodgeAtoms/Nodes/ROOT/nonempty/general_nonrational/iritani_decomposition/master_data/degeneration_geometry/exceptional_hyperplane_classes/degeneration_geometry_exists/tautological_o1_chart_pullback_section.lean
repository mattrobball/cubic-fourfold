module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- On a chart the same comparison transports the quotient for every input section. -/
@[blueprint "tautological_o1_chart_pullback_section"]
theorem tautologicalO1_chart_pullback_section
    {T P Y W : Scheme.{u}} (π : P ⟶ T) (F : T.Modules) (L : P.Modules)
    (q : (Scheme.Modules.pullback π).obj F ⟶ L)
    (g : Y ⟶ P) (πY : Y ⟶ T) (hg : g ≫ π = πY)
    (K : Y.Modules) (hk : K = (Scheme.Modules.pullback g).obj L)
    (f : W ⟶ Y) (ι : W ⟶ P) (hi : f ≫ g = ι)
    (U : T.Opens) (h : ⊤ ≤ f ⁻¹ᵁ (πY ⁻¹ᵁ U)) (hι : ⊤ ≤ ι ⁻¹ᵁ (π ⁻¹ᵁ U)) :
    let qY : (Scheme.Modules.pullback πY).obj F ⟶ K :=
      (Scheme.Modules.pullbackCongr hg).inv.app F ≫
        (Scheme.Modules.pullbackComp g π).inv.app F ≫
        (Scheme.Modules.pullback g).map q ≫ eqToHom hk.symm
    ∃ c : (Scheme.Modules.pullback f).obj K ≅ (Scheme.Modules.pullback ι).obj L,
      ∀ m : Γ(F, U),
        c.hom.app ⊤ (((Scheme.Modules.pullback f).map qY).app ⊤
          (f.pullbackSectionsLE ((Scheme.Modules.pullback πY).obj F) (πY ⁻¹ᵁ U) ⊤ h
            (πY.pullbackSections F U m))) =
          ι.pullbackSectionsLE L (π ⁻¹ᵁ U) ⊤ hι (q.app _ (π.pullbackSections F U m)) := by
  subst πY
  subst ι
  subst K
  intro qY
  refine ⟨(Scheme.Modules.pullbackComp f g).app L, ?_⟩
  intro m
  have hq : qY =
      (Scheme.Modules.pullbackComp g π).inv.app F ≫ (Scheme.Modules.pullback g).map q := by
    change 𝟙 _ ≫ _ ≫ _ ≫ 𝟙 _ = _
    rw [Category.comp_id, Category.id_comp]
  have heval := Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE
    π F U g (π ⁻¹ᵁ U) le_rfl q (W := (g ≫ π) ⁻¹ᵁ U) le_rfl m
  rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self] at heval
  rw [Scheme.Hom.pullbackSectionsLE_naturality, hq, heval]
  exact Scheme.Hom.pullbackSectionsLE_comp_hom g L (π ⁻¹ᵁ U) f ((g ≫ π) ⁻¹ᵁ U) le_rfl h _

end HodgeAtoms

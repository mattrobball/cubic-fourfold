module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The comparison around a square of charts transports each section with the
specified pullback value to its value in the second chart. -/
@[blueprint "tautological_o1_chart_section_square"]
theorem tautologicalO1_chart_section_square
    {P R X V : Scheme.{u}} (a : P ⟶ R) (b : X ⟶ P) (p : X ⟶ V) (j : V ⟶ R)
    (hsq : b ≫ a = p ≫ j)
    (U : R.Opens) (W : P.Opens) (ha : W ≤ a ⁻¹ᵁ U)
    (hb : ⊤ ≤ b ⁻¹ᵁ W) (hj : ⊤ ≤ j ⁻¹ᵁ U)
    {M : R.Modules} {L : P.Modules} {N : V.Modules} {B : X.Modules}
    (i : L ≅ (Scheme.Modules.pullback a).obj M)
    (c : (Scheme.Modules.pullback j).obj M ≅ N)
    (d : (Scheme.Modules.pullback p).obj N ≅ B) :
    ∃ e : (Scheme.Modules.pullback b).obj L ≅ B,
      ∀ (s : Γ(L, W)) (t : Γ(M, U)),
        i.hom.app W s = a.pullbackSectionsLE M U W ha t →
        e.hom.app ⊤ (b.pullbackSectionsLE L W ⊤ hb s) =
          d.hom.app ⊤ (p.pullbackSectionsLE N ⊤ ⊤ (by rw [Scheme.Hom.preimage_top])
            (c.hom.app ⊤ (j.pullbackSectionsLE M U ⊤ hj t))) := by
  refine ⟨(Scheme.Modules.pullback b).mapIso i ≪≫
    (Scheme.Modules.pullbackComp b a).app M ≪≫ (Scheme.Modules.pullbackCongr hsq).app M ≪≫
    ((Scheme.Modules.pullbackComp p j).app M).symm ≪≫
    (Scheme.Modules.pullback p).mapIso c ≪≫ d, ?_⟩
  intro s t hi
  have hp : ⊤ ≤ p ⁻¹ᵁ (⊤ : V.Opens) := by rw [Scheme.Hom.preimage_top]
  have hcomp := Scheme.Hom.pullbackSectionsLE_comp_hom a M U b W ha hb t
  have hcongr := Scheme.Hom.pullbackSectionsLE_congr (b ≫ a) M U ⊤
    (hb.trans (Set.preimage_mono ha)) hsq t
  have hcomp' := Scheme.Hom.pullbackSectionsLE_comp j M U p ⊤ hj hp t
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom,
    Iso.app_inv, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [Scheme.Hom.pullbackSectionsLE_naturality, hi, hcomp, hcongr, hcomp',
    Scheme.Hom.pullbackSectionsLE_naturality]

end HodgeAtoms

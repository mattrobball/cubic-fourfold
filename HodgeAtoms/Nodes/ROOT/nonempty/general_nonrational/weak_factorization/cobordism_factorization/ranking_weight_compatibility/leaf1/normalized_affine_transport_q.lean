module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open AlgebraicGeometry CategoryTheory
open Opposite

namespace HodgeAtoms

/-- Transport along `r` of `Λ` applied to the `b`-pullback of the
`q`-pullback of a section equals the `r`-pullback of `Λ` applied to that
section, after the canonical pullback comparisons: the `b`-pullback
section is first identified, via `b ≫ q = r ≫ q`, with the direct
pullback along `r ≫ q`, then with the `r`-pullback, where naturality of
pullback of sections for `Λ` applies. -/
@[blueprint "normalized_affine_transport_q"]
theorem normalizedAffineTransportQ {X Y T : Scheme} (q : Y ⟶ X) (b r : T ⟶ Y)
    (E : X.Modules)
    (Λ : (Scheme.Modules.pullback q).obj E ⟶ (Scheme.Modules.pullback q).obj E)
    (U : X.Opens) {W : T.Opens} (hbq : b ≫ q = r ≫ q)
    (hWb : W ≤ b ⁻¹ᵁ (q ⁻¹ᵁ U)) (hWr : W ≤ r ⁻¹ᵁ (q ⁻¹ᵁ U)) (u : Γ(E, U)) :
    (((Scheme.Modules.pullbackCongr hbq).hom.app E ≫
        (Scheme.Modules.pullbackComp r q).inv.app E ≫
        (Scheme.Modules.pullback r).map Λ ≫
        (Scheme.Modules.pullbackComp r q).hom.app E).app W)
      (((Scheme.Modules.pullbackComp b q).hom.app E).app W
        (b.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWb
          (q.pullbackSections E U u))) =
    ((Scheme.Modules.pullbackComp r q).hom.app E).app W
      (r.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWr
        (Λ.app (q ⁻¹ᵁ U) (q.pullbackSections E U u))) := by
  have hq : q.pullbackSections E U u =
      q.pullbackSectionsLE E U (q ⁻¹ᵁ U) le_rfl u :=
    (Scheme.Hom.pullbackSectionsLE_self q E U u).symm
  have eB : ((Scheme.Modules.pullbackComp b q).hom.app E).app W
      (b.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWb
        (q.pullbackSections E U u)) =
      (b ≫ q).pullbackSectionsLE E U W hWb u := by
    rw [hq]
    exact Scheme.Hom.pullbackSectionsLE_comp_hom q E U b (q ⁻¹ᵁ U) le_rfl hWb u
  have s1 : ((Scheme.Modules.pullbackCongr hbq).hom.app E).app W
      ((b ≫ q).pullbackSectionsLE E U W hWb u) =
      (r ≫ q).pullbackSectionsLE E U W hWr u :=
    Scheme.Hom.pullbackSectionsLE_congr (b ≫ q) E U W hWb hbq u
  have s2 : ((Scheme.Modules.pullbackComp r q).inv.app E).app W
      ((r ≫ q).pullbackSectionsLE E U W hWr u) =
      r.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWr
        (q.pullbackSectionsLE E U (q ⁻¹ᵁ U) le_rfl u) :=
    Scheme.Hom.pullbackSectionsLE_comp q E U r (q ⁻¹ᵁ U) le_rfl hWr u
  have s3 : ((Scheme.Modules.pullback r).map Λ).app W
      (r.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWr
        (q.pullbackSections E U u)) =
      r.pullbackSectionsLE ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ U) W hWr
        (Λ.app (q ⁻¹ᵁ U) (q.pullbackSections E U u)) :=
    Scheme.Hom.pullbackSectionsLE_naturality r ((Scheme.Modules.pullback q).obj E)
      (q ⁻¹ᵁ U) W hWr Λ (q.pullbackSections E U u)
  have hself : q.pullbackSectionsLE E U (q ⁻¹ᵁ U) le_rfl u =
      q.pullbackSections E U u :=
    Scheme.Hom.pullbackSectionsLE_self q E U u
  simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.ConcreteCategory.comp_apply]
  rw [eB, s1, s2, hself, s3]

end HodgeAtoms

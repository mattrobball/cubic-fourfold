module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback

/-!
# Functions whose two pullbacks agree, tested on a section of a line bundle
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- Let `a` and `q` be morphisms from `P` to `X`, let `M` be a line bundle on `X`, let `τ` be a
morphism from the pullback of `M` along `a` to that along `q`, and let `t` be a section of `M` over
`U` that vanishes nowhere and whose pullbacks correspond under `τ`. Then for a function `g` on `U`
the pullbacks of `g • t` correspond under `τ` if and only if the two pullbacks of `g` are equal. -/
theorem app_pullbackSectionsLE_smul_eq_iff {P X : Scheme.{u}} (a q : P ⟶ X) (M : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    (τ : (Scheme.Modules.pullback a).obj M ⟶ (Scheme.Modules.pullback q).obj M) (U : X.Opens)
    (V : P.Opens) (ha : V ≤ a ⁻¹ᵁ U) (hq : V ≤ q ⁻¹ᵁ U) (t : Γ(M, U))
    (ht : U ≤ M.nonvanishingLocus t)
    (h : τ.app V (a.pullbackSectionsLE M U V ha t) = q.pullbackSectionsLE M U V hq t)
    (g : Γ(X, U)) :
    τ.app V (a.pullbackSectionsLE M U V ha (g • t)) = q.pullbackSectionsLE M U V hq (g • t) ↔
      a.appLE U V ha g = q.appLE U V hq g := by
  have hi : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible P
      ((Scheme.Modules.pullback q).obj M) :=
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback q).obj ⟨M, inferInstance⟩).property
  have hV : V ≤ ((Scheme.Modules.pullback q).obj M).nonvanishingLocus
      (q.pullbackSectionsLE M U V hq t) := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE]
    exact le_inf le_rfl fun x hx => ht (hq hx)
  have h1 : τ.app V (a.pullbackSectionsLE M U V ha (g • t)) =
      a.appLE U V ha g • q.pullbackSectionsLE M U V hq t := by
    rw [map_smulₛₗ, ← h]
    exact Scheme.Modules.Hom.app_smul _ _ _
  have h2 : q.pullbackSectionsLE M U V hq (g • t) =
      q.appLE U V hq g • q.pullbackSectionsLE M U V hq t := map_smulₛₗ _ _ _
  rw [h1, h2]
  exact ⟨fun e => Scheme.Modules.injective_smul_of_le_nonvanishingLocus hV e, fun e => by rw [e]⟩

end HodgeAtoms

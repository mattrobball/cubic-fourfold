module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Topology.Sheaves.Functors

/-!
# The holomorphic-function coefficient comparison

Use the existing `TauCeti.holomorphicStructureSheaf` on both spaces. Precomposition on its analytic
sections gives `O_X ⟶ f_* O_Y`; its transpose under Mathlib's inverse/direct-image adjunction
is the canonical coefficient map `f⁻¹ O_X ⟶ O_Y`. The adjunction unit maps a section on `U`
to the inverse-image sheaf on `f⁻¹ U`; followed by this comparison, it gives precomposition.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace HodgeAtoms

variable {d e : ℕ} {Y X : Type}
  [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  [TopologicalSpace X] [ChartedSpace (Fin e → ℂ) X]

/-- The canonical ring-sheaf coefficient comparison `f⁻¹ O_X ⟶ O_Y`, obtained by transposing
analytic precomposition `O_X ⟶ f_* O_Y` under the inverse/direct-image adjunction.
The direct-image morphism is Tau Ceti's `TauCeti.holomorphicStructureSheaf.homOfContMDiff`,
whose sections are `g ↦ g ∘ f`. -/
@[blueprint "change.6eb247ef5d57c16330b5089a"]
noncomputable def holomorphicFunctionPullback
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω X]
    (f : C^ω⟮𝓘(ℂ, Fin d → ℂ), Y; 𝓘(ℂ, Fin e → ℂ), X⟯) :
    (TopCat.Sheaf.pullback CommRingCat
      (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩)).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) X) ⟶
        TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y := by
  let directImage : TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) X ⟶
      (TopCat.Sheaf.pushforward CommRingCat
        (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩)).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y) :=
    TauCeti.holomorphicStructureSheaf.homOfContMDiff 𝓘(ℂ, Fin d → ℂ) Y f f.contMDiff
  exact ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat
    (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩)).homEquiv
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) X)
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).symm
        directImage

end HodgeAtoms

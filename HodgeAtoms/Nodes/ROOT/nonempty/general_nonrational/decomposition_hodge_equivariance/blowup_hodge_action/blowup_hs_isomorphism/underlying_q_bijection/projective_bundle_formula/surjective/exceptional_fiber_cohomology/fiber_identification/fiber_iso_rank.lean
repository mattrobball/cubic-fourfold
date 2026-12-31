module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.pullback_section_stalk

public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms

/-- Pulling back a locally free module with a fixed local rank preserves that rank. -/
@[blueprint "fiber_iso_rank"]
theorem fiber_iso_rank
    {X Y : Scheme} (g : Y ⟶ X) (E : X.Modules) (r : ℕ)
    (hrank :
      ∀ x : X,
        ∃ U : X.Opens,
          x ∈ U ∧
            Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj E ≅
              SheafOfModules.free (Fin r))) :
    ∀ y : Y,
      ∃ V : Y.Opens,
        y ∈ V ∧
          Nonempty ((Scheme.Modules.restrictFunctor V.ι).obj
            ((Scheme.Modules.pullback g).obj E) ≅ SheafOfModules.free (Fin r)) := by
  intro y
  obtain ⟨U, hyU, htrivial⟩ := hrank (g.base y)
  refine ⟨g ⁻¹ᵁ U, ?_, ?_⟩
  · exact hyU
  · obtain ⟨e⟩ := htrivial
    let gU := g ∣_ U
    refine ⟨HodgeAtoms.pullback_section_stalk_restriction_comparison g U E ≪≫
      (Scheme.Modules.pullback gU).mapIso e ≪≫
      SheafOfModules.pullbackObjFreeIso gU.toRingCatSheafHom (Fin r)⟩

end HodgeAtoms

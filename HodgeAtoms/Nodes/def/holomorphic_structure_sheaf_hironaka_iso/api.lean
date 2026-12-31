module

public import HodgeAtoms.Nodes.«def».holomorphic_structure_sheaf_hironaka_iso
import all HodgeAtoms.Nodes.«def».holomorphic_structure_sheaf_hironaka_iso

public section

open CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The forward Hironaka comparison preserves the underlying function: applied at a point,
its value is the Tau Ceti function of the original section. -/
theorem holomorphicStructureSheafHironakaIso_hom_app_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X]
    (U : (Opens (TopCat.of X))ᵒᵖ)
    (f : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, E) X).obj.obj U) (x : ↥(unop U)) :
    ((holomorphicStructureSheafHironakaIso X).hom.hom.app U f) x =
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, E) X U f x := by
  rfl

end HodgeAtoms

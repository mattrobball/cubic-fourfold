module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.analytic_exponential_sequence_pullback_naturality.holomorphic_function_pullback
public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.CategoryTheory.Sites.Units
public import Mathlib.Algebra.Category.Grp.Colimits

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace HodgeAtoms

variable {d e : ℕ} {Y X : Type}
  [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  [TopologicalSpace X] [ChartedSpace (Fin e → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]
  [IsManifold 𝓘(ℂ, Fin e → ℂ) ω X]

/-- The canonical coefficient comparison on holomorphic units induced by the existing
holomorphic-function pullback. On sections it sends a unit to its analytic precomposition. -/
@[blueprint "change.f22139a43a9161520590fb29"]
noncomputable def holomorphicUnitPullback
    (f : C^ω⟮𝓘(ℂ, Fin d → ℂ), Y; 𝓘(ℂ, Fin e → ℂ), X⟯) :
    (TopCat.Sheaf.pullback AddCommGrpCat
      (TopCat.ofHom ⟨f, f.contMDiff.continuous⟩)).obj ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) X)) ⟶
        (CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y) := by
  let fTop : TopCat.of Y ⟶ TopCat.of X :=
    TopCat.ofHom ⟨f, f.contMDiff.continuous⟩
  let ringDirectImage : TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) X ⟶
      (TopCat.Sheaf.pushforward CommRingCat fTop).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y) :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat fTop).homEquiv
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) X) (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)
        (holomorphicFunctionPullback f)
  let unitDirectImage : (CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) X) ⟶
      (TopCat.Sheaf.pushforward AddCommGrpCat fTop).obj ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)) := {
    hom.app U := AddCommGrpCat.ofHom <|
      MonoidHom.toAdditive (Units.map (ringDirectImage.hom.app U).hom.toMonoidHom)
    hom.naturality := by
      intro U V i
      ext u
      change Additive.ofMul
          (Units.map (ringDirectImage.hom.app V).hom.toMonoidHom
            (Units.map ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) X).obj.map i).hom.toMonoidHom
              (Additive.toMul u))) =
        Additive.ofMul
          (Units.map ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.map ((Opens.map fTop).map i.unop).op).hom.toMonoidHom
            (Units.map (ringDirectImage.hom.app U).hom.toMonoidHom (Additive.toMul u)))
      apply congrArg Additive.ofMul
      apply Units.ext
      have h := congrArg (fun m => m.hom
          ((Additive.toMul u : ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) X).obj.obj U)ˣ) :
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) X).obj.obj U))
        (ringDirectImage.hom.naturality i)
      exact h
  }
  exact ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat fTop).homEquiv
    ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) X)) ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y))).symm unitDirectImage

end HodgeAtoms

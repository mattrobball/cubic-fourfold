module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
public import Hironaka.Manifold.StructureSheaf.Defs

/-!
# Tau Ceti's and Hironaka's holomorphic structure sheaves agree

Let `X` be a topological space with a charted-space structure modelled on a complex normed
space `E`. Tau Ceti's holomorphic
structure sheaf `TauCeti.holomorphicStructureSheaf 𝓘(ℂ, E) X` and Hironaka's analytic structure
sheaf `Manifold.structureSheaf ℂ E X` both have as sections over an open `U` the functions
`f : U → ℂ` satisfying `ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω f` for the induced charted-space structure on
`U`, with restriction of functions as restriction maps. The identity on functions gives an
isomorphism of sheaves of commutative rings between them.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- On a topological space `X` with a charted-space structure modelled on a complex normed
space `E`, this isomorphism of sheaves of commutative rings identifies Tau Ceti's holomorphic
structure sheaf with Hironaka's analytic structure sheaf by preserving the underlying function
of each section on every open set. -/
@[blueprint "def.holomorphic_structure_sheaf_hironaka_iso"]
noncomputable def holomorphicStructureSheafHironakaIso
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] :
    TauCeti.holomorphicStructureSheaf 𝓘(ℂ, E) X ≅ Manifold.structureSheaf ℂ E X := by
  refine
    { hom :=
        ⟨{ app := fun U => CommRingCat.ofHom
              { toFun := fun f =>
                  (⟨TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, E) X U f,
                    TauCeti.holomorphicStructureSheaf.contMDiff f⟩ :
                    C^ω⟮𝓘(ℂ, E), (Opposite.unop U : Opens X); ℂ⟯)
                map_one' := ContMDiffMap.ext fun x =>
                  TauCeti.holomorphicStructureSheaf.one_apply x
                map_mul' := fun f g => ContMDiffMap.ext fun x =>
                  TauCeti.holomorphicStructureSheaf.mul_apply f g x
                map_zero' := ContMDiffMap.ext fun x =>
                  TauCeti.holomorphicStructureSheaf.zero_apply x
                map_add' := fun f g => ContMDiffMap.ext fun x =>
                  TauCeti.holomorphicStructureSheaf.add_apply f g x }
           naturality := fun U V h => by
              apply CommRingCat.hom_ext
              apply RingHom.ext
              intro f
              apply ContMDiffMap.ext
              intro x
              exact TauCeti.holomorphicStructureSheaf.map_apply h f x }⟩
      inv :=
        ⟨{ app := fun U => CommRingCat.ofHom
              { toFun := fun f =>
                  TauCeti.holomorphicStructureSheaf.ofContMDiff (E := E) (H := E) (I := 𝓘(ℂ, E)) (X := X)
                    (U := Opposite.unop U) f.1 f.2
                map_one' := TauCeti.holomorphicStructureSheaf.ext fun x => by
                  erw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
                  simp only [TauCeti.holomorphicStructureSheaf.one_apply]
                  rfl
                map_mul' := fun _ _ => TauCeti.holomorphicStructureSheaf.ext fun x => by
                  erw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
                  simp only [TauCeti.holomorphicStructureSheaf.mul_apply]
                  repeat erw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
                  rfl
                map_zero' := TauCeti.holomorphicStructureSheaf.ext fun x => by
                  erw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
                  simp only [TauCeti.holomorphicStructureSheaf.zero_apply]
                  rfl
                map_add' := fun _ _ => TauCeti.holomorphicStructureSheaf.ext fun x => by
                  erw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
                  simp only [TauCeti.holomorphicStructureSheaf.add_apply]
                  repeat erw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
                  rfl }
           naturality := fun U V h => by
              apply CommRingCat.hom_ext
              apply RingHom.ext
              intro f
              apply TauCeti.holomorphicStructureSheaf.ext
              intro x
              erw [TauCeti.holomorphicStructureSheaf.map_apply,
                TauCeti.holomorphicStructureSheaf.ofContMDiff_apply,
                TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
              rfl }⟩
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply Sheaf.hom_ext
    ext
    erw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
    rfl
  · apply Sheaf.hom_ext
    ext U f
    apply ContMDiffMap.ext
    intro x
    exact TauCeti.holomorphicStructureSheaf.ofContMDiff_apply (I := 𝓘(ℂ, E)) f.1 f.2 x

end HodgeAtoms

end

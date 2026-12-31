module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

universe u

/-- Let `u : T ⟶ Y` be a morphism of schemes, `V` an open subscheme of `Y`, `b : S ⟶ V` a morphism,
`a : T ⟶ P` a morphism, and `H` a scheme over `S` with a morphism `j : H ⟶ P`. An isomorphism over
`S` from the fiber `T ×_Y S` along `b` to `H`, compatible with the maps to `P`, induces such an
isomorphism from the fiber at `b` of the restricted family `T ×_Y V ⟶ V`. That fiber is smooth
over `S` when `H` is, and it has the same topological Krull dimension as `H`. -/
@[blueprint "def.cubic_fourfold.fiber_identification.restricted_fiber_iso"]
theorem restricted_fiber_iso {S T Y P : Scheme.{u}} (u : T ⟶ Y) (V : Y.Opens)
    (b : S ⟶ V.toScheme) (a : T ⟶ P) (H : Over S) (j : H.left ⟶ P)
    (e : Over.mk (pullback.snd u (b ≫ V.ι)) ≅ H)
    (he : e.hom.left ≫ j = pullback.fst u (b ≫ V.ι) ≫ a) :
    ∃ eX : Over.mk (pullback.snd (pullback.snd u V.ι) b) ≅ H,
      eX.hom.left ≫ j = pullback.fst (pullback.snd u V.ι) b ≫ pullback.fst u V.ι ≫ a ∧
      eX.inv.left ≫ pullback.fst (pullback.snd u V.ι) b ≫ pullback.fst u V.ι ≫ a = j ∧
      (Smooth H.hom → Smooth (Over.mk (pullback.snd (pullback.snd u V.ι) b)).hom) ∧
      topologicalKrullDim ↥(pullback (pullback.snd u V.ι) b : Scheme.{u}) =
        topologicalKrullDim H.left := by
  let E₀ : pullback (pullback.snd u V.ι) b ≅ pullback u (b ≫ V.ι) :=
    pullbackLeftPullbackSndIso u V.ι b
  have hsnd : E₀.hom ≫ pullback.snd u (b ≫ V.ι) = pullback.snd (pullback.snd u V.ι) b :=
    pullbackLeftPullbackSndIso_hom_snd u V.ι b
  have hfst : E₀.hom ≫ pullback.fst u (b ≫ V.ι) =
      pullback.fst (pullback.snd u V.ι) b ≫ pullback.fst u V.ι :=
    pullbackLeftPullbackSndIso_hom_fst u V.ι b
  let E₁ : Over.mk (pullback.snd (pullback.snd u V.ι) b) ≅
      Over.mk (pullback.snd u (b ≫ V.ι)) := Over.isoMk E₀ hsnd
  let eX : Over.mk (pullback.snd (pullback.snd u V.ι) b) ≅ H := E₁ ≪≫ e
  have hX : eX.hom.left ≫ j =
      pullback.fst (pullback.snd u V.ι) b ≫ pullback.fst u V.ι ≫ a := by
    let eL : pullback u (b ≫ V.ι) ⟶ H.left := e.hom.left
    have h₁ : eL ≫ j = pullback.fst u (b ≫ V.ι) ≫ a := he
    calc eX.hom.left ≫ j = E₀.hom ≫ eL ≫ j := Category.assoc E₀.hom eL j
      _ = (E₀.hom ≫ pullback.fst u (b ≫ V.ι)) ≫ a := by
        rw [h₁, Category.assoc]
      _ = pullback.fst (pullback.snd u V.ι) b ≫ pullback.fst u V.ι ≫ a := by
        rw [hfst, Category.assoc]
  have hiso : IsIso eX.hom.left := inferInstanceAs (IsIso ((Over.forget _).mapIso eX).hom)
  refine ⟨eX, hX, ?_, ?_, ?_⟩
  · have hinv : eX.inv.left ≫ eX.hom.left = 𝟙 _ := by
      rw [← Over.comp_left, eX.inv_hom_id, Over.id_left]
    rw [← hX, ← Category.assoc, hinv, Category.id_comp]
  · intro hH
    change Smooth (pullback.snd (pullback.snd u V.ι) b)
    have hw : eX.hom.left ≫ H.hom = pullback.snd (pullback.snd u V.ι) b := Over.w eX.hom
    rw [← hw]
    infer_instance
  · exact (Scheme.Hom.homeomorph eX.hom.left).isHomeomorph.topologicalKrullDim_eq

end HodgeAtoms

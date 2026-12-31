module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- A presheaf morphism represented by a finite scheme morphism is quasi-compact. -/
@[blueprint "finite_scheme_base_change_quasi_compact"]
theorem finiteSchemeBaseChange_quasiCompact {Z : SchemePresheaf.{u}} {T : Scheme.{u}}
    (q : Z ⟶ yoneda.obj T)
    (h : ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z),
      IsFinite (yoneda.preimage (e.hom ≫ q))) :
    IsQuasiCompactHom q := by
  intro V hV s
  obtain ⟨U, e, hf⟩ := h
  let f : U ⟶ T := yoneda.preimage (e.hom ≫ q)
  have : IsFinite f := hf
  have hmap : e.hom ≫ q = yoneda.map f := (yoneda.map_preimage (e.hom ≫ q)).symm
  have hqciff : IsQuasiCompactHom (yoneda.map f) ↔ QuasiCompact f :=
    (scheme_agreement f).2.2.2.2.2.2.1
  have hcompact : CompactSpace (Points (pullback (yoneda.map f) (yoneda.map s))) :=
    hqciff.mpr inferInstance V hV s
  have hcomm : pullback.fst (yoneda.map f) (yoneda.map s) ≫ e.hom ≫ q =
      pullback.snd (yoneda.map f) (yoneda.map s) ≫ yoneda.map s := by
    rw [hmap, pullback.condition]
  have hcomm' : pullback.fst q (yoneda.map s) ≫ e.inv ≫ yoneda.map f =
      pullback.snd q (yoneda.map s) ≫ yoneda.map s := by
    rw [← hmap, Iso.inv_hom_id_assoc, pullback.condition]
  let φ : pullback (yoneda.map f) (yoneda.map s) ⟶ pullback q (yoneda.map s) :=
    pullback.lift (pullback.fst (yoneda.map f) (yoneda.map s) ≫ e.hom)
      (pullback.snd (yoneda.map f) (yoneda.map s)) hcomm
  let ψ : pullback q (yoneda.map s) ⟶ pullback (yoneda.map f) (yoneda.map s) :=
    pullback.lift (pullback.fst q (yoneda.map s) ≫ e.inv)
      (pullback.snd q (yoneda.map s)) hcomm'
  have hinv : ψ ≫ φ = 𝟙 _ := by
    apply pullback.hom_ext
    · simp [φ, ψ, Category.assoc]
    · simp [φ, ψ]
  have hinv' : φ ≫ ψ = 𝟙 _ := by
    apply pullback.hom_ext
    · simp [φ, ψ, Category.assoc]
    · simp [φ, ψ]
  have : CompactSpace (Points (pullback (yoneda.map f) (yoneda.map s))) := hcompact
  have : IsIso φ := ⟨⟨ψ, hinv', hinv⟩⟩
  exact (pointsMap_isHomeomorph φ).homeomorph.compactSpace

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.MorphismProperty.Representable
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry_public.representedCommonOpen_geometry

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A dense representable open immersion from a scheme into a presheaf isomorphic to a scheme
induces a dense open immersion of schemes via the Yoneda preimage. -/
@[blueprint "dense_open_of_presheaf_iso"]
theorem denseOpen_of_presheaf_iso {M : SchemePresheaf.{u}} {A Z : Scheme.{u}}
    (j : yoneda.obj A ⟶ M) (e : M ≅ yoneda.obj Z)
    (hjOpen : (@IsOpenImmersion).presheaf j) (hjDense : DenseRange (Points.map j)) :
    let j' : A ⟶ Z := yoneda.preimage (j ≫ e.hom)
    IsOpenImmersion j' ∧ DenseRange j' := by
  intro j'
  have hj'Open : (@IsOpenImmersion).presheaf (yoneda.map j') := by
    have : yoneda.map j' = j ≫ e.hom := yoneda.map_preimage _
    rw [this]
    exact MorphismProperty.RespectsIso.postcomp _ e.hom j hjOpen
  have hidOpen : (@IsOpenImmersion).presheaf (𝟙 (yoneda.obj Z)) := by
    refine ⟨?_, ?_⟩
    · intro T g
      exact ⟨T, 𝟙 T, g, IsPullback.of_vert_isIso (by simp)⟩
    · intro T g P p₁ p₂ hpb
      have : IsIso (yoneda.map p₂) := hpb.isIso_snd_of_isIso
      have : IsIso p₂ := isIso_of_fully_faithful yoneda p₂
      infer_instance
  have hidDense : DenseRange (Points.map (𝟙 (yoneda.obj Z))) := by
    have hsurj : Function.Surjective (Points.map (𝟙 (yoneda.obj Z))) := fun x =>
      ⟨x, pointsMap_id (yoneda.obj Z) x⟩
    exact hsurj.denseRange
  have hgeo := representedCommonOpen_geometry M (yoneda.obj Z) e A Z j (𝟙 (yoneda.obj Z))
    hjOpen hidOpen hjDense hidDense
  have hj'_open : IsOpenImmersion j' := by
    have hpb : IsPullback (𝟙 (yoneda.obj A)) (yoneda.map j') (yoneda.map j') (𝟙 (yoneda.obj Z)) :=
      IsPullback.of_horiz_isIso (by simp)
    exact hj'Open.property (𝟙 (yoneda.obj Z)) (𝟙 (yoneda.obj A)) j' hpb
  have hj'_dense : DenseRange j' := by
    let W := hidOpen.rep.pullback (j ≫ e.hom)
    let wA : W ⟶ A := hidOpen.rep.snd (j ≫ e.hom)
    let wZ : W ⟶ Z := hidOpen.rep.fst' (j ≫ e.hom)
    have hcomm : wZ = wA ≫ j' := by
      apply yoneda.map_injective
      have hw := hidOpen.rep.w (j ≫ e.hom)
      rw [← hidOpen.rep.map_fst'] at hw
      simpa [wZ, wA, j'] using hw
    have hsub : Set.range wZ ⊆ Set.range j' := by
      rw [hcomm]
      rintro _ ⟨w, rfl⟩
      exact ⟨wA w, Scheme.Hom.comp_apply wA j' w⟩
    exact hgeo.2.2.mono hsub
  exact ⟨hj'_open, hj'_dense⟩

end HodgeAtoms.Stack

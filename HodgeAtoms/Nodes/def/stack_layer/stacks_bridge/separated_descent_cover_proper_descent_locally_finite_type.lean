module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

/-- Local finite type on some étale presentation descends along an étale surjective base change:
from a presentation of the pulled-back presheaf, precomposing with the étale surjective first
projection of the fibre product scheme over the base and then with the first projection of
presheaves, which is étale surjective since it is a base change of the cover, gives a
presentation of the original presheaf whose scheme map is a composite of locally finite type
morphisms. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.proper_descent.locally_finite_type"]
theorem holdsViaSome_locallyOfFiniteType_of_pullback_snd_etale_surjective
    {F : SchemePresheaf.{u}} {T T' : Scheme.{u}} {q : F ⟶ yoneda.obj T} (e : T' ⟶ T)
    (he : Etale e) (hes : Surjective e)
    (h : HoldsViaSome @LocallyOfFiniteType (pullback.snd q (yoneda.map e))) :
    HoldsViaSome @LocallyOfFiniteType q := by
  haveI := he
  haveI := hes
  obtain ⟨π', hπ'⟩ := h
  set u' := yoneda.preimage (π'.a ≫ pullback.snd q (yoneda.map e)) with hu'
  have hu'eq : yoneda.map u' = π'.a ≫ pullback.snd q (yoneda.map e) := by simp [hu']
  have hfEt : MorphismProperty.presheaf @Etale (pullback.fst q (yoneda.map e)) :=
    (MorphismProperty.relative_isStableUnderBaseChange (P := @Etale) (F := yoneda)).of_isPullback
      (IsPullback.of_hasPullback q (yoneda.map e)).flip (MorphismProperty.relative_map he)
  have hfSurj : MorphismProperty.presheaf @Surjective (pullback.fst q (yoneda.map e)) :=
    (MorphismProperty.relative_isStableUnderBaseChange (P := @Surjective) (F := yoneda)).of_isPullback
      (IsPullback.of_hasPullback q (yoneda.map e)).flip (MorphismProperty.relative_map hes)
  have hatlas1 : EtaleAtlas (yoneda.map (pullback.fst (u' ≫ e) e) ≫ π'.a) := by
    exact π'.isEtaleAtlas.yoneda_map_comp _
  have hatlas : EtaleAtlas
      ((yoneda.map (pullback.fst (u' ≫ e) e) ≫ π'.a) ≫ pullback.fst q (yoneda.map e)) := by
    have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
    have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Surjective.{u})
    exact ⟨MorphismProperty.comp_mem _ _ _ hatlas1.etale hfEt,
      MorphismProperty.comp_mem _ _ _ hatlas1.surjective hfSurj⟩
  refine ⟨⟨pullback (u' ≫ e) e, _, hatlas⟩, ?_⟩
  change LocallyOfFiniteType (yoneda.preimage
    ((yoneda.map (pullback.fst (u' ≫ e) e) ≫ π'.a) ≫ pullback.fst q (yoneda.map e) ≫ q))
  have hpre : yoneda.preimage
      ((yoneda.map (pullback.fst (u' ≫ e) e) ≫ π'.a) ≫ pullback.fst q (yoneda.map e) ≫ q) =
      pullback.fst (u' ≫ e) e ≫ u' ≫ e := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    conv_lhs => simp only [Category.assoc, pullback.condition]
    rw [← Category.assoc π'.a (pullback.snd q (yoneda.map e)) (yoneda.map e), ← hu'eq,
      ← Functor.map_comp, ← Functor.map_comp]
  rw [hpre]
  haveI := hπ'
  infer_instance

end HodgeAtoms.Stack

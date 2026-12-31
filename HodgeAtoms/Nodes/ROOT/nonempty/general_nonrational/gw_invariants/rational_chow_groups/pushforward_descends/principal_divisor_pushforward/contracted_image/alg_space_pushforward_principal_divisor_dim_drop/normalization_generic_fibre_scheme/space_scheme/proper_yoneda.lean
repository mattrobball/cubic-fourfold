module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom

import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.universally_closed_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.universally_closed_space_hom.api.isClosedMap_of_uc
import HodgeAtoms.Nodes.«def».stack_layer.points_topology.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.LocalFiniteness

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A morphism of schemes whose Yoneda image is proper as a morphism to a representable
presheaf is itself proper. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.space_scheme.proper_yoneda"]
theorem normalizationGenericFibre_space_scheme_proper_yoneda
    {F T : Scheme.{u}} (r : F ⟶ T) (hr : IsProperHom (yoneda.map r)) :
    IsProper r := by
  obtain ⟨hs, ⟨_, hl⟩, hc⟩ := (isProperHom_iff _).mp hr
  refine (isProper_iff r).mpr ⟨(isSeparated_iff r).mpr ?_, (universallyClosed_iff r).mpr ?_, ?_⟩
  · -- Test the presheaf diagonal along the Yoneda comparison isomorphism.
    have hd := (isSeparatedHom_iff _).mp hs
    have h := (IsPullback.of_hasPullback r r).map yoneda
    refine hd.property h.isoPullback.hom (𝟙 _) (pullback.diagonal r)
      (IsPullback.of_horiz_isIso ⟨?_⟩)
    rw [Category.id_comp]
    apply pullback.hom_ext
    · rw [pullback.diagonal_fst, Category.assoc, h.isoPullback_hom_fst,
        ← Functor.map_comp, pullback.diagonal_fst, CategoryTheory.Functor.map_id]
    · rw [pullback.diagonal_snd, Category.assoc, h.isoPullback_hom_snd,
        ← Functor.map_comp, pullback.diagonal_snd, CategoryTheory.Functor.map_id]
  · intro X Y i j g h
    -- This arbitrary scheme pullback represents the tested presheaf pullback.
    have hb := h.flip.map yoneda
    have hg : IsClosedMap (Points.map (yoneda.map g)) := by
      have hmap : Points.map (yoneda.map g) =
          Points.map (pullback.snd (yoneda.map r) (yoneda.map j)) ∘
            Points.map hb.isoPullback.hom := by
        funext p
        rw [Function.comp_apply, ← pointsMap_comp, hb.isoPullback_hom_snd]
      rw [hmap]
      exact ((isUniversallyClosedHom_iff _).mp hc Y j).comp
        (isClosedMap_points_of_iso hb.isoPullback.hom)
    -- On a representable, the preimage of the point classes from a subset is the
    -- ordinary inverse image. Equality of classes can be tested over a common field.
    have hpre {Z W : Scheme.{u}} (C : Set Z) (a : W ⟶ Z) :
        (fun w : W => Points.map (yoneda.map a) (schemePoint W w)) ⁻¹' (schemePoint Z '' C) =
          a ⁻¹' C := by
      ext w
      simp only [Set.mem_preimage, schemePoint_map]
      constructor
      · rintro ⟨z, hz, he⟩
        rw [schemePoint_eq, schemePoint_eq] at he
        obtain ⟨L, hL, p, q, hpq⟩ := points_mk_eq_iff.mp he
        obtain ⟨l⟩ := (isSpecOfField_subsingleton hL).2
        have heq : p ≫ Z.fromSpecResidueField z = q ≫ Z.fromSpecResidueField (a w) := hpq
        have hz' : z = a w := by
          simpa only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] using
            congrArg (fun f : L ⟶ Z => f l) heq
        exact hz' ▸ hz
      · exact fun hw => ⟨a w, hw, rfl⟩
    intro C hC
    have hX : IsClosed (schemePoint X '' C) := by
      apply (Points.isClosed_iff_ofScheme _).mpr
      intro W a
      obtain ⟨f, rfl⟩ := yoneda.map_surjective a
      rw [hpre]
      exact hC.preimage f.continuous
    have hY := hg _ hX
    have himage : Points.map (yoneda.map g) '' (schemePoint X '' C) =
        schemePoint Y '' (g '' C) := by
      rw [Set.image_image, Set.image_image]
      simp only [schemePoint_map]
    rw [himage] at hY
    have htest := (Points.isClosed_iff_ofScheme _).mp hY Y (yoneda.map (𝟙 Y))
    rw [hpre] at htest
    exact htest
  · -- The atlas is represented by an étale surjection, so local finite type descends.
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists _).mp hl
    let e : π.U ⟶ F := yoneda.preimage π.a
    have heq : yoneda.map e = π.a := yoneda.map_preimage π.a
    have ha : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas (yoneda.map e) := by
      rw [heq]
      exact π.isEtaleAtlas
    obtain ⟨he, hsurj⟩ := (TauCeti.AlgebraicGeometry.Spaces.etaleAtlas_yoneda_map_iff e).mp ha
    have hcomp : yoneda.preimage (π.a ≫ yoneda.map r) = e ≫ r :=
      yoneda.map_injective (by rw [Functor.map_preimage, Functor.map_comp, heq])
    have hlft : LocallyOfFiniteType (e ≫ r) := hcomp ▸ hπ
    exact Stacks.AlgebraicGeometry.locallyOfFiniteType_of_comp_of_fppf e r

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Two schemes over an algebraic space have a scheme fibre product: a map from a test scheme
into the representing scheme is the same as a pair of maps to the two schemes agreeing in the
algebraic space. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_presentation_pullback_presheaf_scheme"]
theorem presentationPullbackPresheafScheme (A : AlgSpace.{u}) {X Y : Scheme.{u}}
    (f : yoneda.obj X ⟶ A.obj) (g : yoneda.obj Y ⟶ A.obj) :
    ∃ (P : Scheme.{u}) (pX : P ⟶ X) (pY : P ⟶ Y),
      yoneda.map pX ≫ f = yoneda.map pY ≫ g ∧
      ∀ (T : Scheme.{u}) (x : T ⟶ X) (y : T ⟶ Y),
        f.app (op T) x = g.app (op T) y → ∃! t : T ⟶ P, t ≫ pX = x ∧ t ≫ pY = y := by
  have hf : yoneda.relativelyRepresentable f :=
    A.property.representableDiagonal.relativelyRepresentable f
  have hpb := hf.isPullback g
  have hfst : yoneda.map (yoneda.preimage (hf.fst g)) = hf.fst g :=
    yoneda.map_preimage _
  refine ⟨hf.pullback g, yoneda.preimage (hf.fst g), hf.snd g, ?_, ?_⟩
  · rw [hfst]
    exact hpb.w
  intro T x y hxy
  have heq : yoneda.map x ≫ f = yoneda.map y ≫ g := by
    ext S s
    have hnat := congrArg (fun z => A.obj.map (op s) z) hxy
    have hf2 := NatTrans.naturality_apply f (op s) x
    have hg2 := NatTrans.naturality_apply g (op s) y
    simp only [yoneda_obj_map] at hf2 hg2
    simp only [NatTrans.comp_app, yoneda_map_app]
    exact hf2.trans (hnat.trans hg2.symm)
  refine ⟨yoneda.preimage (hpb.lift (yoneda.map x) (yoneda.map y) heq), ⟨?_, ?_⟩, ?_⟩
  · apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_preimage, hfst]
    exact hpb.lift_fst _ _ _
  · apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_preimage]
    exact hpb.lift_snd _ _ _
  · intro t' ht'
    apply yoneda.map_injective
    apply hpb.hom_ext
    · have e1 : yoneda.map t' ≫ hf.fst g = yoneda.map x := by
        rw [← hfst, ← yoneda.map_comp, ht'.1]
      have e2 : yoneda.map (yoneda.preimage (hpb.lift (yoneda.map x) (yoneda.map y) heq)) ≫
            hf.fst g = yoneda.map x := by
        rw [yoneda.map_preimage]
        exact hpb.lift_fst _ _ _
      rw [e1, e2]
    · have e1 : yoneda.map t' ≫ yoneda.map (hf.snd g) = yoneda.map y := by
        rw [← yoneda.map_comp, ht'.2]
      have e2 : yoneda.map (yoneda.preimage (hpb.lift (yoneda.map x) (yoneda.map y) heq)) ≫
            yoneda.map (hf.snd g) = yoneda.map y := by
        rw [yoneda.map_preimage]
        exact hpb.lift_snd _ _ _
      rw [e1, e2]

end HodgeAtoms.Stack

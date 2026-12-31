module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The point map from the scheme of an étale atlas is surjective. -/
@[blueprint "HodgeAtoms.Stack.etaleAtlas_points_surjective"]
theorem etaleAtlas_points_surjective {F : SchemePresheaf.{u}} {U : Scheme.{u}}
    (a : yoneda.obj U ⟶ F) (ha : EtaleAtlas a) :
    Function.Surjective (fun y : U => Points.map a (schemePoint U y)) := by
  intro p
  obtain ⟨ξ, rfl⟩ := Points.exists_rep p
  set g : yoneda.obj ξ.S ⟶ F := yonedaEquiv.symm ξ.x with hg
  -- the pullback of `a` along `g` is a scheme `W` with projections `π₁ : W ⟶ U`, `π₂ : W ⟶ ξ.S`
  set W : Scheme.{u} := ha.relativelyRepresentable.pullback g with hW
  set π₂ : W ⟶ ξ.S := ha.relativelyRepresentable.snd g with hπ₂
  set π₁ : W ⟶ U := ha.relativelyRepresentable.fst' g with hπ₁
  have hpb : IsPullback (yoneda.map π₁) (yoneda.map π₂) a g := by
    have hp := ha.relativelyRepresentable.isPullback g
    rw [← ha.relativelyRepresentable.map_fst' g] at hp
    exact hp
  -- ξ.S is the spectrum of a field, hence has a point
  obtain ⟨K, hK, ⟨e⟩⟩ := ξ.isSpecOfField
  have hne : Nonempty ξ.S := by
    have : Field ↥K := hK.toField
    obtain ⟨s⟩ : Nonempty (Spec K) := inferInstance
    exact ⟨e.inv s⟩
  -- the base change W ⟶ ξ.S is surjective, so W has a point
  have hsurj : Function.Surjective (fun w : W => π₂ w) :=
    (ha.surjective_snd g).surj
  obtain ⟨w⟩ : Nonempty W := by
    obtain ⟨s⟩ := hne
    obtain ⟨w, -⟩ := hsurj s
    exact ⟨w⟩
  set y : U := π₁ w
  refine ⟨y, ?_⟩
  -- the factorization of the residue field maps
  have hfac : W.fromSpecResidueField w ≫ π₁
      = Spec.map (π₁.residueFieldMap w) ≫ U.fromSpecResidueField y :=
    (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField π₁ w).symm
  -- one Rel step from the chart point at y straight to the representative ξ
  have step23 : Points.mk ⟨Spec (U.residueField y),
      ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, a.app _ (U.fromSpecResidueField y)⟩
      = Points.mk ξ := by
    apply Points.sound
    refine ⟨Spec (W.residueField w), ⟨W.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      Spec.map (Scheme.Hom.residueFieldMap π₁ w), W.fromSpecResidueField w ≫ π₂, ?_⟩
    have key : yonedaEquiv (yoneda.map (U.fromSpecResidueField y) ≫ a)
        = a.app (Opposite.op (Spec (U.residueField y))) (U.fromSpecResidueField y) := by
      rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    have hgx : yonedaEquiv g = ξ.x := Equiv.apply_symm_apply yonedaEquiv ξ.x
    have hmor : yoneda.map (W.fromSpecResidueField w ≫ π₂) ≫ g
        = yoneda.map (W.fromSpecResidueField w ≫ π₁) ≫ a := by
      rw [Functor.map_comp_assoc, ← hpb.w, ← Functor.map_comp_assoc]
    rw [← key, yonedaEquiv_naturality, ← Functor.map_comp_assoc, ← hfac,
      ← hgx, yonedaEquiv_naturality, congrArg yonedaEquiv hmor]
  show Points.map a (Points.mk ⟨Spec (U.residueField y),
      ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, U.fromSpecResidueField y⟩)
    = Points.mk ξ
  rw [Points.map_mk, step23]

end HodgeAtoms.Stack

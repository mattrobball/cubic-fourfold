module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

/-!
# An étale atlas of a fibre product of presheaves on schemes

If `X` and `Y` are presheaves on schemes admitting étale atlases `h_U ⟶ X`, `h_V ⟶ Y`, and `Z`
has representable diagonal, then the scheme `U ×_Z V` with its map to `X ×_Z Y` is an étale
atlas of the fibre product (Stacks Project, Lemma 65.7.2 (04T8), atlas part).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MorphismProperty
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms

namespace Stack

universe u

/-- If `X` and `Y` are presheaves on schemes with étale atlases and `Z` is a presheaf on schemes
with representable diagonal, then for all morphisms `f : X ⟶ Z`, `g : Y ⟶ Z` the fibre product
presheaf `X ×_Z Y` admits an étale atlas. -/
@[blueprint "def.stack_layer.alg_space_pullback.etale_atlas"]
theorem exists_etaleAtlas_pullback {X Y Z : SchemePresheaf.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hX : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ X), EtaleAtlas a)
    (hY : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ Y), EtaleAtlas b)
    (hZ : RepresentableDiagonal Z) :
    ∃ (W : Scheme.{u}) (c : yoneda.obj W ⟶ pullback f g), EtaleAtlas c := by
  obtain ⟨U, a, ha⟩ := hX
  obtain ⟨V, b, hb⟩ := hY
  have hr := hZ.relativelyRepresentable (a ≫ f)
  have sq := hr.isPullback (b ≫ g)
  -- The comparison map `U ×_Z V ⟶ X ×_Z Y` is a composite of an isomorphism and the map
  -- induced by `a` and `b` on fibre products.
  let m : pullback (a ≫ f) (b ≫ g) ⟶ pullback f g :=
    pullback.map (a ≫ f) (b ≫ g) f g a b (𝟙 _) (by simp) (by simp)
  refine ⟨hr.pullback (b ≫ g), sq.isoPullback.hom ≫ m, ?_⟩
  have key : ∀ (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderComposition]
      [Q.IsStableUnderBaseChange], MorphismProperty.presheaf Q a →
      MorphismProperty.presheaf Q b →
      MorphismProperty.presheaf Q (sq.isoPullback.hom ≫ m) := by
    intro Q _ _ hQa hQb
    have : (MorphismProperty.presheaf Q).IsStableUnderBaseChange :=
      relative_isStableUnderBaseChange Q
    rw [(MorphismProperty.presheaf Q).cancel_left_of_respectsIso]
    exact (MorphismProperty.presheaf Q).pullbackMap hQa hQb rfl rfl
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  exact ⟨key @Etale ha.etale hb.etale, key @Surjective ha.surjective hb.surjective⟩

end Stack

end HodgeAtoms

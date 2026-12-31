module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_site_cohomology.scheme_etale_comparison.scheme_etale_category_equivalence.essentially_surjective.etale_of_etale_on_etale_presentation.etale_surjective_precomposition_cancellation

public section
namespace HodgeAtoms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

universe u

/-- Étale-ness of a composite through a presheaf is read on any étale atlas: if
`b : h_W ⟶ F` is an étale atlas and the scheme morphism corresponding to `b ≫ q` is étale,
then for every étale atlas `a : h_U ⟶ F` the scheme morphism corresponding to `a ≫ q` is
étale. -/
@[blueprint "local_presentation_chart_cover_etale_of_atlas_comp"]
theorem etale_preimage_atlas_comp {F : SchemePresheaf.{u}} {U W V : Scheme.{u}}
    {a : yoneda.obj U ⟶ F} (ha : EtaleAtlas a) {b : yoneda.obj W ⟶ F} (hb : EtaleAtlas b)
    (q : F ⟶ yoneda.obj V) (hbq : Etale (yoneda.preimage (b ≫ q))) :
    Etale (yoneda.preimage (a ≫ q)) := by
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  set eU := ha.relativelyRepresentable.fst' b with heU
  set eW := ha.relativelyRepresentable.snd b with heW
  have sq : IsPullback (yoneda.map eU) (yoneda.map eW) a b :=
    ha.relativelyRepresentable.isPullback' b
  have heW' : Etale eW := ha.etale_snd b
  have heU' : Etale eU :=
    MorphismProperty.of_relative_map
      ((MorphismProperty.presheaf @Etale.{u}).of_isPullback sq.flip hb.etale)
  have hsurjU : Surjective eU :=
    MorphismProperty.of_relative_map
      ((MorphismProperty.presheaf @Surjective.{u}).of_isPullback sq.flip hb.surjective)
  have hγ : yoneda.map (yoneda.preimage (a ≫ q)) = a ≫ q := yoneda.map_preimage _
  have hu : yoneda.map (yoneda.preimage (b ≫ q)) = b ≫ q := yoneda.map_preimage _
  have heq : eU ≫ yoneda.preimage (a ≫ q) = eW ≫ yoneda.preimage (b ≫ q) := by
    apply yoneda.map_injective
    calc yoneda.map (eU ≫ yoneda.preimage (a ≫ q)) = yoneda.map eU ≫ (a ≫ q) := by
          rw [Functor.map_comp, hγ]
      _ = (yoneda.map eU ≫ a) ≫ q := (Category.assoc _ _ _).symm
      _ = (yoneda.map eW ≫ b) ≫ q := by rw [sq.w]
      _ = yoneda.map eW ≫ (b ≫ q) := Category.assoc _ _ _
      _ = yoneda.map (eW ≫ yoneda.preimage (b ≫ q)) := by rw [Functor.map_comp, hu]
  have hef : Etale (eU ≫ yoneda.preimage (a ≫ q)) := by
    rw [heq]
    have : Etale eW := heW'
    have : Etale (yoneda.preimage (b ≫ q)) := hbq
    infer_instance
  exact SmoothArtin.etale_surjective_precomposition_cancellation eU _ heU' hsurjU hef

end HodgeAtoms

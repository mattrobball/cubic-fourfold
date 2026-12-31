module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_incl_presheaf_etale_general
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_atlas_jointly_surjective_general
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleCover
import StacksFrontier.AlgebraicGeometry.Limits.SigmaDescent
import TauCeti.CategoryTheory.Limits.Shapes.Products

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v

/-- A morphism from a coproduct of algebraic spaces to `h_T` is smooth, read on an étale
presentation, as soon as each of its restrictions to the summands is. -/
@[blueprint "holds_via_some_smooth_of_cofan"]
theorem holdsViaSome_smooth_of_cofan {I : Type v} [Small.{u} I] {T : Scheme.{u}}
    {Z : I → AlgSpace.{u}} {W : AlgSpace.{u}} (ι : ∀ i, Z i ⟶ W)
    (hι : IsColimit (Cofan.mk W ι)) (f : W.obj ⟶ yoneda.obj T)
    (h : ∀ i, HoldsViaSome @Smooth ((ι i).hom ≫ f)) :
    HoldsViaSome @Smooth f := by
  classical
  -- Choose, for each summand, an étale presentation on which the restriction is smooth.
  have hπ : ∀ i, ∃ π : EtalePresentation (Z i).obj,
      Smooth (yoneda.preimage ((π.a ≫ (ι i).hom) ≫ f)) := by
    intro i
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists ((ι i).hom ≫ f)).1 (h i)
    exact ⟨π, by simpa [Category.assoc] using hπ⟩
  choose π hπ using hπ
  -- Reindex the family along an equivalence with a type in universe `u`.
  obtain ⟨J, ⟨e⟩⟩ := Small.equiv_small (α := I)
  have hι' : IsColimit (Cofan.mk W (fun j : J => ι (e.symm j))) := by
    simpa using (Cofan.mk W ι).isColimitOfEquiv hι e.symm
      (fun j => Iso.refl (Z (e.symm j)))
  -- The composite presentations are representable by étale morphisms.
  haveI : MorphismProperty.IsStableUnderComposition
      (@Etale : MorphismProperty Scheme.{u}) :=
    AlgebraicGeometry.Etale.instIsMultiplicativeScheme.toIsStableUnderComposition
  haveI : (MorphismProperty.presheaf @Etale).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition
      (P := (@Etale : MorphismProperty Scheme.{u})) (F := CategoryTheory.yoneda)
  have ha' : ∀ j : J,
      MorphismProperty.presheaf @Etale ((π (e.symm j)).a ≫ (ι (e.symm j)).hom) := fun j =>
    MorphismProperty.comp_mem _ _ _ (π (e.symm j)).isEtaleAtlas.etale
      (coproductIncl_presheaf_etale_general ι hι (e.symm j))
  -- Glue the composite presentations to a morphism from the coproduct of the presenting
  -- schemes, using that `W.obj` is a Zariski sheaf.
  have hZ : Presieve.IsSheaf Scheme.zariskiTopology W.obj :=
    Presieve.isSheaf_of_le _ (Precoverage.toGrothendieck_mono
      Scheme.zariskiPrecoverage_le_fppfPrecoverage)
      ((isSheaf_iff_isSheaf_of_type _ _).1 W.property.isSheaf)
  obtain ⟨b, hab⟩ := exists_yoneda_sigma_desc hZ
    (fun j : J => (π (e.symm j)).a ≫ (ι (e.symm j)).hom)
  have hb : yoneda.relativelyRepresentable b :=
    W.property.representableDiagonal.relativelyRepresentable b
  have hs : ∀ ⦃T' : Scheme.{u}⦄ (g : yoneda.obj T' ⟶ W.obj) (t : T'),
      ∃ j : J, t ∈ Set.range ((ha' j).rep.snd g) := by
    intro T' g t
    obtain ⟨j, hj⟩ := coproductAtlas_jointlySurjective_general (I := J)
      (Z := fun j : J => Z (e.symm j)) (W := W) (T := T')
      (fun j : J => ι (e.symm j)) hι' (fun j : J => π (e.symm j)) ha' g t
    exact ⟨j, hj⟩
  have hatlas : EtaleAtlas b := EtaleAtlas.of_sigma hb hab ha' hs
  refine (holdsViaSome_iff_exists f).2
    ⟨⟨∐ (fun j : J => (π (e.symm j)).U), b, hatlas⟩, ?_⟩
  -- The scheme morphism induced by `b ≫ f` is the coproduct descent of the components.
  have hdesc_eq : yoneda.preimage (b ≫ f) =
      Sigma.desc (fun j : J =>
        yoneda.preimage (((π (e.symm j)).a ≫ (ι (e.symm j)).hom) ≫ f)) := by
    apply (coproductIsCoproduct _).hom_ext
    intro j
    change Sigma.ι (fun j : J => (π (e.symm j)).U) j.as ≫ yoneda.preimage (b ≫ f) =
      Sigma.ι (fun j : J => (π (e.symm j)).U) j.as ≫ Sigma.desc _
    rw [Sigma.ι_comp_desc]
    apply yoneda.map_injective
    simp [← Category.assoc, hab j.as]
  show Smooth (yoneda.preimage (b ≫ f))
  rw [hdesc_eq]
  haveI : IsZariskiLocalAtSource (@Smooth : MorphismProperty Scheme.{u}) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
  exact IsZariskiLocalAtSource.sigmaDesc (fun j : J => hπ (e.symm j))

end HodgeAtoms.Stack

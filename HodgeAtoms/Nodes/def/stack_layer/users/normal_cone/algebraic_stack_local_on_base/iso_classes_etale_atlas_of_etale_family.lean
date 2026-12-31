module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleCover

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A presheaf of sets on the schemes of a universe `u` which is a sheaf for the fppf topology
and has a diagonal representable by schemes, and which is covered by a family of morphisms from
schemes that are étale as morphisms of presheaves and jointly surjective after every base change
to a scheme, admits an étale atlas from a scheme: there is a scheme `V` and a morphism
`h_V → F` which is representable by étale surjective morphisms of schemes. -/
@[blueprint "iso_classes_etale_atlas_of_etale_family"]
theorem iso_classes_etale_atlas_of_etale_family
    {F : SchemePresheaf.{u}}
    (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
    (hΔ : RepresentableDiagonal F)
    {ι : Type u} {U : ι → Scheme.{u}}
    (a : ∀ i, yoneda.obj (U i) ⟶ F)
    (ha : ∀ i, MorphismProperty.presheaf @Etale (a i))
    (hs : ∀ ⦃T : Scheme.{u}⦄ (g : yoneda.obj T ⟶ F) (x : T),
      ∃ i, x ∈ Set.range ((ha i).rep.snd g)) :
    ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ F), EtaleAtlas b := by
  have hZ : Presieve.IsSheaf Scheme.zariskiTopology F :=
    Presieve.isSheaf_of_le _ (Precoverage.toGrothendieck_mono
      Scheme.zariskiPrecoverage_le_fppfPrecoverage)
      ((CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).1 hF)
  obtain ⟨b, hab⟩ := exists_yoneda_sigma_desc hZ a
  let V : Scheme.{u} := ∐ U
  exact ⟨V, b, EtaleAtlas.of_sigma (hΔ.relativelyRepresentable b) hab ha hs⟩

end HodgeAtoms.Stack

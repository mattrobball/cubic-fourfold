module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import Mathlib.CategoryTheory.Sites.Limits

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- Transport separatedness over a scheme along an isomorphism of presheaves.
This is the arbitrary-universe version of isSeparatedHom_of_iso. -/
theorem IsSeparatedHom.of_iso_over {T : Scheme.{u}} {F G : SchemePresheaf.{u}}
    {p : F ⟶ yoneda.obj T} {q : G ⟶ yoneda.obj T} (hq : IsSeparatedHom q)
    (e : F ≅ G) (he : e.hom ≫ q = p) : IsSeparatedHom p := by
  unfold IsSeparatedHom at *
  have h : p ≫ 𝟙 _ = e.hom ≫ q := (Category.comp_id p).trans he.symm
  let d : pullback p p ≅ pullback q q :=
    asIso (pullback.map p p q q e.hom e.hom (𝟙 _) h h)
  have hd : e.hom ≫ pullback.diagonal q = pullback.diagonal p ≫ d.hom := by
    apply pullback.hom_ext <;> simp [d, pullback.map]
  have : (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion.{u}).RespectsIso :=
    MorphismProperty.relative_respectsIso (P := @AlgebraicGeometry.IsClosedImmersion.{u})
      (F := CategoryTheory.yoneda)
  exact (MorphismProperty.arrow_mk_iso_iff
    (P := MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion.{u})
    (Arrow.isoMk e d hd)).mpr hq

open StacksBridge

/-- The pointwise isomorphism presheaf has the sheaf, separation and presentation
properties required for extension over a smooth group. -/
theorem isomPointwise_geometry_of_dm {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {T : Scheme.{u}} (a b : StackInGroupoids.Hom (schemeStack T) X)
    (R : SpaceRep a b) (hsep : IsSeparatedHom R.isomToBase) :
    Presieve.IsSheaf Scheme.fppfTopology (isomPointwise a b) ∧
      IsSeparatedHom (isomPointwiseToBase a b) ∧
      ∃ π : EtalePresentation (isomPointwise a b),
        FormallyUnramified (yoneda.preimage (π.a ≫ isomPointwiseToBase a b)) ∧
        LocallyOfFiniteType (yoneda.preimage (π.a ≫ isomPointwiseToBase a b)) := by
  obtain ⟨e, _, he⟩ := isomSpace_iso_isomPointwise R
  have h : e.inv ≫ R.isomToBase = isomPointwiseToBase a b := by
    refine NatTrans.ext (funext fun Y => ConcreteCategory.ext_apply ?_)
    rintro ⟨p, i⟩
    exact (he Y p i).trans (isomPointwiseToBase_app a b Y ⟨p, i⟩).symm
  refine ⟨?_, IsSeparatedHom.of_iso_over hsep e.symm h, ?_⟩
  · apply (isSheaf_iff_isSheaf_of_type _ _).mp
    apply (Presheaf.isSheaf_of_iso_iff e).mp
    refine ObjectProperty.prop_limit (Presheaf.IsSheaf Scheme.fppfTopology)
      (parallelPair R.toSource R.toBase) ?_
    intro k
    cases k
    · exact R.isAlgebraicSpace.isSheaf
    · exact (isSheaf_iff_isSheaf_of_type _ (yoneda.obj T)).mpr
        (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
  · obtain ⟨π, hun, hlft⟩ := unramified_diagonal_of_dm X hX T a b R
    let π' : EtalePresentation (isomPointwise a b) :=
      ⟨π.U, π.a ≫ e.hom, π.isEtaleAtlas.comp_iso e⟩
    have hc : π'.a ≫ isomPointwiseToBase a b = π.a ≫ R.isomToBase := by
      change (π.a ≫ e.hom) ≫ _ = _
      rw [← h, Category.assoc, Iso.hom_inv_id_assoc]
    refine ⟨π', ?_⟩
    rw [hc]
    exact ⟨hun, hlft⟩

end HodgeAtoms.Stack

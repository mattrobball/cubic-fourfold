module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.strictify_represented_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_reindex_smooth
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.is_representable_with_postcomp_of_equivalence_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- Every face map of the strictified target relative Čech diagram of a representable
smooth morphism is representable smooth. -/
@[blueprint "relative_cech_diagram_smooth"]
theorem relativeCechDiagram_target_map_smooth
    {G H : SchPseudofunctor.{u}} (hG : IsGroupoidValued G) (hH : IsGroupoidValued H)
    (t : H ⟶ G) (ht : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth) t)
    {P : ObjectProperty (Scheme.{u}ᵒᵖ ⥤ Type u)}
    {B : SemiSimplexCategoryᵒᵖ → P.FullSubcategory}
    (d : ∀ n, Bicategory.Equivalence
      ((relativeCechDiagram.{u + 1, u, u, u + 1} (𝟙 G) t).obj ⟨n⟩)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (B n).obj))
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n) :
    IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
      (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1}
        ((strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (𝟙 G) t) B d).map φ).hom) := by
  let I : Type := Fin (k.unop.len + 1)
  let J : Type := Fin (n.unop.len + 1)
  let r : J → I := fun i => SemiSimplexCategory.homEquiv φ.unop i
  have hr : Function.Injective r := (SemiSimplexCategory.homEquiv φ.unop).injective
  have hreind : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
      (relativeCechReindex.{u + 1, u, u, u + 1} r (𝟙 G) t) :=
    relativeCechReindex_representableSmooth hG hH t ht r hr
  have hpre : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
      ((d k).inv ≫ relativeCechReindex.{u + 1, u, u, u + 1} r (𝟙 G) t) :=
    IsRepresentableWith.comp_equivalence (d k).symm hreind
  have hpost : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
      (((d k).inv ≫ relativeCechReindex.{u + 1, u, u, u + 1} r (𝟙 G) t) ≫ (d n).hom) :=
    isRepresentableWith_postcomp_of_equivalenceData hpre (d n).hom (d n).inv (d n).unit.symm (d n).counit
  have hassoc : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
      ((d k).inv ≫ relativeCechReindex.{u + 1, u, u, u + 1} r (𝟙 G) t ≫ (d n).hom) :=
    isRepresentableWith_of_iso (Bicategory.associator _ _ _) hpost
  obtain ⟨α, hα⟩ := Pseudofunctor.exists_eq_ofPresheafMap
    ((d k).inv ≫ relativeCechReindex.{u + 1, u, u, u + 1} r (𝟙 G) t ≫ (d n).hom)
  have hhom : homOfStrongTrans
      ((d k).inv ≫ relativeCechReindex.{u + 1, u, u, u + 1} r (𝟙 G) t ≫ (d n).hom) = α := by
    rw [hα]
    ext c x
    rfl
  change IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
    (Pseudofunctor.ofPresheafMap.{u + 1}
      (homOfStrongTrans
        ((d k).inv ≫ relativeCechReindex.{u + 1, u, u, u + 1} r (𝟙 G) t ≫ (d n).hom)))
  rw [hhom, ← hα]
  exact hassoc

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api

public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

/-- The first component of a relative Čech square point is the image of the
first component under the map of sources. -/
theorem relativeCechSquarePoint_fst {C : Type u} [Category.{v} C]
    {F G F' G' H H' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z}}
    {f : F ⟶ G} {f' : F' ⟶ G'} {h : G' ⟶ G} {h' : F' ⟶ F}
    {t : H ⟶ G} {t' : H' ⟶ G'} {b : H' ⟶ H}
    (comm : h' ≫ f ≅ f' ≫ h) (e : b ≫ t ≅ t' ≫ h)
    (I : Type) (W : LocallyDiscrete Cᵒᵖ)
    (x : (relativeCechLevel.{u, v, w, z} I f' t').obj W) :
    (relativeCechSquarePoint.{u, v, w, z} comm e I W x).fst = (h'.app W).toFunctor.obj x.fst := by
  rw [relativeCechSquarePoint_eq]

end HodgeAtoms.Stack

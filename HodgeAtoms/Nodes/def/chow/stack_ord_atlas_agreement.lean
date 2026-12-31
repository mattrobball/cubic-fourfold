module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement
import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_etale_refinement
public import HodgeAtoms.Nodes.def.stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlas

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The full branch order is invariant between pointed étale charts. With finite
normalization, it sums all points of the normalization fibre with residue degrees. -/
@[blueprint "stack_ord_atlas_agreement"]
theorem ordAtlas_eq_of_point_eq {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (ξ : StackPoints X) (f : (functionField X ξ)ˣ)
    {U V : Scheme.{u}} [IsLocallyNoetherian U] [IsLocallyNoetherian V]
    (p : StackInGroupoids.Hom (schemeStack U) X)
    (q : StackInGroupoids.Hom (schemeStack V) X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hq : IsRepresentableWith (HoldsViaSome @Etale) q)
    (x : U) (y : V) (hxy : StackPoints.ofScheme p x = StackPoints.ofScheme q y) :
    ordAtlas p x (f : functionField X ξ) = ordAtlas q y (f : functionField X ξ) := by
  obtain ⟨W, a, b, w, r, ha, hb, hax, hby, hra, hrb⟩ :=
    pointedEtaleChartRefinement p q hp hq x y hxy
  let _ : Etale a := ha
  let _ : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian a
  have left := ordAtlas_etale_refinement hX ξ f p hp a ha w r hra
  have right := ordAtlas_etale_refinement hX ξ f q hq b hb w r hrb
  rw [hax] at left
  rw [hby] at right
  exact left.symm.trans right

end HodgeAtoms.Stack

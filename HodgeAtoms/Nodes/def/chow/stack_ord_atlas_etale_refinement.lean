module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.branch_order_eq_length
import HodgeAtoms.Nodes.«def».chow.chart_refinement_fractions
import HodgeAtoms.Nodes.«def».chow.principal_length_etale_base_change
public import HodgeAtoms.Nodes.def.stack_layer.deligne_mumford_stack
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlas
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The full branch order on a pointed chart is invariant under étale scheme refinement. -/
@[blueprint "stack_ord_atlas_etale_refinement"]
theorem ordAtlas_etale_refinement {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (ξ : StackPoints X) (f : (functionField X ξ)ˣ)
    {U W : Scheme.{u}} [IsLocallyNoetherian U] [IsLocallyNoetherian W]
    (p : StackInGroupoids.Hom (schemeStack U) X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (a : W ⟶ U) (ha : Etale a) (w : W)
    (r : StackInGroupoids.Hom (schemeStack W) X)
    (hr : Nonempty (Pseudofunctor.StrongTrans.Modification r ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp p))) :
    ordAtlas r w (f : functionField X ξ) = ordAtlas p (a w) (f : functionField X ξ) := by
  rcases ordAtlas_refinement_fractions hX ξ f p hp a ha w r hr with hzero | h
  · exact hzero.1.trans hzero.2.symm
  obtain ⟨b, _hb, zB, _hw, _hcoA, _hcoB, hredA, hredB, hnoethA, hnoethB, hdimA, hdimB,
    hlocal, hflat, hclosed, c, d, c', d', _hrepA, _hrepB, hc, hc', _hcompat, hcross⟩ := h
  let A := (reducedClosedSubscheme (ordAtlasSupport ξ p)).presheaf.stalk (b zB)
  let B := (reducedClosedSubscheme (ordAtlasSupport ξ r)).presheaf.stalk zB
  let φ : A →+* B := (b.stalkMap zB).hom
  let _ := hredA
  let _ := hredB
  let _ := hnoethA
  let _ := hnoethB
  let _ := hdimA
  let _ := hdimB
  let _ : Algebra A B := φ.toAlgebra
  let _ : IsLocalHom (algebraMap A B) := hlocal
  let _ := hflat
  rw [hc, hc', branchOrder_eq_length, branchOrder_eq_length]
  have horders := congrArg (Ring.ord B) hcross
  rw [Ring.ord_mul B d'.property, Ring.ord_mul' B c'.property] at horders
  change Ring.ord B (algebraMap A B c.val) + Ring.ord B d'.val =
    Ring.ord B c'.val + Ring.ord B (algebraMap A B d.val) at horders
  rw [principalLength_baseChange hclosed, principalLength_baseChange hclosed] at horders
  have hn := congrArg ENat.toNat horders
  rw [ENat.toNat_add (Ring.ord_ne_top c.property) (Ring.ord_ne_top d'.property),
      ENat.toNat_add (Ring.ord_ne_top c'.property) (Ring.ord_ne_top d.property)] at hn
  omega

end HodgeAtoms.Stack

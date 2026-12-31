module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open MarkedCurveSections
namespace PrestableTheory.CurveModel

variable {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n : ℕ}
  {T : PrestableTheory Y n β} (m : T.CurveModel) {S : Scheme.{0}}

/-- The map to the target on a specified marked curve, via the given identification. -/
noncomputable abbrev domainValue (x : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op S⟩)
    {d : T.B.toSchPseudofunctor.obj ⟨op S⟩}
    (b : (T.p.app ⟨op S⟩).toFunctor.obj x ⟶ d) :
    (m.family d).space.left.obj ⟶ yoneda.obj Y.scheme :=
  let z := CoGrothendieck.mk S x
  let v := (stableMapFamily Y n β).obj z
  (m.familyMap (inv b)).hom ≫ (m.total z).hom ≫
    yoneda.map (v.fiber.of.obj.map ≫ pullback.fst Y.structureMap v.base.hom)

/-- A map on a marked curve is realized if it comes from a stable map of class β
with an identification of its domain with the given curve. -/
abbrev realizesDomainMap (d : T.B.toSchPseudofunctor.obj ⟨op S⟩)
    (v : (m.family d).space.left.obj ⟶ yoneda.obj Y.scheme) : Prop :=
  ∃ (x : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op S⟩)
    (b : (T.p.app ⟨op S⟩).toFunctor.obj x ⟶ d), m.domainValue x b = v

end PrestableTheory.CurveModel
end HodgeAtoms.Stack

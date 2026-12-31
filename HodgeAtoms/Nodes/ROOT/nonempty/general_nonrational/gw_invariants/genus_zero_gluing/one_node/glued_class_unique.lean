module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.base_equiv_class

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "dimY(" Y ")" => TopologicalSpace.dim (SmoothProjectiveComplexVariety.over Y).left
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
/-- The square of a scheme over the base. -/
local notation "sq(" Y ")" => Over.mk (pullback.fst (Over.hom Y) (Over.hom Y) ≫ Over.hom Y)
/-- The value of the stable maps at the mark `i`. -/
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))
/-- The map from the matched stack to `X` given by `x` on `P`. -/
local notation "matched(" test "," ι "," x "," X ")" =>
  ((show (StackOver.twoFibreProduct test ι).toOver ⟶ StackOver.toOver X from
    StackOver.twoFibreProductFst test ι ≫ x) : StackOver.Hom (StackOver.twoFibreProduct test ι) X)

/-- The virtual class of the maps from the glued curves is unique: the stacks of prestable curves are unique
up to equivalence, and the class depends only on the complex of the obstruction theory. -/
theorem IsGluedVirtualClass.unique {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
    {n₁ n₂ k : ℕ} {Q : StackOver (Spec (.of ℂ))} {x : StackOver.Hom Q M(Y,n₁,β₁)}
    {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)} {m : ℤ}
    {c c' : rationalChowGroup Q.X m} (hc : IsGluedVirtualClass x y g c)
    (hc' : IsGluedVirtualClass x y g c') : c = c' := by
  obtain ⟨T₁, T₂, T, D, b, hD, a₁, a₂, cart, hQ, q, ⟨h₁⟩, ⟨h₂⟩, E, ⟨i⟩, r₁, r₀, W, hd, rfl⟩ := hc.exists_theory
  obtain ⟨T₁', T₂', T', D', b', hD', a₁', a₂', cart', hQ', q', ⟨h₁'⟩, ⟨h₂'⟩, E', ⟨i'⟩, s₁, s₀, W', hd', rfl⟩ :=
    hc'.exists_theory
  obtain ⟨⟨w₁, hw₁, ⟨c₁⟩⟩, -⟩ := T₁.exists_equiv T₁'
  obtain ⟨⟨w₂, hw₂, ⟨c₂⟩⟩, -⟩ := T₂.exists_equiv T₂'
  obtain ⟨-, ⟨j⟩⟩ := T.exists_equiv T'
  obtain ⟨w, hw, cell⟩ := exists_equiv_of_products cart cart' w₁ hw₁ w₂ hw₂ q q'
    ⟨Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) h₁ w₁.left ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) x.left T₁.p w₁.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) x.left c₁ ≪≫ h₁'.symm⟩
    ⟨Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) h₂ w₂.left ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) y.left T₂.p w₂.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) y.left c₂ ≪≫ h₂'.symm⟩
  exact behrendFantechiVirtualClass_eq_of_baseEquiv hQ hD hD' q q' w hw cell E E' W W'
    ⟨i ≪≫ (dmStackDerivedPullback g.left T.theory.hM hQ.1).mapIso j ≪≫ i'.symm⟩ hd hd'

end HodgeAtoms

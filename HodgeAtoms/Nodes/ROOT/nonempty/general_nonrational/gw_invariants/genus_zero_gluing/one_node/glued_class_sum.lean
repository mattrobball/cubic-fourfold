module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_product_theory

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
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
/-- The composite of two maps over the base. -/
local notation "over(" Q "," P "," X ";" f "," x ")" => ((@CategoryStruct.comp _ _ (StackOver.toOver Q)
  (StackOver.toOver P) (StackOver.toOver X) f x : _) : StackOver.Hom Q X)

/-- An isomorphism of maps to `P` gives one after composition with `x`. -/
theorem nonempty_cell_over {Q' Q P X : StackOver (Spec (.of ℂ))} (q : StackOver.Hom Q' Q)
    (f : StackOver.Hom Q P) (f' : StackOver.Hom Q' P) (x : StackOver.Hom P X)
    (h : Nonempty (Cell(Q'.X, P.X; q.left.vcomp f.left, f'.left))) :
    Nonempty (Cell(Q'.X, X.X; q.left.vcomp over(Q,P,X;f,x).left, over(Q',P,X;f',x).left)) :=
  h.map fun h => (Bicategory.associator (B := SchPseudofunctor.{0}) q.left f.left x.left).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) h x.left

/-- Let `E` be the sum of the obstruction theories of the two pieces on `P`, over `D`. A theory over `D`
on a stack `Q` over `P`, whose complex is the pullback of the obstruction complex of the glued
stable maps, gives the virtual class of the maps from the glued curves. -/
theorem IsGluedVirtualClass.of_sum {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
    {n₁ n₂ k : ℕ} {P Q D : StackOver (Spec (.of ℂ))} {x : StackOver.Hom P M(Y,n₁,β₁)}
    {y : StackOver.Hom P M(Y,n₂,β₂)} {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂}
    (T : PrestableTheory Y k β) {hP : IsDeligneMumford P.X} {b : ℤ}
    (hD : SmoothAlgebraicStackOfDimension D b) {a₁ : StackOver.Hom D T₁.base}
    {a₂ : StackOver.Hom D T₂.base} {p : StackOver.Hom P D}
    {E : RelativePerfectObstructionTheory (X := P.X) (Y := D.X) p.left hP hD.1}
    (hE : IsPrestableProduct T₁ T₂ x y a₁ a₂ p E) (f : StackOver.Hom Q P)
    (g : StackOver.Hom Q M(Y,k,β)) (hQ : IsSeparatedDMFiniteType Q)
    (E' : RelativePerfectObstructionTheory (X := Q.X) (Y := D.X) over(Q,P,D;f,p).left hQ.1 hD.1)
    (iso : Nonempty (@Iso (DerivedCategory.{1} (DifferentialStackModules Q.X)) inferInstance
      (DerivedCategory.Q.obj E'.resolution) ((dmStackDerivedPullback g.left T.theory.hM hQ.1).obj
        (DerivedCategory.Q.obj T.theory.pot.resolution))))
    {r₁ r₀ : ℕ} (W : BehrendFantechiConeWitness (E := E') hQ hD over(Q,P,D;f,p) r₁ r₀) {m : ℤ}
    (hd : b + (r₀ : ℤ) - r₁ = m) {c : rationalChowGroup Q.X m}
    (hc : c = rationalChowReindex hd (behrendFantechiVirtualClass hQ hD over(Q,P,D;f,p) E' W)) :
    IsGluedVirtualClass over(Q,P,M(Y,n₁,β₁);f,x) over(Q,P,M(Y,n₂,β₂);f,y) g c := by
  obtain ⟨e₁, e₂, -⟩ := hE.exists_sum
  exact ⟨T₁, T₂, T, D, b, hD, a₁, a₂, hE.cartesian, hQ, over(Q,P,D;f,p),
    ⟨Bicategory.associator (B := SchPseudofunctor.{0}) f.left p.left a₁.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f.left e₁.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) f.left x.left T₁.p).symm⟩,
    ⟨Bicategory.associator (B := SchPseudofunctor.{0}) f.left p.left a₂.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f.left e₂.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) f.left y.left T₂.p).symm⟩,
    E', iso, r₁, r₀, W, hd, hc⟩

end HodgeAtoms

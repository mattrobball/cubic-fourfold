module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_product_theory
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_pot
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.diagonal_pullback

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
/-- The square of a scheme over the base. -/
local notation "sq(" Y ")" => Over.mk (pullback.fst (Over.hom Y) (Over.hom Y) ≫ Over.hom Y)
/-- The value of the stable maps at the mark `i`. -/
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

/-- **The class of the glued maps along the diagonal.** Let `P` be the product of the stacks of stable
maps of the two pieces and let `z` be the Behrend–Fantechi class of the sum of the two theories. On the
locus where the two values at the node agree, the refined Gysin pullback of `z` along the diagonal
of `Y` is the virtual class of the maps from the glued curves. -/
theorem isGluedVirtualClass_refinedGysin {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
    (hβ : β₁ + β₂ = β) {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {P D : StackOver (Spec (.of ℂ))} (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P M(Y,n₁,β₁)) (y : StackOver.Hom P M(Y,n₂,β₂))
    (xy : IsTwoCartesian x.left y.left M(Y,n₁,β₁).toBase M(Y,n₂,β₂).toBase)
    (T₁ : PrestableTheory Y n₁ β₁) (T₂ : PrestableTheory Y n₂ β₂)
    (hD : SmoothAlgebraicStackOfDimension D ((n₁ : ℤ) - 3 + ((n₂ : ℤ) - 3)))
    (a₁ : StackOver.Hom D T₁.base) (a₂ : StackOver.Hom D T₂.base) (p : StackOver.Hom P D)
    (E : RelativePerfectObstructionTheory (X := P.X) (Y := D.X) p.left hP.1 hD.1)
    (hE : IsPrestableProduct T₁ T₂ x y a₁ a₂ p E) {r₁ r₀ : ℕ}
    (W : BehrendFantechiConeWitness (E := E) hP hD p r₁ r₀)
    (hd : (n₁ : ℤ) - 3 + ((n₂ : ℤ) - 3) + (r₀ : ℤ) - r₁ =
      descendantCycleDim Y n₁ (fun _ => 0) β₁ + descendantCycleDim Y n₂ (fun _ => 0) β₂)
    (hY : IsSeparatedDMFiniteType (schemeOverStack Y.over))
    (hT : IsSeparatedDMFiniteType (schemeOverStack sq(Y.over)))
    (smooth : SmoothAlgebraicStackOfDimension (schemeOverStack Y.over) dimY(Y))
    (test : StackOver.Hom P (schemeOverStack sq(Y.over)))
    (i : StackOver.Hom (schemeOverStack Y.over) (schemeOverStack sq(Y.over)))
    (hi₀ : i.left = schemeStackMap (pullback.lift (𝟙 Y.over.left) (𝟙 Y.over.left) rfl))
    (hi : IsStackRegularClosedImmersionOfCodimension dimY(Y) i.left)
    (hv₁ : Nonempty (Cell(P.X, schemeStack Y.over.left;
      test.left.vcomp (schemeStackMap (pullback.fst Y.over.hom Y.over.hom)),
      x.left.vcomp value(Y,n₁,β₁,i₁))))
    (hv₂ : Nonempty (Cell(P.X, schemeStack Y.over.left;
      test.left.vcomp (schemeStackMap (pullback.snd Y.over.hom Y.over.hom)),
      y.left.vcomp value(Y,n₂,β₂,i₂))))
    (g : StackOver.Hom (StackOver.twoFibreProduct test i) M(Y,k,β))
    (G : OneNodeCutGluing Y i₁ i₂ e
      over(StackOver.twoFibreProduct test i,P,M(Y,n₁,β₁);StackOver.twoFibreProductFst test i,x)
      over(StackOver.twoFibreProduct test i,P,M(Y,n₂,β₂);StackOver.twoFibreProductFst test i,y) g)
    (z : rationalChowGroup P.X
      (descendantCycleDim Y n₁ (fun _ => 0) β₁ + descendantCycleDim Y n₂ (fun _ => 0) β₂))
    (hz : z = rationalChowReindex hd (behrendFantechiVirtualClass hP hD p E W)) :
    IsGluedVirtualClass
      over(StackOver.twoFibreProduct test i,P,M(Y,n₁,β₁);StackOver.twoFibreProductFst test i,x)
      over(StackOver.twoFibreProduct test i,P,M(Y,n₂,β₂);StackOver.twoFibreProductFst test i,y) g
      (refinedGysin hY hT hP i test dimY(Y) hi _ z) := by
  have hS := (schemeStack_isDeligneMumford (Spec (CommRingCat.of ℂ))).isAlgebraicStack
  obtain ⟨T, E', iso, s₁, s₀, W', hd', ε₁, ε₂, d₁, d₂, A, Ω, hΩ, φ, tri, node⟩ :=
    exists_gluedTheory hβ hP x y xy T₁ T₂ hD a₁ a₂ p E hE hY hT hS test i hi₀ hv₁ hv₂ g G
  have hdd : (n₁ : ℤ) - 3 + ((n₂ : ℤ) - 3) + (r₀ : ℤ) - r₁ - (dimY(Y) : ℕ) =
      (n₁ : ℤ) - 3 + ((n₂ : ℤ) - 3) + (s₀ : ℤ) - s₁ :=
    (congrArg (· - ((dimY(Y) : ℕ) : ℤ)) hd).trans hd'.symm
  refine IsGluedVirtualClass.of_sum T hD hE (StackOver.twoFibreProductFst test i) g
    (twoFibreProduct_dmFiniteType hY hT hP i test) E' iso W' hd' ?_
  rw [hz, refinedGysin_reindex hY hT hP i test _ hi hd (congrArg (· - ((dimY(Y) : ℕ) : ℤ)) hd),
    ← behrendFantechiVirtualClass_diagonalPullback hP hY hT hD smooth hS p test i hi₀ hi E W _ rfl E' W'
      ε₁ ε₂ d₁ d₂ A Ω hΩ φ tri node hdd]
  exact (rationalChowReindex_trans_apply _ _ _).symm

end HodgeAtoms

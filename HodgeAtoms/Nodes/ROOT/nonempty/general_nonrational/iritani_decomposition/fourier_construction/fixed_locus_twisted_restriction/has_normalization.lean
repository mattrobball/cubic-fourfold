module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_pullback
public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)


local notation "cmp" => @CategoryStruct.comp (Over (schemeStack base)) inferInstance _ _ _
local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))

variable {X : StackOver base} (Y : SmoothProjectiveComplexVariety)
  (n k : ℕ) (m : Fin (n+1) → ℕ) {W : Fin (n+1) → SmoothProjectiveComplexVariety}
  {f : ∀ i, (W i).over ⟶ Y.over} (β : ∀ i, H₂(W i))
  (u : Fin n ↪ Fin (m 0)) (v : ∀ r : Fin n, Fin (m r.succ))
  (c : Fin k → Fin (n+1)) (a : ∀ l, Fin (m (c l)))
  (x : ∀ i, StackOver.Hom X M(W i,m i,β i))
  {d : H₂(Y)} (g : StackOver.Hom X M(Y,k,d))

/-- Normalization over every separated finite type DM test of a projected
family. Its second arrow is the signed difference of the two evaluations
at each node. Every surviving mark evaluates through its own component. -/
def bigJFixed_hasNormalization : Prop :=
  ∀ {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    (j : StackOver.Hom Q X) (Ω : DifferentialStackModules (schemeStack Y.scheme))
    (_ : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf Ret[schemeStack Y.scheme]) Ω),
  let Z := complexDual ((DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y.scheme)) 0).obj Ω)
  let G := cmp j g
  let p := fun i => cmp j (x i)
  let T := fun t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme) =>
    (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z
  let y := fun i l => (p i).left.vcomp ev(W i,m i,β i,f i,l)
  let z := fun l => G.left.vcomp ev(Y,k,d,𝟙 Y.over,l)
  ∀ (A : D[Q.X]) (B : Fin (n+1) → D[Q.X])
    (w : ∀ (l : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
      Cell(Q.X,schemeStack Y.scheme; z l,t) → (A ⟶ T t))
    (b : ∀ i (l : Fin (m i)) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
      Cell(Q.X,schemeStack Y.scheme; y i l,t) → (B i ⟶ T t)),
  bigJFixed_isMarkedPullback hQ Z (𝟙 Y.over) G A w →
  (∀ i, bigJFixed_isMarkedPullback hQ Z (f i) (p i) (B i) (b i)) →
  ∀ (t : Fin n → StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
    (L : ∀ r, Cell(Q.X,schemeStack Y.scheme; y 0 (u r), t r))
    (R : ∀ r, Cell(Q.X,schemeStack Y.scheme; y r.succ (v r), t r)),
  let N := fun r => T (t r)
  let diff : (⨁ B) ⟶ (⨁ N) := biproduct.lift fun r =>
    biproduct.π B 0 ≫ b 0 (u r) (t r) (L r) -
    biproduct.π B r.succ ≫ b r.succ (v r) (t r) (R r)
  ∃ (res : ∀ i, A ⟶ B i) (δ : (⨁ N) ⟶ A⟦(1 : ℤ)⟧),
    Triangle.mk (biproduct.lift res) diff δ ∈ distTriang _ ∧
    ∀ (l : Fin k) (s : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
      (ε : Cell(Q.X,schemeStack Y.scheme; z l,s))
      (η : Cell(Q.X,schemeStack Y.scheme; y (c l) (a l),s)),
      w l s ε = res (c l) ≫ b (c l) (a l) s η

/-- Expand the marked normalization property on a given ordered family. -/
theorem bigJFixed_hasNormalization_iff :
    bigJFixed_hasNormalization Y n k m (W := W) (f := f) β u v c a x g ↔
  ∀ {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    (j : StackOver.Hom Q X) (Ω : DifferentialStackModules (schemeStack Y.scheme))
    (_ : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf Ret[schemeStack Y.scheme]) Ω),
  let Z := complexDual ((DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y.scheme)) 0).obj Ω)
  let G := cmp j g
  let p := fun i => cmp j (x i)
  let T := fun t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme) =>
    (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z
  let y := fun i l => (p i).left.vcomp ev(W i,m i,β i,f i,l)
  let z := fun l => G.left.vcomp ev(Y,k,d,𝟙 Y.over,l)
  ∀ (A : D[Q.X]) (B : Fin (n+1) → D[Q.X])
    (w : ∀ (l : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
      Cell(Q.X,schemeStack Y.scheme; z l,t) → (A ⟶ T t))
    (b : ∀ i (l : Fin (m i)) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
      Cell(Q.X,schemeStack Y.scheme; y i l,t) → (B i ⟶ T t)),
  bigJFixed_isMarkedPullback hQ Z (𝟙 Y.over) G A w →
  (∀ i, bigJFixed_isMarkedPullback hQ Z (f i) (p i) (B i) (b i)) →
  ∀ (t : Fin n → StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
    (L : ∀ r, Cell(Q.X,schemeStack Y.scheme; y 0 (u r), t r))
    (R : ∀ r, Cell(Q.X,schemeStack Y.scheme; y r.succ (v r), t r)),
  let N := fun r => T (t r)
  let diff : (⨁ B) ⟶ (⨁ N) := biproduct.lift fun r =>
    biproduct.π B 0 ≫ b 0 (u r) (t r) (L r) -
    biproduct.π B r.succ ≫ b r.succ (v r) (t r) (R r)
  ∃ (res : ∀ i, A ⟶ B i) (δ : (⨁ N) ⟶ A⟦(1 : ℤ)⟧),
    Triangle.mk (biproduct.lift res) diff δ ∈ distTriang _ ∧
    ∀ (l : Fin k) (s : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
      (ε : Cell(Q.X,schemeStack Y.scheme; z l,s))
      (η : Cell(Q.X,schemeStack Y.scheme; y (c l) (a l),s)),
      w l s ε = res (c l) ≫ b (c l) (a l) s η := Iff.rfl

end HodgeAtoms.Stack

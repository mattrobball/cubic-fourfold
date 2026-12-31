module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_normalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.maps_restrict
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

open Opposite MarkedCurveSections
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)

variable {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
  {Y W : SmoothProjectiveComplexVariety}
  (Z : D[schemeStack Y.scheme]) {k : ℕ} {β : H₂(W)} (i : W.over ⟶ Y.over)
  (x : StackOver.Hom Q M(W,k,β))
  (E : D[Q.X])
  (v : ∀ (j : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
    Cell(Q.X,schemeStack Y.scheme; x.left.vcomp (value(W,k,β,j).vcomp (schemeStackMap i.left)), t) →
      (E ⟶ (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z))

/-- A complex on the test stack and its evaluations are pulled back
from the universal stable map, using the actual sections at its marks.
The target map also allows postcomposition from the central variety. -/
def bigJFixed_isMarkedPullback : Prop :=
  ∃ (T : PrestableTheory W k β) (μ : T.CurveModel),
  let M₀ := M(W,k,β).X
  let U := twoFibreProductStack T.p T.q
  let π : StackInGroupoids.Hom U M₀ := fst(T.p,T.q)
  ∃ (F : StackInGroupoids.Hom U (schemeStack Y.scheme)),
  F = T.theory.F.vcomp (schemeStackMap i.left) ∧
  ∃ e : E ≅ (dmStackDerivedPullback x.left T.theory.hM hQ.1).obj
    ((R*(π,T.theory.hM,T.theory.hU)).obj ((dmStackDerivedPullback F (SDM Y.scheme) T.theory.hU).obj Z)),
  ∀ j : Fin k,
  let y := value(W,k,β,j).vcomp (schemeStackMap i.left)
  ∃ (s : StackInGroupoids.Hom M₀ U)
    (c : Cell(M₀,M₀; Pseudofunctor.StrongTrans.id M₀.toSchPseudofunctor, s.vcomp π))
    (η : Cell(M₀,schemeStack Y.scheme; s.vcomp F, y)),
    (∀ (S : Scheme.{0}) (d : M₀.toSchPseudofunctor.obj ⟨op S⟩),
      μ.point T.p S (fib[s,⟨op S⟩].obj d) ≫
        μ.familyMap (fib[T.p,⟨op S⟩].map ((c.inv.as.app ⟨op S⟩).toNatTrans.app d)) =
      (μ.family (fib[T.p,⟨op S⟩].obj d)).marking j) ∧
    ∀ (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
      (ζ : Cell(Q.X,schemeStack Y.scheme; x.left.vcomp y,t)),
    v j t ζ = e.hom ≫ (dmStackDerivedPullback x.left T.theory.hM hQ.1).map
      (mapValue T.theory.hM T.theory.hU (SDM Y.scheme) π F s c η Z) ≫
      ((dmDerivedPullbackCompIso y x.left (SDM Y.scheme) T.theory.hM hQ.1).symm ≪≫
        dmEtaleDerivedTwoMorphism (SDM Y.scheme) hQ.1 ζ).hom.app Z

/-- Read off the common prestable square, its sections and the comparison
with all their values after changing base. -/
theorem bigJFixed_isMarkedPullback_iff :
    bigJFixed_isMarkedPullback hQ Z i x E v ↔
  ∃ (T : PrestableTheory W k β) (μ : T.CurveModel),
  let M₀ := M(W,k,β).X
  let U := twoFibreProductStack T.p T.q
  let π : StackInGroupoids.Hom U M₀ := fst(T.p,T.q)
  ∃ (F : StackInGroupoids.Hom U (schemeStack Y.scheme)),
  F = T.theory.F.vcomp (schemeStackMap i.left) ∧
  ∃ e : E ≅ (dmStackDerivedPullback x.left T.theory.hM hQ.1).obj
    ((R*(π,T.theory.hM,T.theory.hU)).obj ((dmStackDerivedPullback F (SDM Y.scheme) T.theory.hU).obj Z)),
  ∀ j : Fin k,
  let y := value(W,k,β,j).vcomp (schemeStackMap i.left)
  ∃ (s : StackInGroupoids.Hom M₀ U)
    (c : Cell(M₀,M₀; Pseudofunctor.StrongTrans.id M₀.toSchPseudofunctor, s.vcomp π))
    (η : Cell(M₀,schemeStack Y.scheme; s.vcomp F, y)),
    (∀ (S : Scheme.{0}) (d : M₀.toSchPseudofunctor.obj ⟨op S⟩),
      μ.point T.p S (fib[s,⟨op S⟩].obj d) ≫
        μ.familyMap (fib[T.p,⟨op S⟩].map ((c.inv.as.app ⟨op S⟩).toNatTrans.app d)) =
      (μ.family (fib[T.p,⟨op S⟩].obj d)).marking j) ∧
    ∀ (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
      (ζ : Cell(Q.X,schemeStack Y.scheme; x.left.vcomp y,t)),
    v j t ζ = e.hom ≫ (dmStackDerivedPullback x.left T.theory.hM hQ.1).map
      (mapValue T.theory.hM T.theory.hU (SDM Y.scheme) π F s c η Z) ≫
      ((dmDerivedPullbackCompIso y x.left (SDM Y.scheme) T.theory.hM hQ.1).symm ≪≫
        dmEtaleDerivedTwoMorphism (SDM Y.scheme) hQ.1 ζ).hom.app Z := Iff.rfl

end HodgeAtoms.Stack

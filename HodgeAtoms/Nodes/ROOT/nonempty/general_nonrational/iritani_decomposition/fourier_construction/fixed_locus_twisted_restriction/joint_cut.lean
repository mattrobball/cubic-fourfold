module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.orbit_binary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_sections

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_domain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stack_product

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


local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
local notation "St" => StackInGroupoids.toSchPseudofunctor
open CategoryTheory.Bicategory MarkedCurveSections
variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
    {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {Q : StackOver (Spec (.of ℂ))}
    {P₁ : PrestableTheory Y n₁ β₁} {P₂ : PrestableTheory Y n₂ β₂} {P : PrestableTheory Y k β}

set_option cleanup.letToHave false in
/-- For the prescribed three curve models, the product of the prestable bases
admits a joint lift of the two domain maps. The gluing cell and the node family
use the very same lift. -/
theorem bigJFixed_joint_cut
    (μ : P.CurveModel) (μ₁ : P₁.CurveModel) (μ₂ : P₂.CurveModel)
    (x : StackOver.Hom Q M(Y,n₁,β₁)) (y : StackOver.Hom Q M(Y,n₂,β₂)) (g : StackOver.Hom Q M(Y,k,β))
    (G : OneNodeCutGluing Y i₁ i₂ e x y g) :
    ∃ (D : StackOver base) (a₁ : StackOver.Hom D P₁.base) (a₂ : StackOver.Hom D P₂.base)
      (q : StackOver.Hom Q D) (γ : StackOver.Hom D P.base)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (e₁ : Cell(Q.X, P₁.B; x.left.vcomp P₁.p, q.left.vcomp a₁.left))
    (e₂ : Cell(Q.X, P₂.B; y.left.vcomp P₂.p, q.left.vcomp a₂.left))
    (c : Cell(Q.X, P.B; g.left.vcomp P.p, q.left.vcomp γ.left))
      (N : OneNodeFamily (pulledCurves γ.left P.q) (pulledCurves a₁.left P₁.q) (pulledCurves a₂.left P₂.q)),
      SmoothAlgebraicStackOfDimension D ((n₁ : ℤ) - 3 + ((n₂ : ℤ) - 3)) ∧
      IsTwoCartesian a₁.left a₂.left P₁.base.toBase P₂.base.toBase ∧
      IsGluedCell μ μ₁ μ₂ G H e₁ e₂ c ∧
      N.IsGluingOf (m := μ.toCurveStackModel) (m₁ := μ₁.toCurveStackModel)
        (m₂ := μ₂.toCurveStackModel) H := by
  obtain ⟨D,a₁,a₂,hD,cart,lift⟩ := exists_stackProduct P₁.theory.hB_dim P₂.theory.hB_dim
  obtain ⟨q,⟨e₁⟩,⟨e₂⟩⟩ := lift Q
    (@CategoryStruct.comp _ _ Q.toOver M(Y,n₁,β₁).toOver P₁.base.toOver x P₁.map)
    (@CategoryStruct.comp _ _ Q.toOver M(Y,n₂,β₂).toOver P₂.base.toOver y P₂.map)
  obtain ⟨γ,⟨H⟩⟩ := exists_gluedBase i₁ i₂ e μ μ₁ μ₂ a₁ a₂
  obtain ⟨c,hc⟩ := exists_gluedCell μ μ₁ μ₂ G H e₁ e₂
  obtain ⟨N,hN⟩ := exists_nodeFamily hD.1 ⟨eqToIso ((Over.w a₁).trans (Over.w γ).symm)⟩
    ⟨eqToIso ((Over.w a₂).trans (Over.w γ).symm)⟩ H
  exact ⟨D,a₁,a₂,q,γ,H,e₁,e₂,c,N,hD,cart,hc,hN⟩

end HodgeAtoms.Stack

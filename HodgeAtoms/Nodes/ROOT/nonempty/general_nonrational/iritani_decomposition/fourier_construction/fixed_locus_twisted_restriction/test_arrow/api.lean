module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_arrow
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_arrow

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf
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
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
open CategoryTheory.Bicategory

open TauCeti.AlgebraicGeometry.Spaces
local notation "base" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β



variable {Y : SmoothProjectiveComplexVariety} {k : ℕ} {β : H₂(Y)}
    {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    (A : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φY : K ≅ A.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    (P : PrestableTheory Y k β) (g : StackOver.Hom Q M(Y,k,β))
    {U : D[Q.X]}
    (ew : U ≅ (dmStackDerivedPullback g.left P.theory.hM hQ.1).obj
      ((R*(fst(P.p,P.q),P.theory.hM,P.theory.hU)).obj
        ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K))))
    (G : RelativeDmCotangentPresentation (g.left.vcomp P.p))
    (ψ : complexDual U ⟶ G.cotangentObject hQ.1 P.theory.hB)

/-- Express the obstruction arrow by the recovered pairing and the specified section isomorphism. -/
theorem bigJFixed_test_arrow_iff :
    bigJFixed_test_arrow hQ A φY P g ew G ψ ↔
    let proj : St (twoFibreProductStack P.p P.q) ⟶ St M(Y,k,β).X := fst(P.p,P.q)
    let W := (R*(proj,P.theory.hM,P.theory.hU)).obj
      ((dmStackDerivedPullback P.theory.F (SDM Y.scheme) P.theory.hU).obj (complexDual K))
    let H := dmStackDerivedPullback g.left P.theory.hM hQ.1
    ∃ (Θ : DerivedCategory.Q.obj P.theory.pot.resolution ≅ complexDual W)
      (hχ : IsIso (dualPullback P.theory.hM hQ.1 g.left W)),
      bigJFixed_curve_recovery P.theory A φY Θ ∧
      ψ = complexDualMap ew.inv ≫ @inv _ _ _ _ (dualPullback P.theory.hM hQ.1 g.left W) hχ ≫
        H.map (Θ.inv ≫ P.theory.pot.morphism) ≫
        (RelativeDmCotangentDescent P.theory.hM hQ.1 P.theory.hB P.theory.hB
          P.p (g.left.vcomp P.p) g.left (𝟙 _) (ρ_ _).symm P.theory.pot.presentation G).val := Iff.rfl

end HodgeAtoms.Stack

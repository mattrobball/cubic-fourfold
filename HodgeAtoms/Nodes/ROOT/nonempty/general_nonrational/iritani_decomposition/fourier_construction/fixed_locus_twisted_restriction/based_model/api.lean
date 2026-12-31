module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_model
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_model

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
    (v : Cell(Q.X,P.B;g.left.vcomp P.p,g.left.vcomp P.p))
    {G D₀ : D[Q.X]} (t : G ⟶ D₀) (l : G ⟶ G) (ψ : complexDual U ⟶ G)
    (H : RelativeDmCotangentPresentation Q.toBase)
    (p : H.cotangentObject hQ.1 (SDM base).isAlgebraicStack ⟶ G)
    (m : D₀ ⟶ (H.cotangentObject hQ.1 (SDM base).isAlgebraicStack)⟦(1 : ℤ)⟧)

/-- Expose all the comparisons with one reference absolute presentation. -/
theorem bigJFixed_based_model_iff :
    bigJFixed_based_model hQ A φY P g ew v t l ψ H p m ↔
    let f := g.left.vcomp P.p
    ∃ (L : RelativeDmCotangentPresentation f)
      (F : RelativeDmCotangentPresentation (f.vcomp P.theory.b))
      (T : StackCotangentTransitivityForComposite f P.theory.b hQ.1 P.theory.hB
        (SDM base).isAlgebraicStack L F)
      (a : G ≅ L.cotangentObject hQ.1 P.theory.hB)
      (j : D₀ ≅ T.pullback⟦(1 : ℤ)⟧),
      F.base = schemeStackSmoothAtlas base ∧
      t ≫ j.hom = a.hom ≫ T.transitivity ∧
      l ≫ a.hom = a.hom ≫ bigJFixed_loop_map (X := Q.X) (C := P.B) (D := P.B)
        (p := f) (q := f) hQ.1 P.theory.hB P.theory.hB (𝟙 _)
        ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) f) ≪≫ v ≪≫
          (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) f).symm) L L ∧
      bigJFixed_test_arrow hQ A φY P g ew L (ψ ≫ a.hom) ∧
      ∃ (e : Cell(Q.X,schemeStack base;
          (Pseudofunctor.StrongTrans.id (St Q.X)).vcomp Q.toBase,f.vcomp P.theory.b))
        (d : Cell(Q.X,schemeStack base;
          (Pseudofunctor.StrongTrans.id (St Q.X)).vcomp (f.vcomp P.theory.b),
          Q.toBase.vcomp (Pseudofunctor.StrongTrans.id (St (schemeStack base))))),
        p ≫ a.hom = bigJFixed_loop_map (X := Q.X) (C := schemeStack base) (D := P.B)
          (p := Q.toBase) (q := f) hQ.1 (SDM base).isAlgebraicStack P.theory.hB P.theory.b e H L ∧
        m = j.hom ≫ T.middle ≫
          (shiftFunctor D[Q.X] (1 : ℤ)).map (bigJFixed_loop_map (X := Q.X) (C := schemeStack base) (D := schemeStack base)
            (p := f.vcomp P.theory.b) (q := Q.toBase) hQ.1 (SDM base).isAlgebraicStack
            (SDM base).isAlgebraicStack (𝟙 _) d F H) := Iff.rfl

end HodgeAtoms.Stack

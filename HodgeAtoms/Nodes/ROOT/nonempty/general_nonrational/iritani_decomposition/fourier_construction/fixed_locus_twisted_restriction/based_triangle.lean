module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ground_triangle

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



open CategoryTheory.Pretriangulated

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

seal stableMapDMRealization unboundedTotalDirectImage dmStackDerivedPullback in
/-- In a simultaneous presentation with the prescribed absolute
object, the three specified maps form the transitivity triangle. -/
theorem bigJFixed_based_triangle
    (hm : bigJFixed_based_model hQ A φY P g ew v t l ψ H p m) :
    Triangle.mk p t m ∈ distTriang D[Q.X] := by
  obtain ⟨L,F,T,a,j,_,ht,_,_,e,d,hp,hj⟩ := (bigJFixed_based_model_iff ..).mp hm
  have tr := bigJFixed_ground_triangle hQ.1 (SDM base).isAlgebraicStack P.theory.hB H T e d
  have paste {X Y Z Y' Z' : D[Q.X]} {x : X ⟶ Y} {y : Y ⟶ Z} {z : Z ⟶ X⟦(1 : ℤ)⟧}
      {x' : X ⟶ Y'} {y' : Y' ⟶ Z'} {z' : Z' ⟶ X⟦(1 : ℤ)⟧} (a : Y ≅ Y') (j : Z ≅ Z')
      (h : x ≫ a.hom = x') (k : y ≫ j.hom = a.hom ≫ y') (w : z = j.hom ≫ z')
      (u : Triangle.mk x' y' z' ∈ distTriang D[Q.X]) :
      Triangle.mk x y z ∈ distTriang D[Q.X] := by
    refine isomorphic_distinguished _ u _ (Triangle.isoMk _ _ (Iso.refl _) a j ?_ k ?_)
    · exact h.trans (Category.id_comp _).symm
    · simp [w]
  exact paste a j hp ht hj tr

end HodgeAtoms.Stack

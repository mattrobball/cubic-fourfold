module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coupled_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_arrow.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_transitivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nodal_dual_pullback

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose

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
    (H : RelativeDmCotangentPresentation Q.toBase)

seal stableMapDMRealization unboundedTotalDirectImage dmStackDerivedPullback in
/-- Every intermediate family with its recovered pairing admits a
based model for the chosen section isomorphism and domain loop. -/
theorem bigJFixed_based_middle (hK : IsBundleComplex K)
    (recov : ∃ Θ, bigJFixed_curve_recovery P.theory A φY Θ) :
    ∃ (G D₀ : D[Q.X]) (t : G ⟶ D₀) (l : G ⟶ G) (ψ : complexDual U ⟶ G)
      (p : H.cotangentObject hQ.1 (SDM base).isAlgebraicStack ⟶ G)
      (m : D₀ ⟶ (H.cotangentObject hQ.1 (SDM base).isAlgebraicStack)⟦(1 : ℤ)⟧),
      bigJFixed_based_model hQ A φY P g ew v t l ψ H p m := by
  obtain ⟨Θ,hΘ⟩ := recov
  let f : St Q.X ⟶ St P.B := g.left.vcomp P.p
  obtain ⟨a⟩ := P.theory.hB.nonempty_smoothAtlas
  let L := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hQ.1 P.theory.hB a
  obtain ⟨F,hF,⟨T⟩⟩ := bigJFixed_evaluation_transitivity hQ.1 P.theory.hB
    (SDM base).isAlgebraicStack f P.theory.b a
  have hdual := bigJFixed_nodal_dualPullback P.theory.hM P.theory.hU hQ.1
    (bigJFixed_universal_nodal P) P.theory.F g.left (complexDual_isBundleComplex hK)
  obtain ⟨ψ,hψ⟩ : ∃ ψ, bigJFixed_test_arrow hQ A φY P g ew L ψ :=
    ⟨_,(bigJFixed_test_arrow_iff ..).mpr ⟨Θ,hdual,hΘ,rfl⟩⟩
  let l := bigJFixed_loop_map (X := Q.X) (C := P.B) (D := P.B) (p := f) (q := f)
    hQ.1 P.theory.hB P.theory.hB (𝟙 _)
    ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) f) ≪≫ v ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) f).symm) L L
  refine ⟨_,_,T.transitivity,l,ψ,bigJFixed_based_lift hQ A φY P g ew v _ _ _ H ?_⟩
  refine (bigJFixed_coupled_model_iff ..).mpr ⟨L,F,T,Iso.refl _,Iso.refl _,hF,?_,?_,?_⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id ψ).symm ▸ hψ

end HodgeAtoms.Stack

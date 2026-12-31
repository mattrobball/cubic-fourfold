module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coupled_model.api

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

seal stableMapDMRealization unboundedTotalDirectImage dmStackDerivedPullback in
/-- Add the incoming absolute map and the boundary to a given
simultaneous comparison without changing its relative data. -/
theorem bigJFixed_based_lift
    (hm : bigJFixed_coupled_model hQ A φY P g ew v t l ψ) :
    ∃ p m, bigJFixed_based_model hQ A φY P g ew v t l ψ H p m := by
  obtain ⟨L,F,T,a,j,hF,ht,hl,hψ⟩ := (bigJFixed_coupled_model_iff ..).mp hm
  let f : St Q.X ⟶ St P.B := g.left.vcomp P.p
  let b : St P.B ⟶ St (schemeStack base) := P.theory.b
  let q : St Q.X ⟶ St (schemeStack base) := Q.toBase
  have h : f ≫ b = q := Over.w
    (@CategoryStruct.comp _ _ Q.toOver M(Y,k,β).toOver P.base.toOver g P.map)
  let e : 𝟙 _ ≫ q ≅ f ≫ b := (λ_ q) ≪≫ eqToIso h.symm
  let d : 𝟙 _ ≫ (f ≫ b) ≅ q ≫ 𝟙 _ := (λ_ (f ≫ b)) ≪≫ eqToIso h ≪≫ (ρ_ q).symm
  let u := bigJFixed_loop_map (X := Q.X) (C := schemeStack base) (D := P.B)
    (p := q) (q := f) hQ.1 (SDM base).isAlgebraicStack P.theory.hB b e H L
  have cancel {X Y Z : D[Q.X]} (u : X ⟶ Z) (a : Y ≅ Z) : (u ≫ a.inv) ≫ a.hom = u := by
    rw [Category.assoc, a.inv_hom_id, Category.comp_id]
  exact ⟨u ≫ a.inv,_,(bigJFixed_based_model_iff ..).mpr
    ⟨L,F,T,a,j,hF,ht,hl,hψ,e,d,cancel u a,rfl⟩⟩

end HodgeAtoms.Stack

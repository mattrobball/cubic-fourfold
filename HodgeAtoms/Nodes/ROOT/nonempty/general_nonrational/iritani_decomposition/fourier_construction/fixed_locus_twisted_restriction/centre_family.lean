module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_off
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_spectrum
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped ZeroObject Bicategory Pseudofunctor.StrongTrans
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
  schemeStack_isDeligneMumford T

attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local instance_reducible] schemeStack
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
attribute [local irreducible] RelativeDmCotangentPresentation.cotangentObject
attribute [local irreducible] RelativeDmCotangentPresentation.ofSmoothAtlas inducedEtaleRingedToposMorphism
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "base" => Spec (CommRingCat.of ℂ)


local notation "PB" => stackFiniteLocallyFree_pullback
open TauCeti.SheafOfModules (ringCatSheaf)
open AlgebraicTopology.Singular
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Two[" K ", " E₁ ", " E₀ "]" =>
  ((K).IsStrictlyGE (-1) ∧ (K).IsStrictlyLE 0 ∧ FLF[(K).X (-1)] ∧ FLF[(K).X 0] ∧
    Nonempty (EtaleOf E₁ ≅ ((K).X (-1)).dual) ∧ Nonempty (EtaleOf E₀ ≅ ((K).X 0).dual))

/-- The index on the actual central family admits the two-term presentation
and vanishes off the image of the weight embedding. -/
theorem bigJFixed_centre_family
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (U : StableMapUniversalCurve Y n β)
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    {W : Finset ℤ} (hw : 0 ∉ W) (ζ : ULift.{0} (Fin 1) →₀ ℤ) (hz : ζ ≠ 0)
    (V : W → FiniteLocallyFreeSheaf Y.scheme)
    (R : ∀ a, StableMapIndexResolution U hM ((normalChartEtaleModule Y.scheme).obj (V a).obj))
    {C : StackOver (Spec (CommRingCat.of ℂ))} (p : StackOver.Hom (stableMapDMRealization Y n β) C)
    (e : stableMapDMRealization Y n β = C) (hp : p = eqToHom (congrArg StackOver.toOver e))
    (E G : W → StackFiniteLocallyFreeModule C.X)
    (ha : ∀ a, Nonempty (stackFiniteLocallyFree_toEtale (PB p.left (E a)) ≅
      stackFiniteLocallyFree_toEtale (R a).EA))
    (hb : ∀ a, Nonempty (stackFiniteLocallyFree_toEtale (PB p.left (G a)) ≅
      stackFiniteLocallyFree_toEtale (R a).EB))

    {D : StackOver base} (hD : IsSeparatedDMFiniteType D) (inc : StackOver.Hom D C)
    (x : StackOver.Hom D M(Y,n,β))
    (hx : x = inc ≫ eqToHom (congrArg StackOver.toOver e.symm))
    {χ : ULift.{0} (Fin 1) →₀ ℤ} {emb : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ)}
    (he : ∀ n : ℤ, emb (Finsupp.embDomain Equiv.ulift.toEmbedding (-(n • χ))) =
      Finsupp.embDomain Equiv.ulift.toEmbedding (-(n • ζ))) :
    let F : D[M(Y,n,β).X] ⥤ D[D.X] := dmStackDerivedPullback x.left hM hD.1
    let κ := fun a : W => Finsupp.embDomain
      (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-(a.val • ζ))
    let B₁ := Function.extend κ G (fun _ => stackFiniteLocallyFree_zero _)
    let B₀ := Function.extend κ E (fun _ => stackFiniteLocallyFree_zero _)

    let A : W → D[M(Y,n,β).X] := fun a => complexDual ((R*(U.proj,hM,U.isDeligneMumford)).obj
      ((dmStackDerivedPullback U.f (SDM Y.scheme) U.isDeligneMumford).obj
        ((DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y.scheme)) 0).obj
          ((normalChartEtaleModule Y.scheme).obj (V a).obj))))
    let Z := Function.extend κ A (fun _ => 0)
    (∀ i, ∃ K : CochainComplex (DifferentialStackModules D.X) ℤ,
      Two[K,PB inc.left (B₁ i),PB inc.left (B₀ i)] ∧
      Nonempty (DerivedCategory.Q.obj K ≅ F.obj (Z i))) ∧
    (∀ i, i ∉ Set.range emb → IsZero (F.obj (Z i))) := by
  intro F κ B₁ B₀ A Z
  constructor
  · subst x
    exact bigJFixed_centre_weights U hM hw ζ hz
      (fun a => (normalChartEtaleModule Y.scheme).obj (V a).obj) R p e hp E G ha hb hD.1 inc.left
  · have add : F.Additive := dmStackDerivedPullback_additive x.left hM hD.1
    have pre : F.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive F
    exact bigJFixed_central_off he F A

end HodgeAtoms.Stack

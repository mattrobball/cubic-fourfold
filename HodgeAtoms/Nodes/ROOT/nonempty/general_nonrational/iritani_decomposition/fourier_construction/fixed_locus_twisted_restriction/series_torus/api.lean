module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_torus
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_torus

public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory.Sheaf

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

open CategoryTheory.Pretriangulated
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

universe u


local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local irreducible] instCategoryDerivedCategory
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "π[" x "," y "]" => TauCeti.Stack.twoFiberProduct.fst.{1,0} x y
local notation "ρ[" x "," y "]" => TauCeti.Stack.twoFiberProduct.snd.{1,0} x y
local notation "U[" x "," y "," m "]" => (⟨twoFibreProductStack x y, (π[x,y]).vcomp (StackOver.toBase m)⟩ : StackOver _)
local notation "Base" S:arg => (⟨schemeStack S, 𝟙 (St (schemeStack S))⟩ : StackOver S)
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor A) (G := StackInGroupoids.toSchPseudofunctor B)) a b

local notation "Tor" S:max r:max => splitTorusOver S (ULift.{0} (Fin r))

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Res(" F "," hF "," N ")" =>
  EquivariantActionGroupoidDescent _ (Tor _ 1).X hF (trivialDmStackGroupAction (Tor _ 1) F)
    N (groupSchemeActionProduct_isDeligneMumford (Tor _ 1) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _) (groupSchemeActionTriple_isDeligneMumford (Tor _ 1) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _)


variable {S : Scheme.{0}} {M Q : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hQ : IsDeligneMumford Q)
    (F : FppfSliceStack S) (hF : IsDeligneMumford (OnBase F).X)
    (i₀ : St (OnBase F).X ⟶ St M) (τ : St Q ⟶ St M) (w₁ : St Q ⟶ St (OnBase F).X)
    (c₁ : w₁ ≫ i₀ ≅ τ) (g₁ : St Q ⟶ St (schemeStack (Tor S 1).X.left)) {N : D[M]}
    (e : Res(F,hF,((dmStackDerivedPullback i₀ hM hF).obj N)))
    (u : (dmStackDerivedPullback τ hM hQ).obj N ⟶ (dmStackDerivedPullback τ hM hQ).obj N)

/-- Read off the spectral summand of the action at one character. -/
theorem bigJFixed_series_torus_iff : bigJFixed_series_torus hM hQ F hF i₀ τ w₁ c₁ g₁ e u ↔
    ∀ (χ : TauCeti.SplitTorus.characterGroup (Fin 1))
      (W : SplitTorusWeightSummandsObjData 1 F hF ((dmStackDerivedPullback i₀ hM hF).obj N) e),
    bigJFixed_spectral_retract
      (u - derivedUnitAction (Z := Q) (dmMonomialEndo g₁ χ) ((dmStackDerivedPullback τ hM hQ).obj N))
      (((W.split χ).map (dmStackDerivedPullback w₁ hF hQ)).trans
        ((dmEtaleDerivedTriangleComparison i₀ w₁ τ c₁ hF hM hQ).app N).retract) := Iff.rfl

end HodgeAtoms.Stack

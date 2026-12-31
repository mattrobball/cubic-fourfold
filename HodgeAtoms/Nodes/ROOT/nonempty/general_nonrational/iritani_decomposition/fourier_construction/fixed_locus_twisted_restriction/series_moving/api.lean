module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_moving
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_moving

public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory.Sheaf

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

open CategoryTheory.Pretriangulated CategoryTheory.Limits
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


variable {Q : StackInGroupoids.{0}} {U V K T : D[Q]}
    (u : U ⟶ U) (d : V ⟶ V) (t : K ⟶ K) (y : T ⟶ T) (a : U ⟶ V)

/-- Apply the cone of the moving parts to one scalar with given spectral summands and splittings. -/
theorem bigJFixed_series_moving_iff : bigJFixed_series_moving u d t y a ↔
    ∀ (σ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (St Q))) ⟶
    SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (St Q))))
    {X₁ X₂ X₃ X₄ : D[Q]} (P₁ : Retract X₁ U) (P₂ : Retract X₂ V) (P₃ : Retract X₃ K) (P₄ : Retract X₄ T),
  bigJFixed_spectral_retract (u - derivedUnitAction (Z := Q) σ U) P₁ →
  bigJFixed_spectral_retract (d - derivedUnitAction (Z := Q) σ V) P₂ →
  bigJFixed_spectral_retract (t - derivedUnitAction (Z := Q) σ K) P₃ →
  (let x := y - derivedUnitAction (Z := Q) σ T
   bigJFixed_spectral_retract ((x ≫ x) ≫ x ≫ x) P₄) →
  ∀ {N₁ N₂ N₄ : D[Q]} (k₁ : X₁ ⊞ N₁ ≅ U) (k₂ : X₂ ⊞ N₂ ≅ V) (k₄ : X₄ ⊞ N₄ ≅ T),
  biprod.inl ≫ k₁.hom = P₁.i → k₁.inv ≫ biprod.fst = P₁.r →
  biprod.inl ≫ k₂.hom = P₂.i → k₂.inv ≫ biprod.fst = P₂.r →
  k₄.inv ≫ biprod.fst = P₄.r →
  ∃ (β : N₂ ⟶ N₄) (γ : N₄ ⟶ N₁⟦(1 : ℤ)⟧),
    Triangle.mk ((biprod.inr ≫ k₁.hom) ≫ a ≫ k₂.inv ≫ biprod.snd) β γ ∈ distTriang D[Q] := Iff.rfl

end HodgeAtoms.Stack

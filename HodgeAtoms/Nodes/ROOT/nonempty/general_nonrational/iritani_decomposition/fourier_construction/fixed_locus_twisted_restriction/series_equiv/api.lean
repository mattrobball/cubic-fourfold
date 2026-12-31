module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_equiv
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_equiv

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


variable {M B Q : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hB : IsAlgebraicStack B) (hQ : IsDeligneMumford Q)
    (g : St M ⟶ St B) (τ : St Q ⟶ St M) (η : τ ≫ g ≅ τ ≫ g)
    (R : RelativeDmCotangentPresentation g) {V : D[M]} (r : V ⟶ R.cotangentObject hM hB)
    (d : (dmStackDerivedPullback τ hM hQ).obj V ⟶ (dmStackDerivedPullback τ hM hQ).obj V)

/-- The equivariance equation for any choice of test presentation. -/
theorem bigJFixed_series_equiv_iff :
    bigJFixed_series_equiv hM hB hQ g τ η R r d ↔
    let f := τ ≫ g
    let H := dmStackDerivedPullback τ hM hQ
    let c := (ρ_ f).symm
    let t := (λ_ f) ≪≫ η ≪≫ c
    ∀ F : RelativeDmCotangentPresentation f,
      let δ := (RelativeDmCotangentDescent hM hQ hB hB g f τ (𝟙 _) c R F).val
      let l := (dmDerivedPullbackIdentityIso Q hQ).inv.app (F.cotangentObject hQ hB) ≫
        (RelativeDmCotangentDescent hQ hQ hB hB f f (𝟙 _) (𝟙 _) t F F).val
      d ≫ H.map r ≫ δ = (H.map r ≫ δ) ≫ l := Iff.rfl

end HodgeAtoms.Stack

module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_profile
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_profile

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


variable {S : Scheme.{0}} {M B Q : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack (schemeStack S))
    (hQ : IsDeligneMumford Q) (b : St B ⟶ St (schemeStack S))
    (g : St M ⟶ St B) (τ : St Q ⟶ St M) (η : τ ≫ g ≅ τ ≫ g)
    (R : RelativeDmCotangentPresentation g)
    {z : St M ⟶ St (schemeStack S)} (J : RelativeDmCotangentPresentation z)
    {N V L : D[M]} (r' : N ⟶ (J.cotangentObject hM hS)) (l' : V ⟶ R.cotangentObject hM hB)
    (a' : N ⟶ V) (tr : R.cotangentObject hM hB ⟶ L⟦(1 : ℤ)⟧)
    (out : L⟦(1 : ℤ)⟧ ⟶ N⟦(1 : ℤ)⟧)
    (d : (dmStackDerivedPullback τ hM hQ).obj (J.cotangentObject hM hS) ⟶ (dmStackDerivedPullback τ hM hQ).obj (J.cotangentObject hM hS))
    (u₀ : (dmStackDerivedPullback τ hM hQ).obj N ⟶ (dmStackDerivedPullback τ hM hQ).obj N)
    (v₀ : (dmStackDerivedPullback τ hM hQ).obj V ⟶ (dmStackDerivedPullback τ hM hQ).obj V)
    (k : (dmStackDerivedPullback τ hM hQ).obj (J.cotangentObject hM hS) ⟶
      (dmStackDerivedPullback τ hM hQ).obj (J.cotangentObject hM hS))

/-- The two marked triangles, absolute squares and simultaneous test on all scalar retracts. -/
theorem bigJFixed_series_profile_iff :
    bigJFixed_series_profile hM hB hS hQ b g τ η R J r' l' a' tr out d u₀ v₀ k ↔
    let f := τ ≫ g
    let c := (ρ_ f).symm
    let H₀ := dmStackDerivedPullback τ hM hQ
    let U₀ := H₀.obj N
    let V₀ := H₀.obj V
    let r := H₀.map r'
    let a₀ := H₀.map a'
    let b₀ := H₀.map l' ≫ H₀.map tr
    let t₀ := (λ_ f) ≪≫ η ≪≫ (ρ_ f).symm
    let p' := inducedEtaleRingedToposMorphism τ hM hQ
    letI := unboundedTotalDirectImageCommShift p'
    letI : H₀.CommShift ℤ := (derivedPullbackDirectImageAdjunction _ _ p').derivedAdj.leftAdjointCommShift ℤ
    let S₀ := H₀.obj (L⟦(1 : ℤ)⟧)
    let j₀ := H₀.map (out) ≫ (H₀.commShiftIso 1).hom.app N
    Triangle.mk (C := D[Q]) a₀ b₀ j₀ ∈ distTriang D[Q] ∧
    ∃ (F₀ : RelativeDmCotangentPresentation f) (F' : RelativeDmCotangentPresentation (f ≫ b))
      (Z : StackCotangentTransitivityForComposite f b hQ hB hS F₀ F')
      (_hd : F'.base = schemeStackSmoothAtlas S)
      (y : Z.pullback ≅ Z.pullback)
      (e : H₀.obj L ≅ Z.pullback),
    let v := (dmDerivedPullbackIdentityIso Q hQ).inv.app (F₀.cotangentObject hQ hB) ≫
      (RelativeDmCotangentDescent hQ hQ hB hB f f (𝟙 _) (𝟙 _) t₀ F₀ F₀).val
    let g₀ := relativeDmCotangentChangeBaseMap b _ Z.chartComparison hQ hB hS
    let j := (H₀.commShiftIso 1).app L ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso e
    let n := j.inv ≫ j₀ ≫ r⟦(1 : ℤ)⟧'
    (𝟙 _ ≫ g₀ = g₀ ≫ v ∧ v ≫ Z.transitivity = Z.transitivity ≫ y.hom⟦(1 : ℤ)⟧' ∧
      y.hom⟦(1 : ℤ)⟧' ≫ Z.middle = Z.middle ≫ (𝟙 _)⟦(1 : ℤ)⟧' ∧
      y.hom⟦(1 : ℤ)⟧' ≫ n ≫ d⟦(1 : ℤ)⟧' = n) ∧
    H₀.map tr ≫ j.hom =
      (RelativeDmCotangentDescent hM hQ hB hB g f τ (𝟙 _) c R F₀).val ≫ Z.transitivity ∧
    (∃ w : τ ≫ z ≅ (f ≫ b) ≫ 𝟙 _,
      let Δ := (RelativeDmCotangentDescent hM hQ hS hS z (f ≫ b) τ (𝟙 _) w J F').val
      let δ := (RelativeDmCotangentDescent hM hQ hB hB g f τ (𝟙 _) c R F₀).val
      a₀ ≫ H₀.map l' ≫ δ = (r ≫ Δ) ≫ g₀ ∧
      j₀ ≫ (r ≫ Δ)⟦(1 : ℤ)⟧' = j.hom ≫ Z.middle) ∧
    ∀ (σ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (St Q))) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (St Q))))
    {X₁ X₂ X₃ : DerivedCategory (DifferentialStackModules Q)}
    (P₁ : Retract X₁ U₀) (P₂ : Retract X₂ V₀) (P₃ : Retract X₃ (H₀.obj (J.cotangentObject hM hS))),
    bigJFixed_spectral_retract (u₀ - derivedUnitAction (Z := Q) σ U₀) P₁ →
    bigJFixed_spectral_retract (v₀ - derivedUnitAction (Z := Q) σ V₀) P₂ →
    bigJFixed_spectral_retract (k - derivedUnitAction (Z := Q) σ (H₀.obj (J.cotangentObject hM hS))) P₃ →
    let x := y.hom⟦(1 : ℤ)⟧' - derivedUnitAction (Z := Q) σ (Z.pullback⟦(1 : ℤ)⟧)
    ∃ (W : DerivedCategory (DifferentialStackModules Q)) (P : Retract W S₀)
      (P₄ : Retract W (Z.pullback⟦(1 : ℤ)⟧)),
      b₀ ≫ P.r ≫ P.i = P₂.r ≫ P₂.i ≫ b₀ ∧
      j₀ ≫ P₁.r⟦(1 : ℤ)⟧' ≫ P₁.i⟦(1 : ℤ)⟧' = P.r ≫ P.i ≫ j₀ ∧
      bigJFixed_spectral_retract ((x ≫ x) ≫ x ≫ x) P₄ ∧
      b₀ ≫ j.hom ≫ P₄.r ≫ P₄.i = P₂.r ≫ P₂.i ≫ b₀ ≫ j.hom ∧ IsIso (P.i ≫ j.hom ≫ P₄.r) ∧
      a₀ ≫ P₂.r ≫ P₂.i = P₁.r ≫ P₁.i ≫ a₀ ∧
      r ≫ P₃.r ≫ P₃.i = P₁.r ≫ P₁.i ≫ r ∧
      Triangle.mk (C := D[Q]) (P₁.i ≫ a₀ ≫ P₂.r) (P₂.i ≫ b₀ ≫ P.r) (P.i ≫ j₀ ≫ P₁.r⟦(1 : ℤ)⟧') ∈ distTriang D[Q] ∧
      ∃ δ, Triangle.mk (C := D[Q]) (P₁.i ≫ a₀ ≫ P₂.r) (P₂.i ≫ b₀ ≫ j.hom ≫ P₄.r) δ ∈ distTriang D[Q] := Iff.rfl

end HodgeAtoms.Stack

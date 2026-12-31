module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_evaluation
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms.BigJAssembly
open HodgeAtoms.Stack

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

open Finset
open scoped Classical

open AlgebraicTopology.Singular Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms

local notation "Laur" => LaurentPolynomial ℂ
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "G(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b


theorem ComponentEvaluation.inclusion
    {F : FppfSliceStack (Spec (CommRingCat.of ℂ))} {hF : IsSeparatedDMFiniteType (OnBase F)}
    {X : FppfSliceStack (Spec (CommRingCat.of ℂ))}
    {hX : IsDeligneMumford (OnBase X).X}
    {hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ)))}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (T')) X.val}
    {actStrict : StrictSliceGroupAction (T') X.val}
    {act : DmStackGroupAction (G := (T').X) (OnBase X).X (OnBase X).toBase}
    {hTX : IsDeligneMumford (groupSchemeActionProduct (T').X (OnBase X)).X}
    {hTTX : IsDeligneMumford (tripDom (G := (T').X) (OnBase X).toBase)}
    {α : (trivialCoherentAction (yonedaGrp.obj (T')) F.val).action ⟶ A.action}
    {D : RelativeDmCotangentPresentation (OnBase X).toBase}
    {K : DerivedCategory (DifferentialStackModules (OnBase X).X)} {φ : K ⟶ D.cotangentObject hX hS}
    (L : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (T').X hX act K hTX
      (smallEtaleHasDerivedCategory _) hTTX (smallEtaleHasDerivedCategory _))
    {x : LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)}
    (_h : CoherentFixedComponentContribution 1 F hF X rfl hX hS A actStrict act hTX α D φ
      L.descentIso (trivialEquivariantDMStack F hF 1) x)
    (hproper : dmFiniteTypeProperStacks.IsProperStack (OnBase F))
    {M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of ℂ)))}
    (π : StackOver.Hom (OnBase F) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (OnBase F) hF.1 hF.2.1 hF.2.2 M.left π.left)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    (p : Polynomial (OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj M) ℂ))
    (cap : Module.End (Localization (equivariantChowDenominators.{0} 1))
      (LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)))
    {R : StackOver S} {c : ConnectedComponents (StackPoints R.X)}
    (inc : StackOver.Hom (OnBase F) R) (hi : IsStackConnectedComponentInclusion inc.left c)
    {f : Fixed R c} (full : ComponentEvaluation L _h hproper π hc coeff p cap inc hi f) :
    f.Z = OnBase F ∧ HEq f.ι inc := by
  cases full
  exact ⟨rfl,HEq.rfl⟩


local notation "SM(" Y "," hT "," m "," β ")" => stableMapEquivariantChowStack Y T' hT (m+1) β (𝟙 T')
local notation "Geo(" Y "," F "," i "," J "," c "," e "," σ "," d ")" =>
  (let pt := Over.mk (𝟙 S)
   let q₀ := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op pt)
   ∃ w : (J c).stack.val.obj ⟨op pt⟩,
     IsBigJFixedShape Y F i ((((J c).equivariant.app ⟨q₀⟩).toFunctor.obj w).obj) ⟨_,e,σ,d⟩)

/-- Data on a represented ambient degree. Components of the right shape
remain available even when the output marking gives zero contribution. -/
structure DegreeFrame
    (Y : SmoothProjectiveComplexVariety) [ModObj (T').X Y.over]
    (hT : IsSplitTorusOver T') [IsFiltered (TorusReparametrizations T')]
    (F₀ : SmoothProjectiveComplexVariety) (i₀ : F₀.over ⟶ Y.over)
    (m₀ : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    {s₀ : ℕ} (e₀ : effectiveNumericalCurveClasses F₀.over.hom) (σ₀ : Fin m₀ → Fin s₀)
    (d₁ : Fin s₀ → effectiveNumericalCurveClasses Y.over.hom)
    (B : Type) (useC : B → Prop) (valC : B → Laur) where
  R : ReparametrizedHomotopyFixedData (SM(Y,hT,m₀,β)).stack (SM(Y,hT,m₀,β)).action
  hR : IsSeparatedDMFiniteType R.stackOver
  I : ∀ c, FixedComponentLocalizationInclusion (SM(Y,hT,m₀,β)) R.toOriginalOver c
  L : Fin (m₀+1) → StackFiniteLocallyFreeModule
    (stackActionQuotient T' (SM(Y,hT,m₀,β)).stack (SM(Y,hT,m₀,β)).action).X
  hL : ∀ i, IsStableMapQuotientMarkedLine Y T' hT (m₀+1) β (𝟙 T') i (L i)
  coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur
  χ : ULift.{0} (Fin 1) →₀ ℤ
  hcoeff : coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
    (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1
  num : B ≃ ConnectedComponents (StackPoints R.stackOver.X)
  incl : ∀ a, useC a → Geo(Y,F₀,i₀,I,(num a),e₀,σ₀,d₁)
  zero : ∀ a, Geo(Y,F₀,i₀,I,(num a),e₀,σ₀,d₁) → ¬ useC a → valC a = 0
  f : ∀ a, Geo(Y,F₀,i₀,I,(num a),e₀,σ₀,d₁) → Fixed R.stackOver (num a)
  hf : ∀ a h, valC a = (f a h).v (f a h).V
  inc : ∀ a h, (f a h).Z = OnBase (I (num a)).stack ∧ HEq (f a h).ι (I (num a)).component

end HodgeAtoms.BigJAssembly

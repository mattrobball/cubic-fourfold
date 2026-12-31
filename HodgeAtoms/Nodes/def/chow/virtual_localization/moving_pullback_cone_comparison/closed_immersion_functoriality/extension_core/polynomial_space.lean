module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.local_family
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- A finite polynomial chart over an affine closed subscheme has the required
finite type structure, with the identity as auxiliary projection. -/
theorem coneSpecialization_polynomialSpace (k : Type) [Field k]
    {R : Type} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    (J : Ideal R) (σ : Type) [Fintype σ] :
    let V := Spec (.of (MvPolynomial σ (R ⧸ J)))
    ∃ _ : V.Over (Spec (.of k)), LocallyOfFiniteType (V ↘ Spec (.of k)) ∧
      IsNoetherian V ∧ Smooth (𝟙 V) ∧ GeometricallyIntegral (𝟙 V) ∧
      PureRelativeDimension 0 (𝟙 V) := by
  intro V
  let A := MvPolynomial σ (R ⧸ J)
  have h₀ : Algebra.FiniteType k R := inferInstance
  have h₁ : Algebra.FiniteType R (R ⧸ J) := inferInstance
  have h₂ : Algebra.FiniteType (R ⧸ J) A := inferInstance
  have ft : Algebra.FiniteType k A := (h₀.trans h₁).trans h₂
  let p : V ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k A))
  have noeth : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  refine ⟨⟨p⟩, (LocallyOfFiniteType.SpecMap_iff _).mpr
    (RingHom.finiteType_algebraMap.mpr ft), inferInstanceAs (IsNoetherian (Spec (.of A))),
    inferInstance, ⟨?_⟩, inferInstance⟩
  intro K _ y Z fst snd sq
  have : IsIso snd := sq.isIso_snd_of_isIso
  have : Nonempty Z := ⟨inv snd (IsLocalRing.closedPoint K)⟩
  exact isIntegral_of_isOpenImmersion snd

end HodgeAtoms.Stack

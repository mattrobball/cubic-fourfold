module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.FiniteFieldPoints

/-!
# Point exhaustion for a split finite étale generic fibre

Step 3 of assessment #719 for `generic_orbit`, proved generally over an
algebraic space `R` with two projections to an irreducible scheme `U`: given a
finite-type algebra point `toR : Spec A -> R` whose second projection is the
canonical generic morphism for `e2`, and factorisation of field points of `R`
over a generic first projection through `toR` after a field extension, target
exhaustiveness for `A` over a splitting field `K` implies that every
field-valued point of `R` over the diagonal source embedding has second
projection listed by the target embeddings. The field extension produced by
factorisation is cancelled by injectivity of precomposition with the spectrum
of a field homomorphism on field-valued points.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Base change of the canonical generic morphism along a ring homomorphism:
composing the generic morphisms of two ring homomorphisms into a function
field is the generic morphism of their composite. The intermediate ring is
only a commutative ring, not a field. -/
theorem specMap_comp_fromSpecFunctionField {U : Scheme.{u}} [IrreducibleSpace U]
    {L M : Type u} [CommRing L] [CommRing M] (ψ : L →+* M)
    (φ : U.functionField →+* L) :
    Spec.map (CommRingCat.ofHom ψ) ≫
        (Spec.map (CommRingCat.ofHom φ) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) =
      Spec.map (CommRingCat.ofHom (ψ.comp φ)) ≫
        TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U := by
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

/-- Two ring homomorphisms into a commutative ring from a function field that
agree pointwise give the same canonical generic morphism. -/
theorem specMap_fromSpecFunctionField_congr {U : Scheme.{u}} [IrreducibleSpace U]
    {L : Type u} [CommRing L] {φ ψ : U.functionField →+* L}
    (h : ∀ a : U.functionField, φ a = ψ a) :
    Spec.map (CommRingCat.ofHom φ) ≫
        TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U =
      Spec.map (CommRingCat.ofHom ψ) ≫
        TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U := by
  have hφψ : φ = ψ := RingHom.ext h
  rw [hφψ]

/-- Base change of an algebraic-space point along a scheme morphism commutes
with postcomposition by a morphism of algebraic spaces, read through
`yoneda.preimage`. -/
theorem yoneda_preimage_ofScheme_map_comp {S T W' : Scheme.{u}} {V : AlgSpace.{u}}
    (f : T ⟶ S) (α : AlgSpace.ofScheme.obj S ⟶ V)
    (φ : V ⟶ AlgSpace.ofScheme.obj W') :
    yoneda.preimage ((AlgSpace.ofScheme.map f ≫ α).hom ≫ φ.hom) =
      f ≫ yoneda.preimage (α.hom ≫ φ.hom) := by
  apply yoneda.map_injective
  simp
  exact Category.assoc _ _ _

/-- Point exhaustion of a split finite étale generic fibre, over a general
algebraic space with two projections to the chart: a field-valued point over
the diagonal source embedding factors through the algebra point after a field
extension, target exhaustiveness gives an index there, and cancelling the
field extension gives the index over the original field. -/
@[blueprint "HodgeAtoms.Stack.genericOrbit_point_exhaustion"]
theorem genericOrbit_point_exhaustion {U : Scheme.{u}} [IrreducibleSpace U]
    {R : AlgSpace.{u}} (p₁ p₂ : R ⟶ AlgSpace.ofScheme.obj U)
    {A : Type u} [CommRing A] [Algebra U.functionField A]
    (toR : AlgSpace.ofScheme.obj (Spec (CommRingCat.of A)) ⟶ R)
    (e₂ : U.functionField →+* A)
    (htgt : yoneda.preimage (toR.hom ≫ p₂.hom) =
      Spec.map (CommRingCat.ofHom e₂) ≫
        TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U)
    (huniv : ∀ {Ω : Type u} [Field Ω]
      (γ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of Ω)) ⟶ R)
      (φ : U.functionField →+* Ω),
      yoneda.preimage (γ.hom ≫ p₁.hom) =
        Spec.map (CommRingCat.ofHom φ) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U →
      ∃ (Ω' : Type u) (instΩ' : Field Ω') (ι : Ω →+* Ω') (χ : A →+* Ω'),
        letI := instΩ'
        (∀ a : U.functionField,
          χ (algebraMap U.functionField A a) = ι (φ a)) ∧
        AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom ι)) ≫ γ =
          AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom χ)) ≫ toR)
    {K I : Type u} [Field K] [Algebra U.functionField K] (i0 : I)
    (e : I → (U.functionField →+* K)) (he0 : e i0 = algebraMap U.functionField K)
    (hexh : ∀ {Ω : Type u} [Field Ω] (ψ : K →+* Ω) (χ : A →+* Ω),
      (∀ a : U.functionField,
        χ (algebraMap U.functionField A a) = ψ (algebraMap U.functionField K a)) →
      ∃ i, ∀ a : U.functionField, χ (e₂ a) = ψ (e i a))
    {Ω' : Type u} [Field Ω'] (ψ : K →+* Ω')
    (γ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of Ω')) ⟶ R)
    (hγ : yoneda.preimage (γ.hom ≫ p₁.hom) =
      Spec.map (CommRingCat.ofHom (ψ.comp (e i0))) ≫
        TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) :
    ∃ i, yoneda.preimage (γ.hom ≫ p₂.hom) =
      Spec.map (CommRingCat.ofHom (ψ.comp (e i))) ≫
        TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U := by
  obtain ⟨Ω'', instΩ'', ι, χ, hχsrc, hfac⟩ := huniv γ (ψ.comp (e i0)) hγ
  letI := instΩ''
  have hsrc : ∀ a : U.functionField,
      χ (algebraMap U.functionField A a) = (ι.comp ψ) (algebraMap U.functionField K a) := by
    intro a
    rw [hχsrc a]
    simp only [RingHom.comp_apply, he0]
  obtain ⟨i, hi⟩ := hexh (ι.comp ψ) χ hsrc
  have hEq : Spec.map (CommRingCat.ofHom ι) ≫ yoneda.preimage (γ.hom ≫ p₂.hom) =
      Spec.map (CommRingCat.ofHom ι) ≫
        (Spec.map (CommRingCat.ofHom (ψ.comp (e i))) ≫
          TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) := by
    calc Spec.map (CommRingCat.ofHom ι) ≫ yoneda.preimage (γ.hom ≫ p₂.hom)
        = yoneda.preimage
            ((AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom ι)) ≫ γ).hom ≫
              p₂.hom) :=
          (yoneda_preimage_ofScheme_map_comp (Spec.map (CommRingCat.ofHom ι)) γ p₂).symm
      _ = yoneda.preimage
            ((AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom χ)) ≫ toR).hom ≫
              p₂.hom) :=
          congrArg (fun β => yoneda.preimage (β.hom ≫ p₂.hom)) hfac
      _ = Spec.map (CommRingCat.ofHom χ) ≫ yoneda.preimage (toR.hom ≫ p₂.hom) :=
          yoneda_preimage_ofScheme_map_comp (Spec.map (CommRingCat.ofHom χ)) toR p₂
      _ = Spec.map (CommRingCat.ofHom χ) ≫
            (Spec.map (CommRingCat.ofHom e₂) ≫
              TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) := by
          rw [htgt]
      _ = Spec.map (CommRingCat.ofHom (χ.comp e₂)) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U :=
          specMap_comp_fromSpecFunctionField χ e₂
      _ = Spec.map (CommRingCat.ofHom (ι.comp (ψ.comp (e i)))) ≫
            TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U :=
          specMap_fromSpecFunctionField_congr (fun a => by
            simp only [RingHom.comp_apply]
            exact hi a)
      _ = Spec.map (CommRingCat.ofHom ι) ≫
            (Spec.map (CommRingCat.ofHom (ψ.comp (e i))) ≫
              TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField U) :=
          (specMap_comp_fromSpecFunctionField ι (ψ.comp (e i))).symm
  exact ⟨i, Stacks.AlgebraicGeometry.specMap_comp_injective_of_field ι hEq⟩

end HodgeAtoms.Stack

module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_spectrum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import StacksFrontier.Algebra.Homology.DerivedCategory.HomEqualDegree

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped ZeroObject
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- Two maps out of a complex in degrees at most `n` that agree on the cohomology of
degree `n` agree after any map to a complex in degrees at least `n`. -/
theorem bigJFixed_degree_upgrade {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {X Y Z : DerivedCategory C} (n : ℤ) (hX : X.IsLE n) (hZ : Z.IsGE n)
    (f g : X ⟶ Y) (t : Y ⟶ Z)
    (h : (DerivedCategory.homologyFunctor C n).map f =
      (DerivedCategory.homologyFunctor C n).map g) : f ≫ t = g ≫ t := by
  have := hX
  have := hZ
  rw [← sub_eq_zero, ← Preadditive.sub_comp]
  apply Stacks.DerivedCategory.eq_zero_of_isLE_of_isGE_of_homologyFunctor_map_eq_zero n
  rw [Functor.map_comp, Functor.map_sub, h, sub_self, zero_comp]

/-- A module placed in degree minus one has no cohomology above degree minus one. -/
theorem bigJFixed_smoothing_isLE {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {L : C} {R : DerivedCategory C}
    (e : R ≅ ((DerivedCategory.singleFunctor C 0).obj L)⟦(1 : ℤ)⟧) : R.IsLE (-1) := by
  have : (((DerivedCategory.singleFunctor C 0).obj L)⟦(1 : ℤ)⟧).IsLE (-1) :=
    (DerivedCategory.TStructure.t (C := C)).isLE_shift _ 0 1 (-1)
  exact (DerivedCategory.TStructure.t (C := C)).isLE_of_iso e.symm (-1)

/-- A complex perfect of amplitude in `[-1, 0]` has no cohomology below degree minus one. -/
theorem bigJFixed_amplitude_isGE {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    {E : D[Q]} (hE : PerfectAmplitudeComplex Q hQ E) : E.IsGE (-1) := by
  rw [DerivedCategory.isGE_iff]
  intro i hi
  exact (perfectAmplitudeComplex_qc_bounded hQ E hE).2 i (by omega) (by omega)

/-- Two maps out of the shifted smoothing conormal that agree on the cohomology of degree
minus one agree after any map to a complex perfect of amplitude in `[-1, 0]`. -/
theorem bigJFixed_smoothing_upgrade {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    {Wp Gc Up : D[Q]} {L : DifferentialStackModules Q}
    (e : Wp ≅ ((DerivedCategory.singleFunctor _ 0).obj L)⟦(1 : ℤ)⟧)
    (hU : PerfectAmplitudeComplex Q hQ Up) (f g : Wp ⟶ Gc) (t : Gc ⟶ Up)
    (h : (DerivedCategory.homologyFunctor _ (-1)).map f =
      (DerivedCategory.homologyFunctor _ (-1)).map g) : f ≫ t = g ≫ t :=
  bigJFixed_degree_upgrade (-1) (bigJFixed_smoothing_isLE e) (bigJFixed_amplitude_isGE hQ hU)
    f g t h

/-- Every map from the shift of the shifted smoothing conormal to a complex with no
cohomology below degree minus one is zero. -/
theorem bigJFixed_smoothing_orthogonal {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {L : C} {R X : DerivedCategory C}
    (e : R ≅ ((DerivedCategory.singleFunctor C 0).obj L)⟦(1 : ℤ)⟧) (hX : X.IsGE (-1))
    (f : R⟦(1 : ℤ)⟧ ⟶ X) : f = 0 := by
  have := bigJFixed_smoothing_isLE e
  have := hX
  have : (R⟦(1 : ℤ)⟧).IsLE (-2) :=
    (DerivedCategory.TStructure.t (C := C)).isLE_shift R (-1) 1 (-2)
  exact CategoryTheory.Triangulated.TStructure.zero (t := DerivedCategory.TStructure.t)
    f (-2) (-1) (by omega)

/-- Every map from the shift of the shifted smoothing conormal to the sum of a complex
perfect of amplitude in `[-1, 0]` and a complex with no cohomology below degree minus one
is zero. -/
theorem bigJFixed_smoothing_orthogonal_sum {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    {Wp Vp E : D[Q]} {L : DifferentialStackModules Q}
    (e : Wp ≅ ((DerivedCategory.singleFunctor _ 0).obj L)⟦(1 : ℤ)⟧)
    (hV : PerfectAmplitudeComplex Q hQ Vp) (hE : E.IsGE (-1))
    (f : Wp⟦(1 : ℤ)⟧ ⟶ Vp ⊞ E) : f = 0 := by
  apply biprod.hom_ext
  · rw [zero_comp]
    exact bigJFixed_smoothing_orthogonal e (bigJFixed_amplitude_isGE hQ hV) _
  · rw [zero_comp]
    exact bigJFixed_smoothing_orthogonal e hE _

/-- The character retract of the shifted smoothing conormal: the whole object at the weight
of the action and zero at every other weight, as a spectral retract. -/
theorem bigJFixed_smoothing_retract {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {I : Type*} [DecidableEq I] (κ : I) {L : C} {R : DerivedCategory C}
    (e : R ≅ ((DerivedCategory.singleFunctor C 0).obj L)⟦(1 : ℤ)⟧)
    (s : I → (R ⟶ R)) (t : R ⟶ R)
    (ht : (DerivedCategory.homologyFunctor C (-1)).map t =
      (DerivedCategory.homologyFunctor C (-1)).map (s κ))
    (hs : ∀ i, i ≠ κ → IsIso (s κ - s i)) (i : I) :
    ∃ P : Retract (((DerivedCategory.singleFunctor C 0).obj (if i = κ then L else 0))⟦(1 : ℤ)⟧) R,
      P.r ≫ P.i = (if i = κ then 𝟙 R else 0) ∧ bigJFixed_spectral_retract (t - s i) P := by
  obtain ⟨P, h1, h2⟩ := bigJFixed_smoothing_spectrum κ e s t ht hs i
  exact ⟨P, h1, (bigJFixed_spectral_retract_iff _ _).mpr h2⟩

end HodgeAtoms.Stack

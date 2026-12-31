module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.Topology.Sober
import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Components
import StacksFrontier.AlgebraicGeometry.NormalProperModel.Basic
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.UniversalHomeomorphism
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.UniversalProperty

/-!
# Lifting morphisms to a normal scheme that is integral and birational over the target
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- A normal integral scheme that is integral and birational over an integral scheme `Z` is
isomorphic over `Z` to the normalization of `Z`. -/
private theorem exists_iso_normalizationScheme {X' Z : Scheme.{u}} [IsIntegral X'] [IsIntegral Z]
    [Stacks.AlgebraicGeometry.IsNormal X'] (ν : X' ⟶ Z) [IsIntegralHom ν]
    (hν : Stacks.AlgebraicGeometry.IsBirational ν) :
    ∃ e : X' ≅ Stacks.AlgebraicGeometry.Scheme.normalizationScheme Z
        (Stacks.AlgebraicGeometry.finite_irreducibleComponents_of_isIntegral Z),
      e.hom ≫ Stacks.AlgebraicGeometry.Scheme.normalization Z
        (Stacks.AlgebraicGeometry.finite_irreducibleComponents_of_isIntegral Z) = ν :=
  Stacks.AlgebraicGeometry.Scheme.exists_iso_normalizationScheme_of_isIntegralHom_of_isBirational
    (Stacks.AlgebraicGeometry.finite_irreducibleComponents_of_isIntegral Z) ν
    (fun U hU => Stacks.AlgebraicGeometry.finite_irreducibleComponents_of_isIntegral X' (ν ⁻¹ᵁ U)
      (QuasiCompact.isCompact_preimage (f := ν) (U : Set Z) U.isOpen hU))
    (fun U _ => Stacks.AlgebraicGeometry.isBirational_morphismRestrict ν hν U)

/-- Let `ν : X' ⟶ Z` be an integral birational morphism from a normal integral scheme to an
integral scheme. A morphism to `Z` from a normal scheme that maps generic points to the generic
point of `Z` lifts uniquely along `ν`. -/
theorem existsUnique_lift_of_isIntegralHom_of_isBirational {X' Z T : Scheme.{u}} [IsIntegral X']
    [IsIntegral Z] [Stacks.AlgebraicGeometry.IsNormal X'] [Stacks.AlgebraicGeometry.IsNormal T]
    (ν : X' ⟶ Z) [IsIntegralHom ν] (hν : Stacks.AlgebraicGeometry.IsBirational ν) (g : T ⟶ Z)
    (hg : ∀ η ∈ genericPoints T, g η ∈ genericPoints Z) : ∃! h : T ⟶ X', h ≫ ν = g := by
  obtain ⟨e, he⟩ := exists_iso_normalizationScheme ν hν
  obtain ⟨l, hl, huniq⟩ := Stacks.AlgebraicGeometry.Scheme.existsUnique_lift_normalization
    (Stacks.AlgebraicGeometry.finite_irreducibleComponents_of_isIntegral Z) g
    (fun η => hg η.1 η.2)
  refine ⟨l ≫ e.inv, ?_, fun k hk => ?_⟩
  · change (l ≫ e.inv) ≫ ν = g
    rw [← he, Category.assoc, Iso.inv_hom_id_assoc, hl]
  · have h1 : k ≫ e.hom = l := huniq _ (by
      change (k ≫ e.hom) ≫ _ = g
      rw [Category.assoc, he]
      exact hk)
    rw [← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A dominant morphism between integral schemes maps generic points to generic points. -/
theorem map_mem_genericPoints_of_isDominant {T Z : Scheme.{u}} [IsIntegral T] [IsIntegral Z]
    (g : T ⟶ Z) [IsDominant g] {η : T} (hη : η ∈ genericPoints T) : g η ∈ genericPoints Z := by
  rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hη ⊢
  have h1 := (genericPoint_spec T).image g.continuous
  rw [Set.image_univ, g.denseRange.closure_range] at h1
  rw [hη]
  exact h1.eq (genericPoint_spec Z)

/-- An integral birational morphism between integral schemes is dominant. -/
theorem isDominant_of_isBirational {X' Z : Scheme.{u}} [IsIntegral X'] [IsIntegral Z] (ν : X' ⟶ Z)
    (hν : Stacks.AlgebraicGeometry.IsBirational ν) : IsDominant ν := by
  refine ⟨?_⟩
  have h1 := hν.bijOn.mapsTo (show genericPoint X' ∈ genericPoints X' by
    simp [genericPoints_eq_singleton])
  rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at h1
  rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro z
  have h2 : z ∈ closure ({genericPoint Z} : Set Z) := by
    rw [(genericPoint_spec Z).def]
    trivial
  exact closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range.mpr ⟨_, h1⟩)) h2

/-- An integral birational morphism from a normal integral scheme to an integral scheme locally of
finite type over a field is finite. -/
theorem isFinite_of_isIntegralHom_of_isBirational {K : Type u} [Field K] {X' Z : Scheme.{u}}
    [IsIntegral X'] [IsIntegral Z] [Stacks.AlgebraicGeometry.IsNormal X'] (ν : X' ⟶ Z)
    [IsIntegralHom ν] (hν : Stacks.AlgebraicGeometry.IsBirational ν)
    (z : Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType z] : IsFinite ν := by
  obtain ⟨e, he⟩ := exists_iso_normalizationScheme ν hν
  have h1 := Stacks.AlgebraicGeometry.Scheme.isFinite_normalization
    (Stacks.AlgebraicGeometry.isNagataScheme_of_locallyOfFiniteType_over_field K z)
    (Stacks.AlgebraicGeometry.finite_irreducibleComponents_of_isIntegral Z)
  rw [← he]
  infer_instance

end HodgeAtoms

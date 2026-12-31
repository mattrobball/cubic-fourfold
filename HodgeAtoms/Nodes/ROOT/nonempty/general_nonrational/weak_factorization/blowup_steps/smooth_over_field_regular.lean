module
/- Smooth schemes over a field are locally Noetherian with regular local rings. -/

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.RingTheory.Smooth.Regular

public section

open CategoryTheory AlgebraicGeometry

universe u

/-- The regular-scheme criterion for a scheme smooth over an arbitrary field (Stacks 056S).
Taking `k = ℂ` gives the complex-field specialization. On an affine open `V ∋ x` the ring
`Γ(X, V)` is a smooth `k`-algebra, and the stalk at `x` is its localization at the prime of `x`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.smooth_over_field_regular"]
theorem smooth_over_field_regular (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [Smooth f] :
    IsLocallyNoetherian X ∧ ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) := by
  refine ⟨LocallyOfFiniteType.isLocallyNoetherian f, fun x => ?_⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hsm : (f.appLE ⊤ V le_top).hom.Smooth :=
    f.smooth_appLE (isAffineOpen_top _) hV le_top
  let φ : k →+* Γ(X, V) :=
    (f.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  have hφ : φ.Smooth :=
    RingHom.Smooth.comp (RingHom.Smooth.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv)) hsm
  let : Algebra k Γ(X, V) := φ.toAlgebra
  have : Algebra.Smooth k Γ(X, V) := hφ.toAlgebra
  let q := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  have := TauCeti.isRegularLocalRing_localization_of_isSmoothAt (R := k) q
  let : Algebra Γ(X, V) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxV⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) q := hV.isLocalization_stalk ⟨x, hxV⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q)
      (X.presheaf.stalk x)).toRingEquiv

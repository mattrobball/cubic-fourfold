module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.AlgebraicGeometry.Over
public import Hironaka.Algebra.RegularSmooth.SmoothAt
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale.quotient_coaction

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

variable (K : Type u) [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)

/-- The algebra structure on the global functions of an affine scheme over a field, read on
spectra. -/
theorem specMap_sectionsAlgebra_top (V : Over 𝐒) [IsAffine V.left] :
    let := V.hom.hironaka_sectionsAlgebra ⊤
    Spec.map (CommRingCat.ofHom (algebraMap K Γ(V.left, ⊤))) = V.left.isoSpec.inv ≫ V.hom := by
  intro _
  rw [Iso.eq_inv_comp]
  change V.left.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
    V.hom.appLE ⊤ ⊤ le_top) = V.hom
  have h : V.hom.appLE ⊤ ⊤ le_top = V.hom.appTop := (Scheme.Hom.app_eq_appLE V.hom).symm
  rw [h, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]

private theorem mem_basicOpen_spec_field (c : Γ(Spec (CommRingCat.of K), ⊤))
    (s : Spec (CommRingCat.of K)) : s ∈ (Spec (CommRingCat.of K)).basicOpen c ↔ c ≠ 0 := by
  constructor
  · rintro h rfl
    rw [Scheme.basicOpen_zero] at h
    exact h
  · intro h
    have h1 : (Scheme.ΓSpecIso (CommRingCat.of K)).hom c ≠ 0 := fun h' =>
      h ((Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.injective
        (h'.trans (map_zero _).symm))
    have h2 : IsUnit c :=
      (MulEquiv.isUnit_map (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv).mp
        (isUnit_iff_ne_zero.mpr h1 : IsUnit (M := K) _)
    rw [Scheme.basicOpen_of_isUnit _ h2]
    trivial

/-- The spectrum of a `K`-algebra as a scheme over `K`. Naming it keeps the algebra structure
visible when the algebra is `K` itself. -/
private noncomputable abbrev specOver (C : Type u) [CommRing C] [Algebra K C] : Over 𝐒 :=
  Scheme.asOver (Spec (CommRingCat.of C)) 𝐒

/-- The values of functions at a rational point `q` of an affine scheme: a homomorphism `q₀` to the
base field such that `q₀ a` vanishes exactly when `a` does at `q`. -/
theorem exists_value_unitPoint (V : Over 𝐒) [IsAffine V.left] [Algebra K Γ(V.left, ⊤)]
    (halg : Spec.map (CommRingCat.ofHom (algebraMap K Γ(V.left, ⊤))) =
      V.left.isoSpec.inv ≫ V.hom) (q : 𝟙_ (Over 𝐒) ⟶ V) :
    ∃ q₀ : Γ(V.left, ⊤) →ₐ[K] K,
      (∀ (C : Type u) [CommRing C] [Algebra K C] (a : Γ(V.left, ⊤)),
        (toUnit (Scheme.asOver (Spec (CommRingCat.of C)) 𝐒) ≫ q).left.appTop a =
          (Scheme.ΓSpecIso (CommRingCat.of C)).inv (algebraMap K C (q₀ a))) ∧
      (∀ a, q.left.appTop a = 0 ↔ q₀ a = 0) ∧
      ∀ y ∈ Set.range q.left.base, ∀ a, y ∈ V.left.basicOpen a ↔ q₀ a ≠ 0 := by
  have hinj : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of K)).inv :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.injective
  obtain ⟨q₀, hq₀⟩ := exists_algHom_of_point V halg (toUnit (specOver K K) ≫ q)
  have hiso : IsIso (toUnit (specOver K K)).left :=
    inferInstanceAs (IsIso (Spec.map (𝟙 (CommRingCat.of K))))
  have hiso' : IsIso (toUnit (specOver K K)).left.appTop :=
    inferInstanceAs (IsIso (Scheme.Γ.map (toUnit (specOver K K)).left.op))
  have hinj' : Function.Injective (toUnit (specOver K K)).left.appTop :=
    (asIso (toUnit (specOver K K)).left.appTop).commRingCatIsoToRingEquiv.injective
  have hzero : ∀ a, q.left.appTop a = 0 ↔ q₀ a = 0 := by
    intro a
    have h1 : (toUnit (specOver K K)).left.appTop (q.left.appTop a) =
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv (q₀ a) := hq₀ a
    constructor
    · intro h
      rw [h] at h1
      exact hinj (h1.symm.trans ((map_zero _).trans (map_zero _).symm))
    · intro h
      rw [h] at h1
      exact hinj' (h1.trans ((map_zero _).trans (map_zero _).symm))
  refine ⟨q₀, fun C _ _ a => ?_, hzero, ?_⟩
  · let s : specOver K C ⟶ specOver K K :=
        Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap K C))) (by
      change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K K)) =
        Spec.map (CommRingCat.ofHom (algebraMap K C))
      rw [← Spec.map_comp]
      rfl)
    have h1 : toUnit (specOver K C) ≫ q = s ≫ toUnit (specOver K K) ≫ q := by
      rw [← Category.assoc, Subsingleton.elim (s ≫ toUnit (specOver K K)) (toUnit _)]
    change (toUnit (specOver K C) ≫ q).left.appTop a = _
    rw [h1, Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hq₀]
    exact (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap K C))) (q₀ a)).symm
  · rintro _ ⟨s, rfl⟩ a
    have h1 : q.left ⁻¹ᵁ V.left.basicOpen a = Scheme.basicOpen _ (q.left.appTop a) :=
      Scheme.preimage_basicOpen q.left a
    have h2 : s ∈ q.left ⁻¹ᵁ V.left.basicOpen a ↔ q.left.appTop a ≠ 0 := by
      rw [h1]
      exact mem_basicOpen_spec_field K _ s
    exact h2.trans (not_congr (hzero a))

/-- An affine scheme over a field is the spectrum of an algebra over the field. -/
theorem exists_specOver_iso (T : Over 𝐒) [IsAffine T.left] :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra K C),
      Nonempty (Scheme.asOver (Spec (CommRingCat.of C)) 𝐒 ≅ T) := by
  let := T.hom.hironaka_sectionsAlgebra ⊤
  exact ⟨Γ(T.left, ⊤), inferInstance, inferInstance,
    ⟨Over.isoMk T.left.isoSpec.symm (specMap_sectionsAlgebra_top K T).symm⟩⟩

/-- The spectrum of the base field maps epimorphically to the terminal object. -/
theorem epi_toUnit_specOver : Epi (toUnit (Scheme.asOver (Spec (CommRingCat.of K)) 𝐒)) := by
  change Epi (toUnit (specOver K K))
  let w : 𝟙_ (Over 𝐒) ⟶ specOver K K := Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ Spec.map (𝟙 (CommRingCat.of K)) = 𝟙 _
    rw [Spec.map_id, Category.comp_id])
  have h : w ≫ toUnit (specOver K K) = 𝟙 _ := Subsingleton.elim _ _
  have : IsSplitEpi (toUnit (specOver K K)) := ⟨⟨⟨w, h⟩⟩⟩
  infer_instance

/-- A rational point of `𝔾ₘ` is a unit `u` of the base field: its value in every algebra is the
image of `u`. -/
theorem exists_unit_of_groupPoint (t : 𝟙_ (Over 𝐒) ⟶ (multiplicativeGroupScheme K).X) :
    ∃ u : Kˣ, (∀ (C : Type u) [CommRing C] [Algebra K C],
        multiplicativeGroupSchemePointsMulEquiv (R := K) (A := C)
          (toUnit (Scheme.asOver (Spec (CommRingCat.of C)) 𝐒) ≫ t) =
          Units.map (algebraMap K C).toMonoidHom u) ∧ (u = 1 → t = 1) := by
  refine ⟨multiplicativeGroupSchemePointsMulEquiv (R := K) (A := K)
    (toUnit (specOver K K) ≫ t), fun C _ _ => ?_, fun h => ?_⟩
  · have h1 := multiplicativeGroupSchemePointsMulEquiv_mapValue (R := K) (Algebra.ofId K C)
      (toUnit (specOver K K) ≫ t)
    rw [← Category.assoc, Subsingleton.elim (_ ≫ toUnit (specOver K K)) (toUnit _)] at h1
    exact h1
  · have h1 : toUnit (specOver K K) ≫ t = 1 :=
      (multiplicativeGroupSchemePointsMulEquiv (R := K) (A := K)).injective
        (h.trans (map_one _).symm)
    have := epi_toUnit_specOver K
    rw [← cancel_epi (toUnit (specOver K K)), h1, MonObj.comp_one]

/-- Every unit of the base field is a rational point of `𝔾ₘ`. -/
theorem exists_groupPoint_of_unit (c : Kˣ) :
    ∃ t : 𝟙_ (Over 𝐒) ⟶ (multiplicativeGroupScheme K).X,
      (∀ (C : Type u) [CommRing C] [Algebra K C],
        multiplicativeGroupSchemePointsMulEquiv (R := K) (A := C)
          (toUnit (Scheme.asOver (Spec (CommRingCat.of C)) 𝐒) ≫ t) =
          Units.map (algebraMap K C).toMonoidHom c) ∧ (t = 1 → c = 1) := by
  let w : 𝟙_ (Over 𝐒) ⟶ specOver K K := Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ Spec.map (𝟙 (CommRingCat.of K)) = 𝟙 _
    rw [Spec.map_id, Category.comp_id])
  let e := multiplicativeGroupSchemePointsMulEquiv (R := K) (A := K)
  have hw : toUnit (specOver K K) ≫ w = 𝟙 _ := by
    apply Over.OverMorphism.ext
    change Spec.map (𝟙 (CommRingCat.of K)) ≫ 𝟙 _ = 𝟙 _
    rw [Spec.map_id, Category.comp_id]
  have ht : toUnit (specOver K K) ≫ w ≫ e.symm c = e.symm c := by
    rw [← Category.assoc, hw, Category.id_comp]
  obtain ⟨u', hu', -⟩ := exists_unit_of_groupPoint K (w ≫ e.symm c)
  have huu : u' = c := by
    have h1 := hu' K
    change e (toUnit (specOver K K) ≫ w ≫ e.symm c) = _ at h1
    rw [ht, MulEquiv.apply_symm_apply] at h1
    exact (h1.trans (Units.ext rfl)).symm
  refine ⟨w ≫ e.symm c, huu ▸ hu', fun h => ?_⟩
  rw [h, MonObj.comp_one] at ht
  exact (EmbeddingLike.map_eq_one_iff (f := e.symm)).mp ht.symm

end HodgeAtoms

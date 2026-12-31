module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.projective_subdivision_of_realizes.stalk_coordinates
import Hironaka.Scheme.IdealSheaf.Order.Constructible
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes

/-!
# The order of an ideal sheaf along boundary components

Whether an ideal sheaf lies in a monomial ideal of the boundary components does not change under
specialization inside the intersection of the components involved, hence is constant on connected
subsets of that intersection.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open IsLocalRing (maximalIdeal)

namespace HodgeAtoms

/-- Containment of the stalk of `I` in the monomial ideal of weight `k` can be checked at a
specialization, when the ideal sheaves of positive weight pass through the generization. -/
@[blueprint "HodgeAtoms.stalkIdeal_le_iSup_prod_iff_of_specializes"]
theorem stalkIdeal_le_iSup_prod_iff_of_specializes {W : Scheme.{0}} {κ : Type*}
    (I : W.IdealSheafData) (P : κ → W.IdealSheafData) (u : κ → ℕ) {ξ z : W} (h : ξ ⤳ z)
    (hξ : ∀ r, u r ≠ 0 → ξ ∈ (P r).support) (v : AddValuation (W.presheaf.stalk z) ℕ∞)
    (hv : ∀ (k : ℕ) (g : W.presheaf.stalk z), (k : ℕ∞) ≤ v g ↔
      g ∈ ⨆ (a : κ →₀ ℕ) (_ : k ≤ Finsupp.weight u a),
        ∏ r ∈ a.support, (P r).stalkIdeal z ^ a r) (k : ℕ) :
    (I.stalkIdeal ξ ≤ ⨆ (a : κ →₀ ℕ) (_ : k ≤ Finsupp.weight u a),
        ∏ r ∈ a.support, (P r).stalkIdeal ξ ^ a r) ↔
      I.stalkIdeal z ≤ ⨆ (a : κ →₀ ℕ) (_ : k ≤ Finsupp.weight u a),
        ∏ r ∈ a.support, (P r).stalkIdeal z ^ a r := by
  let : Algebra (W.presheaf.stalk z) (W.presheaf.stalk ξ) :=
    (W.presheaf.stalkSpecializes h).hom.toAlgebra
  let p : Ideal (W.presheaf.stalk z) :=
    (maximalIdeal (W.presheaf.stalk ξ)).comap (W.presheaf.stalkSpecializes h).hom
  have : IsLocalization.AtPrime (W.presheaf.stalk ξ) p :=
    TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes h
  have hmap (J : W.IdealSheafData) :
      J.stalkIdeal ξ = (J.stalkIdeal z).map (algebraMap _ (W.presheaf.stalk ξ)) :=
    J.stalkIdeal_specializes h
  have hF (k : ℕ) : (⨆ (a : κ →₀ ℕ) (_ : k ≤ Finsupp.weight u a),
        ∏ r ∈ a.support, (P r).stalkIdeal ξ ^ a r) =
      (⨆ (a : κ →₀ ℕ) (_ : k ≤ Finsupp.weight u a),
        ∏ r ∈ a.support, (P r).stalkIdeal z ^ a r).map (algebraMap _ (W.presheaf.stalk ξ)) := by
    rw [Ideal.map_iSup]
    refine iSup_congr fun a => ?_
    rw [Ideal.map_iSup]
    refine iSup_congr fun _ => ?_
    rw [← Ideal.mapHom_apply, map_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [map_pow, Ideal.mapHom_apply, hmap (P r)]
  rw [hF, hmap I]
  refine map_le_map_iff_of_addValuation p _ v hv ?_ (I.stalkIdeal z) k
  refine iSup₂_le fun a ha => ?_
  obtain ⟨r, hr, hur⟩ : ∃ r ∈ a.support, u r ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : Finsupp.weight u a = 0 := by
      rw [Finsupp.weight_apply]
      exact Finset.sum_eq_zero fun r hr => by simp only [hcon r hr, smul_zero]
    omega
  have hrp : (P r).stalkIdeal z ≤ p := by
    refine Ideal.map_le_iff_le_comap.1 ?_
    have h1 : ((P r).stalkIdeal z).map (W.presheaf.stalkSpecializes h).hom = (P r).stalkIdeal ξ :=
      (hmap (P r)).symm
    rw [h1]
    exact IsLocalRing.le_maximalIdeal
      ((Scheme.IdealSheafData.mem_support_iff_stalkIdeal_ne_top (P r) ξ).1 (hξ r hur))
  refine Ideal.prod_le_inf.trans ((Finset.inf_le hr).trans ?_)
  exact (Ideal.pow_le_self (Finsupp.mem_support_iff.1 hr)).trans hrp

/-- A property which is invariant under specialization inside a closed set `T` of a noetherian
sober space is constant on preconnected subsets of `T`. -/
@[blueprint "HodgeAtoms.iff_of_isPreconnected_of_specializes"]
theorem iff_of_isPreconnected_of_specializes {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    [QuasiSober X] {T : Set X} (hT : IsClosed T) (Q : X → Prop)
    (hQ : ∀ y y', y ⤳ y' → y ∈ T → y' ∈ T → (Q y ↔ Q y'))
    {C : Set X} (hC : IsPreconnected C) (hCT : C ⊆ T) {x y : X} (hx : x ∈ C) (hy : y ∈ C) :
    Q x ↔ Q y := by
  obtain ⟨S, hSfin, hSclosed, hSirr, hSeq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hT
  have hconst : ∀ Z ∈ S, ∀ a ∈ Z, ∀ b ∈ Z, (Q a ↔ Q b) := by
    intro Z hZ a ha b hb
    obtain ⟨η, hη⟩ := QuasiSober.sober (hSirr Z hZ) (hSclosed Z hZ)
    have hZT : Z ⊆ T := hSeq ▸ Set.subset_sUnion_of_mem hZ
    exact (hQ η a (hη.specializes ha) (hZT hη.mem) (hZT ha)).symm.trans
      (hQ η b (hη.specializes hb) (hZT hη.mem) (hZT hb))
  have hclosed (R : X → Prop) (hR : ∀ Z ∈ S, ∀ a ∈ Z, ∀ b ∈ Z, (R a ↔ R b)) :
      IsClosed {a | a ∈ T ∧ R a} := by
    have : {a | a ∈ T ∧ R a} = ⋃ Z ∈ {Z | Z ∈ S ∧ ∀ a ∈ Z, R a}, Z := by
      ext a
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨haT, haR⟩
        rw [hSeq] at haT
        obtain ⟨Z, hZ, haZ⟩ := haT
        exact ⟨Z, ⟨hZ, fun b hb => (hR Z hZ a haZ b hb).1 haR⟩, haZ⟩
      · rintro ⟨Z, ⟨hZ, hZR⟩, haZ⟩
        exact ⟨hSeq ▸ Set.mem_sUnion_of_mem haZ hZ, hZR a haZ⟩
    have hfin : {Z | Z ∈ S ∧ ∀ a ∈ Z, R a}.Finite := hSfin.subset fun Z hZ => hZ.1
    rw [this]
    exact hfin.isClosed_biUnion fun Z hZ => hSclosed Z hZ.1
  by_contra hne
  have h := isPreconnected_closed_iff.1 hC {a | a ∈ T ∧ Q a} {a | a ∈ T ∧ ¬ Q a}
    (hclosed Q hconst) (hclosed _ fun Z hZ a ha b hb => not_congr (hconst Z hZ a ha b hb))
    fun a ha => by
      by_cases h : Q a
      · exact Or.inl ⟨hCT ha, h⟩
      · exact Or.inr ⟨hCT ha, h⟩
  have h1 : (C ∩ {a | a ∈ T ∧ Q a}).Nonempty := by
    by_cases hxQ : Q x
    · exact ⟨x, hx, hCT hx, hxQ⟩
    · exact ⟨y, hy, hCT hy, by_contra fun hyQ => hne (iff_of_false hxQ hyQ)⟩
  have h2 : (C ∩ {a | a ∈ T ∧ ¬ Q a}).Nonempty := by
    by_cases hxQ : Q x
    · exact ⟨y, hy, hCT hy, fun hyQ => hne (iff_of_true hxQ hyQ)⟩
    · exact ⟨x, hx, hCT hx, hxQ⟩
  obtain ⟨a, -, ha, ha'⟩ := h h1 h2
  exact ha'.2 ha.2

/-- Every point off `U` lies on a boundary component. -/
@[blueprint "HodgeAtoms.exists_mem_component_of_notMem"]
theorem exists_mem_component_of_notMem {T : Type*} [TopologicalSpace T] {U : Set T}
    (hU : IsOpen U) {y : T} (hy : y ∉ U) :
    ∃ r : (toroidalBoundaryComplex T U).Ray, y ∈ toroidalBoundaryComplex.component r := by
  let y' : ↥(Uᶜ) := ⟨y, hy⟩
  let E : IrreducibleCloseds T :=
    { carrier := Subtype.val '' irreducibleComponent y'
      isIrreducible' := isIrreducible_irreducibleComponent.image _
        continuous_subtypeVal.continuousOn
      isClosed' := hU.isClosed_compl.isClosedEmbedding_subtypeVal.isClosedMap _
        isClosed_irreducibleComponent }
  have hE : Maximal (fun F : IrreducibleCloseds T => (F : Set T) ⊆ Uᶜ) E := by
    refine ⟨?_, fun F hF hEF => ?_⟩
    · rintro _ ⟨a, -, rfl⟩
      exact a.2
    · let F' : Set ↥(Uᶜ) := Subtype.val ⁻¹' (F : Set T)
      have hF' : IsIrreducible F' := by
        refine ⟨⟨y', hEF (show y ∈ (E : Set T) from ⟨y', mem_irreducibleComponent, rfl⟩)⟩,
          fun a b ha hb h1 h2 => ?_⟩
        obtain ⟨a', ha', rfl⟩ := isOpen_induced_iff.1 ha
        obtain ⟨b', hb', rfl⟩ := isOpen_induced_iff.1 hb
        obtain ⟨x1, hx1⟩ := h1
        obtain ⟨x2, hx2⟩ := h2
        obtain ⟨w, hw1, hw2⟩ := F.isIrreducible.isPreirreducible a' b' ha' hb'
          ⟨x1.1, hx1⟩ ⟨x2.1, hx2⟩
        exact ⟨⟨w, hF hw1⟩, hw1, hw2⟩
      have hsub : irreducibleComponent y' ⊆ F' := fun a ha => hEF ⟨a, ha, rfl⟩
      have := eq_irreducibleComponent hF'.isPreirreducible hsub
      intro a ha
      exact ⟨⟨a, hF ha⟩, this ▸ (show (⟨a, hF ha⟩ : ↥(Uᶜ)) ∈ F' from ha), rfl⟩
  have : E ∈ Set.range (toroidalBoundaryComplex.component (T := T) (U := U)) := by
    rw [toroidalBoundaryComplex.range_component]
    exact hE
  obtain ⟨r, hr⟩ := this
  refine ⟨r, ?_⟩
  rw [hr]
  exact ⟨y', mem_irreducibleComponent, rfl⟩

end HodgeAtoms

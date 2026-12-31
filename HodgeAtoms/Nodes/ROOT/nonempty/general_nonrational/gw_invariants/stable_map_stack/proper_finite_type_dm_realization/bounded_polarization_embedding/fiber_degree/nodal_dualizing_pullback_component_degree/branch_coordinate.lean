module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.split_node_chart
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.node_branch_uniformizer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.node_branch_differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.generic_open_immersion_fraction
import Mathlib.AlgebraicGeometry.FunctionField

public section

open CategoryTheory AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped KaehlerDifferential

namespace HodgeAtoms

universe u

/-- For a morphism to an affine scheme, a function lies in the prime of the image of a point
exactly when its pullback vanishes at the point. -/
theorem mem_asIdeal_iff_germ_mem_maximalIdeal {Z : Scheme.{u}} {R : CommRingCat.{u}}
    (q : Z ⟶ Spec R) (z : Z) (t : R) :
    t ∈ (q z).asIdeal ↔ Z.presheaf.germ ⊤ z trivial (q.appTop ((Scheme.ΓSpecIso R).inv t)) ∈
      maximalIdeal (Z.presheaf.stalk z) := by
  have h₁ : q z ∈ (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv t) ↔ t ∉ (q z).asIdeal := by
    rw [basicOpen_eq_of_affine]
    exact PrimeSpectrum.mem_basicOpen _ _
  have h₂ : q z ∈ (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv t) ↔
      z ∈ Z.basicOpen (q.appTop ((Scheme.ΓSpecIso R).inv t)) := by
    change q z ∈ (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv t) ↔
      z ∈ Z.basicOpen (q.app ⊤ ((Scheme.ΓSpecIso R).inv t))
    rw [← Scheme.preimage_basicOpen]
    rfl
  rw [mem_maximalIdeal, mem_nonunits_iff, ← Scheme.mem_basicOpen_top, ← h₂, h₁, not_not]

/-- At a point `z` of an integral scheme `Z` over the node of a split node chart, where the local
ring is a discrete valuation ring and the map to the chart is generically an open immersion, one
of the two node coordinates is a uniformizer and its differential generates all differentials. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.branch_coordinate"]
theorem exists_branch_coordinate {K : Type u} [Field K] {D Z : Scheme.{u}}
    (ρ : D ⟶ Spec (CommRingCat.of K)) (A : SplitNodeChart ρ) [IsIntegral Z]
    [Z.Over (Spec (CommRingCat.of K))] (q : Z ⟶ Spec (CommRingCat.of A.chartRing))
    (hq : q ≫ A.toCurve ≫ ρ = Z ↘ Spec (CommRingCat.of K)) (z : Z)
    [IsDiscreteValuationRing (Z.presheaf.stalk z)]
    (hw : ∀ j : Fin 2, A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing
      (MvPolynomial.X j)) ∈ (q z).asIdeal)
    (hne : q (genericPoint Z) ≠ q z) (G : Z.Opens) [Nonempty G] [IsOpenImmersion (G.ι ≫ q)] :
    ∃ j : Fin 2, ∃ x : Z.presheaf.stalk z,
      x = Z.presheaf.germ ⊤ z trivial (q.appTop ((Scheme.ΓSpecIso (CommRingCat.of A.chartRing)).inv
        (A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X j))))) ∧
      Irreducible x ∧ ∀ s : Z.presheaf.stalk z, ∃ g : Z.presheaf.stalk z,
        KaehlerDifferential.D K (Z.presheaf.stalk z) s =
          g • KaehlerDifferential.D K (Z.presheaf.stalk z) x := by
  let P := MvPolynomial (Fin 2) K
  let S := Z.presheaf.stalk z
  letI : Algebra K A.ambientRing :=
    ((algebraMap P A.ambientRing).comp (algebraMap K P)).toAlgebra
  have : IsScalarTower K P A.ambientRing := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let π : A.chartRing →+* S := ((Z.presheaf.germ ⊤ z trivial).hom.comp q.appTop.hom).comp
    (Scheme.ΓSpecIso (CommRingCat.of A.chartRing)).inv.hom
  have hπ : ∀ t : A.chartRing, π t = Z.presheaf.germ ⊤ z trivial
      (q.appTop ((Scheme.ΓSpecIso (CommRingCat.of A.chartRing)).inv t)) := fun _ => rfl
  let φ₀ : A.ambientRing →+* S := π.comp A.restrict
  have hφ₀ : ∀ e, φ₀ e = π (A.restrict e) := fun _ => rfl
  have hn : ∀ {R R' : CommRingCat.{u}} (f : R ⟶ R') (r : R),
      (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv r) = (Scheme.ΓSpecIso R').inv (f r) :=
    fun f r => (congr($(Scheme.ΓSpecIso_inv_naturality f) r)).symm
  have hcomm : ∀ k : K, φ₀ (algebraMap K A.ambientRing k) = algebraMap K S k := by
    intro k
    rw [Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk_apply,
      Scheme.Modules.baseRingToGlobalSections_apply, ← hq, A.toCurve_comp, hφ₀, hπ]
    simp only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
    rw [hn, hn, hn]
    rfl
  let φ : A.ambientRing →ₐ[K] S := { φ₀ with commutes' := hcomm }
  have hX : ∀ j : Fin 2, φ₀ (algebraMap P A.ambientRing (MvPolynomial.X j)) ∈ maximalIdeal S :=
    fun j => (mem_asIdeal_iff_germ_mem_maximalIdeal q z _).mp (hw j)
  have h0 : φ₀ (algebraMap P A.ambientRing (MvPolynomial.X 0 * MvPolynomial.X 1)) = 0 := by
    have h : algebraMap P A.ambientRing (MvPolynomial.X 0 * MvPolynomial.X 1) ∈
        RingHom.ker A.restrict := by
      rw [A.ker_restrict]
      exact Ideal.mem_span_singleton_self _
    rw [hφ₀, RingHom.mem_ker.mp h, map_zero]
  have hinj : Function.Injective (algebraMap S Z.functionField) :=
    IsFractionRing.injective S Z.functionField
  have : Nonempty (⊤ : Z.Opens) := ⟨⟨z, trivial⟩⟩
  have hF : ∀ y : Γ(Z, ⊤), algebraMap S Z.functionField (Z.presheaf.germ ⊤ z trivial y) =
      Z.germToFunctionField ⊤ y := fun y => Scheme.algebraMap_germ_eq_germToFunctionField _ _ y
  have hlift : ∀ a : Γ(Spec (CommRingCat.of A.chartRing), ⊤), ∃ e : A.ambientRing,
      φ₀ e = Z.presheaf.germ ⊤ z trivial (q.appTop a) := by
    intro a
    obtain ⟨e, he⟩ := A.restrict_surjective
      ((Scheme.ΓSpecIso (CommRingCat.of A.chartRing)).hom a)
    refine ⟨e, ?_⟩
    rw [hφ₀, hπ, he]
    exact congrArg (fun y => Z.presheaf.germ ⊤ z trivial (q.appTop y))
      (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of A.chartRing)) a)
  have hfrac : ∀ s : S, ∃ a b : A.ambientRing, φ₀ b ≠ 0 ∧ s * φ₀ b = φ₀ a := by
    intro s
    obtain ⟨a, b, hb, hab⟩ :=
      exists_fraction_of_generic_openImmersion q G (algebraMap S Z.functionField s)
    obtain ⟨a', ha'⟩ := hlift a
    obtain ⟨b', hb'⟩ := hlift b
    refine ⟨a', b', fun h => hb ?_, hinj ?_⟩
    · rw [← hF, ← hb', h, map_zero]
    · rw [map_mul, hb', ha', hF, hF, hab]
  have hker : RingHom.ker φ₀ ≠ (maximalIdeal S).comap φ₀ := by
    intro heq
    apply hne
    refine PrimeSpectrum.ext (Ideal.ext fun t => ?_)
    obtain ⟨e, rfl⟩ := A.restrict_surjective t
    have hz : A.restrict e ∈ (q z).asIdeal ↔ φ₀ e = 0 := by
      rw [mem_asIdeal_iff_germ_mem_maximalIdeal q z]
      change e ∈ (maximalIdeal S).comap φ₀ ↔ _
      rw [← heq, RingHom.mem_ker]
    have hζ : A.restrict e ∈ (q (genericPoint Z)).asIdeal ↔ φ₀ e = 0 := by
      rw [mem_asIdeal_iff_germ_mem_maximalIdeal q (genericPoint Z), mem_maximalIdeal,
        mem_nonunits_iff]
      change ¬ IsUnit (Z.germToFunctionField ⊤ (q.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of A.chartRing)).inv (A.restrict e)))) ↔ _
      rw [isUnit_iff_ne_zero, not_not, ← hF]
      exact map_eq_zero_iff _ hinj
    exact hζ.trans hz.symm
  rcases irreducible_coordinate_of_node_branch (K := K) φ₀ h0 hX hker hfrac with
    ⟨h1, hirr⟩ | ⟨h1, hirr⟩
  · exact ⟨0, _, rfl, hirr, fun s =>
      exists_D_eq_smul_D_coordinate_of_node_branch φ 1 0 (by decide) h1 hirr hfrac s⟩
  · exact ⟨1, _, rfl, hirr, fun s =>
      exists_D_eq_smul_D_coordinate_of_node_branch φ 0 1 (by decide) h1 hirr hfrac s⟩

end HodgeAtoms

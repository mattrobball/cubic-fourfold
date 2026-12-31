module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.eq_one_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.exists_unique_pi_circuit

/-!
# π-nonsingular cones are the independent cones of π-multiplicity one
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

universe u

/-- The projection of a π-independent simplicial cone is simplicial. -/
theorem isSimplicial_map_fst {E : Type*} [AddCommGroup E] [Module ℝ E]
    {γ : PointedCone ℝ (E × ℝ)} (hs : γ.IsSimplicial) (hd : ¬ IsPiDependent γ) :
    (γ.map (LinearMap.fst ℝ E ℝ)).IsSimplicial := by
  obtain ⟨s, hsf, hli, hsγ⟩ := hs
  have hspan : Submodule.span ℝ (Set.range ((↑) : s → E × ℝ)) =
      Submodule.span ℝ (γ : Set (E × ℝ)) := by
    rw [Subtype.range_coe, ← hsγ]
    exact le_antisymm (Submodule.span_mono PointedCone.subset_hull)
      (Submodule.span_le.2 fun x hx => PointedCone.hull_le_span _ _ hx)
  have hker : Disjoint (Submodule.span ℝ (Set.range ((↑) : s → E × ℝ)))
      (LinearMap.ker (LinearMap.fst ℝ E ℝ)) := by
    rw [hspan, Submodule.disjoint_def]
    rintro ⟨a, t⟩ hx h0
    obtain rfl : a = 0 := h0
    by_contra hne
    have ht : t ≠ 0 := fun h => hne (by rw [h]; rfl)
    refine hd (isPiDependent_iff_mem_span.2 ?_)
    have := Submodule.smul_mem _ t⁻¹ hx
    simpa [ht] using this
  have hli' : LinearIndependent ℝ (LinearMap.fst ℝ E ℝ ∘ ((↑) : s → E × ℝ)) :=
    hli.linearIndependent.map hker
  refine ⟨LinearMap.fst ℝ E ℝ '' s, hsf.image _, ?_, ?_⟩
  · have h := hli'.linearIndepOn_id
    rwa [Set.range_comp, Subtype.range_coe] at h
  · rw [← hsγ]
    simp [PointedCone.map, PointedCone.hull, Submodule.map_span]

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} (B : K.Cobordism)

/-- A π-independent cone of a cobordism is π-nonsingular exactly when its π-multiplicity is one. -/
@[blueprint "pi_multiplicity_eq_one_iff"]
theorem piMultiplicity_eq_one_iff (c : K.Cell) {γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
    (hγ : γ ∈ (B.fan c).cones) (hd : ¬ IsPiDependent γ) :
    piMultiplicity (K.cellLattice c) γ = 1 ↔ K.IsPiNonsingularCone c γ := by
  have : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
  classical
  have hi : IsIntegralLattice (K.cellLattice c) := by
    refine isIntegralLattice_of_basis (Pi.basisFun ℤ (K.rays c)) (Pi.basisFun ℝ (K.rays c)) ?_
    intro r
    funext r'
    rw [Pi.basisFun_apply, Pi.basisFun_apply]
    obtain rfl | h := eq_or_ne r' r
    · simp
    · simp [h]
  have ht : IsToricCone (K.cellLattice c) (γ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) := by
    have hγt := (B.fan c).isToricCone hγ
    refine ⟨hγt.rational.map (f := AddMonoidHom.fst _ _) fun n => rfl, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ hx0 ⟨y, hy, hxy⟩
    have hinj : Set.InjOn Prod.fst (γ : Set ((K.rays c → ℝ) × ℝ)) := by
      rw [isPiDependent_iff, not_not] at hd
      exact hd
    have hsum : x + y = 0 := by
      refine hinj (add_mem hx hy) (zero_mem γ) ?_
      have hxy' : y.1 = -x.1 := hxy
      simp [hxy']
    refine hγt.salient x hx (fun h => hx0 (by rw [h]; rfl)) ?_
    rw [← eq_neg_of_add_eq_zero_right hsum]
    exact hy
  rw [piMultiplicity_of_not_isPiDependent hd, coneMultiplicity_eq_one_iff hi ht
    (isSimplicial_map_fst (B.isSimplicial c γ hγ) hd), isPiNonsingularCone_iff]
  exact (and_iff_right hd).symm

end ConeComplex.Cobordism

end HodgeAtoms

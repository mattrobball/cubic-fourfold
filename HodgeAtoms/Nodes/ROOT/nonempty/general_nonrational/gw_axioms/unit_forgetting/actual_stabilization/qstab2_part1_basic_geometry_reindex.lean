module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Reindexing the markings of a pointed prestable family by a permutation does not change the
number of special points at a point of the total space: the set of points that are non-smooth or
lie on a marking is the same, only its indexing changes. -/
theorem specialPointCount_reindex_perm {T : Scheme.{u}} {n : ℕ}
    (C : PointedPrestableFamily T n) (σ : Equiv.Perm (Fin n)) (η : C.total) :
    specialPointCount (C.reindex σ.toEmbedding) η = specialPointCount C η := by
  unfold specialPointCount
  dsimp only
  apply congrArg Set.ncard
  ext x
  simp only [PointedPrestableFamily.reindex_toBase, PointedPrestableFamily.reindex_marking]
  constructor
  · rintro (h | ⟨i, hi⟩)
    · exact Or.inl h
    · exact Or.inr ⟨σ i, hi⟩
  · rintro (h | ⟨j, hj⟩)
    · exact Or.inl h
    · refine Or.inr ⟨σ.symm j, ?_⟩
      have hidx : (σ.toEmbedding) (σ.symm j) = j := by
        simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
      rw [hidx]
      exact hj

/-- Forgetting a marking commutes with reordering the markings by a permutation: the
forgotten-mark fibre contraction of the reindexed family relative to `x` is the one of the
original family relative to `σ x`. On geometric fibres, reordering only renames the forgotten
section, the contracted components and the special-point counts are the same. -/
@[blueprint "qstab2_part1_basic_geometry_reindex"]
theorem isForgottenMarkFiberContraction_reindex_perm {V S : Scheme.{u}}
    {q : V ⟶ S} {n m : ℕ} {F : PrestableMap q n} {G : PrestableMap q m}
    (σ : Equiv.Perm (Fin n)) (x : Fin n)
    {ρ : F.curve.total ⟶ G.curve.total} {hρ : ρ ≫ G.curve.toBase = F.curve.toBase} :
    IsForgottenMarkFiberContraction (F.reindex σ.toEmbedding) G x ρ hρ ↔
      IsForgottenMarkFiberContraction F G (σ x) ρ hρ := by
  have hspec : ∀ {T : Scheme.{u}} (t : T ⟶ S) (η : (F.pullback t).curve.total),
      specialPointCount ((F.reindex σ.toEmbedding).pullback t).curve η =
        specialPointCount (F.pullback t).curve η := by
    intro T t η
    show specialPointCount ((F.pullback t).curve.reindex σ.toEmbedding) η =
      specialPointCount (F.pullback t).curve η
    exact specialPointCount_reindex_perm (F.pullback t).curve σ η
  rw [isForgottenMarkFiberContraction_iff (F.reindex σ.toEmbedding) G x ρ hρ,
    isForgottenMarkFiberContraction_iff F G (σ x) ρ hρ]
  constructor
  · intro h K _ _ t
    have hK := h K t
    have hEcontract : ∀ {E : Set ((F.reindex σ.toEmbedding).pullback t).curve.total},
        ((F.reindex σ.toEmbedding).pullback t).IsContractedComponent E ↔
          (F.pullback t).IsContractedComponent E := fun {E} => by
      constructor
      · intro hE
        obtain ⟨hirr, hsub⟩ := (PrestableMap.isContractedComponent_iff _).1 hE
        exact (PrestableMap.isContractedComponent_iff _).2 ⟨hirr, hsub⟩
      · intro hE
        obtain ⟨hirr, hsub⟩ := (PrestableMap.isContractedComponent_iff _).1 hE
        exact (PrestableMap.isContractedComponent_iff _).2 ⟨hirr, hsub⟩
    obtain ⟨hIso, hiff, hthird⟩ := hK
    refine ⟨?_, ?_, ?_⟩
    · rcases hIso with hr | ⟨E, hE, hm, hc⟩
      · exact Or.inl hr
      · refine Or.inr ⟨E, hEcontract.mp hE, hm, ?_⟩
        exact (hspec t _).symm.trans hc
    · constructor
      · intro ⟨E, hE, hm, hc⟩
        exact hiff.mp ⟨E, hEcontract.mpr hE, hm, (hspec t _).trans hc⟩
      · intro hnr
        obtain ⟨E, hE, hm, hc⟩ := hiff.mpr hnr
        exact ⟨E, hEcontract.mp hE, hm, (hspec t _).symm.trans hc⟩
    · intro E hE hm hc
      obtain ⟨p, hp, hpre, hsub, hiso⟩ := hthird E (hEcontract.mpr hE) hm ((hspec t _).trans hc)
      exact ⟨p, hp, hpre, hsub, hiso⟩
  · intro h K _ _ t
    have hK := h K t
    have hEcontract : ∀ {E : Set ((F.reindex σ.toEmbedding).pullback t).curve.total},
        ((F.reindex σ.toEmbedding).pullback t).IsContractedComponent E ↔
          (F.pullback t).IsContractedComponent E := fun {E} => by
      constructor
      · intro hE
        obtain ⟨hirr, hsub⟩ := (PrestableMap.isContractedComponent_iff _).1 hE
        exact (PrestableMap.isContractedComponent_iff _).2 ⟨hirr, hsub⟩
      · intro hE
        obtain ⟨hirr, hsub⟩ := (PrestableMap.isContractedComponent_iff _).1 hE
        exact (PrestableMap.isContractedComponent_iff _).2 ⟨hirr, hsub⟩
    obtain ⟨hIso, hiff, hthird⟩ := hK
    refine ⟨?_, ?_, ?_⟩
    · rcases hIso with hr | ⟨E, hE, hm, hc⟩
      · exact Or.inl hr
      · refine Or.inr ⟨E, hEcontract.mpr hE, hm, ?_⟩
        exact (hspec t _).trans hc
    · constructor
      · intro ⟨E, hE, hm, hc⟩
        exact hiff.mp ⟨E, hEcontract.mp hE, hm, (hspec t _).symm.trans hc⟩
      · intro hnr
        obtain ⟨E, hE, hm, hc⟩ := hiff.mpr hnr
        exact ⟨E, hEcontract.mpr hE, hm, (hspec t _).trans hc⟩
    · intro E hE hm hc
      obtain ⟨p, hp, hpre, hsub, hiso⟩ := hthird E (hEcontract.mp hE) hm ((hspec t _).symm.trans hc)
      exact ⟨p, hp, hpre, hsub, hiso⟩

end HodgeAtoms

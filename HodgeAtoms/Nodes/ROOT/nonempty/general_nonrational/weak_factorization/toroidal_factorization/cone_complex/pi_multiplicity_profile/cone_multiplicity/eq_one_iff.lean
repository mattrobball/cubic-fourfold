module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity
public import TauCeti.Geometry.Toric.Algebraic.Regular
public import Mathlib.Geometry.Convex.Cone.Simplicial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.natAbs_det
import TauCeti.Geometry.Toric.Algebraic.Ray.Generation
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Determinant

/-!
# Regular cones are the simplicial cones of multiplicity one
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]

/-- A simplicial toric cone has multiplicity one exactly when it is regular. -/
@[blueprint "toric_cone_multiplicity_eq_one_iff"]
theorem coneMultiplicity_eq_one_iff {i : N →+ V} (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsToricCone i σ) (hs : σ.IsSimplicial) :
    coneMultiplicity i σ = 1 ↔ IsRegularCone i σ := by
  classical
  have := hi.free
  have := hi.finite
  let v : ToricRay σ → N := primitiveGenerator hi hσ
  have hv (ρ : ToricRay σ) : IsPrimitiveGenerator i ρ (v ρ) :=
    isPrimitiveGenerator_primitiveGenerator hi hσ ρ
  have hset : {n : N | ∃ ρ : ToricRay σ, IsPrimitiveGenerator i ρ n} = Set.range v := by
    ext n
    exact ⟨fun ⟨ρ, hρ⟩ => ⟨ρ, (hρ.eq_primitiveGenerator hi hσ).symm⟩,
      fun ⟨ρ, hρ⟩ => ⟨ρ, hρ ▸ hv ρ⟩⟩
  have hspan : Submodule.span ℝ (σ : Set V) = Submodule.span ℝ (i '' Set.range v) := by
    refine le_antisymm (Submodule.span_le.2 fun x hx => ?_) (Submodule.span_mono ?_)
    · have hx' : x ∈ σ := hx
      rw [← hσ.hull_primitiveGenerator hi] at hx'
      exact PointedCone.hull_le_span _ _ hx'
    · rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
      exact ρ.val.isFaceOf.le (hv ρ).mem
  rw [coneMultiplicity_def, hset, AddSubgroup.relIndex_eq_one]
  constructor
  · intro hle
    have hli : LinearIndependent ℤ v := by
      have h1 : LinearIndependent ℤ fun ρ => i (v ρ) :=
        (linearIndependent_of_isPrimitiveGenerator hi.injective hs (Function.Embedding.refl _)
          hv).restrict_scalars (by simpa using Int.cast_injective)
      exact LinearIndependent.of_comp i.toIntLinearMap h1
    let S : Submodule ℤ N := Submodule.span ℤ (Set.range v)
    have hmemS (x : N) : x ∈ S ↔ i x ∈ Submodule.span ℝ (σ : Set V) := by
      constructor
      · intro hx
        have : S ≤ ((Submodule.span ℝ (σ : Set V)).toAddSubgroup.comap i).toIntSubmodule := by
          refine Submodule.span_le.2 ?_
          rintro _ ⟨ρ, rfl⟩
          exact Submodule.subset_span (ρ.val.isFaceOf.le (hv ρ).mem)
        exact this hx
      · intro hx
        have h := hle (show x ∈ (Submodule.span ℝ (σ : Set V)).toAddSubgroup.comap i from hx)
        rw [← Submodule.span_int_eq_addSubgroupClosure] at h
        exact h
    have : Module.IsTorsionFree ℤ (N ⧸ S) := by
      refine .of_smul_eq_zero fun m y hmy => ?_
      obtain ⟨x, rfl⟩ := S.mkQ_surjective y
      by_contra hne
      push Not at hne
      refine hne.2 ?_
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hmemS] at hmy
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hmemS]
      have hm : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hne.1
      have h := Submodule.smul_mem _ (m : ℝ)⁻¹ hmy
      rwa [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, inv_smul_smul₀ hm] at h
    have : Module.Finite ℤ (N ⧸ S) := inferInstance
    let bS : Module.Basis (ToricRay σ) ℤ S := Module.Basis.span hli
    let bQ := Module.finBasis ℤ (N ⧸ S)
    let b := Module.Basis.sumQuot bS bQ
    have : Finite (ToricRay σ) := ToricRay.finite_of_fg hσ.fg
    have := Fintype.ofFinite (ToricRay σ)
    let e := Fintype.equivFin (ToricRay σ ⊕ Fin (Module.finrank ℤ (N ⧸ S)))
    refine ⟨hσ, _, b.reindex e, Function.Embedding.inl.trans e.toEmbedding, ⟨fun ρ => ?_⟩⟩
    have hb : (b.reindex e) ((Function.Embedding.inl.trans e.toEmbedding) ρ) = v ρ := by
      have h1 : ((Module.Basis.span hli ρ : S) : N) = v ρ :=
        congrArg Subtype.val (Module.Basis.span_apply hli ρ)
      rw [Module.Basis.reindex_apply]
      change Module.Basis.sumQuot bS bQ (e.symm (e (Sum.inl ρ))) = v ρ
      rw [e.symm_apply_apply, Module.Basis.sumQuot_inl]
      exact h1
    rw [hb]
    exact hv ρ
  · rintro ⟨-, n, b, r, hb⟩ x hx
    have hbr (ρ : ToricRay σ) : b (r ρ) = v ρ :=
      (hb.isPrimitiveGenerator_apply ρ).eq_primitiveGenerator hi hσ
    have hx' : i x ∈ Submodule.span ℝ ((fun k => i (b k)) '' Set.range r) := by
      have hx1 : i x ∈ Submodule.span ℝ (σ : Set V) := hx
      rw [hspan] at hx1
      refine Submodule.span_mono ?_ hx1
      rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
      exact ⟨r ρ, ⟨ρ, rfl⟩, congrArg i (hbr ρ)⟩
    rw [Finsupp.mem_span_image_iff_linearCombination] at hx'
    obtain ⟨l, hl, hlx⟩ := hx'
    have hcast : Finsupp.linearCombination ℝ (fun k => i (b k))
        ((b.repr x).mapRange (Int.cast : ℤ → ℝ) Int.cast_zero) = i x := by
      conv_rhs => rw [← b.sum_repr x, map_sum]
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Finsupp.mapRange_apply]
    have hleq : l = (b.repr x).mapRange (Int.cast : ℤ → ℝ) Int.cast_zero :=
      (hi.linearIndependent_basis b) (hlx.trans hcast.symm)
    rw [← b.sum_repr x]
    refine sum_mem fun k _ => ?_
    by_cases hk : k ∈ Set.range r
    · obtain ⟨ρ, rfl⟩ := hk
      rw [hbr]
      exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self ρ)) _
    · have h0 : l k = 0 := Finsupp.notMem_support_iff.1 fun hks => hk (hl hks)
      rw [hleq, Finsupp.mapRange_apply, Int.cast_eq_zero] at h0
      rw [h0, zero_smul]
      exact zero_mem _

end HodgeAtoms

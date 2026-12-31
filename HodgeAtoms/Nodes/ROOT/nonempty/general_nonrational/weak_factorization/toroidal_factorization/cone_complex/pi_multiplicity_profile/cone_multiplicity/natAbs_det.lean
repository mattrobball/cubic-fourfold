module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity
public import Mathlib.Geometry.Convex.Cone.Simplicial
public import Mathlib.LinearAlgebra.Determinant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.api
import TauCeti.Geometry.Toric.Algebraic.Ray.Face
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# The multiplicity of a simplicial cone as a determinant
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]

/-- Primitive lattice vectors on different rays of a simplicial cone are linearly independent. -/
theorem linearIndependent_of_isPrimitiveGenerator {i : N →+ V} (hi : Function.Injective i)
    {σ : PointedCone ℝ V} (hσ : σ.IsSimplicial) {ι : Type*} (e : ι ↪ ToricRay σ) {v : ι → N}
    (hv : ∀ k, IsPrimitiveGenerator i (e k) (v k)) :
    LinearIndependent ℝ fun k => i (v k) := by
  obtain ⟨s, -, hs, hσs⟩ := hσ
  have hs' : LinearIndependent ℝ ((↑) : s → V) := hs.linearIndependent
  have hcone : σ = PointedCone.hull ℝ (Set.range ((↑) : s → V)) := by
    rw [Subtype.range_coe, hσs]
  let q := toricRayEquivOfLinearIndependent _ hs' hcone
  have hmem (k : ι) : ((q (e k) : s) : V) ∈ e k :=
    (apply_mem_iff_toricRayEquivOfLinearIndependent _ hs' hcone (e k) (q (e k))).2 rfl
  have hsal : (σ : ConvexCone ℝ V).Salient := by
    rw [hcone]
    exact PointedCone.salient_hull_range hs'
  have hex (k : ι) : ∃ a : ℝ, i (v k) = a • ((q (e k) : s) : V) := by
    have hray : ((e k).toPointedCone : ConvexCone ℝ V).Salient :=
      fun x hx hx0 hnx => hsal x ((e k).val.isFaceOf.le hx) hx0 ((e k).val.isFaceOf.le hnx)
    have h := (hv k).mem
    have h' : i (v k) ∈ (e k).toPointedCone := h
    rw [(e k).eq_hull_singleton hray (hmem k) (hs'.ne_zero _)] at h'
    obtain ⟨a, -, ha⟩ := PointedCone.mem_hull_singleton.1 h'
    exact ⟨a, ha.symm⟩
  choose a ha using hex
  have ha0 (k : ι) : a k ≠ 0 := by
    intro h0
    have := ha k
    rw [h0, zero_smul] at this
    exact (hv k).ne_zero ((map_eq_zero_iff i hi).1 this)
  have hli : LinearIndependent ℝ fun k => ((q (e k) : s) : V) :=
    hs'.comp _ (q.injective.comp e.injective)
  have := hli.units_smul fun k => Units.mk0 (a k) (ha0 k)
  convert this using 2 with k
  exact ha k

/-- The multiplicity of a simplicial cone is the absolute value of the determinant of the primitive
lattice vectors on its rays in a basis of the lattice of lattice vectors in its real span. -/
@[blueprint "toric_cone_multiplicity_eq_det"]
theorem coneMultiplicity_eq_natAbs_det {i : N →+ V} (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : σ.IsSimplicial) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ ToricRay σ) {v : ι → N} (hv : ∀ k, IsPrimitiveGenerator i (e k) (v k))
    (b : Module.Basis ι ℤ ((Submodule.span ℝ (σ : Set V)).toAddSubgroup.comap i))
    (hmem : ∀ k, v k ∈ (Submodule.span ℝ (σ : Set V)).toAddSubgroup.comap i) :
    coneMultiplicity i σ = (b.det fun k => ⟨v k, hmem k⟩).natAbs := by
  classical
  let L : AddSubgroup N := (Submodule.span ℝ (σ : Set V)).toAddSubgroup.comap i
  let w : ι → L := fun k => ⟨v k, hmem k⟩
  have : Module.Free ℤ L := .of_basis b
  have : Module.Finite ℤ L := .of_basis b
  have hset : {n : N | ∃ ρ : ToricRay σ, IsPrimitiveGenerator i ρ n} = Set.range v := by
    have hsal : ∀ ρ : ToricRay σ, (ρ.toPointedCone : ConvexCone ℝ V).Salient := by
      obtain ⟨s, -, hs, hσs⟩ := hσ
      have hcone : σ = PointedCone.hull ℝ (Set.range ((↑) : s → V)) := by
        rw [Subtype.range_coe, hσs]
      have hsσ : (σ : ConvexCone ℝ V).Salient := by
        rw [hcone]
        exact PointedCone.salient_hull_range hs.linearIndependent
      exact fun ρ x hx hx0 hnx => hsσ x (ρ.val.isFaceOf.le hx) hx0 (ρ.val.isFaceOf.le hnx)
    ext n
    constructor
    · rintro ⟨ρ, hρ⟩
      refine ⟨e.symm ρ, ?_⟩
      have hk := hv (e.symm ρ)
      rw [e.apply_symm_apply] at hk
      exact hk.unique hi (hsal ρ) hρ
    · rintro ⟨k, rfl⟩
      exact ⟨e k, hv k⟩
  have hli : LinearIndependent ℤ w := by
    have h1 : LinearIndependent ℤ fun k => i (v k) :=
      (linearIndependent_of_isPrimitiveGenerator hi.injective hσ e.toEmbedding hv).restrict_scalars
        (by simpa using Int.cast_injective)
    have h2 : (fun k => i (v k)) = ⇑(i.toIntLinearMap ∘ₗ L.toIntSubmodule.subtype) ∘ w := rfl
    rw [h2] at h1
    exact h1.of_comp _
  have hcl : (AddSubgroup.closure (Set.range v)).addSubgroupOf L =
      (Submodule.span ℤ (Set.range w)).toAddSubgroup := by
    have hinj : Function.Injective L.subtype := L.subtype_injective
    refine AddSubgroup.map_injective hinj ?_
    have hle : AddSubgroup.closure (Set.range v) ≤ L := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨k, rfl⟩
      exact hmem k
    rw [AddSubgroup.map_addSubgroupOf_eq_of_le hle, Submodule.span_int_eq_addSubgroupClosure,
      AddMonoidHom.map_closure, ← Set.range_comp]
    rfl
  have hindex : coneMultiplicity i σ = (Submodule.span ℤ (Set.range w)).toAddSubgroup.index := by
    rw [coneMultiplicity_def, hset]
    exact congrArg AddSubgroup.index hcl
  have hdet := Submodule.natAbs_det_basis_change (M := L) b (Submodule.span ℤ (Set.range w))
    (Module.Basis.span hli)
  have hw : ((↑) ∘ (Module.Basis.span hli) : ι → L) = w :=
    funext fun k => congrArg Subtype.val (Module.Basis.span_apply hli k)
  rw [hw] at hdet
  exact hindex.trans hdet.symm

end HodgeAtoms

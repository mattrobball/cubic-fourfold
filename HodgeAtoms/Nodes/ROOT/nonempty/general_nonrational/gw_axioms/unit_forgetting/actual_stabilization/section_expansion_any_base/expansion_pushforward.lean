module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import TauCeti.Data.Set.Image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization_seminormal

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Contracting a connected fibre of a prestable curve to a closed point of a
prestable curve preserves the structure sheaf under direct image. -/
theorem expansion_unit_iso {K : Type u} [Field K] [IsAlgClosed K] {X Y : Scheme.{u}}
    (q : X ⟶ Spec (.of K)) [PrestableFamily q] (p : Y ⟶ Spec (.of K)) [PrestableFamily p]
    (r : X ⟶ Y) (hr : r ≫ p = q) {y : Y} (hy : IsClosed ({y} : Set Y))
    (hu : IsIso (r ∣_ (⟨{y}ᶜ, hy.isOpen_compl⟩ : Y.Opens)))
    (he : _root_.IsConnected (r ⁻¹' {y})) :
    IsIso (SheafOfModules.unitToPushforwardObjUnit r.toRingCatSheafHom) := by
  have : IsProper r := by
    have : IsProper (r ≫ p) := by rw [hr]; infer_instance
    exact IsProper.of_comp r p
  have : IsLocallyNoetherian Y :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isLocallyNoetherian_of_isProper_over_field K p
  let U : Y.Opens := ⟨{y}ᶜ, hy.isOpen_compl⟩
  have : IsIso (r ∣_ U) := hu
  have hconn : ∀ z : Y, _root_.IsConnected (r ⁻¹' {z}) := by
    intro z
    by_cases hz : z = y
    · subst z
      exact he
    let v : U.toScheme := ⟨z, hz⟩
    let w := (CategoryTheory.inv (r ∣_ U)) v
    have hw : (r ∣_ U) w = v := by
      unfold w
      rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
      rfl
    have hset : r ⁻¹' {z} = {w.val} := by
      ext x
      change r x = z ↔ x = w.val
      constructor
      · intro hx
        have hxU : r x ∈ U := by rw [hx]; exact v.property
        have hv : (r ∣_ U) ⟨x, hxU⟩ = v :=
          Subtype.ext ((morphismRestrict_base_coe r U ⟨x, hxU⟩).trans hx)
        have hinv : ∀ t : (r ⁻¹ᵁ U).toScheme,
            (CategoryTheory.inv (r ∣_ U)) ((r ∣_ U) t) = t := by
          intro t
          rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]
          rfl
        have heq : (⟨x, hxU⟩ : (r ⁻¹ᵁ U).toScheme) = w :=
          (hinv ⟨x, hxU⟩).symm.trans (congrArg (⇑(CategoryTheory.inv (r ∣_ U))) hv)
        exact congrArg Subtype.val heq
      · rintro rfl
        exact (morphismRestrict_base_coe r U w).symm.trans (congrArg Subtype.val hw)
    rw [hset]
    exact isIrreducible_singleton.isConnected
  -- Connected fibres make the finite part of the Stein factorization bijective.
  have : IsFinite r.fromNormalization := inferInstance
  have : LocallyQuasiFinite r.fromNormalization := inferInstance
  have hinjN : Function.Injective r.fromNormalization := by
    intro a b hab
    obtain ⟨c, hc⟩ := r.exists_preimage_fromNormalization_eq_singleton
      (hconn (r.fromNormalization b))
    have ha : a ∈ r.fromNormalization ⁻¹' {r.fromNormalization b} := hab
    have hb : b ∈ r.fromNormalization ⁻¹' {r.fromNormalization b} := rfl
    rw [hc] at ha hb
    exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
  have hsurjN : Function.Surjective r.fromNormalization := by
    intro z
    obtain ⟨c, hc⟩ := r.exists_preimage_fromNormalization_eq_singleton (hconn z)
    refine ⟨c, ?_⟩
    change c ∈ r.fromNormalization ⁻¹' {z}
    rw [hc]
    rfl
  have hres : ∀ a : r.normalization, IsIso (r.fromNormalization.residueFieldMap a) := by
    intro a
    by_cases ha : r.fromNormalization a = y
    · have hclosed : IsClosed ({a} : Set r.normalization) := by
        rw [← hinjN.preimage_singleton a, ha]
        exact hy.preimage r.fromNormalization.continuous
      exact Stacks.AlgebraicGeometry.isIso_residueFieldMap_of_isClosed r.fromNormalization p a hclosed
    obtain ⟨x, hx⟩ := (Stacks.SteinFactorization.surjective_toNormalization r).surj a
    have hrx : r x = r.fromNormalization a := by
      rw [← hx, ← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization]
    have hxU : r x ∈ U := by rw [hrx]; exact ha
    have hcomp : IsIso ((r.toNormalization ≫ r.fromNormalization).residueFieldMap x) := by
      rw [Scheme.Hom.toNormalization_fromNormalization]
      exact Stacks.AlgebraicGeometry.isIso_residueFieldMap_of_mem_isIso_morphismRestrict r U x hxU
    rw [← hx]
    exact Stacks.AlgebraicGeometry.isIso_residueFieldMap_of_isIso_comp
      r.toNormalization r.fromNormalization x hcomp
  have hUH : Stacks.AlgebraicGeometry.UniversalHomeomorphism r.fromNormalization := by
    rw [Stacks.AlgebraicGeometry.universalHomeomorphism_iff_integral_universallyInjective_surjective]
    exact ⟨inferInstance, UniversallyInjective.of_injective_of_isIso_residueFieldMap
      r.fromNormalization hinjN hres, ⟨hsurjN⟩⟩
  have : AlgebraicGeometry.IsReduced X :=
    AtWorstNodalOfRelativeDimensionOne.isReduced
      (inferInstance : PrestableFamily q).atWorstNodalOfRelativeDimensionOne
  have : IsIso r.fromNormalization :=
    Stacks.AlgebraicGeometry.isIso_of_isSeminormal_target_of_universalHomeomorphism
      r.fromNormalization inferInstance (isSeminormal_of_prestableFamily_field p) hUH hres
  have hc : IsIso (r.toNormalization ≫ r.fromNormalization).c :=
    Stacks.AlgebraicGeometry.ProperFlatStructureSheafSplitting.isIso_c_comp_isIso
      r.toNormalization r.fromNormalization
      (Stacks.SteinFactorization.isIso_c_toNormalization_of_isProper r)
  rw [Scheme.Hom.toNormalization_fromNormalization] at hc
  exact Stacks.AlgebraicGeometry.isIso_unitToPushforwardObjUnit_of_isIso_c r hc

end HodgeAtoms.Stack

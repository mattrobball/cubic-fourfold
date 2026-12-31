module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.completed_homogeneous_sum
import all HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.completed_homogeneous_sum

public noncomputable section

open CategoryTheory
open scoped DirectSum

universe u

namespace HodgeAtoms.NativeFilteredGradedModuleCompletion

variable {C K : Type u} [CommRing C] [AddCommGroup K] [Module C K]
  (G : ℤ → Submodule C K) (F : ℕ → Submodule C K) (hF : Antitone F)

/-- A completed homogeneous sum lies in its degree. -/
theorem completedSum_mem_piece {T : Type*} (w : ℤ) (x : T → G w)
    (hfin : ∀ n, {t | (x t : K) ∉ F n}.Finite) :
    completedSum G F hF w x hfin ∈ piece G F hF w := by
  rw [completedSum]
  exact lift_mem_piece G F hF w _ _ (1 : C)

/-- The truncation of a completed homogeneous sum is the sum of the terms outside that step. -/
theorem proj_completedSum {T : Type*} (w : ℤ) (x : T → G w)
    (hfin : ∀ n, {t | (x t : K) ∉ F n}.Finite) (n : ℕ) :
    proj G F hF w n (completedSum G F hF w x hfin) =
      Submodule.mkQ ((F n).comap (G w).subtype)
        (∑ t ∈ (hfin n).toFinset, x t) := by
  classical
  rw [completedSum, proj_lift_same]
  simp only [LinearMap.toSpanSingleton_apply, one_smul]

/-- A filtration-preserving endomorphism that fixes each term of a homogeneous family fixes the
completed sum of that family. -/
theorem map_completedSum_of_fixed (f : K →ₗ[C] K)
    (hG : ∀ w x, x ∈ G w → f x ∈ G (w + 0))
    (hFF : ∀ n x, x ∈ F n → f x ∈ F n)
    {T : Type*} (w : ℤ) (x : T → G w)
    (hfin : ∀ n, {t | (x t : K) ∉ F n}.Finite)
    (hfix : ∀ t, f (x t : K) = x t) :
    map G F hF G F hF f 0 hG hFF (completedSum G F hF w x hfin) =
      completedSum G F hF w x hfin := by
  classical
  have hmem : map G F hF G F hF f 0 hG hFF (completedSum G F hF w x hfin) ∈
      piece G F hF (w + 0) :=
    map_mem_piece G F hF G F hF f 0 hG hFF w (completedSum G F hF w x hfin)
      (completedSum_mem_piece G F hF w x hfin)
  have hmem' : map G F hF G F hF f 0 hG hFF (completedSum G F hF w x hfin) ∈
      piece G F hF w := by
    simpa [add_zero] using hmem
  apply ext_piece G F hF w hmem' (completedSum_mem_piece G F hF w x hfin)
  intro n
  have hproj := proj_map G F hF G F hF f 0 hG hFF w (completedSum G F hF w x hfin)
      (completedSum_mem_piece G F hF w x hfin) n
  let motive : (d : ℤ) → w + 0 = d → Prop := fun d hd =>
    proj G F hF d n (map G F hF G F hF f 0 hG hFF (completedSum G F hF w x hfin)) =
      Submodule.mapQ ((F n).comap (G w).subtype) ((F n).comap (G d).subtype)
        (f.restrict fun a ha => hd ▸ hG w a ha) (fun _ hx => hFF n _ hx)
        (proj G F hF w n (completedSum G F hF w x hfin))
  have hproj' : motive w (add_zero w) :=
    Eq.rec (motive := motive) hproj (add_zero w)
  rw [hproj', proj_completedSum]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change f ((∑ t ∈ (hfin n).toFinset, x t : G w) : K) =
    ((∑ t ∈ (hfin n).toFinset, x t : G w) : K)
  have hcoe : ((∑ t ∈ (hfin n).toFinset, x t : G w) : K) =
      ∑ t ∈ (hfin n).toFinset, ((x t : G w) : K) := by
    simp
  rw [hcoe, map_sum]
  exact Finset.sum_congr rfl fun t _ => hfix t

variable {K' : Type u} [AddCommGroup K'] [Module C K']
  (G' : ℤ → Submodule C K') (F' : ℕ → Submodule C K') (hF' : Antitone F')

/-- A shifted continuous extension that kills every term of a homogeneous family kills the
completed sum of that family. -/
theorem shiftedMap_completedSum_of_zero (f : K →ₗ[C] K') (c : ℤ) (s : ℕ)
    (hG : ∀ w x, x ∈ G w → f x ∈ G' (w + c))
    (hFF : ∀ n x, x ∈ F (n + s) → f x ∈ F' n)
    {T : Type*} (w : ℤ) (x : T → G w)
    (hfin : ∀ n, {t | (x t : K) ∉ F n}.Finite)
    (hzero : ∀ t, f (x t : K) = 0) :
    shiftedMap G F hF G' F' hF' f c s hG hFF (completedSum G F hF w x hfin) = 0 := by
  classical
  apply ext_piece G' F' hF' (w + c)
    (shiftedMap_mem_piece G F hF G' F' hF' f c s hG hFF w (completedSum G F hF w x hfin)
      (completedSum_mem_piece G F hF w x hfin))
    (Submodule.zero_mem _)
  intro n
  rw [proj_shiftedMap G F hF G' F' hF' f c s hG hFF w (completedSum G F hF w x hfin)
      (completedSum_mem_piece G F hF w x hfin) n, proj_completedSum, map_zero]
  change Submodule.Quotient.mk _ = 0
  rw [← Submodule.Quotient.mk_zero]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change f ((∑ t ∈ (hfin (n + s)).toFinset, x t : G w) : K) = (0 : K')
  have hcoe : ((∑ t ∈ (hfin (n + s)).toFinset, x t : G w) : K) =
      ∑ t ∈ (hfin (n + s)).toFinset, ((x t : G w) : K) := by
    simp
  rw [hcoe, map_sum]
  refine (Finset.sum_congr rfl fun t _ => hzero t).trans ?_
  exact Finset.sum_const_zero

end HodgeAtoms.NativeFilteredGradedModuleCompletion

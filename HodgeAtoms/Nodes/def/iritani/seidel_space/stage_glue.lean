module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_map_eq
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.param_component
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

variable {ι X U V : Type} [TopologicalSpace X] [MulAction (ι → ℂˣ) X]
  [TopologicalSpace U] [MulAction (ι → ℂˣ) U] [TopologicalSpace V] [MulAction (ι → ℂˣ) V]

/-- The maps of finite torus Borel models induced by an equivariant map commute with the
inclusions of smaller models. -/
@[blueprint "torus_borel_descend_inclusion"]
theorem torusBorelDescend_inclusion (f : C(U, X))
    (hf : ∀ (t : ι → ℂˣ) (u : U), f (t • u) = t • f u) {n m : ℕ} (h : n ≤ m) :
    torusBorelDescend (n := n) (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _) (fun _ _ => rfl) f hf ≫
        torusBorelInclusion ι X h =
      torusBorelInclusion ι U h ≫
        torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _)
          (fun _ _ => rfl) f hf := by
  ext p
  induction p using TauCeti.BalancedProduct.ind with
  | h v u =>
    exact ((congrArg (torusBorelInclusion ι X h).hom (torusBorelDescend_mk (MonoidHom.id (ι → ℂˣ))
        (ContinuousMap.id _) (fun _ _ => rfl) f hf v u)).trans
          (torusBorelInclusion_mk h v (f u))).trans
      ((congrArg (torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _)
        (fun _ _ => rfl) f hf).hom (torusBorelInclusion_mk h v u)).trans
          (torusBorelDescend_mk (MonoidHom.id (ι → ℂˣ)) (ContinuousMap.id _) (fun _ _ => rfl)
            f hf (fun i => padNonzero h (v i)) u)).symm

/-- Each component of a torus Borel class restricts to the component on a smaller model. -/
@[blueprint "torus_borel_component_restrict"]
theorem torusBorelCohomology_component_restrict (x : torusBorelCohomology ι X) {n m : ℕ}
    (h : n ≤ m) (d : ℕ) :
    (TopCat.singularCohomologyMap (torusBorelInclusion ι X h) d).hom ((x.val m) d) =
      (x.val n) d := by
  rw [← Stack.ordinaryCohomologyPullback_apply, torusBorelCohomology_pullback_inclusion]

/-- A torus Borel class is determined by its components of degree at most `2m` on the `m`-th
finite model. -/
@[blueprint "torus_borel_ext_of_low_degree"]
theorem torusBorelCohomology_ext_of_le {x y : torusBorelCohomology ι X}
    (h : ∀ m d, d ≤ 2 * m → (x.val m) d = (y.val m) d) : x = y := by
  apply Subtype.ext
  funext m
  refine DFinsupp.ext fun d => ?_
  have hx := torusBorelCohomology_component_restrict x (Nat.le_add_right m d) d
  have hy := torusBorelCohomology_component_restrict y (Nat.le_add_right m d) d
  rw [h (m + d) d (by omega)] at hx
  exact hx.symm.trans hy

/-- Compatible classes of degree at most `2m` on the finite models, zero in large degrees, are the
components of a torus Borel class. -/
@[blueprint "torus_borel_exists_of_low_degree"]
theorem torusBorelCohomology_exists_of_le (N : ℕ)
    (γ : ∀ m d : ℕ, ↥((torusBorelApproximation ι X m).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d))
    (hγ : ∀ {n m : ℕ} (h : n ≤ m) (d : ℕ), d ≤ 2 * n →
      (TopCat.singularCohomologyMap (torusBorelInclusion ι X h) d).hom (γ m d) = γ n d)
    (hN : ∀ m d, d ≤ 2 * m → N < d → γ m d = 0) :
    ∃ c : torusBorelCohomology ι X, ∀ m d, d ≤ 2 * m → (c.val m) d = γ m d := by
  classical
  let cval : ∀ m, OrdinaryCohomologyRing (torusBorelApproximation ι X m) ℂ := fun m =>
    DirectSum.mk _ (Finset.range (N + 1)) fun d =>
      (TopCat.singularCohomologyMap (torusBorelInclusion ι X (Nat.le_add_right m d.1)) d.1).hom
        (γ (m + d.1) d.1)
  have hcval : ∀ m d, (cval m) d =
      (TopCat.singularCohomologyMap (torusBorelInclusion ι X (Nat.le_add_right m d)) d).hom
        (γ (m + d) d) := by
    intro m d
    by_cases hd : d ∈ Finset.range (N + 1)
    · exact DirectSum.mk_apply_of_mem hd
    · refine (DirectSum.mk_apply_of_notMem hd).trans ?_
      rw [hN (m + d) d (by omega) (by rw [Finset.mem_range] at hd; omega), map_zero]
  have hmem : cval ∈ torusBorelCohomology ι X := by
    refine (mem_torusBorelCohomology_iff _).2 ⟨fun n m h => ?_, N, fun m d hd => ?_⟩
    · refine DFinsupp.ext fun d => ?_
      refine (Stack.ordinaryCohomologyPullback_apply ℂ (torusBorelInclusion ι X h)
        (cval m) d).trans ?_
      rw [hcval m d, hcval n d, ← hγ (Nat.add_le_add_right h d) d (by omega),
        ← TopCat.singularCohomologyMap_comp_apply, ← TopCat.singularCohomologyMap_comp_apply,
        torusBorelInclusion_comp, torusBorelInclusion_comp]
    · rw [hcval m d, hN (m + d) d (by omega) hd, map_zero]
  exact ⟨⟨cval, hmem⟩, fun m d hd => (hcval m d).trans (hγ (Nat.le_add_right m d) d hd)⟩

/-- If a class on a larger model pulls back along an equivariant map to the component of a torus
Borel class, then so does its restriction to a smaller model. -/
@[blueprint "torus_borel_leg_restrict"]
theorem torusBorelDescend_restrict_eq (f : C(U, X))
    (hf : ∀ (t : ι → ℂˣ) (u : U), f (t • u) = t • f u) (α : torusBorelCohomology ι U)
    {n m : ℕ} (h : n ≤ m) (d : ℕ)
    (γ : ↥((torusBorelApproximation ι X m).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d))
    (hγ : (TopCat.singularCohomologyMap (torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ))
      (ContinuousMap.id _) (fun _ _ => rfl) f hf) d).hom γ = (α.val m) d) :
    (TopCat.singularCohomologyMap (torusBorelDescend (n := n) (MonoidHom.id (ι → ℂˣ))
        (ContinuousMap.id _) (fun _ _ => rfl) f hf) d).hom
      ((TopCat.singularCohomologyMap (torusBorelInclusion ι X h) d).hom γ) = (α.val n) d := by
  rw [← TopCat.singularCohomologyMap_comp_apply, torusBorelDescend_inclusion f hf h,
    TopCat.singularCohomologyMap_comp_apply, hγ, torusBorelCohomology_component_restrict]

/-- Gluing of torus Borel classes from the finite models: if on every finite model, in degrees at
most twice its index, there is exactly one class with the given pull-backs along two equivariant
maps, then there is exactly one torus Borel class with these pull-backs. -/
@[blueprint "torus_borel_exists_unique_of_stage"]
theorem torusBorelCohomology_existsUnique_of_stage [Finite ι] [ContinuousSMul (ι → ℂˣ) X]
    [ContinuousSMul (ι → ℂˣ) U] [ContinuousSMul (ι → ℂˣ) V]
    (f : C(U, X)) (hf : ∀ (t : ι → ℂˣ) (u : U), f (t • u) = t • f u)
    (g : C(V, X)) (hg : ∀ (t : ι → ℂˣ) (v : V), g (t • v) = t • g v)
    (α : torusBorelCohomology ι U) (β : torusBorelCohomology ι V)
    (hex : ∀ m d, d ≤ 2 * m → ∃! γ : ↥((torusBorelApproximation ι X m).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d),
      (TopCat.singularCohomologyMap (torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ))
          (ContinuousMap.id _) (fun _ _ => rfl) f hf) d).hom γ = (α.val m) d ∧
        (TopCat.singularCohomologyMap (torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ))
          (ContinuousMap.id _) (fun _ _ => rfl) g hg) d).hom γ = (β.val m) d) :
    ∃! c : torusBorelCohomology ι X,
      torusBorelPullback (MonoidHom.id (ι → ℂˣ)) continuous_id f hf c = α ∧
        torusBorelPullback (MonoidHom.id (ι → ℂˣ)) continuous_id g hg c = β := by
  classical
  obtain ⟨-, Nα, hNα⟩ := (mem_torusBorelCohomology_iff _).1 α.2
  obtain ⟨-, Nβ, hNβ⟩ := (mem_torusBorelCohomology_iff _).1 β.2
  have hex' : ∀ m d, ∃ γ : ↥((torusBorelApproximation ι X m).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d), d ≤ 2 * m →
      ((TopCat.singularCohomologyMap (torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ))
          (ContinuousMap.id _) (fun _ _ => rfl) f hf) d).hom γ = (α.val m) d ∧
        (TopCat.singularCohomologyMap (torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ))
          (ContinuousMap.id _) (fun _ _ => rfl) g hg) d).hom γ = (β.val m) d) ∧
      ∀ δ, (TopCat.singularCohomologyMap (torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ))
          (ContinuousMap.id _) (fun _ _ => rfl) f hf) d).hom δ = (α.val m) d →
        (TopCat.singularCohomologyMap (torusBorelDescend (n := m) (MonoidHom.id (ι → ℂˣ))
          (ContinuousMap.id _) (fun _ _ => rfl) g hg) d).hom δ = (β.val m) d → δ = γ := by
    intro m d
    by_cases hd : d ≤ 2 * m
    · obtain ⟨γ, h1, h2⟩ := hex m d hd
      exact ⟨γ, fun _ => ⟨h1, fun δ h h' => h2 δ ⟨h, h'⟩⟩⟩
    · exact ⟨0, fun h => absurd h hd⟩
  choose γ hγ using hex'
  obtain ⟨c, hc⟩ := torusBorelCohomology_exists_of_le (max Nα Nβ) γ
    (fun {n m} h d hd => (hγ n d hd).2 _
      (torusBorelDescend_restrict_eq f hf α h d _ (hγ m d (by omega)).1.1)
      (torusBorelDescend_restrict_eq g hg β h d _ (hγ m d (by omega)).1.2))
    (fun m d hd hN => ((hγ m d hd).2 0
      ((map_zero _).trans (hNα m d (by omega)).symm)
      ((map_zero _).trans (hNβ m d (by omega)).symm)).symm)
  refine ⟨c, ⟨?_, ?_⟩, fun c' hc' => ?_⟩
  · refine torusBorelCohomology_ext_of_le fun m d hd => ?_
    rw [torusBorelPullback_id_stage_apply f hf c m hd, hc m d hd]
    exact (hγ m d hd).1.1
  · refine torusBorelCohomology_ext_of_le fun m d hd => ?_
    rw [torusBorelPullback_id_stage_apply g hg c m hd, hc m d hd]
    exact (hγ m d hd).1.2
  · refine torusBorelCohomology_ext_of_le fun m d hd => ?_
    rw [hc m d hd]
    refine (hγ m d hd).2 _ ?_ ?_
    · rw [← torusBorelPullback_id_stage_apply f hf c' m hd, hc'.1]
    · rw [← torusBorelPullback_id_stage_apply g hg c' m hd, hc'.2]

end HodgeAtoms

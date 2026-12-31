module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile.map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile

/-!
# The profile of a global cone is computed by every representative
-/

public section

namespace HodgeAtoms

universe u

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} {B : K.Cobordism}

/-- The profile of a cone over a cell is unchanged by restriction to a face of the cell. -/
theorem CellCone.IsFaceRestriction.conePiProfile_eq {x y : B.CellCone}
    (hxy : x.IsFaceRestriction y) :
    conePiProfile (K.cellLattice x.cell) x.cone (B.isSimplicial _ _ x.mem) =
      conePiProfile (K.cellLattice y.cell) y.cone (B.isSimplicial _ _ y.mem) := by
  obtain ⟨-, h, hvan, e⟩ := CellCone.isFaceRestriction_iff.1 hxy
  have hinc : Function.Injective (Set.inclusion h) := Set.inclusion_injective h
  let j := Function.ExtendByZero.linearMap ℝ ℝ (Set.inclusion h)
  let J := (Function.ExtendByZero.linearMap ℤ ℤ (Set.inclusion h)).toAddMonoidHom
  let P := (LinearMap.funLeft ℤ ℤ (Set.inclusion h)).toAddMonoidHom
  have hj_apply (v : K.rays y.cell → ℝ) (r : K.rays y.cell) : j v (Set.inclusion h r) = v r :=
    hinc.extend_apply v 0 r
  have hJ_apply (v : K.rays y.cell → ℤ) (r : K.rays y.cell) : J v (Set.inclusion h r) = v r :=
    hinc.extend_apply v 0 r
  have hout (r : K.rays x.cell) (hr : r.1 ∉ K.rays y.cell) : ¬ ∃ a, Set.inclusion h a = r := by
    rintro ⟨a, rfl⟩
    exact hr a.2
  have hj_out (v : K.rays y.cell → ℝ) (r : K.rays x.cell) (hr : r.1 ∉ K.rays y.cell) :
      j v r = 0 := Function.extend_apply' v (0 : K.rays x.cell → ℝ) r (hout r hr)
  have hJ_out (v : K.rays y.cell → ℤ) (r : K.rays x.cell) (hr : r.1 ∉ K.rays y.cell) :
      J v r = 0 := Function.extend_apply' v (0 : K.rays x.cell → ℤ) r (hout r hr)
  have hj : Function.Injective j := fun v w hvw => funext fun r => by
    rw [← hj_apply v, hvw, hj_apply]
  have hJP (n : K.rays y.cell → ℤ) : P (J n) = n := funext fun r => hJ_apply n r
  have hcomm (n : K.rays y.cell → ℤ) : K.cellLattice x.cell (J n) = j (K.cellLattice y.cell n) := by
    funext r
    by_cases hr : r.1 ∈ K.rays y.cell
    · obtain ⟨a, rfl⟩ : ∃ a, Set.inclusion h a = r := ⟨⟨r.1, hr⟩, rfl⟩
      rw [hj_apply]
      exact congrArg (Int.cast : ℤ → ℝ) (hJ_apply n a)
    · rw [hj_out _ _ hr]
      exact (congrArg (Int.cast : ℤ → ℝ) (hJ_out n r hr)).trans Int.cast_zero
  have hsat (n' : K.rays x.cell → ℤ) (v : K.rays y.cell → ℝ)
      (hv : K.cellLattice x.cell n' = j v) : ∃ n, J n = n' := by
    refine ⟨P n', funext fun r => ?_⟩
    by_cases hr : r.1 ∈ K.rays y.cell
    · obtain ⟨a, rfl⟩ : ∃ a, Set.inclusion h a = r := ⟨⟨r.1, hr⟩, rfl⟩
      exact hJ_apply _ a
    · rw [hJ_out _ _ hr]
      have h0 : ((n' r : ℤ) : ℝ) = 0 := (congrFun hv r).trans (hj_out v r hr)
      exact (Int.cast_eq_zero.1 h0).symm
  have hx : x.cone = y.cone.map (j.prodMap LinearMap.id) := by
    have key : ∀ v ∈ x.cone, (j.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
        (((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) v) = v := by
      intro v hv
      refine Prod.ext (funext fun r => ?_) rfl
      by_cases hr : r.1 ∈ K.rays y.cell
      · obtain ⟨a, rfl⟩ : ∃ a, Set.inclusion h a = r := ⟨⟨r.1, hr⟩, rfl⟩
        exact hj_apply _ a
      · exact (hj_out _ _ hr).trans (hvan v hv r hr).symm
    rw [e]
    refine SetLike.ext fun v => ⟨fun hv => PointedCone.mem_map.2
      ⟨_, PointedCone.mem_map.2 ⟨v, hv, rfl⟩, key v hv⟩, ?_⟩
    rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact (key w hw).symm ▸ hw
  have hs : (y.cone.map (j.prodMap LinearMap.id)).IsSimplicial := hx ▸ B.isSimplicial _ _ x.mem
  have := conePiProfile_map (i := K.cellLattice y.cell) (i' := K.cellLattice x.cell) (J := J)
    (P := P) hj hJP hcomm hsat y.cone (B.isSimplicial _ _ y.mem) hs
  rw [← this]
  congr 1

/-- Every representative of a global cone gives the same π-multiplicity profile. -/
@[blueprint "global_cone_pi_profile_eq"]
theorem CellCone.piProfile_toGlobal (x : B.CellCone) :
    x.toGlobal.piProfile =
      conePiProfile (K.cellLattice x.cell) x.cone (B.isSimplicial _ _ x.mem) := by
  have key : ∀ y z : B.CellCone, Relation.EqvGen CellCone.IsFaceRestriction y z →
      conePiProfile (K.cellLattice y.cell) y.cone (B.isSimplicial _ _ y.mem) =
        conePiProfile (K.cellLattice z.cell) z.cone (B.isSimplicial _ _ z.mem) := by
    intro y z h
    induction h with
    | rel y z h => exact h.conePiProfile_eq
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  rw [GlobalCone.piProfile_def]
  exact key _ _ (CellCone.toGlobal_eq_toGlobal_iff.1 x.toGlobal.toGlobal_minimalCellCone)

end ConeComplex.Cobordism

end HodgeAtoms

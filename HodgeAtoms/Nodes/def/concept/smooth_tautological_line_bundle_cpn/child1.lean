module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import Mathlib.Geometry.Manifold.Immersion

@[expose] public section

open Bundle Set Topology
open scoped Manifold ContDiff LinearAlgebra Projectivization

namespace HodgeAtoms.TautologicalLineBundleCPn

/-- The native vector prebundle on `Projectivization ℂ (Fin (n + 1) → ℂ)` whose fiber at a line `p` is the
submodule `p.submodule`, trivialized on each standard affine chart by evaluation at that chart's
nonzero coordinate. -/
@[blueprint "def.concept.smooth_tautological_line_bundle_cpn.child1"]
noncomputable def tautologicalPrebundleCPn (n : ℕ) :
    VectorPrebundle ℂ ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule) := by
  -- analyticity of the coordinate changes `p ↦ (frame_i p)_j • id` on `U_i ∩ U_j`
  have key : ∀ i j : Fin (n + 1), ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
      (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) =>
        ((p.rep i)⁻¹ • p.rep) j • ContinuousLinearMap.id ℂ ℂ)
      (Projectivization.affineOpen i ∩ Projectivization.affineOpen j) := by
    intro i j
    have heq : ∀ p ∈ Projectivization.affineOpen i, (p.rep i)⁻¹ • p.rep =
        Fin.insertNth (α := fun _ ↦ ℂ) i 1 (Projectivization.affineChart i p) := by
      intro p hp
      have h := (Projectivization.mem_affineOpen_iff i p).1 hp
      conv_rhs => rw [← p.mk_rep]
      rw [Projectivization.affineChart_mk, Fin.insertNth_one_div_eq_inv_smul i _ h]
    have hg : ContDiff ℂ ω (fun z : Fin n → ℂ =>
        Fin.insertNth (α := fun _ ↦ ℂ) i 1 z j • ContinuousLinearMap.id ℂ ℂ) :=
      ContDiff.smul (f := fun z : Fin n → ℂ => Fin.insertNth (α := fun _ ↦ ℂ) i 1 z j)
        (g := fun _ => ContinuousLinearMap.id ℂ ℂ)
        (contDiff_pi.1 ((contDiff_const (c := (1 : ℂ))).finInsertNth (F := fun _ ↦ ℂ) i
          contDiff_id) j)
        contDiff_const
    refine ((hg.contMDiff.comp_contMDiffOn
      (Projectivization.contMDiffOn_affineChart i ω)).mono inter_subset_left).congr ?_
    intro p hp
    simp only [Function.comp_apply, heq p hp.1]
  -- the affine-chart pretrivializations `v ↦ v i` over `U_i`
  let e : Fin (n + 1) →
      Pretrivialization ℂ (π ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule)) := fun i =>
    { toFun := fun x => (x.proj, (x.2 : Fin (n + 1) → ℂ) i)
      invFun := fun z => ⟨z.1, ⟨z.2 • ((z.1.rep i)⁻¹ • z.1.rep), Submodule.smul_mem _ _ (by
        rw [Projectivization.submodule_eq]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))⟩⟩
      source := π ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule) ⁻¹'
        Projectivization.affineOpen i
      target := Projectivization.affineOpen i ×ˢ univ
      map_source' := fun x hx => ⟨hx, mem_univ _⟩
      map_target' := fun z hz => hz.1
      left_inv' := by
        rintro ⟨p, v⟩ hx
        have hp : p.rep i ≠ 0 := (Projectivization.mem_affineOpen_iff i p).1 hx
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((Projectivization.submodule_eq p).le v.2)
        congr 1
        apply Subtype.ext
        simp only [← hc, Pi.smul_apply, smul_eq_mul, smul_smul]
        rw [mul_assoc, mul_inv_cancel₀ hp, mul_one]
      right_inv' := by
        rintro ⟨p, c⟩ hz
        have hp : p.rep i ≠ 0 := (Projectivization.mem_affineOpen_iff i p).1 hz.1
        simp [inv_mul_cancel₀ hp]
      open_target := (Projectivization.isOpen_affineOpen i).prod isOpen_univ
      baseSet := Projectivization.affineOpen i
      open_baseSet := Projectivization.isOpen_affineOpen i
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl }
  -- `O(-1)` as a vector prebundle with fibers the lines `L`
  let V : VectorPrebundle ℂ ℂ (fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule) :=
    { pretrivializationAtlas := range e
      pretrivialization_linear' := by
        rintro _ ⟨i, rfl⟩
        refine ⟨fun b _ => ⟨fun x y => ?_, fun c x => ?_⟩⟩
        · change ((x + y : b.submodule) : Fin (n + 1) → ℂ) i =
            (x : Fin (n + 1) → ℂ) i + (y : Fin (n + 1) → ℂ) i
          simp
        · change ((c • x : b.submodule) : Fin (n + 1) → ℂ) i = c * (x : Fin (n + 1) → ℂ) i
          simp
      pretrivializationAt := fun p => e (Projectivization.exists_mem_affineOpen p).choose
      mem_base_pretrivializationAt := fun p =>
        (Projectivization.exists_mem_affineOpen p).choose_spec
      pretrivialization_mem_atlas := fun p => mem_range_self _
      exists_coordChange := by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
        refine ⟨fun p => ((p.rep i)⁻¹ • p.rep) j • ContinuousLinearMap.id ℂ ℂ, ?_, ?_⟩
        · exact (key i j).continuousOn
        · intro b hb v
          rw [Pretrivialization.mk_symm _ hb.1]
          change _ = ((v • ((b.rep i)⁻¹ • b.rep) : Fin (n + 1) → ℂ)) j
          simp [mul_comm]
      totalSpaceMk_isInducing := fun b => by
        have hk : ∀ i : Fin (n + 1), b ∈ Projectivization.affineOpen i →
            IsInducing (e i ∘ TotalSpace.mk b) := by
          intro i hbi
          have hb : b.rep i ≠ 0 := (Projectivization.mem_affineOpen_iff i b).1 hbi
          have hinj : LinearMap.ker ((LinearMap.proj i).comp b.submodule.subtype) = ⊥ := by
            rw [LinearMap.ker_eq_bot']
            intro v hv
            obtain ⟨c, hc⟩ :=
              Submodule.mem_span_singleton.1 ((Projectivization.submodule_eq b).le v.2)
            have h0 : c * b.rep i = 0 := by
              have := congrFun hc i
              simp only [Pi.smul_apply, smul_eq_mul] at this
              simpa [this] using hv
            apply Subtype.ext
            simp [← hc, (mul_eq_zero.1 h0).resolve_right hb]
          change IsInducing (fun v : b.submodule =>
            (b, ((LinearMap.proj i).comp b.submodule.subtype) v))
          exact Topology.isInducing_const_prod.2
            (LinearMap.isClosedEmbedding_of_injective hinj).isInducing
        exact hk _ (Projectivization.exists_mem_affineOpen b).choose_spec }
  exact V

end HodgeAtoms.TautologicalLineBundleCPn

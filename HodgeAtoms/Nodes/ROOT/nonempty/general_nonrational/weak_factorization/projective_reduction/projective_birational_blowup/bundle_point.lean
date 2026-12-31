module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_birational_blowup.proj_point
public import Hironaka.Scheme.ProjectiveBundle.Affine.Defs
import Hironaka.Scheme.ProjectiveBundle.Affine.BaseChange
public import Hironaka.Algebra.SymmetricAlgebra.Away

public section

universe u

open CategoryTheory AlgebraicGeometry HomogeneousLocalization SymmetricAlgebra

namespace HodgeAtoms

variable {R M K : Type u} [CommRing R] [AddCommGroup M] [Module R M] [Field K] [Algebra R K]

/-- The point with values in a field `K` of the projective bundle of `M` given by a linear map
`l : M → K` that does not vanish at `s`. -/
noncomputable def bundlePoint (l : M →ₗ[R] K) (s : M) (hs : l s ≠ 0) :
    Spec (.of K) ⟶ affineProjectiveBundle R M :=
  projPoint (grading R M) (lift l).toRingHom (ι_mem_grading_one s) one_pos
    (by rwa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lift_ι_apply])

/-- The point of `l` is the point of `Proj` of the extension of `l` to the symmetric algebra. -/
theorem bundlePoint_def (l : M →ₗ[R] K) (s : M) (hs : l s ≠ 0)
    (h : (lift l).toRingHom (ι R M s) ≠ 0) :
    bundlePoint l s hs = projPoint (grading R M) (lift l).toRingHom (ι_mem_grading_one s) one_pos h :=
  by rfl

/-- The point does not depend on the element where the linear map is nonzero. -/
theorem bundlePoint_eq (l : M →ₗ[R] K) {s t : M} (hs : l s ≠ 0) (ht : l t ≠ 0) :
    bundlePoint l s hs = bundlePoint l t ht :=
  projPoint_eq (grading R M) _ _ _ _ _ _ _

/-- The coordinates `m / s` of the point of `l` are `l m / l s`. -/
theorem awayEval_dehom (l : M →ₗ[R] K) (s : M) (hs : (lift l).toRingHom (ι R M s) ≠ 0) (m : M) :
    awayEval (grading R M) (lift l).toRingHom (ι R M s) hs (dehom (ι R M s) s rfl (ι R M m)) =
      l m / l s := by
  rw [dehom_ι, frac, awayEval_mk, pow_one, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lift_ι_apply,
    lift_ι_apply]

/-- The constants of the chart at `s` go to their images in `K`. -/
theorem awayEval_toAway (l : M →ₗ[R] K) (s : M) (hs : (lift l).toRingHom (ι R M s) ≠ 0) (r : R) :
    awayEval (grading R M) (lift l).toRingHom (ι R M s) hs (toAway (ι R M s) r) =
      algebraMap R K r := by
  have h : toAway (ι R M s) r = Away.mk (grading R M) (ι_mem_grading_one s) 0
      (algebraMap R _ r) (by simpa using algebraMap_mem_grading_zero (M := M) r) := by
    refine val_injective _ ?_
    rw [val_toAway, Away.val_mk]
    exact congrArg (Localization.mk _) (Subtype.ext (pow_zero _).symm)
  rw [h, awayEval_mk, pow_zero, div_one, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.commutes]

/-- Proportional linear maps give the same point. -/
theorem bundlePoint_congr {l l' : M →ₗ[R] K} {c : K} (hc : c ≠ 0) (h : ∀ m, l' m = c * l m)
    {s : M} (hs : l s ≠ 0) (hs' : l' s ≠ 0) : bundlePoint l' s hs' = bundlePoint l s hs := by
  rw [bundlePoint, bundlePoint, projPoint_def, projPoint_def]
  congr 3
  refine away_ringHom_ext (ι R M s) s rfl (fun r => ?_) fun m => ?_
  · rw [awayEval_toAway, awayEval_toAway]
  · rw [awayEval_dehom, awayEval_dehom, h, h, mul_div_mul_left _ _ hc]

/-- Linear maps that give the same point are proportional. -/
theorem exists_mul_of_bundlePoint_eq {l l' : M →ₗ[R] K} {s t : M} (hs : l s ≠ 0) (ht : l' t ≠ 0)
    (h : bundlePoint l s hs = bundlePoint l' t ht) : ∃ c : K, c ≠ 0 ∧ ∀ m, l' m = c * l m := by
  obtain ⟨x, hx, hx'⟩ : ∃ x, l x ≠ 0 ∧ l' x ≠ 0 := by
    by_cases h1 : l' s = 0
    · by_cases h2 : l t = 0
      · exact ⟨s + t, by rwa [map_add, h2, add_zero], by rwa [map_add, h1, zero_add]⟩
      · exact ⟨t, h2, ht⟩
    · exact ⟨s, hs, h1⟩
  rw [bundlePoint_eq l hs hx, bundlePoint_eq l' ht hx'] at h
  have h1 := awayEval_eq_of_projPoint_eq (grading R M) _ _ _ _ h
  refine ⟨l' x / l x, div_ne_zero hx' hx, fun m => ?_⟩
  have h2 := RingHom.congr_fun h1 (dehom (ι R M x) x rfl (ι R M m))
  rw [awayEval_dehom, awayEval_dehom, div_eq_div_iff hx hx'] at h2
  rw [div_mul_eq_mul_div, eq_div_iff hx, mul_comm (l' x), h2]

/-- The point of `l` lies over the point of `Spec R` given by `R → K`. -/
theorem bundlePoint_π (l : M →ₗ[R] K) (s : M) (hs : l s ≠ 0) :
    bundlePoint l s hs ≫ affineProjectiveBundle.π R M =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
  rw [bundlePoint, projPoint_def, Category.assoc, affineProjectiveBundle.awayι_π, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun r => awayEval_toAway l s _ r

/-- Every point of the projective bundle of `M` with values in `K` over `R → K` is given by a
linear map `M → K`. -/
theorem exists_bundlePoint (p : Spec (.of K) ⟶ affineProjectiveBundle R M)
    (hp : p ≫ affineProjectiveBundle.π R M = Spec.map (CommRingCat.ofHom (algebraMap R K))) :
    ∃ (l : M →ₗ[R] K) (s : M) (hs : l s ≠ 0), p = bundlePoint l s hs := by
  obtain ⟨s, y, hy⟩ : ∃ s : M, p (IsLocalRing.closedPoint K) ∈
      Set.range (Proj.awayι (grading R M) (ι R M s) (ι_mem_grading_one s) one_pos) := by
    obtain ⟨s, y, hy⟩ := (affineProjectiveBundle.chartCover (R := R) (M := M)).openCover.exists_eq
      (p (IsLocalRing.closedPoint K))
    exact ⟨s, y, hy⟩
  have hrange : Set.range p ⊆
      Set.range (Proj.awayι (grading R M) (ι R M s) (ι_mem_grading_one s) one_pos) := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
    exact ⟨y, hy⟩
  obtain ⟨θ', hθ'⟩ := Spec.map_surjective (IsOpenImmersion.lift
    (Proj.awayι (grading R M) (ι R M s) (ι_mem_grading_one s) one_pos) p hrange)
  obtain ⟨θ, hθ⟩ : ∃ θ : Away (grading R M) (ι R M s) →+* K, CommRingCat.ofHom θ = θ' :=
    ⟨θ'.hom, rfl⟩
  have hpθ : p = Spec.map (CommRingCat.ofHom θ) ≫
      Proj.awayι (grading R M) (ι R M s) (ι_mem_grading_one s) one_pos := by
    rw [hθ, hθ', IsOpenImmersion.lift_fac]
  have hconst (r : R) : θ (toAway (ι R M s) r) = algebraMap R K r := by
    rw [hpθ, Category.assoc, affineProjectiveBundle.awayι_π, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp] at hp
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hp)) r
  let l : M →ₗ[R] K :=
    { toFun := fun m => θ (dehom (ι R M s) s rfl (ι R M m))
      map_add' := fun a b => by rw [map_add, map_add, map_add]
      map_smul' := fun r a => by
        rw [map_smul, Algebra.smul_def, map_mul, map_mul, dehom_algebraMap, hconst,
          RingHom.id_apply, Algebra.smul_def] }
  have hl (m : M) : l m = θ (dehom (ι R M s) s rfl (ι R M m)) := rfl
  have hs : l s = 1 := by rw [hl, dehom_e, map_one]
  refine ⟨l, s, hs ▸ one_ne_zero, ?_⟩
  rw [hpθ, bundlePoint, projPoint_def]
  congr 3
  refine away_ringHom_ext (ι R M s) s rfl (fun r => ?_) fun m => ?_
  · rw [awayEval_toAway, hconst]
  · rw [awayEval_dehom, hs, div_one, hl]

/-- Points are compatible with the morphisms of projective bundles induced by semilinear maps. -/
theorem bundlePoint_comp_map {R' M' : Type u} [CommRing R'] [AddCommGroup M'] [Module R' M']
    [Algebra R' K] (φ : R →+* R') (f : M →ₛₗ[φ] M') (hf : Submodule.span R' (Set.range f) = ⊤)
    (hφ : ∀ r, algebraMap R' K (φ r) = algebraMap R K r) (l : M →ₗ[R] K) (l' : M' →ₗ[R'] K)
    (hl : ∀ m, l' (f m) = l m) (s : M) (hs : l s ≠ 0) (hs' : l' (f s) ≠ 0) :
    bundlePoint l' (f s) hs' ≫ affineProjectiveBundle.map φ f hf = bundlePoint l s hs := by
  have hE : ∀ a, (lift l).toRingHom a = (lift l').toRingHom (hironakaGradedMap φ f a) := by
    refine RingHom.congr_fun (g := (lift l').toRingHom.comp (hironakaGradedMap φ f).toRingHom)
      (ringHom_ext_of_algebraMap (fun r => ?_) fun m => ?_)
    · rw [RingHom.comp_apply, GradedRingHom.coe_toRingHom, gradedMap_algebraMap,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, AlgHom.commutes, hφ]
    · rw [RingHom.comp_apply, GradedRingHom.coe_toRingHom, gradedMap_ι,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lift_ι_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, lift_ι_apply, hl]
  have hs1 : (lift l).toRingHom (ι R M s) ≠ 0 := by
    rwa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lift_ι_apply]
  rw [bundlePoint, bundlePoint, ← projPoint_comp_map (grading R M) (grading R' M')
    (hironakaGradedMap φ f) (irrelevant_le_map_gradedMap φ f hf) (lift l').toRingHom
    (lift l).toRingHom hE (ι_mem_grading_one s) one_pos hs1 (gradedMap_ι φ f s)
    (ι_mem_grading_one (f s))
    (by rwa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lift_ι_apply]), affineProjectiveBundle.map]

end HodgeAtoms

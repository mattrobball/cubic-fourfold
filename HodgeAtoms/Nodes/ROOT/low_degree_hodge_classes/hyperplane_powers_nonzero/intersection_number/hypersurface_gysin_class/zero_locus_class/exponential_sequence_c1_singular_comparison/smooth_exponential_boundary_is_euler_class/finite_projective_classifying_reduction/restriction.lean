module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.ComplexProjectiveSpace
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
public import TauCeti.Topology.ComplexProjectiveSpace.Line.Basic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.naturality
public section

open CategoryTheory

namespace HodgeAtoms.FiniteProjectiveRestriction

open TauCeti.ComplexProjectiveSpace Metric AlgebraicTopology HomotopyGroup

local notation "CP" => TauCeti.ComplexProjectiveSpace

attribute [local instance 2000] ModuleCat.Algebra.instLinear

variable {n : ℕ} (h : 2 ≤ n + 1)

/-- Extension by zero, as a map from the unit sphere of `𝕜²` to the unit sphere of `𝕜ⁿ⁺¹`. -/
noncomputable def sphereInclusion {𝕜 : Type*} [RCLike 𝕜] :
    C(sphere (0 : EuclideanSpace 𝕜 (Fin (1 + 1))) 1,
      sphere (0 : EuclideanSpace 𝕜 (Fin (n + 1))) 1) :=
  ⟨(LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb h)).unitSphereMap,
    LinearIsometry.continuous_unitSphereMap _⟩

/-- Extension by zero commutes with unit scalars. -/
theorem sphereInclusion_smul {𝕜 : Type*} [RCLike 𝕜] (c : sphere (0 : 𝕜) 1)
    (x : sphere (0 : EuclideanSpace 𝕜 (Fin (1 + 1))) 1) :
    sphereInclusion h (c • x) = c • sphereInclusion h x := by
  apply Subtype.ext
  exact (LinearIsometry.coe_unitSphereMap_apply
      (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb h)) (c • x)).trans
    ((map_smul (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb h)) (c : 𝕜)
      (x : EuclideanSpace 𝕜 (Fin (1 + 1)))).trans
      (congrArg ((c : 𝕜) • ·) (LinearIsometry.coe_unitSphereMap_apply
        (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb h)) x).symm))

/-- Extension by zero of a unit vector is its expansion in the first two standard vectors. -/
theorem sphereInclusion_eq_standard {𝕜 : Type*} [RCLike 𝕜]
    (v : sphere (0 : EuclideanSpace 𝕜 (Fin (1 + 1))) 1) :
    (sphereInclusion h v : EuclideanSpace 𝕜 (Fin (n + 1))) =
      (v : EuclideanSpace 𝕜 (Fin 2)) 0 •
          WithLp.toLp 2 ((TauCeti.finiteOrthonormalFrame.standard 𝕜 h).val 0) +
        (v : EuclideanSpace 𝕜 (Fin 2)) 1 •
          WithLp.toLp 2 ((TauCeti.finiteOrthonormalFrame.standard 𝕜 h).val 1) := by
  ext i
  have hL : (sphereInclusion h v : EuclideanSpace 𝕜 (Fin (n + 1))).ofLp i =
      Function.extend (Fin.castLE h) (WithLp.ofLp (v : EuclideanSpace 𝕜 (Fin 2))) 0 i :=
    (congrArg (fun y : EuclideanSpace 𝕜 (Fin (n + 1)) => y.ofLp i)
      (LinearIsometry.coe_unitSphereMap_apply
        (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb h)) v)).trans
      (LinearIsometry.piLpExtendByZero_apply_ofLp 2 𝕜 𝕜 (Fin.castLEEmb h)
        (v : EuclideanSpace 𝕜 (Fin (1 + 1))) i)
  rw [hL]
  simp only [TauCeti.finiteOrthonormalFrame.coe_standard, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : ∃ k, Fin.castLE h k = i
  · obtain ⟨k, rfl⟩ := hi
    rw [(Fin.castLE_injective h).extend_apply]
    fin_cases k <;> simp [Fin.ext_iff]
  · rw [Function.extend_apply' _ _ _ hi]
    have h0 : i ≠ 0 := fun e => hi ⟨0, by simp [e]⟩
    have h1 : i ≠ Fin.castLE h 1 := fun e => hi ⟨1, e.symm⟩
    simp [h0, h1]

/-- The standard line `CP¹ → CPⁿ`: the library's projective line of the standard two-frame. -/
noncomputable def lineInclusion : C(CP 1, CP n) :=
  (lineMap n).comp ((ContinuousMap.const _ (TauCeti.finiteOrthonormalFrame.standard ℂ h)).prodMk
    (ContinuousMap.id _))

/-- The line inclusion on the class of a unit vector. -/
theorem lineInclusion_mk (x : sphere (0 : EuclideanSpace ℂ (Fin (1 + 1))) 1) :
    lineInclusion h (mk 1 x) = mk n (sphereInclusion h x) :=
  lineMap_mk (TauCeti.finiteOrthonormalFrame.standard ℂ h) x (sphereInclusion h x)
    (sphereInclusion_eq_standard h x)

/-- Naturality of the fibration boundary, with the base point of the target and the map of
fibres given up to equality. -/
theorem fibrationBoundary_map_of_eq {E B E' B' : TopCat.{0}} {p : E ⟶ B} {p' : E' ⟶ B'}
    {f : E ⟶ E'} {g : B ⟶ B'} (sq : CommSq f p p' g)
    (hp : TauCeti.TopCat.serreFibrations p) (hp' : TauCeti.TopCat.serreFibrations p')
    {N : Type} [Finite N] {b : B} {e : p.fiber b} {b' : B'} (hb : g b = b') {e' : p'.fiber b'}
    (F : C(p.fiber b, p'.fiber b')) (hF : ∀ x, (F x).1 = f x.1) (hFe : F e = e')
    (a : HomotopyGroup (Option N) B b) :
    TauCeti.TopCat.fibrationBoundary hp' e' (HomotopyGroup.map g.hom hb a) =
      HomotopyGroup.map F hFe (TauCeti.TopCat.fibrationBoundary hp e a) := by
  subst hb
  subst hFe
  obtain rfl : F = (sq.fiberMap b).hom :=
    ContinuousMap.ext fun x => Subtype.ext ((hF x).trans (sq.fiberMap_apply_coe b x).symm)
  exact TauCeti.TopCat.fibrationBoundary_map sq hp hp' a

/-- The line inclusion preserves the Hopf boundary. -/
theorem hopfBoundary_lineInclusion (v : sphere (0 : EuclideanSpace ℂ (Fin (1 + 1))) 1)
    {N : Type} [Finite N] (a : HomotopyGroup (Option N) (CP 1) (mk 1 v)) :
    hopfBoundary (sphereInclusion h v) N
        (HomotopyGroup.map (y := mk n (sphereInclusion h v)) (lineInclusion h) (lineInclusion_mk h v) a) =
      hopfBoundary v N a := by
  have sq : CommSq (TopCat.ofHom (sphereInclusion h)) (hopfHom 1) (hopfHom n)
      (TopCat.ofHom (lineInclusion h)) :=
    ⟨by ext x; exact (lineInclusion_mk h x).symm⟩
  have hmem : ∀ y : mk 1 ⁻¹' {mk 1 v}, mk n (sphereInclusion h y.1) = mk n (sphereInclusion h v) := by
    intro y
    have hy : mk 1 y.1 = mk 1 v := y.2
    rw [← lineInclusion_mk, ← lineInclusion_mk, hy]
  let F : C((hopfHom 1).fiber (mk 1 v), (hopfHom n).fiber (mk n (sphereInclusion h v))) :=
    ⟨fun y => ⟨sphereInclusion h y.1, hmem y⟩,
      ((sphereInclusion h).continuous.comp continuous_subtypeVal).subtype_mk _⟩
  have key := fibrationBoundary_map_of_eq sq (mk_mem_serreFibrations 1)
    (mk_mem_serreFibrations n) (b := mk 1 v) (e := ⟨v, rfl⟩)
    (b' := mk n (sphereInclusion h v)) (e' := ⟨sphereInclusion h v, rfl⟩)
    (lineInclusion_mk h v) F (fun _ => rfl) rfl a
  have hφ : ∀ y : mk 1 ⁻¹' {mk 1 v},
      (hopfFiberHomeomorph (sphereInclusion h v)).symm ⟨sphereInclusion h y.1, hmem y⟩ =
      (hopfFiberHomeomorph v).symm y := by
    intro y
    obtain ⟨u, rfl⟩ := (hopfFiberHomeomorph v).surjective y
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_eq]
    apply Subtype.ext
    change sphereInclusion h (hopfFiberHomeomorph v u : mk 1 ⁻¹' {mk 1 v}).1 =
      (hopfFiberHomeomorph (sphereInclusion h v) u :
        mk n ⁻¹' {mk n (sphereInclusion h v)}).1
    rw [coe_hopfFiberHomeomorph_apply, coe_hopfFiberHomeomorph_apply]
    exact sphereInclusion_smul h u v
  rw [hopfBoundary_apply, hopfBoundary_apply]
  refine (congrArg (HomotopyGroup.homeomorphEquivOfEq
    (hopfFiberHomeomorph (sphereInclusion h v)).symm
    ((hopfFiberHomeomorph (sphereInclusion h v)).symm_apply_eq.2
      (hopfFiberHomeomorph_one (sphereInclusion h v)).symm)) key).trans ?_
  generalize TauCeti.TopCat.fibrationBoundary (mk_mem_serreFibrations 1) ⟨v, rfl⟩ a = d
  induction d using Quotient.inductionOn with
  | h γ =>
    simp only [HomotopyGroup.map_mk]
    refine congrArg _ (GenLoop.ext _ _ fun t => ?_)
    rw [GenLoop.map_apply, GenLoop.map_apply, GenLoop.map_apply]
    exact hφ (γ t)

/-- The line inclusion is onto on second homotopy groups. -/
theorem surjective_pi2_lineInclusion (v : sphere (0 : EuclideanSpace ℂ (Fin (1 + 1))) 1) :
    Function.Surjective (HomotopyGroup.map (N := Fin 2) (x := mk 1 v)
      (y := mk n (sphereInclusion h v)) (lineInclusion h) (lineInclusion_mk h v)) := by
  intro b
  have hn1 : Nat.card (Fin 1) < 2 * n := by simp; omega
  have h11 : Nat.card (Fin 1) < 2 * 1 := by simp
  obtain ⟨a', ha'⟩ := (bijective_hopfBoundary v h11).2
    (hopfBoundary (sphereInclusion h v) (Fin 1) (HomotopyGroup.congrEquiv (finSuccEquiv 1) b))
  have e : HomotopyGroup.map (y := mk n (sphereInclusion h v)) (lineInclusion h)
      (lineInclusion_mk h v) a' =
      HomotopyGroup.congrEquiv (finSuccEquiv 1) b :=
    (bijective_hopfBoundary (sphereInclusion h v) hn1).1
      ((hopfBoundary_lineInclusion h v a').trans ha')
  refine ⟨(HomotopyGroup.congrEquiv (finSuccEquiv 1)).symm a', ?_⟩
  apply (HomotopyGroup.congrEquiv (finSuccEquiv 1)).injective
  rw [← HomotopyGroup.map_congrEquiv, Equiv.apply_symm_apply, e]

/-- The line inclusion is onto on second integral homology. -/
theorem surjective_H2_lineInclusion :
    Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) (1 + 1)).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (lineInclusion h))).hom := by
  intro y
  obtain ⟨v, -⟩ := mk_surjective 1 (Classical.arbitrary (CP 1))
  obtain ⟨b, rfl⟩ :=
    (bijective_hurewiczIntHom_of_simplyConnectedSpace (mk n (sphereInclusion h v))).2 y
  obtain ⟨a, ha⟩ := surjective_pi2_lineInclusion h v b.toMul
  refine ⟨hurewiczIntHom (CP 1) (mk 1 v) 1 (Additive.ofMul a), ?_⟩
  rw [← hurewiczIntHom_map (lineInclusion h) (lineInclusion_mk h v) a, ha]
  rfl

/-- If `f : X ⟶ Y` is onto on `H_d(-; ℤ)` and `H_j(Y; ℤ)` is projective for every `j < d`, then
pullback along `f` is injective on `H^d(-; ℤ)`. -/
theorem injective_cohomologyMap_of_surjective_homology {X Y : TopCat.{0}} (f : X ⟶ Y) (d : ℕ)
    (hY : ∀ j < d, Projective (((singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj
      (ModuleCat.of ℤ ℤ)).obj Y))
    (hf : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
      (ModuleCat.of ℤ ℤ)).map f).hom) :
    Function.Injective (AlgebraicTopology.Singular.cohomologyMap ℤ d f) := by
  refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
  have h1 : TopCat.singularCohomologyMap f d
      ((HodgeAtoms.cochainModelComparison ℤ Y d).hom b) = 0 := by
    rw [← HodgeAtoms.integralCochainModelComparison_naturality, hb, map_zero]
  have h2 := TopCat.singularKronecker_naturality f ℤ d
    ((HodgeAtoms.cochainModelComparison ℤ Y d).hom b)
  rw [h1, map_zero] at h2
  have hepi : Epi (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
      (ModuleCat.of ℤ ℤ)).map f) := (ModuleCat.epi_iff_surjective _).2 hf
  have h3 := (cancel_epi _).1 (h2.symm.trans Limits.comp_zero.symm)
  have ht : (HodgeAtoms.cochainModelComparison ℤ Y d).hom b = 0 :=
    (TopCat.singularKronecker_bijective_of_projective_homology_lt Y (R := ModuleCat.of ℤ ℤ)
      (ModuleCat.of ℤ ℤ) d hY).1 (h3.trans (map_zero _).symm)
  exact (ModuleCat.mono_iff_injective _).1 inferInstance (ht.trans (map_zero _).symm)

/-- Under the homeomorphisms from the sphere-quotient models to the projectivizations, the
projectivized extension by zero is the standard line. -/
theorem map_homeomorphProjectivization_lineInclusion
    (hg : Function.Injective (Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE h))) (x : CP 1) :
    Projectivization.map (Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE h)) hg
        (homeomorphProjectivization 1 x) =
      homeomorphProjectivization n (lineInclusion h x) := by
  obtain ⟨y, rfl⟩ := mk_surjective 1 x
  rw [lineInclusion_mk, homeomorphProjectivization_mk, homeomorphProjectivization_mk,
    Projectivization.map_mk]
  have e : Function.ExtendByZero.linearMap ℂ ℂ (Fin.castLE h)
      (y : EuclideanSpace ℂ (Fin (1 + 1))).ofLp =
      (sphereInclusion h y : EuclideanSpace ℂ (Fin (n + 1))).ofLp :=
    (congrArg WithLp.ofLp (LinearIsometry.coe_unitSphereMap_apply
      (LinearIsometry.piLpExtendByZero 2 ℂ ℂ (Fin.castLEEmb h)) y)).symm
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨1, by rw [one_smul]; exact e.symm⟩

end HodgeAtoms.FiniteProjectiveRestriction

/-- The standard linear inclusion of the complex projective line into complex projective n-space induces an injection on integral singular cohomology in degree two. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.finite_projective_classifying_reduction.restriction"]
theorem finiteProjectiveRestriction (n : ℕ) (hn : 1 ≤ n) :
  let h : 2 ≤ n + 1 := by omega
  let a : Fin 2 → Fin (n + 1) := Fin.castLE h
  let g : (Fin 2 → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) := Function.ExtendByZero.linearMap ℂ ℂ a
  let hg : Function.Injective g := Function.extend_injective (Fin.castLE_injective h) 0
  let j : C(Projectivization ℂ (Fin 2 → ℂ), Projectivization ℂ (Fin (n + 1) → ℂ)) :=
     ⟨Projectivization.map g hg, Projectivization.continuous_map hg (LinearMap.continuous_of_finiteDimensional g)⟩
  Function.Injective (AlgebraicTopology.Singular.cohomologyMap ℤ 2 (TopCat.ofHom j)) := by
  intro h a g hg j
  let u : TopCat.of (TauCeti.ComplexProjectiveSpace 1) ⟶
      TopCat.of (Projectivization ℂ (Fin 2 → ℂ)) :=
    TopCat.ofHom ⟨TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 1,
      (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 1).continuous⟩
  let w : TopCat.of (TauCeti.ComplexProjectiveSpace n) ≅
      TopCat.of (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
    TopCat.isoOfHomeo (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n)
  have hsq : TopCat.ofHom (HodgeAtoms.FiniteProjectiveRestriction.lineInclusion h) ≫ w.hom =
      u ≫ TopCat.ofHom j := by
    ext x
    exact (HodgeAtoms.FiniteProjectiveRestriction.map_homeomorphProjectivization_lineInclusion
      h hg x).symm
  have hline := HodgeAtoms.FiniteProjectiveRestriction.injective_cohomologyMap_of_surjective_homology
    (TopCat.ofHom (HodgeAtoms.FiniteProjectiveRestriction.lineInclusion h)) 2
    (fun _ _ => inferInstance) (HodgeAtoms.FiniteProjectiveRestriction.surjective_H2_lineInclusion h)
  refine (injective_iff_map_eq_zero _).2 fun α hα => ?_
  have hzero : AlgebraicTopology.Singular.cohomologyMap ℤ 2
      (TopCat.ofHom (HodgeAtoms.FiniteProjectiveRestriction.lineInclusion h))
      (AlgebraicTopology.Singular.cohomologyMap ℤ 2 w.hom α) = 0 := by
    rw [← LinearMap.comp_apply, ← AlgebraicTopology.Singular.cohomologyMap_comp, hsq,
      AlgebraicTopology.Singular.cohomologyMap_comp, LinearMap.comp_apply, hα, map_zero]
  have hw0 : AlgebraicTopology.Singular.cohomologyMap ℤ 2 w.hom α = 0 :=
    hline (hzero.trans (map_zero _).symm)
  have hid : AlgebraicTopology.Singular.cohomologyMap ℤ 2 (w.inv ≫ w.hom) α = 0 := by
    rw [AlgebraicTopology.Singular.cohomologyMap_comp, LinearMap.comp_apply, hw0, map_zero]
  rw [w.inv_hom_id, AlgebraicTopology.Singular.cohomologyMap_id] at hid
  exact hid

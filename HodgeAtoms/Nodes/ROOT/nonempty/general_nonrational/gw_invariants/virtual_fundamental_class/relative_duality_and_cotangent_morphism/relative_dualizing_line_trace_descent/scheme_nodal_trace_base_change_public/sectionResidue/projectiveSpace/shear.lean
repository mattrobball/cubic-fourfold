module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.topCechClassBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_normalized_trace_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace.evaluation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derived_section_evaluates_at_class.api
public import StacksFrontier.RingTheory.SymmetricAlgebra.BaseChangeBijective
public import TauCeti.RingTheory.TensorProduct.IsBaseChange
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Maps
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Unit
public import TauCeti.AlgebraicGeometry.Scheme.SectionsBaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms

public section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)
open scoped TensorProduct

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

theorem projectiveSpaceTopCechClass_smul_eq_zero
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M) (s : R)
    (h : s • projectiveSpaceTopCechClass n b = 0) : s = 0 := by
  classical
  let S := Spec (CommRingCat.of R)
  let A := homogeneousSubmodule R M
  let P := Proj A
  let p := projToSpec R M
  let T := Proj.twistingSheaf A (-(n + 1 : ℤ))
  let W := (DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T
  let O : S.Modules := SheafOfModules.unit (Scheme.ringCatSheaf S)
  obtain ⟨τ, hτ⟩ := projectiveSpaceNormalizedTrace_exists (R := R) (M := M) n b
  obtain ⟨_, ξ, hξ, hξτ⟩ := IsProjectiveSpaceNormalizedTrace.exists_section n b τ hτ
  let g : Γ(S, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of R)).inv s
  let σ := fun a : Γ(S, ⊤) =>
    (DerivedCategory.singleFunctor (Scheme.Modules S) (0 : ℤ)).map
      (AlgebraicGeometry.Scheme.Modules.globalSectionsSmul (X := S) O a)
  have hsmul : p.appTop g • projectiveSpaceTopCechClass n b = 0 := by
    have hgapp : p.appTop g =
        AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections R P s := by
      simp only [g, p, P, A]
      rw [AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections_apply,
        TauCeti.SymmetricAlgebra.over_eq_projToSpec]
    rw [hgapp]
    exact (AlgebraicGeometry.Scheme.Modules.base_smul_cohomology R P T n s
      (projectiveSpaceTopCechClass n b)).symm.trans h
  have hξ0a : derivedSectionEvaluatesAtClass p T n 0 (σ g ≫ ξ) := by
    have h' := derivedSectionEvaluatesAtClass.smul g hξ
    rw [hsmul] at h'
    simpa [σ] using h'
  have hξ0b : derivedSectionEvaluatesAtClass p T n 0 (σ 0 ≫ ξ) := by
    have h' := derivedSectionEvaluatesAtClass.smul (0 : Γ(S, ⊤)) hξ
    dsimp only [σ, O] at h' ⊢
    simp only [map_zero, zero_smul] at h' ⊢
    exact h'
  have huniq := derivedSectionEvaluatesAtClass.unique hξ0a hξ0b
  have hσg : σ g = 0 := by
    calc
      σ g = (σ g ≫ ξ) ≫ τ := by rw [Category.assoc, hξτ, Category.comp_id]
      _ = (σ 0 ≫ ξ) ≫ τ := by rw [huniq]
      _ = σ 0 := by rw [Category.assoc, hξτ, Category.comp_id]
      _ = 0 := by
        change (DerivedCategory.singleFunctor (Scheme.Modules S) (0 : ℤ)).map
          (AlgebraicGeometry.Scheme.Modules.globalSectionsSmul O 0) = 0
        rw [AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_zero]
        simp
  have hsmul0 : AlgebraicGeometry.Scheme.Modules.globalSectionsSmul O g = 0 := by
    have hmap : (DerivedCategory.singleFunctor (Scheme.Modules S) (0 : ℤ)).map
        (AlgebraicGeometry.Scheme.Modules.globalSectionsSmul O g) = 0 := by
      simpa [σ] using hσg
    have hzero : (DerivedCategory.singleFunctor (Scheme.Modules S) (0 : ℤ)).map
        (0 : O ⟶ O) = 0 := by simp
    exact (DerivedCategory.singleFunctor (Scheme.Modules S) (0 : ℤ)).map_injective
      (hmap.trans hzero.symm)
  have hg0 : g = 0 := by
    apply AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_injective O
    rw [hsmul0, AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_zero]
  have h' : (Scheme.ΓSpecIso (CommRingCat.of R)).inv s = 0 := by
    simpa [g] using hg0
  have h2 := congrArg (fun x => (Scheme.ΓSpecIso (CommRingCat.of R)).hom x) h'
  simpa using h2

theorem projectiveSpaceTopCechClass_baseChange_facts
    {R M R' M' : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing R'] [AddCommGroup M'] [Module R' M']
    (n : ℕ) (φ : R →+* R') (f : M →ₛₗ[φ] M')
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (b' : Module.Basis (ULift.{u} (Fin (n + 1))) R' M')
    (hf : ∀ i, f (b i) = b' i) :
    ∃ (ψ : homogeneousSubmodule R M →+*ᵍ homogeneousSubmodule R' M')
      (hψ : HomogeneousIdeal.irrelevant (homogeneousSubmodule R' M') ≤
        HomogeneousIdeal.map ψ (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M))),
      (∀ r : R, ψ (algebraMap R (SymmetricAlgebra R M) r) =
        algebraMap R' (SymmetricAlgebra R' M') (φ r)) ∧
      (∀ (bsrc : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
        (btgt : Module.Basis (ULift.{u} (Fin (n + 1))) R' M'),
        (∀ i, f (bsrc i) = btgt i) →
        (show Cohomology (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ))) n from
          (cohomologyFunctor (Proj (homogeneousSubmodule R' M')) n).map
              (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ)))
            ((Proj.map ψ hψ).cohomologyPullback _ n (projectiveSpaceTopCechClass n bsrc))) =
          projectiveSpaceTopCechClass n btgt) ∧
      (∀ (r : R)
        (x : Cohomology (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))) n),
        (show Cohomology (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ))) n from
          (cohomologyFunctor (Proj (homogeneousSubmodule R' M')) n).map
              (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ)))
            ((Proj.map ψ hψ).cohomologyPullback _ n (r • x))) =
          φ r •
            (show Cohomology (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ))) n from
              (cohomologyFunctor (Proj (homogeneousSubmodule R' M')) n).map
                (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ)))
                ((Proj.map ψ hψ).cohomologyPullback _ n x))) := by
  classical
  let ψ : homogeneousSubmodule R M →+*ᵍ homogeneousSubmodule R' M' :=
    { toRingHom := SymmetricAlgebra.mapₛₗ f
      map_mem := fun {k x} hx =>
        TauCeti.SymmetricAlgebra.mapₛₗ_mem_homogeneousSubmodule f hx }
  have hψR : ∀ r : R, ψ (algebraMap R (SymmetricAlgebra R M) r) =
      algebraMap R' (SymmetricAlgebra R' M') (φ r) := by
    intro r
    exact SymmetricAlgebra.mapₛₗ_algebraMap f r
  letI : Algebra R R' := φ.toAlgebra
  letI : Module R M' := Module.compHom M' φ
  letI : IsScalarTower R R' M' := IsScalarTower.of_algebraMap_smul (fun r x => rfl)
  letI : SMul R' (SymmetricAlgebra R' M') :=
    (inferInstance : Algebra R' (SymmetricAlgebra R' M')).toSMul
  letI : Algebra R (SymmetricAlgebra R' M') :=
    Algebra.compHom (SymmetricAlgebra R' M') φ
  letI : SMul R (SymmetricAlgebra R' M') :=
    (inferInstance : Algebra R (SymmetricAlgebra R' M')).toSMul
  letI : Module R (SymmetricAlgebra R' M') := Algebra.toModule
  letI : IsScalarTower R R' (SymmetricAlgebra R' M') :=
    IsScalarTower.of_algebraMap_smul (fun r x => rfl)
  let fL : M →ₗ[R] M' :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun r m => f.map_smulₛₗ r m }
  have hbcM : IsBaseChange R' fL :=
    Module.Basis.isBaseChange_of_map_basis (A := R) (S := R') (M := M) (N := M') b b' fL hf
  let fA : SymmetricAlgebra R M →ₗ[R] SymmetricAlgebra R' M' :=
    { toFun := fun x => ψ x
      map_add' := fun x y => map_add ψ x y
      map_smul' := fun r x => by
        change ψ (r • x) = φ r • ψ x
        rw [Algebra.smul_def (R := R) (A := SymmetricAlgebra R M) r x, map_mul, hψR r,
          ← Algebra.smul_def (R := R') (A := SymmetricAlgebra R' M') (φ r) (ψ x)] }
  have hmap_eq : Stacks.SymmetricAlgebra.mapₛₗ (M := M) (N := M') φ f =
      (SymmetricAlgebra.mapₛₗ f :
        SymmetricAlgebra R M →+* SymmetricAlgebra R' M') := by
    apply Stacks.SymmetricAlgebra.ringHom_ext
    · intro r
      simp
    · intro m
      simp
  have hu : letI := φ.toAlgebra
      ∃ c : R' ⊗[R] M →+ M',
        (∀ (bb : R') (m : M), c (bb ⊗ₜ m) = bb • f m) ∧ Function.Bijective c := by
    refine ⟨(fL.liftBaseChange R').toAddMonoidHom, ?_, ?_⟩
    · intro bb m
      change bb • f m = bb • f m
      rfl
    · exact hbcM.liftBaseChange_bijective
  have hΨ : ∀ (bb : R') (s : SymmetricAlgebra R M),
      (fA.liftBaseChange R').toAddMonoidHom (bb ⊗ₜ s) =
        algebraMap R' (SymmetricAlgebra R' M') bb *
          (Stacks.SymmetricAlgebra.mapₛₗ φ f) s := by
    intro bb s
    change (fA.liftBaseChange R') (bb ⊗ₜ s) =
      algebraMap R' (SymmetricAlgebra R' M') bb *
        (Stacks.SymmetricAlgebra.mapₛₗ φ f) s
    rw [LinearMap.liftBaseChange_tmul]
    have hfAs : fA s = Stacks.SymmetricAlgebra.mapₛₗ φ f s := by
      rw [hmap_eq]
      rfl
    rw [← hfAs]
    exact Algebra.smul_def bb (fA s)
  have hbcA : IsBaseChange R' fA := by
    rw [IsBaseChange.iff_liftBaseChange_bijective]
    have hbij := Stacks.SymmetricAlgebra.bijective_of_bijective_baseChange φ f hu
      (fA.liftBaseChange R').toAddMonoidHom hΨ
    exact hbij
  have hψ : HomogeneousIdeal.irrelevant (homogeneousSubmodule R' M') ≤
      HomogeneousIdeal.map ψ (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)) :=
    HomogeneousIdeal.irrelevant_le_map_of_isBaseChange (𝒜 := homogeneousSubmodule R M)
      (ℬ := homogeneousSubmodule R' M') ψ hψR hbcA
  have hsq : IsPullback (Proj.map ψ hψ) (projToSpec R' M') (projToSpec R M)
      (Spec.map (CommRingCat.ofHom φ)) := by
    have h := Proj.isPullback_map_of_isBaseChange (R := R) (A := SymmetricAlgebra R M)
      (𝒜 := homogeneousSubmodule R M) (S := R') (B := SymmetricAlgebra R' M')
      (ℬ := homogeneousSubmodule R' M') ψ hψR hbcA
    simpa [AlgebraicGeometry.Proj.toSpecCoeff_homogeneousSubmodule,
      RingHom.algebraMap_toAlgebra] using h
  refine ⟨ψ, hψ, hψR, ?_, ?_⟩
  · intro bsrc btgt hbtgt
    have hψb : ∀ i, ψ (SymmetricAlgebra.ι R M (bsrc i)) =
        SymmetricAlgebra.ι R' M' (btgt i) := by
      intro i
      change SymmetricAlgebra.mapₛₗ f (SymmetricAlgebra.ι R M (bsrc i)) =
        SymmetricAlgebra.ι R' M' (btgt i)
      rw [SymmetricAlgebra.mapₛₗ_ι, hbtgt i]
    have hθ : ∀ m : ℤ, IsIso (Proj.pullbackTwistingSheafMap ψ hψ m) :=
      fun m => TauCeti.SymmetricAlgebra.isIso_pullbackTwistingSheafMap ψ hψ m
    exact projectiveSpaceTopCechClass_baseChange (R := R) (M := M) (R' := R') (M' := M')
      n bsrc btgt φ ψ hψ hψb hψR hsq hθ
  · intro r x
    let P := Proj (homogeneousSubmodule R M)
    let P' := Proj (homogeneousSubmodule R' M')
    let g : P' ⟶ P := Proj.map ψ hψ
    let T := Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))
    let T' := Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ))
    let θ : (Scheme.Modules.pullback g).obj T ⟶ T' :=
      Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))
    have hsq' : IsPullback g (P' ↘ Spec (.of R')) (P ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R R'))) := by
      simpa [g, P, P', TauCeti.SymmetricAlgebra.over_eq_projToSpec,
        RingHom.algebraMap_toAlgebra] using hsq
    have htop : g.appTop (AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections R P r) =
        AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections R' P' (φ r) := by
      have htop0 := TauCeti.AlgebraicGeometry.appTop_baseRingToGlobalSections_of_isPullback
        (R := R) (R' := R') (X := P) (Y := P') (g := g) hsq' r
      simpa [RingHom.algebraMap_toAlgebra] using htop0
    have hcalc :
        (show Cohomology T' n from
          (cohomologyFunctor P' n).map θ (g.cohomologyPullback T n (r • x))) =
          φ r •
            (show Cohomology T' n from
              (cohomologyFunctor P' n).map θ (g.cohomologyPullback T n x)) := by
      rw [AlgebraicGeometry.Scheme.Modules.base_smul_cohomology R P T n r x]
      rw [g.cohomologyPullback_smul T n
        (AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections R P r) x]
      rw [htop]
      rw [← AlgebraicGeometry.Scheme.Modules.base_smul_cohomology R' P'
        ((Scheme.Modules.pullback g).obj T) n (φ r) (g.cohomologyPullback T n x)]
      have hlin := (AlgebraicGeometry.Scheme.Modules.cohomologyMapBaseLinear R' P' θ n).map_smul
        (φ r) (g.cohomologyPullback T n x)
      rw [← AlgebraicGeometry.Scheme.Modules.cohomologyMapBaseLinear_apply
        (R := R') (X := P') (f := θ) (i := n)
        (x := φ r • g.cohomologyPullback T n x)]
      rw [← AlgebraicGeometry.Scheme.Modules.cohomologyMapBaseLinear_apply
        (R := R') (X := P') (f := θ) (i := n)
        (x := g.cohomologyPullback T n x)]
      exact hlin
    simpa [P, P', g, T, θ] using hcalc

theorem projectiveSpaceTopCechClass_shear {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (j : ULift.{u} (Fin (n + 1)))
    (d : ULift.{u} (Fin (n + 1)) → R)
    (b' : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (hd : d j = 0) (hb : ∀ i, b' i = b i - d i • b j) :
    projectiveSpaceTopCechClass n b' = projectiveSpaceTopCechClass n b := by
  classical
  let I := ULift.{u} (Fin (n + 1))
  let B0 : Type u := MvPolynomial (Fin 0) (ULift.{u} ℤ)
  letI : CommRing B0 :=
    inferInstanceAs (CommRing (MvPolynomial (Fin 0) (ULift.{u} ℤ)))
  letI : CommSemiring B0 :=
    inferInstanceAs (CommSemiring (MvPolynomial (Fin 0) (ULift.{u} ℤ)))
  let Su : Type u := MvPolynomial I B0
  letI : CommRing Su := inferInstanceAs (CommRing (MvPolynomial I B0))
  letI : CommSemiring Su := inferInstanceAs (CommSemiring (MvPolynomial I B0))
  let M0 : Type u := I → Su
  letI : AddCommMonoid M0 := inferInstanceAs (AddCommMonoid (I → Su))
  letI : Module Su M0 := inferInstanceAs (Module Su (I → Su))
  let b0 : Module.Basis I Su M0 := Pi.basisFun Su I
  let d0 : I → Su := fun i => if i = j then 0 else MvPolynomial.X i
  have hd0 : d0 j = 0 := by simp [d0]
  let shearL : M0 →ₗ[Su] M0 := b0.constr Su (fun i => b0 i - d0 i • b0 j)
  let shearInv : M0 →ₗ[Su] M0 := b0.constr Su (fun i => b0 i + d0 i • b0 j)
  have hshearL_basis (i : I) : shearL (b0 i) = b0 i - d0 i • b0 j :=
    b0.constr_basis Su (fun i => b0 i - d0 i • b0 j) i
  have hshearInv_basis (i : I) : shearInv (b0 i) = b0 i + d0 i • b0 j :=
    b0.constr_basis Su (fun i => b0 i + d0 i • b0 j) i
  have hshear_inv : shearInv.comp shearL = LinearMap.id := by
    apply b0.ext
    intro i
    rw [LinearMap.comp_apply, hshearL_basis i, map_sub, map_smul, hshearInv_basis i,
      hshearInv_basis j, hd0, zero_smul, add_zero, add_sub_cancel_right, LinearMap.id_apply]
  have hshear_l_inv : shearL.comp shearInv = LinearMap.id := by
    apply b0.ext
    intro i
    rw [LinearMap.comp_apply, hshearInv_basis i, map_add, map_smul, hshearL_basis i,
      hshearL_basis j, hd0, zero_smul, sub_zero, LinearMap.id_apply]
    exact sub_add_cancel (b0 i) (d0 i • b0 j)
  let shear : M0 ≃ₗ[Su] M0 :=
    { toFun := shearL
      invFun := shearInv
      map_add' := shearL.map_add
      map_smul' := shearL.map_smul
      left_inv := fun v => by
        have h := LinearMap.congr_fun hshear_inv v
        simpa [LinearMap.comp_apply] using h
      right_inv := fun v => by
        have h := LinearMap.congr_fun hshear_l_inv v
        simpa [LinearMap.comp_apply] using h }
  let b0' : Module.Basis I Su M0 := b0.map shear
  have hb0' : ∀ i, b0' i = b0 i - d0 i • b0 j := by
    intro i
    rw [Module.Basis.map_apply]
    exact hshearL_basis i
  obtain ⟨r, hr⟩ := projectiveSpaceTopCechClass_generates n b0
    (projectiveSpaceTopCechClass n b0')
  obtain ⟨r', hr'⟩ := projectiveSpaceTopCechClass_generates n b0'
    (projectiveSpaceTopCechClass n b0)
  have hrr' : r * r' = 1 := by
    have h1 : (r * r') • projectiveSpaceTopCechClass n b0' =
        projectiveSpaceTopCechClass n b0' := by
      rw [mul_smul, ← hr', ← hr]
    have h0 : (r * r' - 1) • projectiveSpaceTopCechClass n b0' = 0 := by
      rw [sub_smul, one_smul, h1, sub_self]
    have := projectiveSpaceTopCechClass_smul_eq_zero n b0' (r * r' - 1) h0
    exact sub_eq_zero.mp this
  have hunit : IsUnit r :=
    ⟨⟨r, r', hrr', by rw [mul_comm, hrr']⟩, rfl⟩
  obtain ⟨a, haUnit, hrC⟩ :=
    (MvPolynomial.isUnit_iff_eq_C_of_isReduced (σ := I) (R := B0) (P := r)).1 hunit
  -- specialize the universal shear to the constant ring by sending all variables to zero
  let φ0 : Su →+* B0 := MvPolynomial.eval₂Hom (RingHom.id B0) (fun _ : I => (0 : B0))
  have hφ0X (i : I) : φ0 (MvPolynomial.X i) = 0 :=
    MvPolynomial.eval₂Hom_X' (RingHom.id B0) (fun _ : I => (0 : B0)) i
  have hφ0d0 : ∀ i : I, φ0 (d0 i) = 0 := by
    intro i
    by_cases hi : i = j
    · have hdi : d0 i = 0 := by simp [d0, hi]
      rw [hdi, map_zero]
    · have hdi : d0 i = MvPolynomial.X i := by simp [d0, hi]
      rw [hdi]
      exact hφ0X i
  let M1 : Type u := I → B0
  letI : AddCommMonoid M1 := inferInstanceAs (AddCommMonoid (I → B0))
  letI : Module B0 M1 := inferInstanceAs (Module B0 (I → B0))
  let b1 : Module.Basis I B0 M1 := Pi.basisFun B0 I
  let f0 : M0 →ₛₗ[φ0] M1 :=
    { toFun := fun v i => φ0 (v i)
      map_add' := fun v w => by
        funext i
        change φ0 (v i + w i) = φ0 (v i) + φ0 (w i)
        exact map_add φ0 (v i) (w i)
      map_smul' := fun r v => by
        funext i
        change φ0 (r * v i) = φ0 r * φ0 (v i)
        exact map_mul φ0 r (v i) }
  have hbasis_entry : ∀ (R0 : Type u) [CommRing R0] (i k : I),
      (Pi.basisFun R0 I i) k = if k = i then (1 : R0) else 0 := by
    intro R0 _ i k
    rw [Pi.basisFun_apply, Pi.single_apply]
  have hf0_b : ∀ i, f0 (b0 i) = b1 i := by
    intro i
    funext k
    change φ0 ((Pi.basisFun Su I i) k) = (Pi.basisFun B0 I i) k
    rw [hbasis_entry Su i k, hbasis_entry B0 i k]
    by_cases hki : k = i <;> simp [hki]
  have hf0_b' : ∀ i, f0 (b0' i) = b1 i := by
    intro i
    rw [hb0' i, map_sub, map_smulₛₗ, hf0_b i, hf0_b j, hφ0d0 i, zero_smul, sub_zero]
  obtain ⟨ψ0, hψ0, hψ0R, hbc0, hsem0⟩ :=
    projectiveSpaceTopCechClass_baseChange_facts (R := Su) (M := M0) (R' := B0) (M' := M1)
      n φ0 f0 b0 b1 hf0_b
  let BC0 (x : Cohomology (Proj.twistingSheaf (homogeneousSubmodule Su M0) (-(n + 1 : ℤ))) n) :
      Cohomology (Proj.twistingSheaf (homogeneousSubmodule B0 M1) (-(n + 1 : ℤ))) n :=
    (cohomologyFunctor (Proj (homogeneousSubmodule B0 M1)) n).map
      (Proj.pullbackTwistingSheafMap ψ0 hψ0 (-(n + 1 : ℤ)))
      ((Proj.map ψ0 hψ0).cohomologyPullback _ n x)
  have hbc0_b : BC0 (projectiveSpaceTopCechClass n b0) =
      projectiveSpaceTopCechClass n b1 := by
    exact hbc0 b0 b1 hf0_b
  have hbc0_b' : BC0 (projectiveSpaceTopCechClass n b0') =
      projectiveSpaceTopCechClass n b1 := by
    exact hbc0 b0' b1 hf0_b'
  have hsem0' : ∀ (r : Su)
      (x : Cohomology (Proj.twistingSheaf (homogeneousSubmodule Su M0) (-(n + 1 : ℤ))) n),
      BC0 (r • x) = φ0 r • BC0 x := by
    intro r x
    exact hsem0 r x
  have hEq : φ0 r • projectiveSpaceTopCechClass n b1 =
      projectiveSpaceTopCechClass n b1 := by
    calc
      φ0 r • projectiveSpaceTopCechClass n b1
          = φ0 r • BC0 (projectiveSpaceTopCechClass n b0) := by rw [← hbc0_b]
      _ = BC0 (r • projectiveSpaceTopCechClass n b0) :=
            (hsem0' r (projectiveSpaceTopCechClass n b0)).symm
      _ = BC0 (projectiveSpaceTopCechClass n b0') := by rw [hr]
      _ = projectiveSpaceTopCechClass n b1 := hbc0_b'
  have hφ0r : φ0 r = 1 := by
    have hz : (φ0 r - 1) • projectiveSpaceTopCechClass n b1 = 0 := by
      rw [sub_smul, one_smul, hEq, sub_self]
    exact sub_eq_zero.mp (projectiveSpaceTopCechClass_smul_eq_zero n b1 (φ0 r - 1) hz)
  have ha1 : a = 1 := by
    have h : φ0 (MvPolynomial.C a) = 1 := by
      rw [← hrC]
      exact hφ0r
    have hCa : φ0 (MvPolynomial.C a) = a := by
      change MvPolynomial.eval₂Hom (RingHom.id B0) (fun _ : I => (0 : B0))
        (MvPolynomial.C a) = a
      rw [MvPolynomial.eval₂Hom_C, RingHom.id_apply]
    rw [hCa] at h
    exact h
  have hr1 : r = 1 := by
    rw [hrC, ha1]
    simp
  have h_univ : projectiveSpaceTopCechClass n b0' =
      projectiveSpaceTopCechClass n b0 := by
    rw [hr, hr1, one_smul]
  -- specialize the universal equality to the given basis and shear data
  let castC : ULift.{u} ℤ →+* R :=
    (Int.castRingHom R).comp
      ((ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ) : ULift.{u} ℤ →+* ℤ)
  let castB : B0 →+* R := MvPolynomial.eval₂Hom castC (fun _ : Fin 0 => (0 : R))
  let φd : Su →+* R := MvPolynomial.eval₂Hom castB d
  have hφdX (i : I) : φd (MvPolynomial.X i) = d i :=
    MvPolynomial.eval₂Hom_X' castB d i
  have hφdd0 : ∀ i : I, φd (d0 i) = d i := by
    intro i
    by_cases hi : i = j
    · have hdi : d0 i = 0 := by simp [d0, hi]
      have hdiR : d i = 0 := by rw [hi, hd]
      rw [hdi, map_zero, hdiR]
    · have hd0i : d0 i = MvPolynomial.X i := by simp [d0, hi]
      rw [hd0i]
      exact hφdX i
  let fd : M0 →ₛₗ[φd] M :=
    { toFun := fun v => ∑ i, φd (v i) • b i
      map_add' := fun v w => by
        change (∑ i, φd ((v + w) i) • b i) =
          (∑ i, φd (v i) • b i) + ∑ i, φd (w i) • b i
        calc
          (∑ i, φd ((v + w) i) • b i)
              = ∑ i, (φd (v i) • b i + φd (w i) • b i) := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [show (v + w) i = v i + w i from rfl, map_add, add_smul]
          _ = (∑ i, φd (v i) • b i) + ∑ i, φd (w i) • b i :=
                Finset.sum_add_distrib
      map_smul' := fun r v => by
        change (∑ i, φd ((r • v) i) • b i) =
          φd r • ∑ i, φd (v i) • b i
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        change φd (r * v i) • b i = φd r • (φd (v i) • b i)
        rw [map_mul, mul_smul] }
  have hfd_b : ∀ i, fd (b0 i) = b i := by
    intro i
    change (∑ k, φd ((Pi.basisFun Su I i) k) • b k) = b i
    rw [Finset.sum_eq_single i]
    · rw [hbasis_entry Su i i, if_pos rfl, map_one, one_smul]
    · intro k _ hki
      rw [hbasis_entry Su i k, if_neg hki, map_zero, zero_smul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hfd_b' : ∀ i, fd (b0' i) = b' i := by
    intro i
    rw [hb0' i, map_sub, map_smulₛₗ, hfd_b i, hfd_b j, hφdd0 i]
    exact (hb i).symm
  obtain ⟨ψd, hψd, hψdR, hbcd, _⟩ :=
    projectiveSpaceTopCechClass_baseChange_facts (R := Su) (M := M0) (R' := R) (M' := M)
      n φd fd b0 b hfd_b
  let BCd (x : Cohomology (Proj.twistingSheaf (homogeneousSubmodule Su M0) (-(n + 1 : ℤ))) n) :
      Cohomology (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))) n :=
    (cohomologyFunctor (Proj (homogeneousSubmodule R M)) n).map
      (Proj.pullbackTwistingSheafMap ψd hψd (-(n + 1 : ℤ)))
      ((Proj.map ψd hψd).cohomologyPullback _ n x)
  have hbcd_b : BCd (projectiveSpaceTopCechClass n b0) =
      projectiveSpaceTopCechClass n b := by
    exact hbcd b0 b hfd_b
  have hbcd_b' : BCd (projectiveSpaceTopCechClass n b0') =
      projectiveSpaceTopCechClass n b' := by
    exact hbcd b0' b' hfd_b'
  calc
    projectiveSpaceTopCechClass n b' = BCd (projectiveSpaceTopCechClass n b0') :=
      hbcd_b'.symm
    _ = BCd (projectiveSpaceTopCechClass n b0) := by rw [h_univ]
    _ = projectiveSpaceTopCechClass n b := hbcd_b

end HodgeAtoms

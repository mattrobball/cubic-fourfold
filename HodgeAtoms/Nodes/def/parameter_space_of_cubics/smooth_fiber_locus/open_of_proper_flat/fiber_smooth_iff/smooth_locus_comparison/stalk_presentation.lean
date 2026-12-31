module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

public section

open CategoryTheory
open AlgebraicGeometry
open scoped TensorProduct

universe u

@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.open_of_proper_flat.fiber_smooth_iff.smooth_locus_comparison.stalk_presentation"]
theorem «def.parameter_space_of_cubics.smooth_fiber_locus.open_of_proper_flat.fiber_smooth_iff.smooth_locus_comparison.stalk_presentation»
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f] (x : X) :
    let R := Y.presheaf.stalk (f x)
    let S := X.presheaf.stalk x
    letI : Algebra R S := (f.stalkMap x).hom.toAlgebra
    ∃ (P : Type u) (hP : CommRing P) (aP : Algebra R P),
      @Algebra.FinitePresentation R P _ hP.toRing.toSemiring aP ∧
      ∃ (M : Submonoid P) (aPS : Algebra P S),
        aPS.algebraMap.comp aP.algebraMap = (f.stalkMap x).hom ∧
          @IsLocalization P hP.toCommSemiring M S inferInstance aPS := by
  dsimp only
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.2.preimage f.continuous)
  let B := Γ(Y, U)
  let A := Γ(X, V)
  let R := Y.presheaf.stalk (f x)
  let S := X.presheaf.stalk x
  let φ : B →+* A := (f.appLE U V hVU).hom
  let p := (hU.primeIdealOf ⟨f x, hVU hxV⟩).asIdeal
  let q := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  let : Algebra B A := φ.toAlgebra
  let : Algebra B R := (Y.presheaf.germ U (f x) (hVU hxV)).hom.toAlgebra
  let β : B →+* S := (X.presheaf.germ V x hxV).hom.comp φ
  let : Algebra B S := β.toAlgebra
  let : Algebra R S := (f.stalkMap x).hom.toAlgebra
  let : Algebra A S := (X.presheaf.germ V x hxV).hom.toAlgebra
  have hφfp : φ.FinitePresentation := f.finitePresentation_appLE hU hV hVU
  have hcomp :
      (f.stalkMap x).hom.comp (Y.presheaf.germ U (f x) (hVU hxV)).hom =
        (X.presheaf.germ V x hxV).hom.comp φ := by
    ext b
    simp [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, φ,
      X.presheaf.germ_res_apply]
  let : IsScalarTower B R S := IsScalarTower.of_algebraMap_eq' (by
    change β = (f.stalkMap x).hom.comp
      (Y.presheaf.germ U (f x) (hVU hxV)).hom
    exact hcomp.symm)
  have hpq : q.comap φ = p := by
    simpa [p, q, φ] using congrArg PrimeSpectrum.asIdeal
      (AlgebraicGeometry.IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hxV)
  let M₁ : Submonoid A := Algebra.algebraMapSubmonoid A p.primeCompl
  let M₂ : Submonoid A := q.primeCompl
  let P := R ⊗[B] A
  let : Algebra R P := Algebra.TensorProduct.leftAlgebra
  let : Algebra A P := Algebra.TensorProduct.rightAlgebra
  have hPfp : Algebra.FinitePresentation R P := by
    let : Algebra.FinitePresentation B A := hφfp
    infer_instance
  have hRloc : IsLocalization p.primeCompl R := by
    exact hU.isLocalization_stalk ⟨f x, hVU hxV⟩
  have hSloc : IsLocalization M₂ S := by
    exact hV.isLocalization_stalk ⟨x, hxV⟩
  have hMle : M₁ ≤ M₂ := by
    rintro z ⟨b, hb, rfl⟩
    intro hq
    apply hb
    rw [← hpq]
    exact hq
  let ψ : A →ₐ[B] S :=
    { (X.presheaf.germ V x hxV).hom with
      commutes' := by intro b; rfl }
  let hθ : P →ₐ[R] S := ψ.liftEquiv B R A S
  let aPS : Algebra P S := hθ.toRingHom.toAlgebra
  have hθA : hθ.toRingHom.comp (Algebra.TensorProduct.includeRight (R := B)
      (A := R) (B := A)).toRingHom = (X.presheaf.germ V x hxV).hom := by
    ext a
    change hθ (1 ⊗ₜ[B] a) = (X.presheaf.germ V x hxV).hom a
    have h : (AlgHom.liftEquiv B R A S).symm hθ = ψ := by
      exact (AlgHom.liftEquiv B R A S).left_inv ψ
    rw [← AlgHom.liftEquiv_symm_apply (R := B) (S := R) (A := A) (B := S) hθ a,
      h]
    rfl
  have hAS : IsScalarTower A P S := by
    let : Algebra P S := aPS
    apply IsScalarTower.of_algebraMap_eq'
    exact hθA.symm
  let : Algebra P S := aPS
  let : IsScalarTower A P S := hAS
  let : IsScalarTower A S S := IsScalarTower.of_algebraMap_eq' rfl
  have hT : IsLocalization (Algebra.algebraMapSubmonoid S M₁) S := by
    apply IsLocalization.of_le_isUnit
    rintro z ⟨a, ha, rfl⟩
    have ha₂ : a ∈ M₂ := hMle ha
    change IsUnit ((X.presheaf.germ V x hxV).hom a)
    exact IsLocalization.map_units (M := M₂) S ⟨a, ha₂⟩
  have hlocal : IsLocalization (Algebra.algebraMapSubmonoid P M₂) S :=
    IsLocalization.commutes P S S M₁ M₂
  refine ⟨P, inferInstance, inferInstance, hPfp, Algebra.algebraMapSubmonoid P M₂,
    aPS, ?_, hlocal⟩
  ext r
  change hθ (algebraMap R P r) = (f.stalkMap x).hom r
  exact hθ.commutes r

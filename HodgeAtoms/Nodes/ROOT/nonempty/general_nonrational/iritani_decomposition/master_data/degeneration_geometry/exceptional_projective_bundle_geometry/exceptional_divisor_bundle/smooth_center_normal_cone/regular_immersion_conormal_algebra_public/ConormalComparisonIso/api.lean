module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Ideal.CotangentBaseChange
public import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.BaseChange
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra_public.ConormalComparisonIso
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.LocalProperties.Projective
public import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.RingTheory.ReesAlgebra.BaseChange
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra_public.ConormalComparisonIso

/-!
# The conormal algebra of a regular closed immersion

Mathlib has no symmetric algebra or graded algebra of a sheaf of modules on a scheme and no regular
immersions.  The sheaves `Sym_{𝒪_Z}(C_{Z/X})` and `C_{Z/X,*} = ⊕ₙ Iⁿ/Iⁿ⁺¹` are quasi-coherent, and
over the affine open `Z ∩ U = Spec (A / I)` of `Z`, where `U = Spec A` is an affine open of `X` and
`I = I_Z(U)`, their sections are `Sym_{A/I}(I/I²)` and `⊕ₙ Iⁿ/Iⁿ⁺¹`.  So the sheaf statement is
stated through `A / I`, `I / I² = Ideal.Cotangent I`, `SymmetricAlgebra (A / I)` and the
degree-graded `A/I`-algebra `(A / I) ⊗[A] reesAlgebra I = reesAlgebra I / I • reesAlgebra I`,
whose degree-`n` part is `Iⁿ / Iⁿ⁺¹`.  The canonical graded map is the unique `A/I`-algebra map
sending `x mod I²` to the degree-one class of `x`.
-/

open AlgebraicGeometry CategoryTheory Polynomial TensorProduct

universe u

@[expose] public section



/-- For an ideal in an arbitrary commutative ring, the canonical conormal comparison property
survives localization at one element. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.conormal_comparison_local.principal_open_locality.principal_localization"]
theorem HodgeAtoms.conormal_comparison_iso_principal_localization
    {A : Type*} [CommRing A] (I : Ideal A) (f : A)
    (hI : HodgeAtoms.ConormalComparisonIso I) :
    HodgeAtoms.ConormalComparisonIso
      (I.map (algebraMap A (Localization.Away f))) := by
  classical
  let B := Localization.Away f
  let J : Ideal B := I.map (algebraMap A B)
  let C := A ⧸ I
  let D := B ⧸ J
  obtain ⟨e, he⟩ := hI
  let T := B ⊗[A] A
  let K : Ideal T := I.map (Algebra.TensorProduct.includeRight.toRingHom : A →+* T)
  let q : T ≃ₐ[B] B := Algebra.TensorProduct.rid A B B
  have hKJ : K.map q.toRingHom = J := by
    change (I.map _).map _ = I.map _
    rw [Ideal.map_map]
    congr 1
    ext a
    change a • (1 : B) = algebraMap A B a
    simp [Algebra.smul_def]
  have hJK : J.map q.symm.toRingHom = K := by
    rw [← hKJ, Ideal.map_map]
    have hcomp : q.symm.toRingHom.comp q.toRingHom = RingHom.id T := by
      apply RingHom.ext
      intro t
      exact q.symm_apply_apply t
    rw [hcomp, Ideal.map_id]
  have hα : K ≤ J.comap q.toAlgHom := by
    exact Ideal.map_le_iff_le_comap.mp hKJ.le
  have hβ : J ≤ K.comap q.symm.toAlgHom := by
    exact Ideal.map_le_iff_le_comap.mp hJK.le
  let α : K.Cotangent →ₗ[B] J.Cotangent := Ideal.mapCotangent K J q.toAlgHom hα
  let β : J.Cotangent →ₗ[B] K.Cotangent := Ideal.mapCotangent J K q.symm.toAlgHom hβ
  let η₀ : K.Cotangent ≃ₗ[B] J.Cotangent :=
    { α with
      invFun := β
      left_inv := by
        intro z
        obtain ⟨z, rfl⟩ := K.toCotangent_surjective z
        change K.toCotangent ⟨q.symm (q z), _⟩ = K.toCotangent z
        congr 1
        exact Subtype.ext (q.symm_apply_apply z)
      right_inv := by
        intro z
        obtain ⟨z, rfl⟩ := J.toCotangent_surjective z
        change J.toCotangent ⟨q (q.symm z), _⟩ = J.toCotangent z
        congr 1
        exact Subtype.ext (q.apply_symm_apply z) }
  let η : B ⊗[A] I.Cotangent ≃ₗ[B] J.Cotangent :=
    (I.tensorCotangentEquiv A B).trans η₀
  have hη (b : B) (x : I) :
      η (b ⊗ₜ[A] I.toCotangent x) =
        b • J.toCotangent ⟨algebraMap A B x, Ideal.mem_map_of_mem _ x.2⟩ := by
    change η₀ (I.tensorCotangentEquiv A B (b ⊗ₜ[A] I.toCotangent x)) = _
    rw [Ideal.tensorCotangentEquiv_tmul, map_smul]
    congr 1
    change J.toCotangent ⟨q (1 ⊗ₜ[A] (x : A)), _⟩ = _
    congr 1
    apply Subtype.ext
    change (x : A) • (1 : B) = algebraMap A B x
    simp [Algebra.smul_def]
  let N := D ⊗[C] I.Cotangent
  let : Module C J.Cotangent := Module.compHom J.Cotangent (algebraMap C D)
  let : IsScalarTower C D J.Cotangent := IsScalarTower.of_compHom C D J.Cotangent
  let : IsScalarTower A D J.Cotangent :=
    IsScalarTower.of_algebraMap_smul (fun (a : A) (m : J.Cotangent) => by
      rw [IsScalarTower.algebraMap_apply A B D,
        IsScalarTower.algebraMap_smul D (algebraMap A B a) m,
        IsScalarTower.algebraMap_smul B a m])
  let : IsScalarTower A C J.Cotangent :=
    IsScalarTower.of_algebraMap_smul (fun (a : A) (m : J.Cotangent) => by
      change algebraMap C D (algebraMap A C a) • m = a • m
      rw [← IsScalarTower.algebraMap_apply A C D, IsScalarTower.algebraMap_smul D])
  let kA : I.Cotangent →ₗ[A] J.Cotangent :=
    Ideal.mapCotangent I J (Algebra.ofId A B) Ideal.le_comap_map
  let k : I.Cotangent →ₗ[C] J.Cotangent :=
    LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective kA
  let u : N →ₗ[D] J.Cotangent := LinearMap.liftBaseChange D k
  let t₀ : I.Cotangent →ₗ[A] N :=
    { toFun := fun m => (1 : D) ⊗ₜ[C] m
      map_add' := fun m n => TensorProduct.tmul_add _ _ _
      map_smul' := fun a m => by
        rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul C a m,
          TensorProduct.tmul_smul]
        exact IsScalarTower.algebraMap_smul C a ((1 : D) ⊗ₜ[C] m : N) }
  let t : B ⊗[A] I.Cotangent →ₗ[B] N := LinearMap.liftBaseChange B t₀
  let vB : J.Cotangent →ₗ[B] N := t ∘ₗ η.symm.toLinearMap
  let v : J.Cotangent →ₗ[D] N :=
    LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective vB
  have hu (x : I) : u ((1 : D) ⊗ₜ[C] I.toCotangent x) =
      J.toCotangent ⟨algebraMap A B x, Ideal.mem_map_of_mem _ x.2⟩ := by
    change (1 : D) • kA (I.toCotangent x) = _
    rw [one_smul]
    rfl
  have hv (x : I) :
      v (J.toCotangent ⟨algebraMap A B x, Ideal.mem_map_of_mem _ x.2⟩) =
        (1 : D) ⊗ₜ[C] I.toCotangent x := by
    have hx : η.symm (J.toCotangent ⟨algebraMap A B x, Ideal.mem_map_of_mem _ x.2⟩) =
        1 ⊗ₜ[A] I.toCotangent x := by
      apply η.injective
      rw [η.apply_symm_apply, hη, one_smul]
    change t (η.symm (J.toCotangent ⟨algebraMap A B x, Ideal.mem_map_of_mem _ x.2⟩)) = _
    rw [hx]
    change (1 : B) • ((1 : D) ⊗ₜ[C] I.toCotangent x : N) = _
    exact one_smul B ((1 : D) ⊗ₜ[C] I.toCotangent x : N)
  have huv (z : J.Cotangent) : u (v z) = z := by
    obtain ⟨z, rfl⟩ := η.surjective z
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul b m =>
      obtain ⟨x, rfl⟩ := I.toCotangent_surjective m
      rw [hη, ← IsScalarTower.algebraMap_smul D]
      simp only [map_smul, hv, hu]
  have hvu (z : N) : v (u z) = z := by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul d m =>
      obtain ⟨x, rfl⟩ := I.toCotangent_surjective m
      have hd : d ⊗ₜ[C] I.toCotangent x =
          d • ((1 : D) ⊗ₜ[C] I.toCotangent x : N) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hd, map_smul, map_smul, hu, hv]
  let ξ : N ≃ₗ[D] J.Cotangent :=
    { u with invFun := v, left_inv := hvu, right_inv := huv }
  let π : SymmetricAlgebra D N ≃ₐ[D] SymmetricAlgebra D J.Cotangent :=
    SymmetricAlgebra.mapEquiv D ξ
  let β : D ⊗[C] SymmetricAlgebra C I.Cotangent ≃ₐ[D] SymmetricAlgebra D N :=
    (SymmetricAlgebra.scalarTensorBialgEquiv (k := C) (K := D) (M := I.Cotangent)).toAlgEquiv
  let σ : SymmetricAlgebra D J.Cotangent ≃ₐ[D] D ⊗[C] SymmetricAlgebra C I.Cotangent :=
    π.symm.trans β.symm
  have hπ (z : J.Cotangent) :
      π.symm (SymmetricAlgebra.ι D J.Cotangent z) =
        SymmetricAlgebra.ι D N (ξ.symm z) := by
    apply π.injective
    rw [π.apply_symm_apply, SymmetricAlgebra.mapEquiv_ι]
    exact congrArg (SymmetricAlgebra.ι D J.Cotangent) (ξ.apply_symm_apply z).symm
  have hσ (x : I) : σ (SymmetricAlgebra.ι D J.Cotangent
      (J.toCotangent ⟨algebraMap A B x, Ideal.mem_map_of_mem _ x.2⟩)) =
        1 ⊗ₜ[C] SymmetricAlgebra.ι C I.Cotangent (I.toCotangent x) := by
    change β.symm (π.symm (SymmetricAlgebra.ι D J.Cotangent
      (J.toCotangent ⟨algebraMap A B x, Ideal.mem_map_of_mem _ x.2⟩))) = _
    rw [hπ]
    change β.symm (SymmetricAlgebra.ι D N
      (v (J.toCotangent ⟨algebraMap A B x, Ideal.mem_map_of_mem _ x.2⟩))) = _
    rw [hv]
    exact SymmetricAlgebra.scalarTensorBialgEquiv_symm_ι_tmul (k := C) (K := D) 1 (I.toCotangent x)
  let ρ : B ⊗[A] reesAlgebra I ≃ₐ[B] reesAlgebra (I.map (algebraMap A B)) :=
    reesAlgebra.baseChangeEquiv I B
  have hρ : ∀ (n : ℕ) (x : A) (hx : x ∈ I ^ n),
      (ρ (1 ⊗ₜ[A] ⟨monomial n x, reesAlgebra.monomial_mem.2 hx⟩) : B[X]) =
        monomial n (algebraMap A B x) := by
    intro n x hx
    simp [ρ]
  let ε : D ⊗[C] SymmetricAlgebra C I.Cotangent ≃ₐ[D] D ⊗[C] (C ⊗[A] reesAlgebra I) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : D ≃ₐ[D] D) e
  let τ : D ⊗[C] (C ⊗[A] reesAlgebra I) ≃ₐ[D] D ⊗[B] reesAlgebra J :=
    (Algebra.TensorProduct.cancelBaseChange A C D D (reesAlgebra I)).trans
      ((Algebra.TensorProduct.cancelBaseChange A B D D (reesAlgebra I)).symm.trans
        (Algebra.TensorProduct.congr (AlgEquiv.refl : D ≃ₐ[D] D) ρ))
  let φ : SymmetricAlgebra D J.Cotangent ≃ₐ[D] D ⊗[B] reesAlgebra J :=
    σ.trans (ε.trans τ)
  let r : J →ₗ[B] D ⊗[B] reesAlgebra J :=
    { toFun := fun x => 1 ⊗ₜ[B]
        (⟨monomial 1 (x : B), reesAlgebra.monomial_mem.2 (by simp)⟩ : reesAlgebra J)
      map_add' := fun x y => by
        rw [← TensorProduct.tmul_add]; congr 1; ext1; simp
      map_smul' := fun b x => by
        rw [RingHom.id_apply, ← TensorProduct.tmul_smul]; congr 1; ext1
        simp [Polynomial.smul_monomial] }
  let φLin : SymmetricAlgebra D J.Cotangent →ₗ[D] D ⊗[B] reesAlgebra J :=
    { toFun := φ
      map_add' := map_add φ
      map_smul' := map_smul φ }
  let l : J →ₗ[B] D ⊗[B] reesAlgebra J :=
    φLin.restrictScalars B ∘ₗ
      (SymmetricAlgebra.ι D J.Cotangent).restrictScalars B ∘ₗ J.toCotangent
  have hgen (x : I) : l ⟨algebraMap A B x, Ideal.mem_map_of_mem _ x.2⟩ =
      r ⟨algebraMap A B x, Ideal.mem_map_of_mem _ x.2⟩ := by
    have hr : ρ (1 ⊗ₜ[A]
        (⟨monomial 1 (x : A), reesAlgebra.monomial_mem.2 (by simp)⟩ : reesAlgebra I)) =
        (⟨monomial 1 (algebraMap A B x), reesAlgebra.monomial_mem.2
          (by simpa using Ideal.mem_map_of_mem (algebraMap A B) x.2)⟩ : reesAlgebra J) := by
      apply Subtype.ext
      exact hρ 1 x (by simp)
    change τ (ε (σ (SymmetricAlgebra.ι D J.Cotangent
      (J.toCotangent ⟨algebraMap A B x, Ideal.mem_map_of_mem _ x.2⟩)))) = _
    rw [hσ x]
    change τ (1 ⊗ₜ[C] e (SymmetricAlgebra.ι C I.Cotangent (I.toCotangent x))) = _
    rw [he x]
    dsimp only [τ, AlgEquiv.trans_apply]
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul,
      Algebra.TensorProduct.cancelBaseChange_symm_tmul]
    change 1 ⊗ₜ[B] ρ (1 ⊗ₜ[A]
      (⟨monomial 1 (x : A), reesAlgebra.monomial_mem.2 (by simp)⟩ : reesAlgebra I)) = _
    rw [hr]
    rfl
  have hlr : l = r := by
    ext x
    refine Submodule.span_induction
      (p := fun y hy => l ⟨y, hy⟩ = r ⟨y, hy⟩) ?_ ?_ ?_ ?_ x.2
    · rintro y ⟨a, ha, rfl⟩
      exact hgen ⟨a, ha⟩
    · exact map_zero l |>.trans (map_zero r).symm
    · intro x y hx hy hxl hyl
      change l (⟨x, hx⟩ + ⟨y, hy⟩) = r (⟨x, hx⟩ + ⟨y, hy⟩)
      rw [map_add, map_add, hxl, hyl]
    · intro b y hy hyl
      change l (b • ⟨y, hy⟩) = r (b • ⟨y, hy⟩)
      rw [map_smul, map_smul, hyl]
  refine ⟨φ, ?_⟩
  intro x
  exact DFunLike.congr_fun hlr x


set_option maxHeartbeats 400000 in
/-- For an ideal in an arbitrary commutative ring, the canonical conormal comparison property
can be checked on any family of principal opens whose defining elements generate the unit
ideal. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.conormal_comparison_local.principal_open_locality.principal_open_cover_locality"]
theorem HodgeAtoms.conormal_comparison_iso_of_principal_cover_localizations
    {A : Type*} [CommRing A] (I : Ideal A) (S : Set A)
    (hS : Ideal.span S = ⊤)
    (hlocal : ∀ f : S, HodgeAtoms.ConormalComparisonIso
      (I.map (algebraMap A (Localization.Away (f : A))))) :
    HodgeAtoms.ConormalComparisonIso I := by
  classical
  let C := A ⧸ I
  let M := SymmetricAlgebra C I.Cotangent
  let N := C ⊗[A] reesAlgebra I
  let r : I →ₗ[A] N :=
    { toFun := fun x => 1 ⊗ₜ[A]
        (⟨monomial 1 (x : A), reesAlgebra.monomial_mem.2 (by simp)⟩ : reesAlgebra I)
      map_add' := fun x y => by
        rw [← TensorProduct.tmul_add]; congr 1; ext1; simp
      map_smul' := fun a x => by
        rw [RingHom.id_apply, ← TensorProduct.tmul_smul]; congr 1; ext1
        simp [Polynomial.smul_monomial] }
  have hker : I • (⊤ : Submodule A I) ≤ LinearMap.ker r := by
    refine Submodule.smul_le.2 fun a ha x hx => ?_
    rw [LinearMap.mem_ker, map_smul]
    change a • ((1 : C) ⊗ₜ[A]
      (⟨monomial 1 (x : A), reesAlgebra.monomial_mem.2 (by simp)⟩ : reesAlgebra I)) = 0
    rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.2 ha,
      TensorProduct.zero_tmul]
  let gA : I.Cotangent →ₗ[A] N := Submodule.liftQ _ r hker
  let g : I.Cotangent →ₗ[C] N :=
    LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective gA
  let c : M →ₐ[C] N := SymmetricAlgebra.lift g
  have hc (x : I) : c (SymmetricAlgebra.ι C I.Cotangent (I.toCotangent x)) =
      1 ⊗ₜ[A]
        (⟨monomial 1 (x : A), reesAlgebra.monomial_mem.2 (by simp)⟩ : reesAlgebra I) := by
    rw [SymmetricAlgebra.lift_ι_apply]
    rfl
  let cA : M →ₗ[A] N :=
    { toFun := c
      map_add' := fun x y => c.map_add x y
      map_smul' := fun a x => by
        rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul C a x,
          ← IsScalarTower.algebraMap_smul C a (c x)]
        exact map_smul c (algebraMap A C a) x }
  have hbij : Function.Bijective c := by
    change Function.Bijective cA
    apply bijective_of_localized_span S hS cA
    intro f
    let B := Localization.Away (f : A)
    let J : Ideal B := I.map (algebraMap A B)
    let D := B ⧸ J
    obtain ⟨e, he⟩ := hlocal f
    obtain ⟨σ, hσ, τ, hτ⟩ := HodgeAtoms.conormal_flat_base_change_equivalences (B := B) I
    let θ : D ⊗[C] M ≃ₐ[D] D ⊗[C] N := σ.symm.trans (e.trans τ.symm)
    have hθgen (x : I) : θ (1 ⊗ₜ[C] SymmetricAlgebra.ι C I.Cotangent
        (I.toCotangent x)) = 1 ⊗ₜ[C] c (SymmetricAlgebra.ι C I.Cotangent
          (I.toCotangent x)) := by
      apply τ.injective
      change τ (τ.symm (e (σ.symm (1 ⊗ₜ[C] SymmetricAlgebra.ι C I.Cotangent
        (I.toCotangent x))))) = _
      rw [τ.apply_symm_apply, ← hσ x, σ.symm_apply_apply, he, hc, hτ]
    let θAlg : D ⊗[C] M →ₐ[C] D ⊗[C] N :=
      { toFun := θ
        map_one' := map_one θ
        map_mul' := map_mul θ
        map_zero' := map_zero θ
        map_add' := map_add θ
        commutes' := fun r => by
          change θ (algebraMap C (D ⊗[C] M) r) = algebraMap C (D ⊗[C] N) r
          rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply]
          have h1 : (algebraMap C D r ⊗ₜ[C] (1 : M)) = algebraMap C D r • (1 : D ⊗[C] M) := by
            change algebraMap C D r ⊗ₜ[C] (1 : M) = (algebraMap C D r • (1 : D)) ⊗ₜ[C] (1 : M)
            rw [smul_eq_mul, mul_one]
          have h2 : (algebraMap C D r ⊗ₜ[C] (1 : N)) = algebraMap C D r • (1 : D ⊗[C] N) := by
            change algebraMap C D r ⊗ₜ[C] (1 : N) = (algebraMap C D r • (1 : D)) ⊗ₜ[C] (1 : N)
            rw [smul_eq_mul, mul_one]
          rw [h1, h2, map_smul, map_one] }
    let a : M →ₐ[C] D ⊗[C] N := θAlg.comp Algebra.TensorProduct.includeRight
    let b : M →ₐ[C] D ⊗[C] N := Algebra.TensorProduct.includeRight.comp c
    have hab : a = b := by
      apply SymmetricAlgebra.algHom_ext (R := C) (M := I.Cotangent)
        (A := D ⊗[C] N) (F := a) (G := b)
      apply LinearMap.ext
      intro z
      obtain ⟨x, rfl⟩ := I.toCotangent_surjective z
      exact hθgen x
    have hθ (z : M) : θ (1 ⊗ₜ[C] z) = 1 ⊗ₜ[C] c z :=
      DFunLike.congr_fun hab z
    let : IsScalarTower A C (D ⊗[C] M) :=
      IsScalarTower.of_algebraMap_smul (fun (a : A) (z : D ⊗[C] M) => by
        rw [← IsScalarTower.algebraMap_smul D a z,
          IsScalarTower.algebraMap_apply A C D, IsScalarTower.algebraMap_smul D])
    let : IsScalarTower A C (D ⊗[C] N) :=
      IsScalarTower.of_algebraMap_smul (fun (a : A) (z : D ⊗[C] N) => by
        rw [← IsScalarTower.algebraMap_smul D a z,
          IsScalarTower.algebraMap_apply A C D, IsScalarTower.algebraMap_smul D])
    let m : M →ₗ[A] D ⊗[C] M := (TensorProduct.mk C D M 1).restrictScalars A
    let n : N →ₗ[A] D ⊗[C] N := (TensorProduct.mk C D N 1).restrictScalars A
    let hm : IsLocalizedModule (.powers (f : A)) m :=
      IsLocalizedModule.restrictScalars (.powers (f : A)) (TensorProduct.mk C D M 1)
    let hn : IsLocalizedModule (.powers (f : A)) n :=
      IsLocalizedModule.restrictScalars (.powers (f : A)) (TensorProduct.mk C D N 1)
    let μ : LocalizedModule (.powers (f : A)) M ≃ₗ[A] D ⊗[C] M :=
      IsLocalizedModule.linearEquiv (.powers (f : A)) (LocalizedModule.mkLinearMap _ M) m
    let ν : LocalizedModule (.powers (f : A)) N ≃ₗ[A] D ⊗[C] N :=
      IsLocalizedModule.linearEquiv (.powers (f : A)) (LocalizedModule.mkLinearMap _ N) n
    have hmap_pt (x : LocalizedModule (.powers (f : A)) M) :
        ν (LocalizedModule.map (.powers (f : A)) cA x) =
          θ (μ x) := by
      induction x using LocalizedModule.induction_on with
      | h z s =>
        obtain ⟨u, hu⟩ := hn.map_units s
        have hinj : Function.Injective (fun w : D ⊗[C] N => s.1 • w) := fun a b hab => by
          have h1 : u.inv (u.val a) = a := LinearMap.congr_fun u.inv_val a
          have h2 : u.inv (u.val b) = b := LinearMap.congr_fun u.inv_val b
          rw [hu] at h1 h2
          exact h1.symm.trans ((congrArg u.inv hab).trans h2)
        apply hinj
        change s.1 • ν (LocalizedModule.map (.powers (f : A)) cA
            (LocalizedModule.mk z s)) = s.1 • θ (μ (LocalizedModule.mk z s))
        have hsmul_mk : s.1 • LocalizedModule.mk z s = LocalizedModule.mkLinearMap (.powers (f : A)) M z := by
          rw [LocalizedModule.smul'_mk, LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_eq]
          exact ⟨1, by simp; rfl⟩
        have hsmul_mkN : LocalizedModule.mk (s.1 • cA z) s = LocalizedModule.mkLinearMap (.powers (f : A)) N (cA z) := by
          rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_eq]
          exact ⟨1, by simp; rfl⟩
        have hsmul_θ (w : D ⊗[C] M) : s.1 • θ w = θ (s.1 • w) := by
          rw [← IsScalarTower.algebraMap_smul D s.1 w,
            ← IsScalarTower.algebraMap_smul D s.1 (θ w)]
          exact (θ.map_smul' (algebraMap A D s.1) w).symm
        rw [LocalizedModule.map_mk, ← map_smul ν, LocalizedModule.smul'_mk, hsmul_mkN,
          hsmul_θ, ← map_smul μ, hsmul_mk,
          IsLocalizedModule.linearEquiv_apply, IsLocalizedModule.linearEquiv_apply]
        exact (hθ z).symm
    constructor
    · intro x y hxy
      apply μ.injective
      apply θ.injective
      exact (hmap_pt x).symm.trans ((congrArg ν hxy).trans (hmap_pt y))
    · intro y
      obtain ⟨x, hx⟩ := (θ.bijective.comp μ.bijective).surjective (ν y)
      refine ⟨x, ν.injective ?_⟩
      exact (hmap_pt x).trans hx
  refine ⟨{ toEquiv := Equiv.ofBijective c hbij
            map_mul' := map_mul c
            map_add' := map_add c
            map_smul' := fun r x => by
              change c (r • x) = r • c x
              exact map_smul c r x }, ?_⟩
  exact hc


/-- The canonical conormal comparison property is preserved by flat base change. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.conormal_comparison_local.neighborhood_principal_cover.flat_base_change"]
theorem HodgeAtoms.conormal_comparison_iso_flat_base_change
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] (I : Ideal A) (hI : HodgeAtoms.ConormalComparisonIso I) :
    HodgeAtoms.ConormalComparisonIso (I.map (algebraMap A B)) := by
  classical
  let J := I.map (algebraMap A B)
  let C := A ⧸ I
  let D := B ⧸ J
  obtain ⟨e, he⟩ := hI
  obtain ⟨σ, hσ, τ, hτ⟩ := HodgeAtoms.conormal_flat_base_change_equivalences (B := B) I
  let ε : D ⊗[C] SymmetricAlgebra C I.Cotangent ≃ₐ[D]
      D ⊗[C] (C ⊗[A] reesAlgebra I) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : D ≃ₐ[D] D) e
  let φ : SymmetricAlgebra D J.Cotangent ≃ₐ[D] D ⊗[B] reesAlgebra J :=
    σ.trans (ε.trans τ)
  let r : J →ₗ[B] D ⊗[B] reesAlgebra J :=
    { toFun := fun x => 1 ⊗ₜ[B]
        (⟨monomial 1 (x : B), reesAlgebra.monomial_mem.2 (by simp)⟩ : reesAlgebra J)
      map_add' := fun x y => by
        rw [← TensorProduct.tmul_add]; congr 1; ext1; simp
      map_smul' := fun b x => by
        rw [RingHom.id_apply, ← TensorProduct.tmul_smul]; congr 1; ext1
        simp [Polynomial.smul_monomial] }
  let φLin : SymmetricAlgebra D J.Cotangent →ₗ[D] D ⊗[B] reesAlgebra J :=
    { toFun := φ
      map_add' := map_add φ
      map_smul' := map_smul φ }
  let l : J →ₗ[B] D ⊗[B] reesAlgebra J :=
    φLin.restrictScalars B ∘ₗ
      (SymmetricAlgebra.ι D J.Cotangent).restrictScalars B ∘ₗ J.toCotangent
  have hgen (x : I) : l ⟨algebraMap A B x, Ideal.mem_map_of_mem _ x.2⟩ =
      r ⟨algebraMap A B x, Ideal.mem_map_of_mem _ x.2⟩ := by
    change τ (ε (σ (SymmetricAlgebra.ι D J.Cotangent
      (J.toCotangent ⟨algebraMap A B x, Ideal.mem_map_of_mem _ x.2⟩)))) = _
    rw [hσ x]
    change τ (1 ⊗ₜ[C] e (SymmetricAlgebra.ι C I.Cotangent (I.toCotangent x))) = _
    rw [he x]
    exact hτ x
  have hlr : l = r := by
    ext x
    refine Submodule.span_induction
      (p := fun y hy => l ⟨y, hy⟩ = r ⟨y, hy⟩) ?_ ?_ ?_ ?_ x.2
    · rintro y ⟨a, ha, rfl⟩
      exact hgen ⟨a, ha⟩
    · exact map_zero l |>.trans (map_zero r).symm
    · intro x y hx hy hxl hyl
      change l (⟨x, hx⟩ + ⟨y, hy⟩) = r (⟨x, hx⟩ + ⟨y, hy⟩)
      rw [map_add, map_add, hxl, hyl]
    · intro b y hy hyl
      change l (b • ⟨y, hy⟩) = r (b • ⟨y, hy⟩)
      rw [map_smul, map_smul, hyl]
  exact ⟨φ, fun x => DFunLike.congr_fun hlr x⟩

/-- A pointwise affine-neighborhood hypothesis for a closed immersion gives a principal-open
cover of any fixed affine open on which the localized kernel ideals have the conormal comparison
property. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.conormal_comparison_local.neighborhood_principal_cover"]
theorem HodgeAtoms.conormal_comparison_iso_neighborhood_principal_cover
    {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (h : ∀ z : Z, ∃ V : X.affineOpens, i z ∈ (V : X.Opens) ∧
      HodgeAtoms.ConormalComparisonIso (i.ker.ideal V))
    (U : X.affineOpens) :
    ∃ S : Set Γ(X, U), Ideal.span S = ⊤ ∧
      ∀ f : S, HodgeAtoms.ConormalComparisonIso
        ((i.ker.ideal U).map
          (algebraMap (Γ(X, U)) (Localization.Away (f : Γ(X, U))))) := by
  classical
  have hbasic (V : X.affineOpens) (f : Γ(X, V))
      (hV : HodgeAtoms.ConormalComparisonIso (i.ker.ideal V)) :
      HodgeAtoms.ConormalComparisonIso (i.ker.ideal (X.affineBasicOpen f)) := by
    let := V.prop.isLocalization_basicOpen f
    let : Module.Flat (Γ(X, V)) (Γ(X, X.basicOpen f)) :=
      IsLocalization.flat _ (Submonoid.powers f)
    have hmap : (i.ker.ideal V).map
        (algebraMap (Γ(X, V)) (Γ(X, X.basicOpen f))) =
        i.ker.ideal (X.affineBasicOpen f) := i.ker.map_ideal_basicOpen V f
    rw [← hmap]
    exact HodgeAtoms.conormal_comparison_iso_flat_base_change
      (A := Γ(X, V)) (B := Γ(X, X.basicOpen f)) (i.ker.ideal V) hV
  have htop (V : X.affineOpens) :
      HodgeAtoms.ConormalComparisonIso (⊤ : Ideal Γ(X, V)) := by
    let φ : SymmetricAlgebra (Γ(X, V) ⧸ (⊤ : Ideal Γ(X, V)))
        (⊤ : Ideal Γ(X, V)).Cotangent →ₐ[Γ(X, V) ⧸ (⊤ : Ideal Γ(X, V))]
        (Γ(X, V) ⧸ (⊤ : Ideal Γ(X, V))) ⊗[Γ(X, V)] reesAlgebra (⊤ : Ideal Γ(X, V)) :=
      SymmetricAlgebra.lift 0
    have hsource : Subsingleton
        (SymmetricAlgebra (Γ(X, V) ⧸ (⊤ : Ideal Γ(X, V)))
          (⊤ : Ideal Γ(X, V)).Cotangent) := Module.subsingleton (Γ(X, V) ⧸ (⊤ : Ideal Γ(X, V))) _
    have htarget : Subsingleton
        ((Γ(X, V) ⧸ (⊤ : Ideal Γ(X, V))) ⊗[Γ(X, V)]
          reesAlgebra (⊤ : Ideal Γ(X, V))) := Module.subsingleton (Γ(X, V) ⧸ (⊤ : Ideal Γ(X, V))) _
    have hφ : Function.Bijective φ :=
      ⟨fun x y _ => hsource.elim x y, fun y => ⟨0, htarget.elim _ _⟩⟩
    exact ⟨AlgEquiv.ofBijective φ hφ, fun x => htarget.elim _ _⟩
  have hsupp : (i.ker.support : Set X) = Set.range i := by
    rw [i.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq]
  have hpoint (x : U.1) : ∃ f : Γ(X, U), (x : X) ∈ X.basicOpen f ∧
      HodgeAtoms.ConormalComparisonIso (i.ker.ideal (X.affineBasicOpen f)) := by
    by_cases hx : (x : X) ∈ Set.range i
    · obtain ⟨z, hz⟩ := hx
      obtain ⟨V, hzV, hV⟩ := h z
      have hxV : (x : X) ∈ V.1 := hz ▸ hzV
      obtain ⟨f, g, hfg, hxf⟩ :=
        exists_basicOpen_le_affine_inter U.prop V.prop x ⟨x.prop, hxV⟩
      refine ⟨f, hxf, ?_⟩
      have heq : X.affineBasicOpen f = X.affineBasicOpen g := Subtype.ext hfg
      rw [heq]
      exact hbasic V g hV
    · let V : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
      obtain ⟨f, hfV, hxf⟩ := U.prop.exists_basicOpen_le (⟨x, hx⟩ : V) x.prop
      let W := X.affineBasicOpen f
      have hW : i.ker.ideal W = ⊤ := by
        apply PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp
        have himage : W.prop.fromSpec '' PrimeSpectrum.zeroLocus
            (i.ker.ideal W : Set Γ(X, W)) = ∅ := by
          rw [W.prop.fromSpec_image_zeroLocus, ← i.ker.coe_support_inter, hsupp]
          apply Set.eq_empty_of_forall_notMem
          rintro y ⟨hy, hyW⟩
          exact hfV hyW hy
        exact Set.image_eq_empty.mp himage
      refine ⟨f, hxf, ?_⟩
      change HodgeAtoms.ConormalComparisonIso (i.ker.ideal W)
      rw [hW]
      exact htop W
  choose f hf hproperty using hpoint
  have hspan : Ideal.span (Set.range f) = ⊤ := by
    rw [← U.prop.self_le_iSup_basicOpen_iff]
    intro x hx
    rw [iSup_range', TopologicalSpace.Opens.mem_iSup]
    exact ⟨⟨x, hx⟩, hf ⟨x, hx⟩⟩
  obtain ⟨t, ht, htspan⟩ := (Ideal.span_eq_top_iff_finite _).mp hspan
  refine ⟨(t : Set Γ(X, U)), htspan, ?_⟩
  intro a
  obtain ⟨x, hx⟩ := ht a.prop
  have ha : HodgeAtoms.ConormalComparisonIso (i.ker.ideal (X.affineBasicOpen a.val)) := by
    rw [← hx]
    exact hproperty x
  let : Algebra (Γ(X, U)) (Γ(X, X.affineBasicOpen a.val)) :=
    (X.presheaf.map (homOfLE (X.affineBasicOpen_le a.val)).op).hom.toAlgebra
  let : IsLocalization.Away a.val (Γ(X, X.affineBasicOpen a.val)) :=
    U.prop.isLocalization_of_eq_basicOpen a.val (homOfLE (X.affineBasicOpen_le a.val)) rfl
  let e : Localization.Away a.val ≃ₐ[Γ(X, U)] Γ(X, X.affineBasicOpen a.val) :=
    IsLocalization.algEquiv (Submonoid.powers a.val) _ _
  let : Algebra (Γ(X, X.affineBasicOpen a.val)) (Localization.Away a.val) := e.symm.toRingHom.toAlgebra
  let : Module.Flat (Γ(X, X.affineBasicOpen a.val)) (Localization.Away a.val) :=
    Module.Flat.of_linearEquiv
      (LinearEquiv.ofBijective (Algebra.linearMap (Γ(X, X.affineBasicOpen a.val)) (Localization.Away a.val))
        e.symm.bijective).symm
  have hmap : (i.ker.ideal (X.affineBasicOpen a.val)).map e.symm.toRingHom =
      (i.ker.ideal U).map (algebraMap (Γ(X, U)) (Localization.Away a.val)) := by
    have hideal : (i.ker.ideal U).map
        (algebraMap (Γ(X, U)) (Γ(X, X.affineBasicOpen a.val))) =
        i.ker.ideal (X.affineBasicOpen a.val) := i.ker.map_ideal_basicOpen U a.val
    rw [← hideal, Ideal.map_map]
    congr 1
    ext r
    exact e.symm.commutes r
  rw [← hmap]
  exact HodgeAtoms.conormal_comparison_iso_flat_base_change
    (A := Γ(X, X.affineBasicOpen a.val)) (B := Localization.Away a.val)
    (i.ker.ideal (X.affineBasicOpen a.val)) ha



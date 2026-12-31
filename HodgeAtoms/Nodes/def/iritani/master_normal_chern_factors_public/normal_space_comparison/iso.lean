module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.fibre
import TauCeti.AlgebraicGeometry.Modules.Pullback.ResidueField

public noncomputable section

open AlgebraicGeometry CategoryTheory Topology
open scoped AlgebraicGeometry Manifold ContDiff Topology TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

/-- Sections of isomorphic sheaves of modules are linearly equivalent, via the
isomorphism's application to sections. -/
noncomputable def sectionsEquivOfIso {X : Scheme} {F G : X.Modules} (e : F ≅ G)
    (U : X.Opens) : Γ(F, U) ≃ₗ[Γ(X, U)] Γ(G, U) :=
  LinearEquiv.ofBijective (e.hom.appₗ U) (by
    constructor
    · intro s t hst
      have h1 : ∀ s : Γ(F, U), e.inv.appₗ U (e.hom.appₗ U s) = s := by
        intro s
        have hcomp := congrFun (congrArg DFunLike.coe
          (Scheme.Modules.Hom.appₗ_comp e.hom e.inv U)) s
        rw [Iso.hom_inv_id, Scheme.Modules.Hom.appₗ_id] at hcomp
        exact hcomp.symm
      calc s = e.inv.appₗ U (e.hom.appₗ U s) := (h1 s).symm
        _ = e.inv.appₗ U (e.hom.appₗ U t) := by rw [hst]
        _ = t := h1 t
    · intro t
      refine ⟨e.inv.appₗ U t, ?_⟩
      have hcomp := congrFun (congrArg DFunLike.coe
        (Scheme.Modules.Hom.appₗ_comp e.inv e.hom U)) t
      rw [Iso.inv_hom_id, Scheme.Modules.Hom.appₗ_id] at hcomp
      exact hcomp.symm)

theorem sectionsEquivOfIso_apply {X : Scheme} {F G : X.Modules} (e : F ≅ G)
    (U : X.Opens) (s : Γ(F, U)) :
    sectionsEquivOfIso e U s = e.hom.app U s := by
  simp only [sectionsEquivOfIso]
  exact (LinearEquiv.ofBijective_apply (e.hom.appₗ U) _).trans
    (Scheme.Modules.Hom.appₗ_apply e.hom U s)

/-- The stalk homomorphism at a complex point, as an algebra homomorphism over the
local ring itself. -/
noncomputable def stalkHomAlgHom {Y : Over (Spec (CommRingCat.of ℂ))} (w : ComplexPoint Y) :
    letI : Algebra (Y.left.presheaf.stalk w.underlying) ℂ := w.stalkHom.hom.toAlgebra
    (Y.left.presheaf.stalk w.underlying) →ₐ[Y.left.presheaf.stalk w.underlying] ℂ :=
  letI : Algebra (Y.left.presheaf.stalk w.underlying) ℂ := w.stalkHom.hom.toAlgebra
  { toRingHom := w.stalkHom.hom, commutes' := fun o => rfl }

theorem stalkHom_surjective {Y : Over (Spec (CommRingCat.of ℂ))} (w : ComplexPoint Y) :
    Function.Surjective (stalkHomAlgHom w) := by
  intro c
  refine ⟨@algebraMap ℂ (Y.left.presheaf.stalk w.underlying) _ _
    (Y.hom.stalkAlgebra w.underlying) c, ?_⟩
  show w.stalkHom.hom (@algebraMap ℂ (Y.left.presheaf.stalk w.underlying) _ _
    (Y.hom.stalkAlgebra w.underlying) c) = c
  rw [← germ_algebraMap w ⊤ trivial c, ← evaluate_of_mem ⊤ _ w trivial]
  exact evaluate_overSpecAlgebraMap ⊤ c w trivial

theorem stalkHom_ker {Y : Over (Spec (CommRingCat.of ℂ))} (w : ComplexPoint Y) :
    RingHom.ker w.stalkHom.hom =
      IsLocalRing.maximalIdeal (Y.left.presheaf.stalk w.underlying) := by
  ext x
  simp only [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal]
  constructor
  · intro hx hu
    have hunit : IsUnit (w.stalkHom.hom x) := (isUnit_map_iff w.stalkHom.hom x).mpr hu
    rw [hx] at hunit
    exact not_isUnit_zero hunit
  · intro hx
    by_contra hne
    exact hx ((isUnit_map_iff w.stalkHom.hom x).mp (isUnit_iff_ne_zero.mpr hne))

/-- The residue field at a complex point, identified with `ℂ` as an algebra over the
local ring, via the stalk homomorphism. -/
noncomputable def residueFieldAlgEquivComplex {Y : Over (Spec (CommRingCat.of ℂ))}
    (w : ComplexPoint Y) :
    letI : Algebra (Y.left.presheaf.stalk w.underlying) ℂ := w.stalkHom.hom.toAlgebra
    (Y.left.presheaf.stalk w.underlying ⧸
      IsLocalRing.maximalIdeal (Y.left.presheaf.stalk w.underlying))
      ≃ₐ[Y.left.presheaf.stalk w.underlying] ℂ :=
  letI : Algebra (Y.left.presheaf.stalk w.underlying) ℂ := w.stalkHom.hom.toAlgebra
  (Ideal.quotientEquivAlgOfEq (Y.left.presheaf.stalk w.underlying) (stalkHom_ker w).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := stalkHomAlgHom w) (stalkHom_surjective w))

theorem residueFieldAlgEquivComplex_apply_mk {Y : Over (Spec (CommRingCat.of ℂ))}
    (w : ComplexPoint Y) (o : Y.left.presheaf.stalk w.underlying) :
    residueFieldAlgEquivComplex w (Ideal.Quotient.mk _ o) = w.stalkHom.hom o := by
  letI : Algebra (Y.left.presheaf.stalk w.underlying) ℂ := w.stalkHom.hom.toAlgebra
  simp only [residueFieldAlgEquivComplex]
  exact (congrArg _ (Ideal.quotientEquivAlgOfEq_mk
    (Y.left.presheaf.stalk w.underlying) (stalkHom_ker w).symm o)).trans
    (Ideal.quotientKerAlgEquivOfSurjective_mk (stalkHom_surjective w) o)


/-- Scalar action of the residue field on sections over `Spec κ(w)`, restricted along
`ΓSpecIso.inv`. -/
instance smulResidueSections {Y : Over (Spec (CommRingCat.of ℂ))}
    (w : ComplexPoint Y)
    (M : (Spec (CommRingCat.of (Y.left.residueField w.underlying))).Modules) :
    SMul (Y.left.residueField w.underlying) Γ(M, ⊤) :=
  SMul.comp Γ(M, ⊤)
    ⇑(Scheme.ΓSpecIso (CommRingCat.of (Y.left.residueField w.underlying))).inv.hom

/-- Scalar tower for sections over `Spec κ(w)` restricted along `ΓSpecIso.inv`. -/
instance isScalarTowerResidueSections {Y : Over (Spec (CommRingCat.of ℂ))}
    (w : ComplexPoint Y)
    (M : (Spec (CommRingCat.of (Y.left.residueField w.underlying))).Modules) :
    IsScalarTower (Y.left.residueField w.underlying)
      Γ(Spec (CommRingCat.of (Y.left.residueField w.underlying)), ⊤) Γ(M, ⊤) :=
  ⟨fun r s m => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩

/-- Commuting scalars for sections over `Spec κ(w)` restricted along `ΓSpecIso.inv`. -/
instance smulCommClassResidueSections {Y : Over (Spec (CommRingCat.of ℂ))}
    (w : ComplexPoint Y)
    (M : (Spec (CommRingCat.of (Y.left.residueField w.underlying))).Modules) :
    SMulCommClass (Y.left.residueField w.underlying)
      Γ(Spec (CommRingCat.of (Y.left.residueField w.underlying)), ⊤) Γ(M, ⊤) :=
  ⟨fun r s m => by
    show (Scheme.ΓSpecIso (CommRingCat.of (Y.left.residueField w.underlying))).inv.hom r •
        (s • m) =
      s • ((Scheme.ΓSpecIso (CommRingCat.of (Y.left.residueField w.underlying))).inv.hom r • m)
    rw [← mul_smul, ← mul_smul, mul_comm]⟩


/-- Tensoring with `S` over `R`, for a ring isomorphism `e : R ≃+* S` that is the
algebra map, recovers `M` as an `S`-module. -/
noncomputable def tensorRingEquivEquiv {R S M : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Algebra R S] [Module R M] [Module S M]
    [IsScalarTower R S M] [SMulCommClass R S M]
    (e : R ≃+* S) (he : ∀ r, e r = algebraMap R S r) :
    (S ⊗[R] M) ≃ₗ[S] M :=
  LinearEquiv.ofLinear
    { toFun := TensorProduct.lift
        { toFun := fun s => s • (LinearMap.id : M →ₗ[R] M),
          map_add' := fun s1 s2 => by
            ext m
            exact add_smul s1 s2 m,
          map_smul' := fun r s => by
            ext m
            exact smul_assoc r s m },
      map_add' := fun x y => map_add _ _ _,
      map_smul' := by
        intro s x
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul t m =>
          haveI : TensorProduct.CompatibleSMul R S S M :=
            ⟨fun r m n => by
              calc (r • m) ⊗ₜ[R] n = ((e.symm r) • m) ⊗ₜ[R] n := by
                    congr 1
                    show r * m = (e.symm r) • m
                    rw [Algebra.smul_def, ← he, RingEquiv.apply_symm_apply]
                _ = (e.symm r) • (m ⊗ₜ[R] n) := rfl
                _ = m ⊗ₜ[R] ((e.symm r) • n) := (TensorProduct.tmul_smul (e.symm r) m n).symm
                _ = m ⊗ₜ[R] (r • n) := by
                    congr 1
                    show (e.symm r) • n = r • n
                    conv_rhs => rw [← RingEquiv.apply_symm_apply e r, he]
                    exact (IsScalarTower.algebraMap_smul S (e.symm r) n).symm⟩
          rw [← TensorProduct.tmul_smul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
          show t • (s • m) = s • (t • m)
          exact smul_comm t s m
        | add x y hx hy => simp [map_add, smul_add, hx, hy] }
    { toFun := fun m => (1 : S) ⊗ₜ[R] m,
      map_add' := fun m1 m2 => by rw [TensorProduct.tmul_add],
      map_smul' := by
        intro s m
        haveI : TensorProduct.CompatibleSMul R S S M :=
          ⟨fun r m n => by
            calc (r • m) ⊗ₜ[R] n = ((e.symm r) • m) ⊗ₜ[R] n := by
                  congr 1
                  show r * m = (e.symm r) • m
                  rw [Algebra.smul_def, ← he, RingEquiv.apply_symm_apply]
              _ = (e.symm r) • (m ⊗ₜ[R] n) := rfl
              _ = m ⊗ₜ[R] ((e.symm r) • n) := (TensorProduct.tmul_smul (e.symm r) m n).symm
              _ = m ⊗ₜ[R] (r • n) := by
                  congr 1
                  show (e.symm r) • n = r • n
                  conv_rhs => rw [← RingEquiv.apply_symm_apply e r, he]
                  exact (IsScalarTower.algebraMap_smul S (e.symm r) n).symm⟩
        show (1 : S) ⊗ₜ[R] (s • m) = s • ((1 : S) ⊗ₜ[R] m)
        rw [TensorProduct.tmul_smul] }
    (by
      ext m
      simp [TensorProduct.lift.tmul])
    (by
      ext m
      simp [TensorProduct.lift.tmul, map_one])

/-- Tensoring with `K` over `R` and then identifying `K` with `ℂ` over `R` gives the
tensor product with `ℂ`; this commutes with the scalar action of a ring `A` mapping
to `K` and to `ℂ` compatibly, given a `ℂ`-action on the tensor product compatible
with pure tensors. -/
noncomputable def tensorResidueEquiv {R A K M N : Type*} [CommRing R] [CommRing A] [CommRing K]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    [Algebra R K] [Algebra R ℂ] [Module ℂ (M ⊗[R] ℂ)]
    (φ : A →+* K) (e : K ≃ₐ[R] ℂ) (ψ : A →+* ℂ)
    (hψ : ∀ a, ψ a = e (φ a))
    (f : N ≃ₗ[R] M)
    (hcompat : ∀ (c : ℂ) (m : M) (d : ℂ), c • (m ⊗ₜ[R] d) = m ⊗ₜ[R] (c • d)) :
    letI : Module A (K ⊗[R] N) := Module.compHom _ φ
    letI : Module A (M ⊗[R] ℂ) := Module.compHom _ ψ
    (K ⊗[R] N) ≃ₗ[A] (M ⊗[R] ℂ) := by
  letI : Module A (K ⊗[R] N) := Module.compHom _ φ
  letI : Module A (M ⊗[R] ℂ) := Module.compHom _ ψ
  set eox := (TensorProduct.congr e.toLinearEquiv f).trans (TensorProduct.comm R ℂ M) with heox
  show (K ⊗[R] N) ≃ₗ[A] (M ⊗[R] ℂ)
  refine ⟨{ toFun := eox, map_add' := eox.map_add', map_smul' := ?_ }, eox.symm,
    fun x => eox.symm_apply_apply x, fun x => eox.apply_symm_apply x⟩
  intro a x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul k n =>
    show eox ((φ a * k) ⊗ₜ[R] n) = ψ a • eox (k ⊗ₜ[R] n)
    calc eox ((φ a * k) ⊗ₜ[R] n)
        = f n ⊗ₜ[R] (e (φ a) * e k) := by simp [heox, map_mul]
      _ = f n ⊗ₜ[R] (ψ a * e k) := by rw [hψ]
      _ = ψ a • eox (k ⊗ₜ[R] n) := by
          show f n ⊗ₜ[R] (ψ a * e k) = ψ a • (f n ⊗ₜ[R] e k)
          rw [hcompat, smul_eq_mul]
  | add x y hx hy => simp [map_add, smul_add, hx, hy]

end HodgeAtoms

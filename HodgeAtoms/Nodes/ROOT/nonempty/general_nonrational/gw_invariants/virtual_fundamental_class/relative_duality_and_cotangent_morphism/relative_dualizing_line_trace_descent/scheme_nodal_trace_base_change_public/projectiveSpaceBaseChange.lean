module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BaseChange
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear
public import StacksFrontier.LinearAlgebra.SymmetricPower.BaseChangeOfEquiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback)

open scoped MonoidalCategory TensorProduct

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

/-- Projective space and its twisting sheaves commute with a change of the base ring. -/
theorem exists_projectiveSpace_baseChange {R M R' M' ι : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [CommRing R'] [AddCommGroup M'] [Module R' M'] (b : Module.Basis ι R M)
    (b' : Module.Basis ι R' M') (φ : R →+* R') :
    ∃ (ψ : homogeneousSubmodule R M →+*ᵍ homogeneousSubmodule R' M')
      (hψ : HomogeneousIdeal.irrelevant (homogeneousSubmodule R' M') ≤
        HomogeneousIdeal.map ψ (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M))),
      (∀ j, ψ (SymmetricAlgebra.ι R M (b j)) = SymmetricAlgebra.ι R' M' (b' j)) ∧
      (∀ x : R, ψ (algebraMap R _ x) = algebraMap R' _ (φ x)) ∧
      IsPullback (Proj.map ψ hψ) (projToSpec R' M') (projToSpec R M)
        (Spec.map (CommRingCat.ofHom φ)) ∧
      ∀ n : ℤ, IsIso (Proj.pullbackTwistingSheafMap ψ hψ n) := by
  letI := φ.toAlgebra
  letI : Module R M' := Module.restrictScalars R R' M'
  letI : IsScalarTower R R' M' := IsScalarTower.of_algebraMap_smul (A := R') fun _ _ ↦ rfl
  letI : Algebra R (SymmetricAlgebra R' M') := Algebra.compHom (SymmetricAlgebra R' M') φ
  letI instModR'Sym : Module R' (SymmetricAlgebra R' M') := Algebra.toModule (R := R') (A := SymmetricAlgebra R' M')
  letI : SMul R' (SymmetricAlgebra R' M') := instModR'Sym.toDistribMulAction.toDistribSMul.toSMulZeroClass.toSMul
  letI instModRSym : Module R (SymmetricAlgebra R' M') := Module.restrictScalars R R' (SymmetricAlgebra R' M')
  letI : SMul R (SymmetricAlgebra R' M') := instModRSym.toDistribMulAction.toDistribSMul.toSMulZeroClass.toSMul
  letI : IsScalarTower R R' (SymmetricAlgebra R' M') :=
    IsScalarTower.of_algebraMap_smul (A := R') fun r x ↦ by
      rfl
  let l : M →ₗ[R] M' := b.constr R' (fun j ↦ b' j)
  have hl : ∀ j, l (b j) = b' j := fun j ↦ Module.Basis.constr_basis b R' (fun j ↦ b' j) j
  have hbl : IsBaseChange R' l := Module.Basis.isBaseChange_of_map_basis b b' l hl
  let u : M →ₛₗ[φ] M' :=
    { toFun := l
      map_add' := l.map_add
      map_smul' := fun r m ↦ l.map_smul r m }
  let ψr : SymmetricAlgebra R M →+* SymmetricAlgebra R' M' := Stacks.SymmetricAlgebra.mapₛₗ φ u
  have hψmem : ∀ {n : ℕ} {x : SymmetricAlgebra R M},
      x ∈ homogeneousSubmodule R M n → ψr x ∈ homogeneousSubmodule R' M' n :=
    fun hx ↦ Stacks.SymmetricAlgebra.mapₛₗ_mem_symmetricPower φ u _ hx
  let ψ : homogeneousSubmodule R M →+*ᵍ homogeneousSubmodule R' M' := ⟨ψr, hψmem⟩
  have h1 : ∀ j, ψ (SymmetricAlgebra.ι R M (b j)) = SymmetricAlgebra.ι R' M' (b' j) := by
    intro j
    change ψr (SymmetricAlgebra.ι R M (b j)) = SymmetricAlgebra.ι R' M' (b' j)
    rw [show ψr = Stacks.SymmetricAlgebra.mapₛₗ φ u from rfl, Stacks.SymmetricAlgebra.mapₛₗ_ι]
    congr 1
    exact hl j
  have h2 : ∀ x : R, ψ (algebraMap R _ x) = algebraMap R' _ (φ x) := by
    intro x
    change ψr (algebraMap R (SymmetricAlgebra R M) x) = algebraMap R' _ (φ x)
    rw [show ψr = Stacks.SymmetricAlgebra.mapₛₗ φ u from rfl,
      Stacks.SymmetricAlgebra.mapₛₗ_algebraMap]
  have hfR : ∀ r : R, ψ (algebraMap R (SymmetricAlgebra R M) r) =
      algebraMap R (SymmetricAlgebra R' M') r :=
    fun r ↦ Stacks.SymmetricAlgebra.mapₛₗ_algebraMap φ u r
  let alg : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R' M' :=
    { toRingHom := ψ.toRingHom, commutes' := hfR }
  have hφ₀ : ∀ r, φ r = algebraMap R R' r := fun _ ↦ rfl
  have he : ∀ m : M, hbl.equiv (1 ⊗ₜ[R] m) = u m := by
    intro m
    rw [hbl.equiv_tmul 1 m, one_smul R' (l m)]
    rfl
  have hkey : ∀ x : SymmetricAlgebra R M, ψr x =
      Stacks.SymmetricAlgebra.mapₛₗ (RingHom.id R') hbl.equiv.toLinearMap
        ((Stacks.SymmetricAlgebra.symmetricAlgebraBaseChange R R' M).symm (1 ⊗ₜ[R] x)) :=
    fun x ↦ show Stacks.SymmetricAlgebra.mapₛₗ φ u x = _ from
      Stacks.SymmetricAlgebra.mapₛₗ_eq_mapₛₗ_symmetricAlgebraBaseChange_symm
        hφ₀ u hbl.equiv he x
  have hmap : ∀ y, SymmetricAlgebra.map R' hbl.equiv.toLinearMap y =
      Stacks.SymmetricAlgebra.mapₛₗ (RingHom.id R') hbl.equiv.toLinearMap y := by
    intro y
    induction y using SymmetricAlgebra.induction with
    | algebraMap r =>
        rw [AlgHom.map_algebraMap, Stacks.SymmetricAlgebra.mapₛₗ_algebraMap,
          RingHom.id_apply]
    | ι m =>
        rw [SymmetricAlgebra.map_apply_ι, Stacks.SymmetricAlgebra.mapₛₗ_ι]
    | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hfg : ∀ y, Stacks.SymmetricAlgebra.mapₛₗ (RingHom.id R') hbl.equiv.toLinearMap
      (Stacks.SymmetricAlgebra.mapₛₗ (RingHom.id R') hbl.equiv.symm.toLinearMap y) = y :=
    fun y ↦ (Stacks.SymmetricAlgebra.mapₛₗ_eq_comp hbl.equiv.symm.toLinearMap
        hbl.equiv.toLinearMap LinearMap.id (fun _ ↦ rfl)
        (fun m ↦ (hbl.equiv.apply_symm_apply m).symm) y).symm.trans
      (Stacks.SymmetricAlgebra.mapₛₗ_eq_self LinearMap.id (fun _ ↦ rfl) (fun _ ↦ rfl) y)
  have hgf : ∀ y, Stacks.SymmetricAlgebra.mapₛₗ (RingHom.id R') hbl.equiv.symm.toLinearMap
      (Stacks.SymmetricAlgebra.mapₛₗ (RingHom.id R') hbl.equiv.toLinearMap y) = y :=
    fun y ↦ (Stacks.SymmetricAlgebra.mapₛₗ_eq_comp hbl.equiv.toLinearMap
        hbl.equiv.symm.toLinearMap LinearMap.id (fun _ ↦ rfl)
        (fun m ↦ (hbl.equiv.symm_apply_apply m).symm) y).symm.trans
      (Stacks.SymmetricAlgebra.mapₛₗ_eq_self LinearMap.id (fun _ ↦ rfl) (fun _ ↦ rfl) y)
  have hinj : Function.Injective (SymmetricAlgebra.map R' hbl.equiv.toLinearMap) := by
    intro a b hab
    rw [hmap a, hmap b] at hab
    calc a = Stacks.SymmetricAlgebra.mapₛₗ (RingHom.id R') hbl.equiv.symm.toLinearMap
              (Stacks.SymmetricAlgebra.mapₛₗ (RingHom.id R') hbl.equiv.toLinearMap a) :=
          (hgf a).symm
      _ = Stacks.SymmetricAlgebra.mapₛₗ (RingHom.id R') hbl.equiv.symm.toLinearMap
              (Stacks.SymmetricAlgebra.mapₛₗ (RingHom.id R') hbl.equiv.toLinearMap b) :=
          congrArg _ hab
      _ = b := hgf b
  have hsurj : Function.Surjective (SymmetricAlgebra.map R' hbl.equiv.toLinearMap) := by
    intro y
    refine ⟨Stacks.SymmetricAlgebra.mapₛₗ (RingHom.id R') hbl.equiv.symm.toLinearMap y, ?_⟩
    rw [hmap]
    exact hfg y
  let eSym : SymmetricAlgebra R' (R' ⊗[R] M) ≃ₐ[R'] SymmetricAlgebra R' M' :=
    AlgEquiv.ofBijective (SymmetricAlgebra.map R' hbl.equiv.toLinearMap) ⟨hinj, hsurj⟩
  have he2 : ∀ x : SymmetricAlgebra R M,
      ((Stacks.SymmetricAlgebra.symmetricAlgebraBaseChange R R' M).symm.toLinearEquiv.trans
        eSym.toLinearEquiv) (1 ⊗ₜ[R] x) = alg.toLinearMap x := by
    intro x
    calc ((Stacks.SymmetricAlgebra.symmetricAlgebraBaseChange R R' M).symm.toLinearEquiv.trans
            eSym.toLinearEquiv) (1 ⊗ₜ[R] x)
        = eSym ((Stacks.SymmetricAlgebra.symmetricAlgebraBaseChange R R' M).symm
            (1 ⊗ₜ[R] x)) := rfl
      _ = SymmetricAlgebra.map R' hbl.equiv.toLinearMap
            ((Stacks.SymmetricAlgebra.symmetricAlgebraBaseChange R R' M).symm
              (1 ⊗ₜ[R] x)) := AlgEquiv.ofBijective_apply _ _ _
      _ = Stacks.SymmetricAlgebra.mapₛₗ (RingHom.id R') hbl.equiv.toLinearMap
            ((Stacks.SymmetricAlgebra.symmetricAlgebraBaseChange R R' M).symm
              (1 ⊗ₜ[R] x)) := hmap _
      _ = ψr x := (hkey x).symm
      _ = ψ.toRingHom x := rfl
      _ = alg.toLinearMap x := rfl
  have hf : IsBaseChange R' alg.toLinearMap := IsBaseChange.of_equiv
    ((Stacks.SymmetricAlgebra.symmetricAlgebraBaseChange R R' M).symm.toLinearEquiv.trans
      eSym.toLinearEquiv) he2
  let hψ : HomogeneousIdeal.irrelevant (homogeneousSubmodule R' M') ≤
      HomogeneousIdeal.map ψ (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)) :=
    HomogeneousIdeal.irrelevant_le_map_of_isBaseChange (homogeneousSubmodule R M) ψ hfR hf
  have hsq := AlgebraicGeometry.Proj.isPullback_map_of_isBaseChange
    (homogeneousSubmodule R M) ψ hfR hf
  rw [AlgebraicGeometry.Proj.toSpecCoeff_homogeneousSubmodule,
    AlgebraicGeometry.Proj.toSpecCoeff_homogeneousSubmodule] at hsq
  have htwist : ∀ n : ℤ, IsIso (Proj.pullbackTwistingSheafMap ψ hψ n) :=
    fun n ↦ AlgebraicGeometry.Proj.isIso_pullbackTwistingSheafMap_of_isBaseChange ψ hψ hfR hf n
  refine ⟨ψ, hψ, h1, h2, ?_, htwist⟩
  exact hsq

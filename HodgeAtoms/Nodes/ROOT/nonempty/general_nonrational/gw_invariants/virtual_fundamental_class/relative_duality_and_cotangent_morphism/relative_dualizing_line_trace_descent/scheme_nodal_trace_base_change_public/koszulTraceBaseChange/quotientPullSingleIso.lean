module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import StacksFrontier.AlgebraicGeometry.AffineBaseChange.Units
import StacksFrontier.AlgebraicGeometry.SectionsColimit.PullbackComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.unit_flat_terms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison.bounded_above
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.koszulTraceBaseChange.koszulAugmentationBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.koszulRingMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.koszulRingMapEval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.extendSingle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.shiftSingle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pullSingleQ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.transposeSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrameSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.quotientBaseChange.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.modelMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.koszul_top_ext_carrying_theta_base_change_koszul

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (pullback)
open MonoidalCategory
open scoped TensorProduct ChangeOfRings

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "α[" f "]" =>
  @Functor.totalLeftDerivedCounit _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

/-- The associated sheaf of a finite free module over a commutative ring is flat as a sheaf of
modules on the prime spectrum. -/
theorem flat_tilde_of_free_of_finite {A : Type u} [CommRing A]
    (M : ModuleCat.{u} A) [Module.Free A M] [Module.Finite A M] :
    _root_.Flat.{u} (Spec (CommRingCat.of A)).sheaf
      ((tilde.functor (CommRingCat.of A)).obj M) := by
  let S := Spec (CommRingCat.of A)
  let R := S.sheaf
  let Mod := SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)
  have flat_of_iso : ∀ {F G : Mod}, (F ≅ G) → _root_.Flat.{u} R F → _root_.Flat.{u} R G :=
    fun e hF => (exactFunctor Mod Mod).prop_of_iso ((tensoringLeft Mod).mapIso e) hF
  have flat_zero : ∀ {F : Mod}, Limits.IsZero F → _root_.Flat.{u} R F := by
    intro F hF
    have h1 := unit_flat_terms R 1
    have hz : Limits.IsZero ((HomologicalComplex.tensorUnit Mod (ComplexShape.up ℤ)).X 1) := by
      dsimp [HomologicalComplex.tensorUnit]
      exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ Mod) 1 (by omega)
    exact flat_of_iso (hz.iso hF) h1
  have flat_unit : _root_.Flat.{u} R (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) := by
    have h0 := unit_flat_terms R 0
    simpa [HomologicalComplex.tensorUnit] using h0
  have flat_biprod : ∀ {F G : Mod}, _root_.Flat.{u} R F → _root_.Flat.{u} R G →
      _root_.Flat.{u} R (F ⊞ G) := by
    intro F G hF hG
    let H₁ : Mod ⥤ Mod := tensorLeft F
    let H₂ : Mod ⥤ Mod := tensorLeft G
    have : Limits.HasBinaryBiproducts (Mod ⥤ Mod) := Limits.HasBinaryBiproducts.of_hasBinaryProducts
    have : Limits.PreservesBinaryBiproducts (curriedTensor Mod) :=
      Limits.preservesBinaryBiproducts_of_preservesBiproducts _
    have e : tensorLeft (F ⊞ G) ≅ H₁ ⊞ H₂ := (curriedTensor Mod).mapBiprod F G
    have eL : (Limits.pair H₁ H₂).flip ⋙ (evaluation _ _).obj ⟨Limits.WalkingPair.left⟩ ≅ H₁ :=
      flipCompEvaluation _ _
    have eR : (Limits.pair H₁ H₂).flip ⋙ (evaluation _ _).obj ⟨Limits.WalkingPair.right⟩ ≅ H₂ :=
      flipCompEvaluation _ _
    have hF₁ : Limits.PreservesFiniteLimits H₁ := hF.1
    have hF₂ : Limits.PreservesFiniteColimits H₁ := hF.2
    have hG₁ : Limits.PreservesFiniteLimits H₂ := hG.1
    have hG₂ : Limits.PreservesFiniteColimits H₂ := hG.2
    refine ⟨?_, ?_⟩
    · have : Limits.PreservesFiniteLimits (Limits.pair H₁ H₂).flip :=
        preservesFiniteLimits_of_evaluation _ (fun k => by
          rcases k with ⟨_ | _⟩
          · exact Limits.preservesFiniteLimits_of_natIso eL.symm
          · exact Limits.preservesFiniteLimits_of_natIso eR.symm)
      exact Limits.preservesFiniteLimits_of_natIso
        (e ≪≫ Limits.biprod.isoProd H₁ H₂ ≪≫ Limits.limitIsoFlipCompLim (Limits.pair H₁ H₂)).symm
    · have : Limits.PreservesFiniteColimits (Limits.pair H₁ H₂).flip :=
        preservesFiniteColimits_of_evaluation _ (fun k => by
          rcases k with ⟨_ | _⟩
          · exact Limits.preservesFiniteColimits_of_natIso eL.symm
          · exact Limits.preservesFiniteColimits_of_natIso eR.symm)
      exact Limits.preservesFiniteColimits_of_natIso
        (e ≪≫ Limits.biprod.isoCoprod H₁ H₂ ≪≫ Limits.colimitIsoFlipCompColim (Limits.pair H₁ H₂)).symm
  have : (tilde.functor (CommRingCat.of A)).Additive := ⟨by intros; exact tilde.map_add _ _⟩
  have : (tilde.functor (CommRingCat.of A)).IsLeftAdjoint :=
    (tilde.adjunction (R := CommRingCat.of A)).isLeftAdjoint
  have flat_fin : ∀ m : ℕ, _root_.Flat.{u} R
      ((tilde.functor (CommRingCat.of A)).obj (ModuleCat.of A (Fin m → A))) := by
    intro m
    induction m with
    | zero =>
      refine flat_zero ((tilde.functor (CommRingCat.of A)).map_isZero ?_)
      exact ModuleCat.isZero_of_subsingleton (ModuleCat.of A (Fin 0 → A))
    | succ m ih =>
      let eSplit : (Fin (m + 1) → A) ≃ₗ[A] A × (Fin m → A) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun f => by
            funext i
            refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun p => by
            ext <;> simp
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let eBiprod : ModuleCat.of A (Fin (m + 1) → A) ≅
          ModuleCat.of A A ⊞ ModuleCat.of A (Fin m → A) :=
        eSplit.toModuleIso ≪≫
          (ModuleCat.biprodIsoProd (ModuleCat.of A A) (ModuleCat.of A (Fin m → A))).symm
      have : Limits.PreservesBinaryBiproduct (ModuleCat.of A A) (ModuleCat.of A (Fin m → A))
          (tilde.functor (CommRingCat.of A)) :=
        Limits.preservesBinaryBiproduct_of_preservesBinaryCoproduct (tilde.functor (CommRingCat.of A))
      let eTilde : (tilde.functor (CommRingCat.of A)).obj (ModuleCat.of A (Fin (m + 1) → A)) ≅
          (tilde.functor (CommRingCat.of A)).obj (ModuleCat.of A A) ⊞
            (tilde.functor (CommRingCat.of A)).obj (ModuleCat.of A (Fin m → A)) :=
        (tilde.functor (CommRingCat.of A)).mapIso eBiprod ≪≫
          (tilde.functor (CommRingCat.of A)).mapBiprod _ _
      have hSelf : _root_.Flat.{u} R ((tilde.functor (CommRingCat.of A)).obj (ModuleCat.of A A)) :=
        flat_of_iso tildeSelf.symm flat_unit
      exact flat_of_iso eTilde.symm (flat_biprod hSelf ih)
  let b := Module.Free.chooseBasis A M
  let : Fintype (Module.Free.ChooseBasisIndex A M) := Module.Free.ChooseBasisIndex.fintype A M
  let eqFin := Fintype.equivFin (Module.Free.ChooseBasisIndex A M)
  let eM : ModuleCat.of A (Fin (Fintype.card (Module.Free.ChooseBasisIndex A M)) → A) ≅ M :=
    ((b.equivFun.trans (LinearEquiv.funCongrLeft A A eqFin.symm)).symm).toModuleIso
  exact flat_of_iso ((tilde.functor (CommRingCat.of A)).mapIso eM) (flat_fin _)

/-- A map of exterior powers over a ring map `φ : A →+* A'` that sends each wedge of vectors to
the wedge of their coordinatewise `φ`-images induces an isomorphism after pulling back along
`Spec φ` and composing with the restriction-of-scalars direct-image transpose. -/
theorem koszulRingMap_transpose_isIso {A A' : Type u} [CommRing A] [CommRing A']
    (φ : A →+* A') {c : ℕ} (n : ℕ)
    (f : ModuleCat.of A (⋀[A]^n (Fin c → A)) ⟶
      (ModuleCat.restrictScalars φ).obj (ModuleCat.of A' (⋀[A']^n (Fin c → A'))))
    (hf : ∀ v : Fin n → Fin c → A,
      f.hom (exteriorPower.ιMulti A n v) =
        (exteriorPower.ιMulti A' n (fun i => φ ∘ v i) : ⋀[A']^n (Fin c → A'))) :
    IsIso ((pullback (Spec.map (CommRingCat.ofHom φ))).map
        ((tilde.functor (CommRingCat.of A)).map f) ≫
      (pullback (Spec.map (CommRingCat.ofHom φ))).map
        (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom φ)
          (ModuleCat.of A' (⋀[A']^n (Fin c → A')))).hom ≫
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (CommRingCat.ofHom φ))).counit.app
        (tilde (ModuleCat.of A' (⋀[A']^n (Fin c → A'))))) := by
  have hSection : ∀ {M : ModuleCat.{u} A} {N : ModuleCat.{u} A'}
      (f₀ : M ⟶ (ModuleCat.restrictScalars φ).obj N)
      (g : (ModuleCat.extendScalars φ).obj M ⟶ N),
      (∀ m : M, g.hom ((1 : A') ⊗ₜ[A,φ] m) = f₀.hom m) →
      (Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso (CommRingCat.ofHom φ)).hom.app M ≫
          (tilde.functor (CommRingCat.of A')).map g =
        (pullback (Spec.map (CommRingCat.ofHom φ))).map
          ((tilde.functor (CommRingCat.of A)).map f₀) ≫
        (pullback (Spec.map (CommRingCat.ofHom φ))).map
          (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom φ) N).hom ≫
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (CommRingCat.ofHom φ))).counit.app
          (tilde N) := by
    intro M N f₀ g hg
    refine pullback_tilde_map_eq (CommRingCat.ofHom φ) f₀ _ fun m => ?_
    have h1 := Stacks.AlgebraicGeometry.AffineBaseChange.tildePullbackIso_unit
      (CommRingCat.ofHom φ) M m
    have h2 := Stacks.AlgebraicGeometry.SectionsColimit.moduleSpecΓ_map_tilde_map_apply
      (A := CommRingCat.of A') g ((1 : A') ⊗ₜ[A,φ] m)
    have h3 : ((tilde.toTildeΓNatIso (R := CommRingCat.of A')).hom.app N).hom
        (g.hom ((1 : A') ⊗ₜ[A,φ] m)) =
      ((tilde.toTildeΓNatIso (R := CommRingCat.of A')).hom.app N).hom (f₀.hom m) := by
      rw [hg m]
    exact specSections_comp_two
      ((Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso (CommRingCat.ofHom φ)).hom.app M)
      ((tilde.functor (CommRingCat.of A')).map g) _
      h1 (h2.trans h3)
  let : Algebra A A' := φ.toAlgebra
  let M := ModuleCat.of A (⋀[A]^n (Fin c → A))
  let N := ModuleCat.of A' (⋀[A']^n (Fin c → A'))
  let e₀ : ((ModuleCat.extendScalars φ).obj M : Type u) ≃ₗ[A'] (A' ⊗[A] (⋀[A]^n (Fin c → A))) :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let isoMod : (ModuleCat.extendScalars φ).obj M ≅ N :=
    (e₀.trans (extPowBaseChangeIso (A := A) (B := A') (r := c) n)).toModuleIso
  have hLinear : ∀ m : M, isoMod.hom.hom ((1 : A') ⊗ₜ[A,φ] m) = f.hom m := by
    let g₁ : (⋀[A]^n (Fin c → A)) →ₗ[A]
        ((ModuleCat.restrictScalars φ).obj N) :=
      { toFun := fun m => extPowBaseChangeIso (A := A) (B := A') (r := c) n ((1 : A') ⊗ₜ[A] m)
        map_add' := fun x y => by
          change extPowBaseChangeIso (A := A) (B := A') (r := c) n ((1 : A') ⊗ₜ[A] (x + y)) =
            extPowBaseChangeIso (A := A) (B := A') (r := c) n ((1 : A') ⊗ₜ[A] x) +
              extPowBaseChangeIso (A := A) (B := A') (r := c) n ((1 : A') ⊗ₜ[A] y)
          rw [TensorProduct.tmul_add, map_add]
        map_smul' := fun a x => by
          change extPowBaseChangeIso (A := A) (B := A') (r := c) n ((1 : A') ⊗ₜ[A] (a • x)) =
            φ a • extPowBaseChangeIso (A := A) (B := A') (r := c) n ((1 : A') ⊗ₜ[A] x)
          rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul A' a, map_smul]
          rfl }
    have hEq : g₁ = f.hom := by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      change extPowBaseChangeIso (A := A) (B := A') (r := c) n
          ((1 : A') ⊗ₜ[A] exteriorPower.ιMulti A n v) = f.hom (exteriorPower.ιMulti A n v)
      exact (extPowBaseChangeIso_pinning (A := A) (B := A') (r := c) n v).trans (hf v).symm
    intro m
    exact LinearMap.congr_fun hEq m
  have heq := hSection f isoMod.hom hLinear
  rw [← heq]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
    (Functor.map_isIso (tilde.functor (CommRingCat.of A')) isoMod.hom)

/-- Over an arbitrary ring map `φ : A →+* A'`, when both `r` and `φ ∘ r` are weakly regular, the
derived pullback of the one-term quotient sheaf `A / (r)` agrees with `A' / (φ ∘ r)` via the
quotient base-change isomorphism `e`. -/
theorem isSchemeAffinePullSingle_quotient_isIso
    {A A' : Type u} [CommRing A] [CommRing A'] {c : ℕ} (φ : A →+* A') (r : Fin c → A)
    (hI : Ideal.span (Set.range (dotProductEquiv A (Fin c) r)) ≤
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))).comap φ)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r))
    (hreg' : RingTheory.Sequence.IsWeaklyRegular A' (List.ofFn (φ ∘ r)))
    (e : (pullback (Spec.map (CommRingCat.ofHom φ))).obj
        ((tilde.functor (CommRingCat.of A)).obj (ModuleCat.of A (ULift.{u}
          (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) ≅
      (tilde.functor (CommRingCat.of A')).obj (ModuleCat.of A' (ULift.{u}
        (A' ⧸ Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))))))
    (he : e.hom = quotientSheafBaseChange φ _ _ hI) :
    IsIso (isSchemeAffinePullSingle (Spec.map (CommRingCat.ofHom φ)) (-1) e) := by
  have hadd : (tilde.functor (CommRingCat.of A)).Additive := ⟨by intros; exact tilde.map_add _ _⟩
  have hadd' : (tilde.functor (CommRingCat.of A')).Additive := ⟨by intros; exact tilde.map_add _ _⟩
  let δ := dotProductEquiv A (Fin c) r
  let δ' := dotProductEquiv A' (Fin c) (φ ∘ r)
  let B := ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range δ)))
  let B' := ModuleCat.of A' (ULift.{u} (A' ⧸ Ideal.span (Set.range δ')))
  let K₀ := TauCeti.koszulComplex δ
  let K₀' := TauCeti.koszulComplex δ'
  let emb := ComplexShape.embeddingDownNat
  let K := (shiftFunctor (CochainComplex (ModuleCat.{u} A) ℤ) (1 : ℤ)).obj (K₀.extend emb)
  let K' := (shiftFunctor (CochainComplex (ModuleCat.{u} A') ℤ) (1 : ℤ)).obj (K₀'.extend emb)
  obtain ⟨ψ₀, hψ₀⟩ := exists_koszulComplex_ringMap φ r
  let ψExt : K₀.extend emb ⟶
      ((ModuleCat.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (K₀'.extend emb) :=
    HomologicalComplex.extendMap ψ₀ emb ≫
      (Stacks.HomologicalComplex.mapHomologicalComplexExtendIso
        (ModuleCat.restrictScalars φ) K₀' emb).hom
  let ψ : K ⟶
      ((ModuleCat.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K' :=
    (shiftFunctor (CochainComplex (ModuleCat.{u} A) ℤ) (1 : ℤ)).map ψExt ≫
      (((ModuleCat.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso
        (1 : ℤ)).inv.app (K₀'.extend emb)
  let aug := koszulAugmentationChainMap A (Fin c → A) δ
  let aug' := koszulAugmentationChainMap A' (Fin c → A') δ'
  let x₀ : K₀.extend emb ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj B :=
    (emb.extendFunctor (ModuleCat.{u} A)).map aug ≫
      (HomologicalComplex.extendSingleIso emb B 0 0 rfl).hom
  let x₀' : K₀'.extend emb ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A') 0).obj B' :=
    (emb.extendFunctor (ModuleCat.{u} A')).map aug' ≫
      (HomologicalComplex.extendSingleIso emb B' 0 0 rfl).hom
  let x : K ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A) (-1)).obj B :=
    (shiftFunctor (CochainComplex (ModuleCat.{u} A) ℤ) (1 : ℤ)).map x₀ ≫
      ((CochainComplex.singleFunctors (ModuleCat.{u} A)).shiftIso 1 (-1) 0 (by omega)).hom.app B
  let x' : K' ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A') (-1)).obj B' :=
    (shiftFunctor (CochainComplex (ModuleCat.{u} A') ℤ) (1 : ℤ)).map x₀' ≫
      ((CochainComplex.singleFunctors (ModuleCat.{u} A')).shiftIso 1 (-1) 0 (by omega)).hom.app B'
  have hx₀_iso : IsIso (DerivedCategory.Q.map x₀) := by
    have haug : QuasiIso aug := by
      obtain ⟨P, isoK, hP⟩ := koszulProjectiveResolutionOfWeaklyRegular r hreg
      apply (quasiIso_iff_comp_left isoK.hom aug).mp
      rw [← hP]
      infer_instance
    have : QuasiIso ((emb.extendFunctor (ModuleCat.{u} A)).map aug) :=
      (HomologicalComplex.quasiIso_extendMap_iff aug emb).mpr haug
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
  have hx₀'_iso : IsIso (DerivedCategory.Q.map x₀') := by
    have haug' : QuasiIso aug' := by
      obtain ⟨P', isoK', hP'⟩ := koszulProjectiveResolutionOfWeaklyRegular (φ ∘ r) hreg'
      apply (quasiIso_iff_comp_left isoK'.hom aug').mp
      rw [← hP']
      infer_instance
    have : QuasiIso ((emb.extendFunctor (ModuleCat.{u} A')).map aug') :=
      (HomologicalComplex.quasiIso_extendMap_iff aug' emb).mpr haug'
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
  have hx_iso : IsIso (DerivedCategory.Q.map x) :=
    isIso_Q_map_shift_single (a := -1) (a' := 0) (by omega) x₀
  have hx'_iso : IsIso (DerivedCategory.Q.map x') :=
    isIso_Q_map_shift_single (a := -1) (a' := 0) (by omega) x₀'
  have hxExt : ψExt ≫ ((ModuleCat.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).map x₀' ≫
      (HomologicalComplex.singleMapHomologicalComplex (ModuleCat.restrictScalars φ)
        (ComplexShape.up ℤ) 0).hom.app B' =
      x₀ ≫ (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).map
        (quotientSpanRestrictLinear φ _ _ hI) :=
    extend_single_square (ModuleCat.restrictScalars φ) emb (i := 0) (i' := 0) rfl ψ₀ x₀ x₀'
      (quotientSpanRestrictLinear φ _ _ hI)
      ((congrArg (fun z => ψ₀.f 0 ≫ (ModuleCat.restrictScalars φ).map z)
          (koszulAugmentation_extend_zero (φ ∘ r))).trans
        ((koszulRingMap_augmentation φ r hI ψ₀ hψ₀).trans
          (congrArg (· ≫ quotientSpanRestrictLinear φ _ _ hI)
            (koszulAugmentation_extend_zero r)).symm))
  have hxSq : ψ ≫ ((ModuleCat.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).map x' ≫
      (HomologicalComplex.singleMapHomologicalComplex (ModuleCat.restrictScalars φ)
        (ComplexShape.up ℤ) (-1)).hom.app B' =
      x ≫ (CochainComplex.singleFunctor (ModuleCat.{u} A) (-1)).map
        (quotientSpanRestrictLinear φ _ _ hI) :=
    shift_single_square (ModuleCat.restrictScalars φ) (by omega) x₀ x₀' ψExt
      (quotientSpanRestrictLinear φ _ _ hI) hxExt
  let ρ : ModuleCat.restrictScalars φ ⋙ tilde.functor (CommRingCat.of A) ⋙
      pullback (Spec.map (CommRingCat.ofHom φ)) ⟶ tilde.functor (CommRingCat.of A') :=
    { app := fun N => (pullback (Spec.map (CommRingCat.ofHom φ))).map
        (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom φ) N).hom ≫
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (CommRingCat.ofHom φ))).counit.app
          (tilde N)
      naturality := fun _ _ g => restrictScalarsTranspose_natural (CommRingCat.ofHom φ) g }
  let κ : ((pullback (Spec.map (CommRingCat.ofHom φ))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((tilde.functor (CommRingCat.of A)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶
      ((tilde.functor (CommRingCat.of A')).mapHomologicalComplex (ComplexShape.up ℤ)).obj K' :=
    ((pullback (Spec.map (CommRingCat.ofHom φ))).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (((tilde.functor (CommRingCat.of A)).mapHomologicalComplex (ComplexShape.up ℤ)).map ψ) ≫
    (NatTrans.mapHomologicalComplex ρ (ComplexShape.up ℤ)).app K'
  have hκ_f (i : ℤ) : κ.f i = (pullback (Spec.map (CommRingCat.ofHom φ))).map
      ((tilde.functor (CommRingCat.of A)).map (ψ.f i)) ≫ ρ.app (K'.X i) := rfl
  have hSquare : L[Spec.map (CommRingCat.ofHom φ)].map (DerivedCategory.Q.map
      (((tilde.functor (CommRingCat.of A)).mapHomologicalComplex (ComplexShape.up ℤ)).map x ≫
        (HomologicalComplex.singleMapHomologicalComplex (tilde.functor (CommRingCat.of A))
          (ComplexShape.up ℤ) (-1)).hom.app B)) ≫
        isSchemeAffinePullSingle (Spec.map (CommRingCat.ofHom φ)) (-1) e =
      α[Spec.map (CommRingCat.ofHom φ)].app _ ≫ DerivedCategory.Q.map κ ≫ DerivedCategory.Q.map
        (((tilde.functor (CommRingCat.of A')).mapHomologicalComplex (ComplexShape.up ℤ)).map x' ≫
          (HomologicalComplex.singleMapHomologicalComplex (tilde.functor (CommRingCat.of A'))
            (ComplexShape.up ℤ) (-1)).hom.app B') := by
    have s := mapped_single_square (tilde.functor (CommRingCat.of A))
      (tilde.functor (CommRingCat.of A')) (pullback (Spec.map (CommRingCat.ofHom φ)))
      (ModuleCat.restrictScalars φ) ρ x x' ψ (quotientSpanRestrictLinear φ _ _ hI) hxSq κ hκ_f e.hom
      (pullback_tilde_map_eq (CommRingCat.ofHom φ) (quotientSpanRestrictLinear φ _ _ hI) e.hom
        fun m => by
          rw [he]
          exact (quotientSheafBaseChange_section φ _ _ hI m).trans
            (congrArg _ (quotientSpanRestrictLinear_apply φ _ _ hI m).symm))
    refine (isSchemeAffinePullSingle_Q_map _ _ e _).trans (congrArg (_ ≫ ·) ?_)
    exact (congrArg DerivedCategory.Q.map s).trans (Functor.map_comp _ _ _)
  have h1 : IsIso (L[Spec.map (CommRingCat.ofHom φ)].map (DerivedCategory.Q.map
      (((tilde.functor (CommRingCat.of A)).mapHomologicalComplex (ComplexShape.up ℤ)).map x ≫
        (HomologicalComplex.singleMapHomologicalComplex (tilde.functor (CommRingCat.of A))
          (ComplexShape.up ℤ) (-1)).hom.app B))) := by
    have := isIso_Q_map_tilde_single (A := CommRingCat.of A) x
    exact Functor.map_isIso _ _
  have h2 : IsIso (DerivedCategory.Q.map
      (((tilde.functor (CommRingCat.of A')).mapHomologicalComplex (ComplexShape.up ℤ)).map x' ≫
        (HomologicalComplex.singleMapHomologicalComplex (tilde.functor (CommRingCat.of A'))
          (ComplexShape.up ℤ) (-1)).hom.app B')) :=
    isIso_Q_map_tilde_single (A := CommRingCat.of A') x'
  have h3 : IsIso (α[Spec.map (CommRingCat.ofHom φ)].app
      (((tilde.functor (CommRingCat.of A)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) := by
    refine SchemeEtaleZariski.isIso_totalLeftDerivedCounit_of_boundedAbove_flat
      (Spec.map (CommRingCat.ofHom φ))
      (((tilde.functor (CommRingCat.of A)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      (-1) ?_ ?_
    · intro i hi
      have hzi : Limits.IsZero (K.X i) :=
        K₀.isZero_extend_X emb (i + 1) fun n => by
          change -(n : ℤ) ≠ i + 1
          omega
      exact (tilde.functor (CommRingCat.of A)).map_isZero hzi
    · intro i
      by_cases hi : 0 < i + 1
      · have hzi : Limits.IsZero (K.X i) :=
          K₀.isZero_extend_X emb (i + 1) fun n => by
            change -(n : ℤ) ≠ i + 1
            omega
        have hzt : Limits.IsZero ((((tilde.functor (CommRingCat.of A)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K).X i) :=
          (tilde.functor (CommRingCat.of A)).map_isZero hzi
        have hunit1 := unit_flat_terms (Spec (CommRingCat.of A)).sheaf 1
        have hz1 : Limits.IsZero ((HomologicalComplex.tensorUnit
            (Spec (CommRingCat.of A)).Modules (ComplexShape.up ℤ)).X 1) := by
          dsimp [HomologicalComplex.tensorUnit]
          exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ 1 (by omega)
        exact (exactFunctor _ _).prop_of_iso
          ((tensoringLeft (Spec (CommRingCat.of A)).Modules).mapIso (hz1.iso hzt)) hunit1
      · let n : ℕ := (-(i + 1)).toNat
        have hn : emb.f n = i + 1 := by
          change -(n : ℤ) = i + 1
          dsimp [n]
          omega
        let eX : K.X i ≅ K₀.X n := K₀.extendXIso emb hn
        have hFree : Module.Free A (K₀.X n) := by
          change Module.Free A (⋀[A]^n (Fin c → A))
          infer_instance
        have hFin : Module.Finite A (K₀.X n) := by
          change Module.Finite A (⋀[A]^n (Fin c → A))
          infer_instance
        have hFlatN := flat_tilde_of_free_of_finite (K₀.X n)
        exact (exactFunctor _ _).prop_of_iso
          ((tensoringLeft (Spec (CommRingCat.of A)).Modules).mapIso
            ((tilde.functor (CommRingCat.of A)).mapIso eX.symm)) hFlatN
  have h4 : IsIso (DerivedCategory.Q.map κ) := by
    have hκ_iso : IsIso κ := by
      have : ∀ i, IsIso (κ.f i) := fun i => by
        by_cases hi : 0 < i + 1
        · have hz : Limits.IsZero (K.X i) :=
            K₀.isZero_extend_X emb (i + 1) fun n => by
              change -(n : ℤ) ≠ i + 1
              omega
          have hz' : Limits.IsZero (K'.X i) :=
            K₀'.isZero_extend_X emb (i + 1) fun n => by
              change -(n : ℤ) ≠ i + 1
              omega
          have hSrc : Limits.IsZero ((((pullback (Spec.map (CommRingCat.ofHom φ))).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj (((tilde.functor (CommRingCat.of A)).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj K)).X i) :=
            (pullback (Spec.map (CommRingCat.ofHom φ))).map_isZero
              ((tilde.functor (CommRingCat.of A)).map_isZero hz)
          have hTgt : Limits.IsZero ((((tilde.functor (CommRingCat.of A')).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj K').X i) :=
            (tilde.functor (CommRingCat.of A')).map_isZero hz'
          have hIsoEq : κ.f i = (hSrc.iso hTgt).hom := hSrc.eq_of_src _ _
          rw [hIsoEq]
          infer_instance
        · let n : ℕ := (-(i + 1)).toNat
          have hn : emb.f n = i + 1 := by
            change -(n : ℤ) = i + 1
            dsimp [n]
            omega
          have hψi : ψ.f i = (K₀.extendXIso emb hn).hom ≫ ψ₀.f n ≫
              (ModuleCat.restrictScalars φ).map (K₀'.extendXIso emb hn).inv := by
            change (((shiftFunctor (CochainComplex (ModuleCat.{u} A) ℤ) (1 : ℤ)).map ψExt).f i) ≫
                ((((ModuleCat.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso
                  (1 : ℤ)).inv.app (K₀'.extend emb)).f i = _
            rw [Functor.mapHomologicalComplex_commShiftIso_inv_app_f]
            exact (Category.comp_id
              (((shiftFunctor (CochainComplex (ModuleCat.{u} A) ℤ) (1 : ℤ)).map ψExt).f i)).trans
              (Stacks.HomologicalComplex.extendMap_mapHomologicalComplexExtendIso_f
                (ModuleCat.restrictScalars φ) K₀' ψ₀ emb hn)
          have hκEq : κ.f i =
              (pullback (Spec.map (CommRingCat.ofHom φ))).map
                ((tilde.functor (CommRingCat.of A)).map (K₀.extendXIso emb hn).hom) ≫
              ((pullback (Spec.map (CommRingCat.ofHom φ))).map
                ((tilde.functor (CommRingCat.of A)).map (ψ₀.f n)) ≫ ρ.app (K₀'.X n)) ≫
              (tilde.functor (CommRingCat.of A')).map (K₀'.extendXIso emb hn).inv := by
            rw [hκ_f i, hψi]
            simp only [Functor.map_comp, Category.assoc]
            have hnat := ρ.naturality (K₀'.extendXIso emb hn).inv
            dsimp at hnat
            exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hnat)
          have hMid : IsIso ((pullback (Spec.map (CommRingCat.ofHom φ))).map
              ((tilde.functor (CommRingCat.of A)).map (ψ₀.f n)) ≫ ρ.app (K₀'.X n)) :=
            koszulRingMap_transpose_isIso φ n (ψ₀.f n) (hψ₀ n)
          rw [hκEq]
          exact IsIso.comp_isIso
      exact HomologicalComplex.Hom.isIso_of_components κ
    exact Functor.map_isIso _ _
  have hRHS : IsIso (α[Spec.map (CommRingCat.ofHom φ)].app
      (((tilde.functor (CommRingCat.of A)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
      DerivedCategory.Q.map κ ≫ DerivedCategory.Q.map
        (((tilde.functor (CommRingCat.of A')).mapHomologicalComplex (ComplexShape.up ℤ)).map x' ≫
          (HomologicalComplex.singleMapHomologicalComplex (tilde.functor (CommRingCat.of A'))
            (ComplexShape.up ℤ) (-1)).hom.app B')) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ h3 (@IsIso.comp_isIso _ _ _ _ _ _ _ h4 h2)
  rw [← hSquare] at hRHS
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h1 hRHS

end HodgeAtoms

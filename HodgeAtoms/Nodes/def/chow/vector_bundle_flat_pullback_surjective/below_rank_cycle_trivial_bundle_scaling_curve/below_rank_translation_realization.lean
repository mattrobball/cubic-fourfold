module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.below_rank_translation_cover_dimension
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.below_rank_translation_scheme
import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_sheaf
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.FinTrdeg
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact
import StacksFrontier.AlgebraicGeometry.Descent.PreimageOpenOfIsPullback
import StacksFrontier.AlgebraicGeometry.Quot.LinearEquationsRepresentable
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_succ

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section Helpers

/-- If `N` is an integral scheme locally of finite type over a field `K` of dimension `m < r`,
then any `r` global sections of `N` satisfy a nonzero polynomial over `K`. -/
private lemma exists_nonzero_mvPolynomial_aeval_eq_zero
    {K : Type u} [Field K] (N : Over (Spec (CommRingCat.of K)))
    (hNint : AlgebraicGeometry.IsIntegral N.left)
    (hNlft : LocallyOfFiniteType N.hom)
    (m r : ℕ) (hmr : m < r)
    (hNdim : topologicalKrullDim N.left = WithBot.some (m : ℕ∞))
    (g : Fin r → Γ(N.left, ⊤)) :
    letI : Algebra K Γ(N.left, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ N.hom.appTop).hom.toAlgebra
    ∃ P : MvPolynomial (Fin r) K, P ≠ 0 ∧ MvPolynomial.aeval g P = 0 := by
  let : N.left.Over (Spec (CommRingCat.of K)) := ⟨N.hom⟩
  have : AlgebraicGeometry.IsIntegral N.left := hNint
  have : LocallyOfFiniteType (N.left ↘ Spec (CommRingCat.of K)) := hNlft
  let : Algebra K Γ(N.left, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ N.hom.appTop).hom.toAlgebra
  have hinj : Function.Injective (N.left.germToFunctionField ⊤).hom :=
    Scheme.germToFunctionField_injective (X := N.left) ⊤
  have htrdeg_nat : (Algebra.trdeg K N.left.functionField).toNat = m := by
    have h := TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField K
      (X := N.left)
    rw [hNdim] at h
    exact_mod_cast h.symm
  by_contra hnone
  push Not at hnone
  have hind : AlgebraicIndependent K (fun i => (N.left.germToFunctionField ⊤).hom (g i)) := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hPne
    apply hnone P hPne
    apply hinj
    rw [map_zero]
    have hcomm : (N.left.germToFunctionField ⊤).hom (MvPolynomial.aeval g P) =
        MvPolynomial.aeval (fun i => (N.left.germToFunctionField ⊤).hom (g i)) P := by
      have h : ∀ p : MvPolynomial (Fin r) K,
          (N.left.germToFunctionField ⊤).hom (MvPolynomial.aeval g p) =
            MvPolynomial.aeval (fun i => (N.left.germToFunctionField ⊤).hom (g i)) p := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C a =>
          simp only [MvPolynomial.aeval_C]
          have h := Scheme.baseRingToFunctionField_eq_comp_appLE K N.left ⊤
          change (N.left.germToFunctionField ⊤).hom
              (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ N.hom.appTop).hom a) =
            Scheme.baseRingToFunctionField K N.left a
          have happ : N.hom.appTop = (N.left ↘ Spec (CommRingCat.of K)).appLE ⊤ ⊤ le_top := by
            rw [Scheme.Hom.appTop]
            simp [Scheme.Hom.appLE]
            exact (Category.comp_id _).symm
          rw [happ]
          exact (congrFun (congrArg DFunLike.coe h) a).symm
        | add p q hp hq =>
          simp only [map_add, hp, hq]
        | mul_X p i hp =>
          simp only [map_mul, MvPolynomial.aeval_X, hp]
      exact h P
    rw [hcomm, hP]
  have hle : Cardinal.lift.{u, 0} (r : Cardinal) ≤
      Cardinal.lift.{0, u} (Algebra.trdeg K N.left.functionField) := by
    have h := hind.lift_cardinalMk_le_trdeg
    simpa [Cardinal.mk_fintype, Fintype.card_fin] using h
  have hfin : Algebra.trdeg K N.left.functionField < Cardinal.aleph0 := by
    have : Algebra.EssFiniteType K N.left.functionField := inferInstance
    exact trdeg_lt_aleph0 (K := K) (L := N.left.functionField)
  have hle_nat : r ≤ (Algebra.trdeg K N.left.functionField).toNat := by
    have hcast : Algebra.trdeg K N.left.functionField =
        ((Algebra.trdeg K N.left.functionField).toNat : Cardinal) :=
      (Cardinal.cast_toNat_of_lt_aleph0 hfin).symm
    rw [hcast] at hle
    have hle' : (r : Cardinal.{0}) ≤ ((Algebra.trdeg K N.left.functionField).toNat : Cardinal.{0}) := by
      simpa using hle
    exact_mod_cast hle'
  omega

/-- Nagata change of coordinates: for any nonzero polynomial `P ∈ K[X_0, ..., X_n]`,
there is a `K`-algebra automorphism `φ` of `K[X_0, ..., X_n]` and a monic polynomial
`Q ∈ (K[X_0, ..., X_{n-1}])[T]` such that for any `g` with `P(g) = 0`, the transformed
coordinates `g' = g ∘ φ⁻¹` satisfy `Q(g'_1, ..., g'_n)(g'_0) = 0`. -/
private lemma exists_nagata_monic {K : Type u} [Field K] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) K) (hP : P ≠ 0) :
    ∃ (φ : MvPolynomial (Fin (n + 1)) K ≃ₐ[K] MvPolynomial (Fin (n + 1)) K)
      (Q : Polynomial (MvPolynomial (Fin n) K)),
      Q.Monic ∧
      ∀ (R : Type u) [CommRing R] [Algebra K R] (g : Fin (n + 1) → R),
        MvPolynomial.aeval g P = 0 →
        let g' : Fin (n + 1) → R := fun i => MvPolynomial.aeval g (φ.symm (MvPolynomial.X i))
        Q.eval₂ (MvPolynomial.aeval (fun j : Fin n => g' j.succ)).toRingHom (g' 0) = 0 := by
  let φ := NoetherNormalization.varChange P
  let f := MvPolynomial.finSuccEquiv K n (φ P)
  have hu : IsUnit f.leadingCoeff := NoetherNormalization.varChange_leadingCoeff_isUnit P hP
  let Q : Polynomial (MvPolynomial (Fin n) K) := Polynomial.C (↑hu.unit⁻¹ : MvPolynomial (Fin n) K) * f
  refine ⟨φ, Q, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_C_mul_of_isUnit hu.unit⁻¹.isUnit]
    exact hu.unit.inv_mul
  · intro R _ _ g hg g'
    have hcomp :
        Q.eval₂ (MvPolynomial.aeval (fun j : Fin n => g' j.succ)).toRingHom (g' 0) =
          MvPolynomial.aeval (fun j : Fin n => g' j.succ) (↑hu.unit⁻¹ : MvPolynomial (Fin n) K) *
            f.eval₂ (MvPolynomial.aeval (fun j : Fin n => g' j.succ)).toRingHom (g' 0) := by
      simp [Q, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    rw [hcomp]
    have hf : f.eval₂ (MvPolynomial.aeval (fun j : Fin n => g' j.succ)).toRingHom (g' 0) = 0 := by
      have h1 : f.eval₂ (MvPolynomial.aeval (fun j : Fin n => g' j.succ)).toRingHom (g' 0) =
          MvPolynomial.aeval g' (φ P) := by
        rw [show f = MvPolynomial.finSuccEquiv K n (φ P) from rfl]
        rw [MvPolynomial.finSuccEquiv_apply]
        have : ∀ p : MvPolynomial (Fin (n + 1)) K,
            Polynomial.eval₂ (MvPolynomial.aeval (fun j : Fin n => g' j.succ)).toRingHom (g' 0)
              (MvPolynomial.eval₂Hom
                (Polynomial.C.comp (MvPolynomial.C : K →+* MvPolynomial (Fin n) K))
                (fun i : Fin (n + 1) => Fin.cases Polynomial.X (fun k => Polynomial.C (MvPolynomial.X k)) i) p) =
              MvPolynomial.aeval g' p := by
          intro p
          induction p using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq =>
            rw [map_add, Polynomial.eval₂_add, map_add, hp, hq]
          | mul_X p i hp =>
            cases i using Fin.cases with
            | zero =>
              rw [map_mul, Polynomial.eval₂_mul, map_mul, hp]
              simp
            | succ j =>
              rw [map_mul, Polynomial.eval₂_mul, map_mul, hp]
              simp
        exact this (φ P)
      rw [h1]
      have h2 : MvPolynomial.aeval g' (φ P) = MvPolynomial.aeval g P := by
        have hg'eq : MvPolynomial.aeval g' = (MvPolynomial.aeval g).comp φ.symm.toAlgHom := by
          ext i
          simp [g']
        rw [hg'eq, AlgHom.comp_apply]
        change MvPolynomial.aeval g (φ.symm (φ P)) = MvPolynomial.aeval g P
        rw [φ.symm_apply_apply]
      rw [h2, hg]
    rw [hf, mul_zero]

/-- If `q : Z ⟶ 𝔸¹_U` is finite and the affine-line coordinate in `Γ(Z, ⊤)` satisfies a
monic polynomial over `Γ(U, ⊤)`, then `q ≫ (𝔸¹_U ↘ U) : Z ⟶ U` is finite. -/
private lemma isFinite_comp_affineLine_proj_of_monic_eval_eq_zero
    {U Z : Scheme.{u}} (q : Z ⟶ 𝔸(PUnit.{u + 1}; U)) [IsFinite q]
    (Q : Polynomial Γ(U, ⊤)) (hQ : Q.Monic)
    (heval : Q.eval₂ (q ≫ (𝔸(PUnit.{u + 1}; U) ↘ U)).appTop.hom
      (q.appTop (AffineSpace.coord U PUnit.unit)) = 0) :
    IsFinite (q ≫ (𝔸(PUnit.{u + 1}; U) ↘ U)) := by
  let πU : 𝔸(PUnit.{u + 1}; U) ⟶ U := 𝔸(PUnit.{u + 1}; U) ↘ U
  rw [IsFinite.iff_isIntegralHom_and_locallyOfFiniteType]
  refine ⟨?_, inferInstance⟩
  haveI : IsAffineHom (q ≫ πU) := inferInstance
  refine ⟨fun V hV => ?_⟩
  let A := Γ(U, V)
  let B := Γ(Z, (q ≫ πU) ⁻¹ᵁ V)
  let C := Γ(𝔸(PUnit.{u + 1}; U), πU ⁻¹ᵁ V)
  let f1 : A →+* C := (πU.app V).hom
  let f2 : C →+* B := (q.app (πU ⁻¹ᵁ V)).hom
  have hf_eq : ((q ≫ πU).app V).hom = f2.comp f1 := rfl
  rw [hf_eq]
  have hf2 : f2.IsIntegral := IsIntegralHom.isIntegral_app q (πU ⁻¹ᵁ V)
    (hV.preimage πU)
  intro b
  -- Every element of `C` maps to an element of `B` integral over `A` (since `C` is generated
  -- over `A` by the restriction of `coord U PUnit.unit`).
  let : Algebra A B := (f2.comp f1).toAlgebra
  let : Algebra C B := f2.toAlgebra
  have : Algebra.IsIntegral C B := ⟨hf2⟩
  let tV : C := (𝔸(PUnit.{u + 1}; U)).presheaf.map (homOfLE le_top).op
    (AffineSpace.coord U PUnit.unit)
  have htV_int : IsIntegral A (f2 tV) := by
    let QV : Polynomial A := Q.map (U.presheaf.map (homOfLE le_top).op).hom
    refine ⟨QV, hQ.map _, ?_⟩
    have h1 : QV.eval₂ (f2.comp f1) (f2 tV) =
        (Z.presheaf.map (homOfLE le_top).op).hom
          (Q.eval₂ (q ≫ πU).appTop.hom (q.appTop (AffineSpace.coord U PUnit.unit))) := by
      rw [Polynomial.eval₂_map, Polynomial.hom_eval₂]
      congr 1
      · ext a
        exact congrArg (fun g : Γ(U, ⊤) ⟶ Γ(Z, (q ≫ πU) ⁻¹ᵁ V) => g a)
          ((q ≫ πU).naturality (homOfLE (le_top : V ≤ ⊤)).op)
      · exact congrArg (fun g : Γ(𝔸(PUnit.{u + 1}; U), ⊤) ⟶ Γ(Z, (q ≫ πU) ⁻¹ᵁ V) =>
            g (AffineSpace.coord U PUnit.unit))
          (q.naturality (homOfLE (le_top : πU ⁻¹ᵁ V ≤ ⊤)).op)
    change QV.eval₂ (f2.comp f1) (f2 tV) = 0
    rw [h1, heval, map_zero]
  have hC_int : ∀ c : C, IsIntegral A (f2 c) := by
    intro c
    -- Identify `C` with `MvPolynomial PUnit.{u + 1} A` over `A`.
    have : IsOpenImmersion hV.fromSpec :=
      AlgebraicGeometry.IsAffineOpen.isOpenImmersion_fromSpec hV
    have hW := AffineSpace.isPullback_map (n := PUnit.{u + 1}) hV.fromSpec
    have : IsOpenImmersion (AffineSpace.map PUnit.{u + 1} hV.fromSpec) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback hW.flip
        (AlgebraicGeometry.IsAffineOpen.isOpenImmersion_fromSpec hV)
    let eW := Stacks.AlgebraicGeometry.isoPreimageOpensRange_of_isPullback hW.flip
    have hr : hV.fromSpec.opensRange = V := by
      ext x
      simp
    let eV : (πU ⁻¹ᵁ V).toScheme ≅ Spec (CommRingCat.of (MvPolynomial PUnit.{u + 1} A)) :=
      eqToIso (congrArg (fun W => (πU ⁻¹ᵁ W).toScheme) hr.symm) ≪≫
        eW.symm ≪≫ AffineSpace.SpecIso PUnit.{u + 1} (CommRingCat.of A)
    let ψ : C ⟶ CommRingCat.of (MvPolynomial PUnit.{u + 1} A) :=
      (Scheme.Opens.topIso (πU ⁻¹ᵁ V)).inv ≫
        eV.inv.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial PUnit.{u + 1} A))).hom
    let ψInv : CommRingCat.of (MvPolynomial PUnit.{u + 1} A) ⟶ C :=
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial PUnit.{u + 1} A))).inv ≫
        eV.hom.appTop ≫
        (Scheme.Opens.topIso (πU ⁻¹ᵁ V)).hom
    have hψ_comp : ψ ≫ ψInv = 𝟙 C := by
      simp only [ψ, ψInv, Category.assoc, Iso.hom_inv_id_assoc]
      have h1 : eV.inv.appTop ≫ eV.hom.appTop = 𝟙 _ := by
        rw [← Scheme.Hom.comp_appTop, eV.hom_inv_id]
        simp
      rw [reassoc_of% h1, Iso.inv_hom_id]
    have hψInv_comp : ψInv ≫ ψ = 𝟙 _ := by
      simp only [ψ, ψInv, Category.assoc, Iso.hom_inv_id_assoc]
      have h1 : eV.hom.appTop ≫ eV.inv.appTop = 𝟙 _ := by
        rw [← Scheme.Hom.comp_appTop, eV.inv_hom_id]
        simp
      rw [reassoc_of% h1, Iso.inv_hom_id]
    have hι : eV.inv ≫ (πU ⁻¹ᵁ V).ι =
        (AffineSpace.SpecIso PUnit.{u + 1} (CommRingCat.of A)).inv ≫
          AffineSpace.map PUnit.{u + 1} hV.fromSpec := by
      have hcast : ∀ (W₁ W₂ : U.Opens) (h : W₁ = W₂),
          eqToHom (congrArg (fun W => (πU ⁻¹ᵁ W).toScheme) h) ≫ (πU ⁻¹ᵁ W₂).ι =
            (πU ⁻¹ᵁ W₁).ι := by
        rintro _ _ rfl
        simp
      dsimp [eV]
      simp only [Category.assoc]
      rw [hcast _ _ hr]
      exact congrArg _ (Stacks.AlgebraicGeometry.isoPreimageOpensRange_of_isPullback_hom_ι hW.flip)
    have hψ_tV : ψ.hom tV = MvPolynomial.X PUnit.unit := by
      have htop : (𝔸(PUnit.{u + 1}; U)).presheaf.map (homOfLE (le_top : πU ⁻¹ᵁ V ≤ ⊤)).op ≫
          (Scheme.Opens.topIso (πU ⁻¹ᵁ V)).inv = (πU ⁻¹ᵁ V).ι.appTop := by
        rw [Scheme.Opens.topIso_inv, Scheme.Hom.appTop, Scheme.Opens.ι_app]
        exact ((𝔸(PUnit.{u + 1}; U)).presheaf.map_comp _ _).symm.trans
          (congrArg (𝔸(PUnit.{u + 1}; U)).presheaf.map (Subsingleton.elim _ _))
      change ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial PUnit.{u + 1} A))).hom).hom
        (eV.inv.appTop.hom ((Scheme.Opens.topIso (πU ⁻¹ᵁ V)).inv.hom tV)) = _
      have heq : eV.inv.appTop.hom ((Scheme.Opens.topIso (πU ⁻¹ᵁ V)).inv.hom tV) =
          (eV.inv ≫ (πU ⁻¹ᵁ V).ι).appTop.hom (AffineSpace.coord U PUnit.unit) := by
        have hcomp := congrArg (fun g : Γ(𝔸(PUnit.{u + 1}; U), ⊤) ⟶ _ =>
            g.hom (AffineSpace.coord U PUnit.unit)) htop
        rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
        exact congrArg eV.inv.appTop.hom hcomp
      rw [heq, hι, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply,
        AffineSpace.map_appTop_coord, AffineSpace.SpecIso_inv_appTop_coord]
      exact congrArg (fun g : CommRingCat.of (MvPolynomial PUnit.{u + 1} A) ⟶ _ =>
        g.hom (MvPolynomial.X PUnit.unit)) (Scheme.ΓSpecIso _).inv_hom_id
    have hψInv_X : ψInv.hom (MvPolynomial.X PUnit.unit) = tV := by
      rw [← hψ_tV]
      exact congrArg (fun g : C ⟶ C => g.hom tV) hψ_comp
    have hψ_f1 : ∀ a : A, ψ.hom (f1 a) = MvPolynomial.C a := by
      intro a
      have hmap : eV.inv ≫ (πU ⁻¹ᵁ V).ι ≫ πU =
          Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ hV.fromSpec := by
        rw [reassoc_of% hι, AffineSpace.map_over, AffineSpace.SpecIso_inv_over_assoc]
      have hle : (⊤ : (Spec (CommRingCat.of (MvPolynomial PUnit.{u + 1} A))).Opens) ≤
          (eV.inv ≫ (πU ⁻¹ᵁ V).ι ≫ πU) ⁻¹ᵁ V := by
        rw [hmap]
        intro x _
        let y := (Spec.map (CommRingCat.ofHom (MvPolynomial.C (R := A) (σ := PUnit.{u + 1})))).base x
        change hV.fromSpec.base y ∈ (V : Set U)
        have hmem : hV.fromSpec.base y ∈ Set.range hV.fromSpec.base := Set.mem_range_self y
        rwa [hV.range_fromSpec] at hmem
      have hle_ι : (⊤ : (πU ⁻¹ᵁ V).toScheme.Opens) ≤ ((πU ⁻¹ᵁ V).ι ≫ πU) ⁻¹ᵁ V := by
        intro x _
        exact x.property
      have h1 : πU.app V ≫ (Scheme.Opens.topIso (πU ⁻¹ᵁ V)).inv =
          ((πU ⁻¹ᵁ V).ι ≫ πU).appLE V ⊤ hle_ι := by
        rw [Scheme.Hom.appLE]
        change πU.app V ≫ (Scheme.Opens.topIso (πU ⁻¹ᵁ V)).inv =
          πU.app V ≫ (πU ⁻¹ᵁ V).ι.app (πU ⁻¹ᵁ V) ≫ _
        congr 1
        rw [Scheme.Opens.ι_app, Scheme.Opens.topIso_inv]
        have hres : (𝔸(PUnit.{u + 1}; U)).presheaf.map
              (homOfLE (Set.image_preimage_subset (πU ⁻¹ᵁ V).ι.base (πU ⁻¹ᵁ V))).op ≫
            (πU ⁻¹ᵁ V).toScheme.presheaf.map (homOfLE hle_ι).op =
            (𝔸(PUnit.{u + 1}; U)).presheaf.map
              (eqToHom (πU ⁻¹ᵁ V).ι_image_top).op := by
          change (𝔸(PUnit.{u + 1}; U)).presheaf.map _ ≫ (𝔸(PUnit.{u + 1}; U)).presheaf.map _ = _
          exact ((𝔸(PUnit.{u + 1}; U)).presheaf.map_comp _ _).symm.trans
            (congrArg (𝔸(PUnit.{u + 1}; U)).presheaf.map (Subsingleton.elim _ _))
        exact hres.symm
      have hopen : πU.app V ≫ (Scheme.Opens.topIso (πU ⁻¹ᵁ V)).inv ≫ eV.inv.appTop =
          (eV.inv ≫ (πU ⁻¹ᵁ V).ι ≫ πU).appLE V ⊤ hle := by
        have hcomp_appLE :
            ((πU ⁻¹ᵁ V).ι ≫ πU).appLE V ⊤ hle_ι ≫ eV.inv.appLE ⊤ ⊤ le_top =
              (eV.inv ≫ (πU ⁻¹ᵁ V).ι ≫ πU).appLE V ⊤ hle :=
          Scheme.Hom.appLE_comp_appLE eV.inv ((πU ⁻¹ᵁ V).ι ≫ πU) V ⊤ ⊤ hle_ι le_top
        have htop_eV : eV.inv.appLE ⊤ ⊤ le_top = eV.inv.appTop := by
          unfold Scheme.Hom.appLE Scheme.Hom.appTop
          have hsub : (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of
              (MvPolynomial PUnit.{u + 1} A))).Opens) ≤ eV.inv ⁻¹ᵁ ⊤)).op =
              𝟙 (op (eV.inv ⁻¹ᵁ ⊤)) := Subsingleton.elim _ _
          exact (congrArg (eV.inv.app ⊤ ≫ ·)
            ((congrArg _ hsub).trans (CategoryTheory.Functor.map_id _ _))).trans
            (Category.comp_id _)
        rw [← Category.assoc, h1, ← htop_eV, hcomp_appLE]
      have hval : ψ.hom (f1 a) =
          (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial PUnit.{u + 1} A))).hom.hom
            (((eV.inv ≫ (πU ⁻¹ᵁ V).ι ≫ πU).appLE V ⊤ hle).hom a) := by
        change ((πU.app V ≫ (Scheme.Opens.topIso (πU ⁻¹ᵁ V)).inv ≫ eV.inv.appTop) ≫
            (Scheme.ΓSpecIso _).hom).hom a = _
        rw [hopen]
        rfl
      rw [hval]
      have hle_from : (⊤ : (Spec A).Opens) ≤ hV.fromSpec ⁻¹ᵁ V := by
        rw [hV.fromSpec_preimage_self]
      have hle_spec : (⊤ : (Spec (CommRingCat.of (MvPolynomial PUnit.{u + 1} A))).Opens) ≤
          (Spec.map (CommRingCat.ofHom (MvPolynomial.C (R := A) (σ := PUnit.{u + 1})))) ⁻¹ᵁ ⊤ :=
        le_top
      have hle_comp : (⊤ : (Spec (CommRingCat.of (MvPolynomial PUnit.{u + 1} A))).Opens) ≤
          (Spec.map (CommRingCat.ofHom (MvPolynomial.C (R := A) (σ := PUnit.{u + 1}))) ≫
            hV.fromSpec) ⁻¹ᵁ V := by
        rw [← hmap]; exact hle
      have happ_eq : (eV.inv ≫ (πU ⁻¹ᵁ V).ι ≫ πU).appLE V ⊤ hle =
          hV.fromSpec.appLE V ⊤ hle_from ≫
            (Spec.map (CommRingCat.ofHom (MvPolynomial.C (R := A) (σ := PUnit.{u + 1})))).appLE
              ⊤ ⊤ hle_spec := by
        have haux : ∀ (g₁ g₂ : Spec (CommRingCat.of (MvPolynomial PUnit.{u + 1} A)) ⟶ U)
            (_ : g₁ = g₂) (e₁ : ⊤ ≤ g₁ ⁻¹ᵁ V) (e₂ : ⊤ ≤ g₂ ⁻¹ᵁ V),
            g₁.appLE V ⊤ e₁ = g₂.appLE V ⊤ e₂ := by
          rintro _ _ rfl _ _; rfl
        rw [haux _ _ hmap hle hle_comp]
        exact (Scheme.Hom.appLE_comp_appLE
          (Spec.map (CommRingCat.ofHom (MvPolynomial.C (R := A) (σ := PUnit.{u + 1}))))
          hV.fromSpec V ⊤ ⊤ hle_from hle_spec).symm
      rw [happ_eq]
      have hfrom_eq : hV.fromSpec.appLE V ⊤ hle_from = (Scheme.ΓSpecIso A).inv := by
        rw [Scheme.Hom.appLE, IsAffineOpen.fromSpec_app_self, Category.assoc]
        have hsub : (Spec A).presheaf.map (eqToHom hV.fromSpec_preimage_self).op ≫
            (Spec A).presheaf.map (homOfLE hle_from).op = 𝟙 _ := by
          rw [← (Spec A).presheaf.map_comp]
          have : (eqToHom hV.fromSpec_preimage_self).op ≫ (homOfLE hle_from).op = 𝟙 _ :=
            Subsingleton.elim _ _
          rw [this, (Spec A).presheaf.map_id]
        exact (congrArg _ hsub).trans (Category.comp_id _)
      have hspec_eq :
          (Spec.map (CommRingCat.ofHom (MvPolynomial.C (R := A) (σ := PUnit.{u + 1})))).appLE
            ⊤ ⊤ hle_spec =
          (Spec.map (CommRingCat.ofHom (MvPolynomial.C (R := A) (σ := PUnit.{u + 1})))).appTop := by
        unfold Scheme.Hom.appLE Scheme.Hom.appTop
        have : (homOfLE hle_spec).op = 𝟙 _ := Subsingleton.elim _ _
        rw [this]
        exact (congrArg _ (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)
      rw [hfrom_eq, hspec_eq]
      change ((Scheme.ΓSpecIso A).inv ≫
          (Spec.map (CommRingCat.ofHom (MvPolynomial.C (R := A) (σ := PUnit.{u + 1})))).appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial PUnit.{u + 1} A))).hom).hom a =
        MvPolynomial.C a
      rw [← Scheme.ΓSpecIso_inv_naturality_assoc]
      simp
    have hψInv_C : ∀ a : A, ψInv.hom (MvPolynomial.C a) = f1 a := by
      intro a
      rw [← hψ_f1 a]
      exact congrArg (fun g : C ⟶ C => g.hom (f1 a)) hψ_comp
    let pC : MvPolynomial PUnit.{u + 1} A := ψ.hom c
    have hc_eq : c = MvPolynomial.eval₂ f1 (fun _ => tV) pC := by
      have hc1 : c = ψInv.hom pC := by
        exact (congrArg (fun g : C ⟶ C => g.hom c) hψ_comp).symm
      rw [hc1]
      induction pC using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.eval₂_C]
        exact hψInv_C a
      | add p q hp hq =>
        rw [map_add, MvPolynomial.eval₂_add, hp, hq]
      | mul_X p i hp =>
        cases i
        rw [map_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp, hψInv_X]
    have hceval : f2 c = MvPolynomial.eval₂ (f2.comp f1) (fun _ => f2 tV) pC := by
      rw [hc_eq, MvPolynomial.hom_eval₂]
    rw [hceval]
    induction pC using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.eval₂_C]
      exact isIntegral_algebraMap
    | add p q hp hq =>
      simp only [MvPolynomial.eval₂_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      exact hp.mul htV_int
  obtain ⟨p, hpMonic, hpb⟩ := hf2 b
  let S : Subalgebra A B := integralClosure A B
  let f2S : C →+* S := f2.codRestrict S.toSubring (fun c => hC_int c)
  have hbS : IsIntegral S b := by
    refine ⟨p.map f2S, hpMonic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpb
  have : Algebra.IsIntegral A S := ⟨fun s => by
    obtain ⟨q, hqM, hq0⟩ := s.2
    refine ⟨q, hqM, Subtype.ext ?_⟩
    have hval := Polynomial.hom_eval₂ q (algebraMap A S) S.val.toRingHom s
    change (S.val.toRingHom) (Polynomial.eval₂ (algebraMap A S) s q) = 0
    rw [hval]
    exact hq0⟩
  exact isIntegral_trans b hbS

/-- When a projection `proj : V ⟶ X` represents a presheaf `F` on the big site of `X` via a
universal section `univ`, morphisms in each fibre of `V` are uniquely determined by their images
in `X`, and a morphism `k` in the fibre of `X` lifts to `V` iff it intertwines `univ`. -/
private theorem section_stack_lift_hom_unique
    {X V : StackInGroupoids.{u}}
    (proj : V.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (F : X.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ Type u)
    (univ : ((Pseudofunctor.CoGrothendieck.map proj).op ⋙ F).sections)
    (hEquiv :
      (let projection := (Pseudofunctor.CoGrothendieck.map proj).op
       let comparison : V.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ F.Elements :=
         { obj := fun y => ⟨univ.1 y⟩
           map := fun f => ⟨projection.map f, univ.2 f⟩
           map_id := fun y => Functor.Elements.Hom.ext (projection.map_id y)
           map_comp := fun f g => Functor.Elements.Hom.ext (projection.map_comp f g) }
       comparison.IsEquivalence))
    (B : Scheme.{u}) (v w : V.toSchPseudofunctor.obj (.mk (op B))) :
    (∀ a b : v ⟶ w,
      (proj.app (.mk (op B))).toFunctor.map a = (proj.app (.mk (op B))).toFunctor.map b →
      a = b) ∧
    (∀ (k : (proj.app (.mk (op B))).toFunctor.obj v ⟶ (proj.app (.mk (op B))).toFunctor.obj w),
      univ.1 (op ⟨B, v⟩) =
        F.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor B).map k).op
          (univ.1 (op ⟨B, w⟩)) →
      ∃ φ : v ⟶ w, (proj.app (.mk (op B))).toFunctor.map φ = k) ∧
    (∀ (φ : v ⟶ w),
      univ.1 (op ⟨B, v⟩) =
        F.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor B).map
          ((proj.app (.mk (op B))).toFunctor.map φ)).op
          (univ.1 (op ⟨B, w⟩))) := by
  let projection := (Pseudofunctor.CoGrothendieck.map proj).op
  let comparison : V.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ F.Elements :=
    { obj := fun y => ⟨univ.1 y⟩
      map := fun f => ⟨projection.map f, univ.2 f⟩
      map_id := fun y => Functor.Elements.Hom.ext (projection.map_id y)
      map_comp := fun f g => Functor.Elements.Hom.ext (projection.map_comp f g) }
  have : comparison.IsEquivalence := hEquiv
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    let aC := (Pseudofunctor.CoGrothendieck.ι V.toSchPseudofunctor B).map a
    let bC := (Pseudofunctor.CoGrothendieck.ι V.toSchPseudofunctor B).map b
    have hcomp_eq : comparison.map aC.op = comparison.map bC.op := by
      apply Functor.Elements.Hom.ext
      apply congrArg Quiver.Hom.op
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
      change ((Pseudofunctor.CoGrothendieck.map proj).map aC).fiber =
        ((Pseudofunctor.CoGrothendieck.map proj).map bC).fiber ≫ eqToHom rfl
      rw [eqToHom_refl, Category.comp_id,
        Pseudofunctor.CoGrothendieck.map_map_fiber,
        Pseudofunctor.CoGrothendieck.map_map_fiber]
      change (proj.app (.mk (op B))).toFunctor.map aC.fiber ≫
          (proj.naturality (𝟙 (LocallyDiscrete.mk (op B)))).hom.toNatTrans.app _ =
        (proj.app (.mk (op B))).toFunctor.map bC.fiber ≫
          (proj.naturality (𝟙 (LocallyDiscrete.mk (op B)))).hom.toNatTrans.app _
      have haC : aC.fiber = a ≫ (V.toSchPseudofunctor.mapId (.mk (op B))).inv.toNatTrans.app w := rfl
      have hbC : bC.fiber = b ≫ (V.toSchPseudofunctor.mapId (.mk (op B))).inv.toNatTrans.app w := rfl
      rw [haC, hbC]
      change (proj.app (.mk (op B))).toFunctor.map
            (a ≫ (V.toSchPseudofunctor.mapId (.mk (op B))).inv.toNatTrans.app w) ≫ _ =
          (proj.app (.mk (op B))).toFunctor.map
            (b ≫ (V.toSchPseudofunctor.mapId (.mk (op B))).inv.toNatTrans.app w) ≫ _
      rw [Functor.map_comp, Functor.map_comp, hab]
    have h := Quiver.Hom.op_inj (comparison.map_injective hcomp_eq)
    have hf : aC.fiber = bC.fiber := by
      have hcongr := Pseudofunctor.CoGrothendieck.Hom.congr h
      change aC.fiber = bC.fiber ≫ eqToHom rfl at hcongr
      rw [eqToHom_refl, Category.comp_id] at hcongr
      exact hcongr
    exact (cancel_mono ((V.toSchPseudofunctor.mapId (.mk (op B))).inv.toNatTrans.app w)).mp hf
  · intro k hk
    let kC : (Pseudofunctor.CoGrothendieck.map proj).obj ⟨B, v⟩ ⟶
        (Pseudofunctor.CoGrothendieck.map proj).obj ⟨B, w⟩ :=
      (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor B).map k
    let kEl : comparison.obj (op ⟨B, w⟩) ⟶ comparison.obj (op ⟨B, v⟩) :=
      ⟨kC.op, hk.symm⟩
    let φOp := comparison.preimage kEl
    have hφ := comparison.map_preimage kEl
    have hproj : (Pseudofunctor.CoGrothendieck.map proj).map φOp.unop = kC :=
      Quiver.Hom.op_inj (congrArg Functor.Elements.Hom.hom hφ)
    have haux : ∀ (b : B ⟶ B) (hb : b = 𝟙 B)
        (fib : v ⟶ (V.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj w),
        (Pseudofunctor.CoGrothendieck.map proj).map
          (⟨b, fib⟩ : (⟨B, v⟩ : V.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨B, w⟩) = kC →
        ∃ φ : v ⟶ w, (proj.app (.mk (op B))).toFunctor.map φ = k := by
      rintro _ rfl fib hfib
      let φ : v ⟶ w :=
        fib ≫ (V.toSchPseudofunctor.mapId (.mk (op B))).hom.toNatTrans.app w
      refine ⟨φ, ?_⟩
      have hcongr := Pseudofunctor.CoGrothendieck.Hom.congr hfib
      change ((Pseudofunctor.CoGrothendieck.map proj).map
          (⟨𝟙 B, fib⟩ : (⟨B, v⟩ : V.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨B, w⟩)).fiber =
        kC.fiber ≫ eqToHom rfl at hcongr
      rw [eqToHom_refl, Category.comp_id] at hcongr
      have hleft : ((Pseudofunctor.CoGrothendieck.map proj).map
          (⟨𝟙 B, fib⟩ : (⟨B, v⟩ : V.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨B, w⟩)).fiber =
          (proj.app (.mk (op B))).toFunctor.map φ ≫
            (X.toSchPseudofunctor.mapId (.mk (op B))).inv.toNatTrans.app
              ((proj.app (.mk (op B))).toFunctor.obj w) := by
        rw [Pseudofunctor.CoGrothendieck.map_map_fiber]
        change (proj.app (.mk (op B))).toFunctor.map fib ≫
            (proj.naturality (𝟙 (LocallyDiscrete.mk (op B)))).hom.toNatTrans.app w = _
        rw [Pseudofunctor.StrongTrans.naturality_id_hom_app proj (.mk (op B)) w]
        change (proj.app (.mk (op B))).toFunctor.map fib ≫
            ((proj.app (.mk (op B))).toFunctor.map
              ((V.toSchPseudofunctor.mapId (.mk (op B))).hom.toNatTrans.app w) ≫
            (X.toSchPseudofunctor.mapId (.mk (op B))).inv.toNatTrans.app
              ((proj.app (.mk (op B))).toFunctor.obj w)) = _
        rw [← Category.assoc]
        exact congrArg (· ≫ _)
          ((proj.app (.mk (op B))).toFunctor.map_comp fib
            ((V.toSchPseudofunctor.mapId (.mk (op B))).hom.toNatTrans.app w)).symm
      rw [hleft] at hcongr
      exact (cancel_mono
        ((X.toSchPseudofunctor.mapId (.mk (op B))).inv.toNatTrans.app
          ((proj.app (.mk (op B))).toFunctor.obj w))).mp hcongr
    exact haux φOp.unop.base (congrArg Pseudofunctor.CoGrothendieck.Hom.base hproj)
      φOp.unop.fiber hproj
  · intro φ
    let φC := (Pseudofunctor.CoGrothendieck.ι V.toSchPseudofunctor B).map φ
    have h := univ.2 φC.op
    have hmap : (Pseudofunctor.CoGrothendieck.map proj).map φC =
        (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor B).map
          ((proj.app (.mk (op B))).toFunctor.map φ) := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
      change ((proj.app (.mk (op B))).toFunctor.map
            (φ ≫ (V.toSchPseudofunctor.mapId (.mk (op B))).inv.toNatTrans.app w) ≫
          (proj.naturality (𝟙 (LocallyDiscrete.mk (op B)))).hom.toNatTrans.app w) =
        ((proj.app (.mk (op B))).toFunctor.map φ ≫
          (X.toSchPseudofunctor.mapId (.mk (op B))).inv.toNatTrans.app _) ≫ eqToHom rfl
      rw [eqToHom_refl, Category.comp_id, CategoryTheory.Functor.map_comp, Category.assoc]
      have hnat := Pseudofunctor.StrongTrans.naturality_id_hom_app proj (.mk (op B)) w
      rw [hnat]
      have hinv : (V.toSchPseudofunctor.mapId (.mk (op B))).inv.toNatTrans.app w ≫
          (V.toSchPseudofunctor.mapId (.mk (op B))).hom.toNatTrans.app w = 𝟙 w :=
        congrArg (fun τ => τ.toNatTrans.app w)
          (V.toSchPseudofunctor.mapId (.mk (op B))).inv_hom_id
      have hmid : (proj.app (.mk (op B))).toFunctor.map φ ≫
          (proj.app (.mk (op B))).toFunctor.map
            ((V.toSchPseudofunctor.mapId (.mk (op B))).inv.toNatTrans.app w) ≫
          (proj.app (.mk (op B))).toFunctor.map
            ((V.toSchPseudofunctor.mapId (.mk (op B))).hom.toNatTrans.app w) =
          (proj.app (.mk (op B))).toFunctor.map φ := by
        rw [← CategoryTheory.Functor.map_comp, hinv, CategoryTheory.Functor.map_id, Category.comp_id]
      have hmid' := congrArg (· ≫ (X.toSchPseudofunctor.mapId (.mk (op B))).inv.toNatTrans.app
        ((proj.app (.mk (op B))).toFunctor.obj w)) hmid
      simpa only [Category.assoc] using hmid'
    change F.map ((Pseudofunctor.CoGrothendieck.map proj).map φC).op _ = _ at h
    rw [hmap] at h
    exact h.symm

/-- Given a morphism of stacks `proj : V ⟶ X` representing a presheaf `F` on the big site of
`X` via a universal section `univ` (i.e., the comparison functor `V.CoGrothendieckᵒᵖ ⥤ F.Elements`
is an equivalence), any two morphisms `g₁ g₂ : Y ⟶ V` whose projections to `X` are isomorphic
by a strong-transformation isomorphism intertwining their pulled-back universal sections are
themselves isomorphic as strong transformations. -/
private theorem strongTrans_iso_of_represents
    {Y X V : StackInGroupoids.{u}}
    (proj : V.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (F : X.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ Type u)
    (univ : ((Pseudofunctor.CoGrothendieck.map proj).op ⋙ F).sections)
    (hEquiv :
      (let projection := (Pseudofunctor.CoGrothendieck.map proj).op
       let comparison : V.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ F.Elements :=
         { obj := fun y => ⟨univ.1 y⟩
           map := fun f => ⟨projection.map f, univ.2 f⟩
           map_id := fun y => Functor.Elements.Hom.ext (projection.map_id y)
           map_comp := fun f g => Functor.Elements.Hom.ext (projection.map_comp f g) }
       comparison.IsEquivalence))
    (g₁ g₂ : Y.toSchPseudofunctor ⟶ V.toSchPseudofunctor)
    (α : @Iso (Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      (g₁.vcomp proj) (g₂.vcomp proj))
    (hsec : ∀ (B : Scheme.{u}) (y : Y.toSchPseudofunctor.obj (.mk (op B))),
      univ.1 (op ⟨B, (g₁.app (.mk (op B))).toFunctor.obj y⟩) =
        F.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor B).map
          ((α.hom.as.app (.mk (op B))).toNatTrans.app y)).op
          (univ.1 (op ⟨B, (g₂.app (.mk (op B))).toFunctor.obj y⟩))) :
    Nonempty (@Iso (Y.toSchPseudofunctor ⟶ V.toSchPseudofunctor)
      CategoryTheory.Pseudofunctor.StrongTrans.homCategory g₁ g₂) := by
  let projection := (Pseudofunctor.CoGrothendieck.map proj).op
  let comparison : V.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ F.Elements :=
    { obj := fun y => ⟨univ.1 y⟩
      map := fun f => ⟨projection.map f, univ.2 f⟩
      map_id := fun y => Functor.Elements.Hom.ext (projection.map_id y)
      map_comp := fun f g => Functor.Elements.Hom.ext (projection.map_comp f g) }
  have : comparison.IsEquivalence := hEquiv
  have hfid : ∀ (B : Scheme.{u}) (v w : V.toSchPseudofunctor.obj (.mk (op B))) (a b : v ⟶ w),
      (proj.app (.mk (op B))).toFunctor.map a = (proj.app (.mk (op B))).toFunctor.map b →
      a = b := by
    intro B v w a b hab
    let aC := (Pseudofunctor.CoGrothendieck.ι V.toSchPseudofunctor B).map a
    let bC := (Pseudofunctor.CoGrothendieck.ι V.toSchPseudofunctor B).map b
    have hcomp_eq : comparison.map aC.op = comparison.map bC.op := by
      apply Functor.Elements.Hom.ext
      apply congrArg Quiver.Hom.op
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
      change ((Pseudofunctor.CoGrothendieck.map proj).map aC).fiber =
        ((Pseudofunctor.CoGrothendieck.map proj).map bC).fiber ≫ eqToHom rfl
      rw [eqToHom_refl, Category.comp_id,
        Pseudofunctor.CoGrothendieck.map_map_fiber,
        Pseudofunctor.CoGrothendieck.map_map_fiber]
      change (proj.app (.mk (op B))).toFunctor.map aC.fiber ≫
          (proj.naturality (𝟙 (LocallyDiscrete.mk (op B)))).hom.toNatTrans.app _ =
        (proj.app (.mk (op B))).toFunctor.map bC.fiber ≫
          (proj.naturality (𝟙 (LocallyDiscrete.mk (op B)))).hom.toNatTrans.app _
      have haC : aC.fiber = a ≫ (V.toSchPseudofunctor.mapId (.mk (op B))).inv.toNatTrans.app w := rfl
      have hbC : bC.fiber = b ≫ (V.toSchPseudofunctor.mapId (.mk (op B))).inv.toNatTrans.app w := rfl
      rw [haC, hbC]
      change (proj.app (.mk (op B))).toFunctor.map
            (a ≫ (V.toSchPseudofunctor.mapId (.mk (op B))).inv.toNatTrans.app w) ≫ _ =
          (proj.app (.mk (op B))).toFunctor.map
            (b ≫ (V.toSchPseudofunctor.mapId (.mk (op B))).inv.toNatTrans.app w) ≫ _
      rw [Functor.map_comp, Functor.map_comp, hab]
    have h := Quiver.Hom.op_inj (comparison.map_injective hcomp_eq)
    have hf : aC.fiber = bC.fiber := by
      have hcongr := Pseudofunctor.CoGrothendieck.Hom.congr h
      change aC.fiber = bC.fiber ≫ eqToHom rfl at hcongr
      rw [eqToHom_refl, Category.comp_id] at hcongr
      exact hcongr
    exact (cancel_mono ((V.toSchPseudofunctor.mapId (.mk (op B))).inv.toNatTrans.app w)).mp hf
  -- Helper: lift a fibre morphism `k : proj(v) ⟶ proj(w)` intertwining `univ` to `v ⟶ w`.
  have liftHom : ∀ (B : Scheme.{u}) (v w : V.toSchPseudofunctor.obj (.mk (op B)))
      (k : (proj.app (.mk (op B))).toFunctor.obj v ⟶ (proj.app (.mk (op B))).toFunctor.obj w),
      univ.1 (op ⟨B, v⟩) =
        F.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor B).map k).op
          (univ.1 (op ⟨B, w⟩)) →
      ∃ φ : v ⟶ w, (proj.app (.mk (op B))).toFunctor.map φ = k := by
    intro B v w k hk
    let kC : (Pseudofunctor.CoGrothendieck.map proj).obj ⟨B, v⟩ ⟶
        (Pseudofunctor.CoGrothendieck.map proj).obj ⟨B, w⟩ :=
      (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor B).map k
    let kEl : comparison.obj (op ⟨B, w⟩) ⟶ comparison.obj (op ⟨B, v⟩) :=
      ⟨kC.op, hk.symm⟩
    let φOp := comparison.preimage kEl
    have hφ := comparison.map_preimage kEl
    have hproj : (Pseudofunctor.CoGrothendieck.map proj).map φOp.unop = kC :=
      Quiver.Hom.op_inj (congrArg Functor.Elements.Hom.hom hφ)
    have haux : ∀ (b : B ⟶ B) (hb : b = 𝟙 B)
        (fib : v ⟶ (V.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj w),
        (Pseudofunctor.CoGrothendieck.map proj).map
          (⟨b, fib⟩ : (⟨B, v⟩ : V.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨B, w⟩) = kC →
        ∃ φ : v ⟶ w, (proj.app (.mk (op B))).toFunctor.map φ = k := by
      rintro _ rfl fib hfib
      let φ : v ⟶ w :=
        fib ≫ (V.toSchPseudofunctor.mapId (.mk (op B))).hom.toNatTrans.app w
      refine ⟨φ, ?_⟩
      have hcongr := Pseudofunctor.CoGrothendieck.Hom.congr hfib
      change ((Pseudofunctor.CoGrothendieck.map proj).map
          (⟨𝟙 B, fib⟩ : (⟨B, v⟩ : V.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨B, w⟩)).fiber =
        kC.fiber ≫ eqToHom rfl at hcongr
      rw [eqToHom_refl, Category.comp_id] at hcongr
      have hleft : ((Pseudofunctor.CoGrothendieck.map proj).map
          (⟨𝟙 B, fib⟩ : (⟨B, v⟩ : V.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨B, w⟩)).fiber =
          (proj.app (.mk (op B))).toFunctor.map φ ≫
            (X.toSchPseudofunctor.mapId (.mk (op B))).inv.toNatTrans.app
              ((proj.app (.mk (op B))).toFunctor.obj w) := by
        rw [Pseudofunctor.CoGrothendieck.map_map_fiber]
        change (proj.app (.mk (op B))).toFunctor.map fib ≫
            (proj.naturality (𝟙 (LocallyDiscrete.mk (op B)))).hom.toNatTrans.app w = _
        rw [Pseudofunctor.StrongTrans.naturality_id_hom_app proj (.mk (op B)) w]
        change (proj.app (.mk (op B))).toFunctor.map fib ≫
            ((proj.app (.mk (op B))).toFunctor.map
              ((V.toSchPseudofunctor.mapId (.mk (op B))).hom.toNatTrans.app w) ≫
            (X.toSchPseudofunctor.mapId (.mk (op B))).inv.toNatTrans.app
              ((proj.app (.mk (op B))).toFunctor.obj w)) = _
        rw [← Category.assoc]
        exact congrArg (· ≫ _)
          ((proj.app (.mk (op B))).toFunctor.map_comp fib
            ((V.toSchPseudofunctor.mapId (.mk (op B))).hom.toNatTrans.app w)).symm
      rw [hleft] at hcongr
      exact (cancel_mono
        ((X.toSchPseudofunctor.mapId (.mk (op B))).inv.toNatTrans.app
          ((proj.app (.mk (op B))).toFunctor.obj w))).mp hcongr
    exact haux φOp.unop.base (congrArg Pseudofunctor.CoGrothendieck.Hom.base hproj)
      φOp.unop.fiber hproj
  -- Lift components `α.hom` and `α.inv` on every fibre over `B`.
  have hcomp_exists : ∀ (B : Scheme.{u}) (y : Y.toSchPseudofunctor.obj (.mk (op B))),
      ∃ e : (g₁.app (.mk (op B))).toFunctor.obj y ≅ (g₂.app (.mk (op B))).toFunctor.obj y,
        (proj.app (.mk (op B))).toFunctor.map e.hom =
          (α.hom.as.app (.mk (op B))).toNatTrans.app y := by
    intro B y
    obtain ⟨φ0, hφ⟩ := liftHom B _ _ ((α.hom.as.app (.mk (op B))).toNatTrans.app y) (hsec B y)
    let φ : (g₁.app (.mk (op B))).toFunctor.obj y ⟶ (g₂.app (.mk (op B))).toFunctor.obj y := φ0
    have hinv_sec : univ.1 (op ⟨B, (g₂.app (.mk (op B))).toFunctor.obj y⟩) =
        F.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor B).map
          ((α.inv.as.app (.mk (op B))).toNatTrans.app y)).op
          (univ.1 (op ⟨B, (g₁.app (.mk (op B))).toFunctor.obj y⟩)) := by
      have hinv : (α.inv.as.app (.mk (op B))).toNatTrans.app y ≫
          (α.hom.as.app (.mk (op B))).toNatTrans.app y = 𝟙 _ :=
        congrArg (fun τ => (τ.as.app (.mk (op B))).toNatTrans.app y) α.inv_hom_id
      have h1 := congrArg (fun s =>
        F.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor B).map
          ((α.inv.as.app (.mk (op B))).toNatTrans.app y)).op s) (hsec B y)
      change _ = (F.map _ ≫ F.map _) _ at h1
      rw [← F.map_comp, ← op_comp,
        ← (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor B).map_comp, hinv,
        (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor B).map_id, op_id, F.map_id] at h1
      exact h1.symm
    obtain ⟨ψ0, hψ⟩ := liftHom B _ _ ((α.inv.as.app (.mk (op B))).toNatTrans.app y) hinv_sec
    let ψ : (g₂.app (.mk (op B))).toFunctor.obj y ⟶ (g₁.app (.mk (op B))).toFunctor.obj y := ψ0
    refine ⟨{ hom := φ
              inv := ψ
              hom_inv_id := hfid B _ _ _ _ (by
                rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
                change (proj.app (.mk (op B))).toFunctor.map φ0 ≫
                    (proj.app (.mk (op B))).toFunctor.map ψ0 = _
                rw [hφ, hψ]
                exact congrArg (fun τ => (τ.as.app (.mk (op B))).toNatTrans.app y) α.hom_inv_id)
              inv_hom_id := hfid B _ _ _ _ (by
                rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
                change (proj.app (.mk (op B))).toFunctor.map ψ0 ≫
                    (proj.app (.mk (op B))).toFunctor.map φ0 = _
                rw [hψ, hφ]
                exact congrArg (fun τ => (τ.as.app (.mk (op B))).toNatTrans.app y) α.inv_hom_id) },
      hφ⟩
  -- Build the `StrongTrans.isoMk` from `hcomp_exists`.
  choose e he using hcomp_exists
  refine ⟨Pseudofunctor.StrongTrans.isoMk
    (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun y => e b.as.unop y) (fun {y₁ y₂} u =>
      hfid b.as.unop _ _ _ _ (by
        simp only [Functor.map_comp, he]
        exact (α.hom.as.app b).toNatTrans.naturality u))))
    (fun {a b} f => by
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext y
      exact hfid b.as.unop _ _ _ _ (by
        have hnat := congrArg (fun τ => τ.toNatTrans.app y) (α.hom.as.naturality f)
        change (proj.app b).toFunctor.map
            ((e b.as.unop ((Y.toSchPseudofunctor.map f).toFunctor.obj y)).hom ≫
              (g₂.naturality f).hom.toNatTrans.app y) =
          (proj.app b).toFunctor.map
            ((g₁.naturality f).hom.toNatTrans.app y ≫
              (V.toSchPseudofunctor.map f).toFunctor.map (e a.as.unop y).hom)
        change (α.hom.as.app b).toNatTrans.app ((Y.toSchPseudofunctor.map f).toFunctor.obj y) ≫
            ((g₂ ≫ proj).naturality f).hom.toNatTrans.app y =
          ((g₁ ≫ proj).naturality f).hom.toNatTrans.app y ≫
            (X.toSchPseudofunctor.map f).toFunctor.map ((α.hom.as.app a).toNatTrans.app y) at hnat
        rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
          Pseudofunctor.StrongTrans.comp_naturality_hom_app] at hnat
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, he]
        have hsq := (proj.naturality f).hom.toNatTrans.naturality (e a.as.unop y).hom
        change (proj.app b).toFunctor.map ((V.toSchPseudofunctor.map f).toFunctor.map (e a.as.unop y).hom) ≫
            (proj.naturality f).hom.toNatTrans.app ((g₂.app a).toFunctor.obj y) =
          (proj.naturality f).hom.toNatTrans.app ((g₁.app a).toFunctor.obj y) ≫
            (X.toSchPseudofunctor.map f).toFunctor.map
              ((proj.app a).toFunctor.map (e a.as.unop y).hom) at hsq
        rw [he] at hsq
        apply (cancel_mono ((proj.naturality f).hom.toNatTrans.app
          ((g₂.app a).toFunctor.obj y))).mp
        rw [Category.assoc, hsq]
        have hL :
            ((α.hom.as.app b).toNatTrans.app ((Y.toSchPseudofunctor.map f).toFunctor.obj y) ≫
              (proj.app b).toFunctor.map ((g₂.naturality f).hom.toNatTrans.app y)) ≫
              (proj.naturality f).hom.toNatTrans.app ((g₂.app a).toFunctor.obj y) =
            (α.hom.as.app b).toNatTrans.app ((Y.toSchPseudofunctor.map f).toFunctor.obj y) ≫
              (proj.app b).toFunctor.map ((g₂.naturality f).hom.toNatTrans.app y) ≫
              (proj.naturality f).hom.toNatTrans.app ((g₂.app a).toFunctor.obj y) :=
          Category.assoc _ _ _
        have hR :
            ((proj.app b).toFunctor.map ((g₁.naturality f).hom.toNatTrans.app y) ≫
              (proj.naturality f).hom.toNatTrans.app ((g₁.app a).toFunctor.obj y)) ≫
              (X.toSchPseudofunctor.map f).toFunctor.map ((α.hom.as.app a).toNatTrans.app y) =
            (proj.app b).toFunctor.map ((g₁.naturality f).hom.toNatTrans.app y) ≫
              (proj.naturality f).hom.toNatTrans.app ((g₁.app a).toFunctor.obj y) ≫
              (X.toSchPseudofunctor.map f).toFunctor.map ((α.hom.as.app a).toNatTrans.app y) :=
          Category.assoc _ _ _
        exact hL.trans (hnat.trans hR)))⟩

/-- The composition of two strong transformations that are representable by finite schemes
over every test scheme is again representable by finite schemes over every test scheme. -/
private theorem isRepresentableWith_finScheme_comp {A B C : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom A B) (g : StackInGroupoids.Hom B C)
    (hf : IsRepresentableWith (fun _ _ q => MorphismProperty.presheaf @IsFinite q) f)
    (hg : IsRepresentableWith (fun _ _ q => MorphismProperty.presheaf @IsFinite q) g) :
    IsRepresentableWith (fun _ _ q => MorphismProperty.presheaf @IsFinite q) (f.vcomp g) := by
  refine ⟨A.isGroupoid, C.isGroupoid, fun T0 t0 => ?_⟩
  obtain ⟨Rg, hRg_fin⟩ := hg.2.2 T0 t0
  obtain ⟨U, eU, hUfin⟩ := (IntegralSubstack.finite_presheaf_iff Rg.toBase).mp hRg_fin
  let qg : U ⟶ T0 := yoneda.preimage (eU.hom ≫ Rg.toBase)
  have : IsFinite qg := hUfin
  let eUg : (schemeStack U).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} g t0 :=
    (HodgeAtoms.Stack.ofPresheafHom eU.hom).vcomp Rg.bicategoricalEquivalence.hom
  have heUg_eq : ∀ b : Scheme.{u}ᵒᵖ, (eUg.app ⟨b⟩).toFunctor.IsEquivalence := fun b => by
    have h1 : ((HodgeAtoms.Stack.ofPresheafHom eU.hom).app ⟨b⟩).toFunctor.IsEquivalence := by
      refine Functor.IsEquivalence.mk' ((HodgeAtoms.Stack.ofPresheafHom eU.inv).app ⟨b⟩).toFunctor
        (NatIso.ofComponents (fun z => eqToIso (by
          rcases z with ⟨⟨z⟩⟩
          apply ULift.ext; apply Discrete.ext
          exact (congrFun (congrArg (fun τ => τ.app b) eU.hom_inv_id) z).symm))
          (fun {z₁ z₂} _ => Subsingleton.elim (α := z₁.down ⟶
            ((((HodgeAtoms.Stack.ofPresheafHom eU.hom).app ⟨b⟩).toFunctor ⋙
              ((HodgeAtoms.Stack.ofPresheafHom eU.inv).app ⟨b⟩).toFunctor).obj z₂).down) _ _))
        (NatIso.ofComponents (fun z => eqToIso (by
          rcases z with ⟨⟨z⟩⟩
          apply ULift.ext; apply Discrete.ext
          exact congrFun (congrArg (fun τ => τ.app b) eU.inv_hom_id) z))
          (fun {z₁ z₂} _ => Subsingleton.elim (α :=
            ((((HodgeAtoms.Stack.ofPresheafHom eU.inv).app ⟨b⟩).toFunctor ⋙
              ((HodgeAtoms.Stack.ofPresheafHom eU.hom).app ⟨b⟩).toFunctor).obj z₁).down ⟶
              z₂.down) _ _))
    have h2 : (Rg.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor.IsEquivalence :=
      Rg.isEquivalence b
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h1 h2
  let uB : (schemeStack U).toSchPseudofunctor ⟶ B.toSchPseudofunctor :=
    eUg.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t0)
  obtain ⟨Rf, hRf_fin⟩ := hf.2.2 U uB
  obtain ⟨S, eS, hSfin⟩ := (IntegralSubstack.finite_presheaf_iff Rf.toBase).mp hRf_fin
  let qf : S ⟶ U := yoneda.preimage (eS.hom ≫ Rf.toBase)
  have : IsFinite qf := hSfin
  let eSf : (schemeStack S).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f uB :=
    (HodgeAtoms.Stack.ofPresheafHom eS.hom).vcomp Rf.bicategoricalEquivalence.hom
  have heSf_eq : ∀ b : Scheme.{u}ᵒᵖ, (eSf.app ⟨b⟩).toFunctor.IsEquivalence := fun b => by
    have h1 : ((HodgeAtoms.Stack.ofPresheafHom eS.hom).app ⟨b⟩).toFunctor.IsEquivalence := by
      refine Functor.IsEquivalence.mk' ((HodgeAtoms.Stack.ofPresheafHom eS.inv).app ⟨b⟩).toFunctor
        (NatIso.ofComponents (fun z => eqToIso (by
          rcases z with ⟨⟨z⟩⟩
          apply ULift.ext; apply Discrete.ext
          exact (congrFun (congrArg (fun τ => τ.app b) eS.hom_inv_id) z).symm))
          (fun {z₁ z₂} _ => Subsingleton.elim (α := z₁.down ⟶
            ((((HodgeAtoms.Stack.ofPresheafHom eS.hom).app ⟨b⟩).toFunctor ⋙
              ((HodgeAtoms.Stack.ofPresheafHom eS.inv).app ⟨b⟩).toFunctor).obj z₂).down) _ _))
        (NatIso.ofComponents (fun z => eqToIso (by
          rcases z with ⟨⟨z⟩⟩
          apply ULift.ext; apply Discrete.ext
          exact congrFun (congrArg (fun τ => τ.app b) eS.inv_hom_id) z))
          (fun {z₁ z₂} _ => Subsingleton.elim (α :=
            ((((HodgeAtoms.Stack.ofPresheafHom eS.inv).app ⟨b⟩).toFunctor ⋙
              ((HodgeAtoms.Stack.ofPresheafHom eS.hom).app ⟨b⟩).toFunctor).obj z₁).down ⟶
              z₂.down) _ _))
    have h2 : (Rf.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor.IsEquivalence :=
      Rf.isEquivalence b
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h1 h2
  let liftMid : TauCeti.Stack.twoFiberProduct.{u + 1, u} f uB ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t0) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t0)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f uB)
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f uB).vcomp eUg)
      (TauCeti.Stack.twoFiberProduct.iso f uB ≪≫
        (Bicategory.associator (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f uB) eUg
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t0)).symm)
  have hliftMid_eq : ∀ b : Scheme.{u}ᵒᵖ, (liftMid.app ⟨b⟩).toFunctor.IsEquivalence := fun b => by
    have := heUg_eq b
    let EU := (eUg.app ⟨b⟩).toFunctor.asEquivalence
    let invF : Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t0).app ⟨b⟩).toFunctor ⥤
        Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor (uB.app ⟨b⟩).toFunctor :=
      { obj := fun x =>
          { fst := x.fst
            snd := EU.inverse.obj x.snd
            iso := x.iso ≪≫
              ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t0).app ⟨b⟩).toFunctor.mapIso
                (EU.counitIso.app x.snd).symm }
        map := fun α =>
          { fst := α.fst
            snd := EU.inverse.map α.snd
            w := by
              have hw := α.w
              have hnat : α.snd ≫ EU.counitIso.inv.app _ =
                  EU.counitIso.inv.app _ ≫ EU.functor.map (EU.inverse.map α.snd) :=
                EU.counitIso.inv.naturality α.snd
              change (f.app ⟨b⟩).toFunctor.map α.fst ≫
                  (_ ≫ ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t0).app ⟨b⟩).toFunctor.map
                    (EU.counitIso.inv.app _)) =
                (_ ≫ ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t0).app ⟨b⟩).toFunctor.map
                  (EU.counitIso.inv.app _)) ≫
                  ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t0).app ⟨b⟩).toFunctor.map
                    (EU.functor.map (EU.inverse.map α.snd))
              rw [← Category.assoc, hw, Category.assoc, Category.assoc,
                ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
              exact congrArg (fun k => _ ≫
                ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t0).app ⟨b⟩).toFunctor.map k)
                hnat }
        map_id := fun x => by
          apply Limits.CategoricalPullback.hom_ext
          · rfl
          · change EU.inverse.map (𝟙 x.snd) = 𝟙 (EU.inverse.obj x.snd)
            exact EU.inverse.map_id x.snd
        map_comp := fun α β => by
          apply Limits.CategoricalPullback.hom_ext
          · rfl
          · change EU.inverse.map (α.snd ≫ β.snd) = EU.inverse.map α.snd ≫ EU.inverse.map β.snd
            exact EU.inverse.map_comp α.snd β.snd }
    refine Functor.IsEquivalence.mk' invF
      (NatIso.ofComponents
        (fun x => Limits.CategoricalPullback.mkIso (Iso.refl _) (EU.unitIso.app x.snd) (by
          have htri : EU.functor.map (EU.unitIso.hom.app x.snd) ≫
              EU.counitIso.hom.app (EU.functor.obj x.snd) = 𝟙 (EU.functor.obj x.snd) :=
            EU.functor_unitIso_comp x.snd
          have hci : EU.counitIso.hom.app (EU.functor.obj x.snd) ≫
              EU.counitIso.inv.app (EU.functor.obj x.snd) = 𝟙 _ :=
            (EU.counitIso.app (EU.functor.obj x.snd)).hom_inv_id
          have hinv : EU.counitIso.inv.app (EU.functor.obj x.snd) =
              EU.functor.map (EU.unitIso.hom.app x.snd) := by
            calc EU.counitIso.inv.app (EU.functor.obj x.snd)
                = 𝟙 (EU.functor.obj x.snd) ≫ EU.counitIso.inv.app (EU.functor.obj x.snd) :=
                    (Category.id_comp _).symm
              _ = (EU.functor.map (EU.unitIso.hom.app x.snd) ≫
                    EU.counitIso.hom.app (EU.functor.obj x.snd)) ≫
                    EU.counitIso.inv.app (EU.functor.obj x.snd) := by rw [htri]
              _ = EU.functor.map (EU.unitIso.hom.app x.snd) := by
                  rw [Category.assoc, hci]
                  exact Category.comp_id _
          change (f.app ⟨b⟩).toFunctor.map (𝟙 x.fst) ≫
              ((x.iso.hom ≫ 𝟙 _) ≫
                ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t0).app ⟨b⟩).toFunctor.map
                  (EU.counitIso.inv.app (EU.functor.obj x.snd))) =
            x.iso.hom ≫ ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t0).app ⟨b⟩).toFunctor.map
              (EU.functor.map (EU.unitIso.hom.app x.snd))
          rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, hinv]))
        (fun α => by
          apply Limits.CategoricalPullback.hom_ext
          · change α.fst ≫ 𝟙 _ = 𝟙 _ ≫ α.fst; rw [Category.comp_id, Category.id_comp]
          · exact EU.unitIso.hom.naturality α.snd))
      (NatIso.ofComponents
        (fun y => Limits.CategoricalPullback.mkIso (Iso.refl _) (EU.counitIso.app y.snd) (by
          have hic : EU.counitIso.inv.app y.snd ≫ EU.counitIso.hom.app y.snd = 𝟙 y.snd :=
            (EU.counitIso.app y.snd).inv_hom_id
          change (f.app ⟨b⟩).toFunctor.map (𝟙 y.fst) ≫ y.iso.hom =
            ((y.iso.hom ≫
              ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t0).app ⟨b⟩).toFunctor.map
                (EU.counitIso.inv.app y.snd)) ≫ 𝟙 _) ≫
              ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t0).app ⟨b⟩).toFunctor.map
                (EU.counitIso.hom.app y.snd)
          rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
            Category.assoc, ← CategoryTheory.Functor.map_comp, hic,
            CategoryTheory.Functor.map_id, Category.comp_id]))
        (fun α => by
          apply Limits.CategoricalPullback.hom_ext
          · change α.fst ≫ 𝟙 _ = 𝟙 _ ≫ α.fst; rw [Category.comp_id, Category.id_comp]
          · exact EU.counitIso.hom.naturality α.snd))
  let Φ : (schemeStack S).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} (f.vcomp g) t0 :=
    (eSf.vcomp liftMid).vcomp
      (TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} g t0 f)
  have hΦ_eq : ∀ b : Scheme.{u}ᵒᵖ, (Φ.app ⟨b⟩).toFunctor.IsEquivalence := fun b => by
    have h12 := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (heSf_eq b) (hliftMid_eq b)
    have h3 := TauCeti.Stack.twoFiberProduct.isEquivalence_pullbackRightPullbackFst_app.{u + 1, u}
      g t0 f ⟨b⟩
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h12 h3
  let Q : SpaceRep (f.vcomp g) t0 :=
    { space := yoneda.obj S
      isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj S
      equiv := fun b => (Φ.app ⟨b⟩).toFunctor
      isEquivalence := hΦ_eq
      naturality := fun {b b'} u => Cat.Hom.toNatIso (Φ.naturality u.toLoc) }
  have hQbase : Q.toBase = yoneda.map (qf ≫ qg) := by
    ext b s
    change Q.toBase.app b s = (yoneda.map (qf ≫ qg)).app b s
    rw [SpaceRep.toBase_app Q b s]
    have h2 : (((eSf.app ⟨b⟩).toFunctor.obj ⟨⟨s⟩⟩).snd).down.as = s ≫ qf := by
      have hb := SpaceRep.toBase_app Rf b (eS.hom.app b s)
      have hm : (eS.hom ≫ Rf.toBase).app b s = (yoneda.map qf).app b s := by
        rw [show yoneda.map qf = eS.hom ≫ Rf.toBase from yoneda.map_preimage _]
      exact hb.symm.trans hm
    have h3 : ((Φ.app ⟨b⟩).toFunctor.obj ⟨⟨s⟩⟩).snd.down.as =
        ((Rg.equiv b).obj ⟨⟨eU.hom.app b (s ≫ qf)⟩⟩).snd.down.as := by
      change ((Rg.equiv b).obj ⟨⟨eU.hom.app b (((eSf.app ⟨b⟩).toFunctor.obj ⟨⟨s⟩⟩).snd.down.as)⟩⟩).snd.down.as = _
      rw [h2]
    have h4 : ((Rg.equiv b).obj ⟨⟨eU.hom.app b (s ≫ qf)⟩⟩).snd.down.as = (s ≫ qf) ≫ qg := by
      have hb := SpaceRep.toBase_app Rg b (eU.hom.app b (s ≫ qf))
      have hm : (eU.hom ≫ Rg.toBase).app b (s ≫ qf) = (yoneda.map qg).app b (s ≫ qf) := by
        rw [show yoneda.map qg = eU.hom ≫ Rg.toBase from yoneda.map_preimage _]
      exact hb.symm.trans hm
    exact h3.trans (h4.trans (Category.assoc s qf qg))
  refine ⟨Q, (IntegralSubstack.finite_presheaf_iff Q.toBase).mpr ⟨S, Iso.refl _, ?_⟩⟩
  change IsFinite (yoneda.preimage (𝟙 (yoneda.obj S) ≫ Q.toBase))
  rw [Category.id_comp, hQbase, yoneda.preimage_map]
  infer_instance

/-- Transfer a `SpaceRep` across a fibrewise bijection between categorical pullbacks whose
comparison maps are faithful over a projection `proj`, compatible with base projection `πU`
and restriction along scheme morphisms. -/
private noncomputable def spaceRep_of_pullback_bij
    {V X : StackInGroupoids.{u}}
    (proj : V.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hfaith : ∀ (B : Scheme.{u}) (v w : V.toSchPseudofunctor.obj (.mk (op B)))
      (a b : v ⟶ w),
      (proj.app (.mk (op B))).toFunctor.map a = (proj.app (.mk (op B))).toFunctor.map b → a = b)
    {S1 S2 U U' : Scheme.{u}}
    (f : (schemeStack S1).toSchPseudofunctor ⟶ V.toSchPseudofunctor)
    (j : (schemeStack S2).toSchPseudofunctor ⟶ V.toSchPseudofunctor)
    (u' : (schemeStack U').toSchPseudofunctor ⟶ V.toSchPseudofunctor)
    (u : (schemeStack U).toSchPseudofunctor ⟶ V.toSchPseudofunctor)
    (R' : SpaceRep f u')
    (πU : U' ⟶ U)
    (ψ_obj : ∀ bo : Scheme.{u}ᵒᵖ,
      Limits.CategoricalPullback (f.app ⟨bo⟩).toFunctor (u'.app ⟨bo⟩).toFunctor →
      Limits.CategoricalPullback (j.app ⟨bo⟩).toFunctor (u.app ⟨bo⟩).toFunctor)
    (ψ_inv_obj : ∀ bo : Scheme.{u}ᵒᵖ,
      Limits.CategoricalPullback (j.app ⟨bo⟩).toFunctor (u.app ⟨bo⟩).toFunctor →
      Limits.CategoricalPullback (f.app ⟨bo⟩).toFunctor (u'.app ⟨bo⟩).toFunctor)
    (hψ_snd : ∀ bo p, (ψ_obj bo p).snd.down.as = p.snd.down.as ≫ πU)
    (hunit_fst : ∀ bo p, (ψ_inv_obj bo (ψ_obj bo p)).fst = p.fst)
    (hunit_snd : ∀ bo p, (ψ_inv_obj bo (ψ_obj bo p)).snd = p.snd)
    (hunit_proj : ∀ bo p,
      (proj.app ⟨bo⟩).toFunctor.map (ψ_inv_obj bo (ψ_obj bo p)).iso.hom =
        eqToHom (congrArg (fun x => (proj.app ⟨bo⟩).toFunctor.obj ((f.app ⟨bo⟩).toFunctor.obj x))
            (hunit_fst bo p)) ≫
          (proj.app ⟨bo⟩).toFunctor.map p.iso.hom ≫
          eqToHom (congrArg (fun x => (proj.app ⟨bo⟩).toFunctor.obj ((u'.app ⟨bo⟩).toFunctor.obj x))
            (hunit_snd bo p)).symm)
    (hcounit_fst : ∀ bo q, (ψ_obj bo (ψ_inv_obj bo q)).fst = q.fst)
    (hcounit_snd : ∀ bo q, (ψ_obj bo (ψ_inv_obj bo q)).snd = q.snd)
    (hcounit_proj : ∀ bo q,
      (proj.app ⟨bo⟩).toFunctor.map (ψ_obj bo (ψ_inv_obj bo q)).iso.hom =
        eqToHom (congrArg (fun x => (proj.app ⟨bo⟩).toFunctor.obj ((j.app ⟨bo⟩).toFunctor.obj x))
            (hcounit_fst bo q)) ≫
          (proj.app ⟨bo⟩).toFunctor.map q.iso.hom ≫
          eqToHom (congrArg (fun x => (proj.app ⟨bo⟩).toFunctor.obj ((u.app ⟨bo⟩).toFunctor.obj x))
            (hcounit_snd bo q)).symm)
    (hnat_fst : ∀ {b b' : Scheme.{u}ᵒᵖ} (φb : b ⟶ b')
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R'.space).obj ⟨b⟩),
      (ψ_obj b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f u' φb).obj ((R'.equiv b).obj x))).fst =
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} j u φb).obj (ψ_obj b ((R'.equiv b).obj x))).fst)
    (hnat_snd : ∀ {b b' : Scheme.{u}ᵒᵖ} (φb : b ⟶ b')
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R'.space).obj ⟨b⟩),
      (ψ_obj b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f u' φb).obj ((R'.equiv b).obj x))).snd =
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} j u φb).obj (ψ_obj b ((R'.equiv b).obj x))).snd)
    (hnat_proj : ∀ {b b' : Scheme.{u}ᵒᵖ} (φb : b ⟶ b')
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R'.space).obj ⟨b⟩),
      (proj.app ⟨b'⟩).toFunctor.map
          (ψ_obj b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f u' φb).obj
            ((R'.equiv b).obj x))).iso.hom =
        eqToHom (congrArg (fun z => (proj.app ⟨b'⟩).toFunctor.obj ((j.app ⟨b'⟩).toFunctor.obj z))
            (hnat_fst φb x)) ≫
          (proj.app ⟨b'⟩).toFunctor.map
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} j u φb).obj
              (ψ_obj b ((R'.equiv b).obj x))).iso.hom ≫
          eqToHom (congrArg (fun z => (proj.app ⟨b'⟩).toFunctor.obj ((u.app ⟨b'⟩).toFunctor.obj z))
            (hnat_snd φb x)).symm) :
    { R : SpaceRep j u // ∃ h : R.space = R'.space,
      ∀ (b : Scheme.{u}ᵒᵖ) (x : R'.space.obj b),
        R.toBase.app b (cast (congrArg (fun P => P.obj b) h.symm) x) =
          R'.toBase.app b x ≫ πU } := by
  have hpull_eq : ∀ {bo : Scheme.{u}ᵒᵖ} {S_ A_ : Scheme.{u}}
      (f1 : (schemeStack S_).toSchPseudofunctor ⟶ V.toSchPseudofunctor)
      (f2 : (schemeStack A_).toSchPseudofunctor ⟶ V.toSchPseudofunctor)
      {p₁ p₂ : Limits.CategoricalPullback (f1.app ⟨bo⟩).toFunctor (f2.app ⟨bo⟩).toFunctor}
      (h1 : p₁.fst = p₂.fst) (h2 : p₁.snd = p₂.snd),
      (proj.app ⟨bo⟩).toFunctor.map p₁.iso.hom =
        eqToHom (congrArg (fun x => (proj.app ⟨bo⟩).toFunctor.obj ((f1.app ⟨bo⟩).toFunctor.obj x)) h1) ≫
          (proj.app ⟨bo⟩).toFunctor.map p₂.iso.hom ≫
          eqToHom (congrArg (fun x => (proj.app ⟨bo⟩).toFunctor.obj ((f2.app ⟨bo⟩).toFunctor.obj x)) h2).symm →
      p₁ = p₂ := by
    intro bo S_ A_ f1 f2 p₁ p₂ h1 h2 hproj
    cases p₁ with | mk x1 y1 i1 =>
    cases p₂ with | mk x2 y2 i2 =>
    dsimp at h1 h2 hproj
    subst h1; subst h2
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hproj
    congr 1; apply Iso.ext
    exact hfaith bo.unop _ _ i1.hom i2.hom hproj
  have hobj_eq_of_hom : ∀ {bo : Scheme.{u}ᵒᵖ} {S_ A_ : Scheme.{u}}
      (f1 : (schemeStack S_).toSchPseudofunctor ⟶ V.toSchPseudofunctor)
      (f2 : (schemeStack A_).toSchPseudofunctor ⟶ V.toSchPseudofunctor)
      {p₁ p₂ : Limits.CategoricalPullback (f1.app ⟨bo⟩).toFunctor (f2.app ⟨bo⟩).toFunctor},
      (p₁ ⟶ p₂) → p₁ = p₂ := by
    intro bo S_ A_ f1 f2 p₁ p₂ m
    have h1 : p₁.fst = p₂.fst := ULift.ext (Discrete.ext (Discrete.eq_of_hom m.fst))
    have h2 : p₁.snd = p₂.snd := ULift.ext (Discrete.ext (Discrete.eq_of_hom m.snd))
    cases p₁ with | mk x1 y1 i1 =>
    cases p₂ with | mk x2 y2 i2 =>
    dsimp at h1 h2; subst h1; subst h2
    congr 1; apply Iso.ext
    have hw := m.w
    have hf1 : m.fst = 𝟙 _ := Discrete.hom_eq
    have hs1 : m.snd = 𝟙 _ := Discrete.hom_eq
    rw [hf1, hs1, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id] at hw
    exact hw.symm
  let Ψ : ∀ bo : Scheme.{u}ᵒᵖ,
      Limits.CategoricalPullback (f.app ⟨bo⟩).toFunctor (u'.app ⟨bo⟩).toFunctor ⥤
      Limits.CategoricalPullback (j.app ⟨bo⟩).toFunctor (u.app ⟨bo⟩).toFunctor := fun bo =>
    { obj := ψ_obj bo
      map := fun m => eqToHom (congrArg (ψ_obj bo) (hobj_eq_of_hom f u' m))
      map_id := fun _ => rfl
      map_comp := fun _ _ => by simp only [eqToHom_trans] }
  let ΨInv : ∀ bo : Scheme.{u}ᵒᵖ,
      Limits.CategoricalPullback (j.app ⟨bo⟩).toFunctor (u.app ⟨bo⟩).toFunctor ⥤
      Limits.CategoricalPullback (f.app ⟨bo⟩).toFunctor (u'.app ⟨bo⟩).toFunctor := fun bo =>
    { obj := ψ_inv_obj bo
      map := fun m => eqToHom (congrArg (ψ_inv_obj bo) (hobj_eq_of_hom j u m))
      map_id := fun _ => rfl
      map_comp := fun _ _ => by simp only [eqToHom_trans] }
  have hunit : ∀ bo : Scheme.{u}ᵒᵖ, 𝟭 _ ≅ Ψ bo ⋙ ΨInv bo := fun bo =>
    NatIso.ofComponents
      (fun p => eqToIso (hpull_eq f u' (hunit_fst bo p) (hunit_snd bo p) (hunit_proj bo p)).symm)
      (fun _ => by apply Limits.CategoricalPullback.hom_ext <;> exact Discrete.hom_eq)
  have hcounit : ∀ bo : Scheme.{u}ᵒᵖ, ΨInv bo ⋙ Ψ bo ≅ 𝟭 _ := fun bo =>
    NatIso.ofComponents
      (fun q => eqToIso (hpull_eq j u (hcounit_fst bo q) (hcounit_snd bo q) (hcounit_proj bo q)))
      (fun _ => by apply Limits.CategoricalPullback.hom_ext <;> exact Discrete.hom_eq)
  have hΨ_equiv : ∀ b : Scheme.{u}ᵒᵖ, (Ψ b).IsEquivalence := fun b =>
    (CategoryTheory.Equivalence.mk (Ψ b) (ΨInv b) (hunit b) (hcounit b)).isEquivalence_functor
  let R : SpaceRep j u :=
    { space := R'.space
      isAlgebraicSpace := R'.isAlgebraicSpace
      equiv := fun b => R'.equiv b ⋙ Ψ b
      isEquivalence := fun b =>
        let := R'.isEquivalence b
        let := hΨ_equiv b
        Functor.isEquivalence_trans (R'.equiv b) (Ψ b)
      naturality := fun {b b'} φb =>
        NatIso.ofComponents
          (fun x => (Ψ b').mapIso ((R'.naturality φb).app x) ≪≫
            eqToIso (hpull_eq j u (hnat_fst φb x) (hnat_snd φb x) (hnat_proj φb x)))
          (fun _ => by apply Limits.CategoricalPullback.hom_ext <;> exact Discrete.hom_eq) }
  refine ⟨R, rfl, ?_⟩
  intro b x
  exact (SpaceRep.toBase_app R b x).trans
    ((hψ_snd b ((R'.equiv b).obj ⟨⟨x⟩⟩)).trans (congrArg (· ≫ πU) (SpaceRep.toBase_app R' b x).symm))

/-- Applying `proj` to the structure isomorphism of `twoFiberProduct.map` commutes with
a lift over `proj` whose composites with `proj` factor through scheme morphisms `π₁, π₂`. -/
private lemma proj_map_twoFiberProduct_map_eq
    {V X : StackInGroupoids.{u}}
    (proj : V.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {S1 S2 U U' : Scheme.{u}}
    (f : (schemeStack S1).toSchPseudofunctor ⟶ V.toSchPseudofunctor)
    (j : (schemeStack S2).toSchPseudofunctor ⟶ V.toSchPseudofunctor)
    (u' : (schemeStack U').toSchPseudofunctor ⟶ V.toSchPseudofunctor)
    (u : (schemeStack U).toSchPseudofunctor ⟶ V.toSchPseudofunctor)
    (π₁ : S2 ⟶ S1) (π₂ : U' ⟶ U)
    (hjp : j ≫ proj = (HodgeAtoms.Stack.ofPresheafHom (yoneda.map π₁)).vcomp (f ≫ proj))
    (hu'p : u' ≫ proj = (HodgeAtoms.Stack.ofPresheafHom (yoneda.map π₂)).vcomp (u ≫ proj))
    {b b' : Scheme.{u}ᵒᵖ} (φb : b ⟶ b')
    (p : Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor (u'.app ⟨b⟩).toFunctor)
    (q : Limits.CategoricalPullback (j.app ⟨b⟩).toFunctor (u.app ⟨b⟩).toFunctor)
    (q' : Limits.CategoricalPullback (j.app ⟨b'⟩).toFunctor (u.app ⟨b'⟩).toFunctor)
    (ht : q.fst.down.as ≫ π₁ = p.fst.down.as)
    (hv : p.snd.down.as ≫ π₂ = q.snd.down.as)
    (ht' : q'.fst.down.as = φb.unop ≫ q.fst.down.as)
    (hv' : q'.snd.down.as = φb.unop ≫ q.snd.down.as)
    (hobj_j : ∀ (bo : Scheme.{u}ᵒᵖ) (tB : bo.unop ⟶ S2) (nB : bo.unop ⟶ S1), tB ≫ π₁ = nB →
      (proj.app ⟨bo⟩).toFunctor.obj ((j.app ⟨bo⟩).toFunctor.obj ⟨⟨tB⟩⟩) =
        (proj.app ⟨bo⟩).toFunctor.obj ((f.app ⟨bo⟩).toFunctor.obj ⟨⟨nB⟩⟩))
    (hobj_u : ∀ (bo : Scheme.{u}ᵒᵖ) (vB' : bo.unop ⟶ U') (vB : bo.unop ⟶ U), vB' ≫ π₂ = vB →
      (proj.app ⟨bo⟩).toFunctor.obj ((u'.app ⟨bo⟩).toFunctor.obj ⟨⟨vB'⟩⟩) =
        (proj.app ⟨bo⟩).toFunctor.obj ((u.app ⟨bo⟩).toFunctor.obj ⟨⟨vB⟩⟩))
    (hq_proj : (proj.app ⟨b⟩).toFunctor.map q.iso.hom =
      eqToHom (hobj_j b q.fst.down.as p.fst.down.as ht) ≫
        (proj.app ⟨b⟩).toFunctor.map p.iso.hom ≫
        eqToHom (hobj_u b p.snd.down.as q.snd.down.as hv))
    (hq'_proj : (proj.app ⟨b'⟩).toFunctor.map q'.iso.hom =
      eqToHom (hobj_j b' q'.fst.down.as (φb.unop ≫ p.fst.down.as)
          (by rw [ht', Category.assoc, ht])) ≫
        (proj.app ⟨b'⟩).toFunctor.map
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f u' φb).obj p).iso.hom ≫
        eqToHom (hobj_u b' (φb.unop ≫ p.snd.down.as) q'.snd.down.as
          (by rw [hv', Category.assoc, hv]))) :
    (proj.app ⟨b'⟩).toFunctor.map q'.iso.hom =
      eqToHom (congrArg (fun z => (proj.app ⟨b'⟩).toFunctor.obj ((j.app ⟨b'⟩).toFunctor.obj z))
          (ULift.ext (Discrete.ext ht'))) ≫
        (proj.app ⟨b'⟩).toFunctor.map
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} j u φb).obj q).iso.hom ≫
        eqToHom (congrArg (fun z => (proj.app ⟨b'⟩).toFunctor.obj ((u.app ⟨b'⟩).toFunctor.obj z))
          (ULift.ext (Discrete.ext hv'))).symm := by
  have heq_left : ∀ {C : Type (u + 1)} [Category.{u} C]
      {a b c d e : C} (h1 : a = b) (h2 : b = c) (g : c ⟶ d) (h3 : d = e),
      eqToHom h1 ≫ (eqToHom h2 ≫ g ≫ eqToHom h3) = eqToHom (h1.trans h2) ≫ g ≫ eqToHom h3 := by
    rintro _ _ _ _ _ _ _ rfl rfl g rfl; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have heq_right : ∀ {C : Type (u + 1)} [Category.{u} C]
      {a b c d e : C} (h1 : a = b) (g : b ⟶ c) (h2 : c = d) (h3 : d = e),
      (eqToHom h1 ≫ g ≫ eqToHom h2) ≫ eqToHom h3 = eqToHom h1 ≫ g ≫ eqToHom (h2.trans h3) := by
    rintro _ _ _ _ _ _ _ rfl g rfl rfl; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have heq_conj : ∀ {C : Type (u + 1)} [Category.{u} C]
      {a b c d e f : C} (h1 : a = b) (h2 : b = c) (h3 : d = e) (h4 : e = f) (g : c ⟶ d),
      eqToHom h1 ≫ (eqToHom h2 ≫ g ≫ eqToHom h3) ≫ eqToHom h4 =
        eqToHom (h1.trans h2) ≫ g ≫ eqToHom (h3.trans h4) := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl g; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hcomp_eqToHom_nat : ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
      (G : C ⥤ D) {x y : C} (h : x = y),
      G.map (eqToHom h) = eqToHom (congrArg G.obj h) := by
    rintro _ _ _ _ G _ _ rfl; simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
  have hvcomp_hom : ∀ {A B C : SchPseudofunctor.{u}} (η : A ⟶ B) (θ : B ⟶ C) (x : A.obj ⟨b⟩),
      ((η.vcomp θ).naturality φb.toLoc).hom.toNatTrans.app x =
        (θ.app ⟨b'⟩).toFunctor.map ((η.naturality φb.toLoc).hom.toNatTrans.app x) ≫
          (θ.naturality φb.toLoc).hom.toNatTrans.app ((η.app ⟨b⟩).toFunctor.obj x) := by
    intro A B C η θ x
    change (𝟙 _ ≫ (θ.app ⟨b'⟩).toFunctor.map ((η.naturality φb.toLoc).hom.toNatTrans.app x) ≫
      𝟙 _ ≫ (θ.naturality φb.toLoc).hom.toNatTrans.app ((η.app ⟨b⟩).toFunctor.obj x) ≫ 𝟙 _) = _
    simp only [Category.id_comp, Category.comp_id]
  have hvcomp_inv : ∀ {A B C : SchPseudofunctor.{u}} (η : A ⟶ B) (θ : B ⟶ C) (x : A.obj ⟨b⟩),
      ((η.vcomp θ).naturality φb.toLoc).inv.toNatTrans.app x =
        (θ.naturality φb.toLoc).inv.toNatTrans.app ((η.app ⟨b⟩).toFunctor.obj x) ≫
          (θ.app ⟨b'⟩).toFunctor.map ((η.naturality φb.toLoc).inv.toNatTrans.app x) := by
    intro A B C η θ x
    change ((((𝟙 _ ≫ (θ.naturality φb.toLoc).inv.toNatTrans.app ((η.app ⟨b⟩).toFunctor.obj x)) ≫ 𝟙 _) ≫
      (θ.app ⟨b'⟩).toFunctor.map ((η.naturality φb.toLoc).inv.toNatTrans.app x)) ≫ 𝟙 _) = _
    simp only [Category.id_comp, Category.comp_id]
  have hnat_j : (proj.app ⟨b'⟩).toFunctor.map
        ((j.naturality φb.toLoc).hom.toNatTrans.app q.fst) ≫
      (proj.naturality φb.toLoc).hom.toNatTrans.app ((j.app ⟨b⟩).toFunctor.obj q.fst) =
      eqToHom (hobj_j b' (φb.unop ≫ q.fst.down.as) (φb.unop ≫ p.fst.down.as)
        (by rw [Category.assoc, ht])) ≫
      (proj.app ⟨b'⟩).toFunctor.map
        ((f.naturality φb.toLoc).hom.toNatTrans.app p.fst) ≫
      (proj.naturality φb.toLoc).hom.toNatTrans.app ((f.app ⟨b⟩).toFunctor.obj p.fst) ≫
      (X.toSchPseudofunctor.map φb.toLoc).toFunctor.map
        (eqToHom (hobj_j b q.fst.down.as p.fst.down.as ht).symm) := by
    have hL := (hvcomp_hom j proj q.fst).symm
    have hR := (hvcomp_hom f proj p.fst).symm
    have hfp : ∀ {α β : (schemeStack S2).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
        (h : α = β) (x : (schemeStack S2).toSchPseudofunctor.obj ⟨b⟩),
        (α.naturality φb.toLoc).hom.toNatTrans.app x =
          eqToHom (congrArg (fun γ => (γ.app ⟨b'⟩).toFunctor.obj
              (((schemeStack S2).toSchPseudofunctor.map φb.toLoc).toFunctor.obj x)) h) ≫
            (β.naturality φb.toLoc).hom.toNatTrans.app x ≫
            eqToHom (congrArg (fun γ => (X.toSchPseudofunctor.map φb.toLoc).toFunctor.obj
              ((γ.app ⟨b⟩).toFunctor.obj x)) h).symm := by
      rintro _ _ rfl x; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    have hcomp_nat : (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map π₁)).vcomp
          (f ≫ proj)).naturality φb.toLoc).hom.toNatTrans.app q.fst =
        eqToHom (by
          change (proj.app ⟨b'⟩).toFunctor.obj ((f.app ⟨b'⟩).toFunctor.obj ⟨⟨(φb.unop ≫ q.fst.down.as) ≫ π₁⟩⟩) =
            (proj.app ⟨b'⟩).toFunctor.obj ((f.app ⟨b'⟩).toFunctor.obj ⟨⟨φb.unop ≫ p.fst.down.as⟩⟩)
          congr 2; apply ULift.ext; apply Discrete.ext; rw [Category.assoc, ht]) ≫
        ((f ≫ proj).naturality φb.toLoc).hom.toNatTrans.app p.fst ≫
        eqToHom (by
          change (X.toSchPseudofunctor.map φb.toLoc).toFunctor.obj
              ((proj.app ⟨b⟩).toFunctor.obj ((f.app ⟨b⟩).toFunctor.obj ⟨⟨p.fst.down.as⟩⟩)) =
            (X.toSchPseudofunctor.map φb.toLoc).toFunctor.obj
              ((proj.app ⟨b⟩).toFunctor.obj ((f.app ⟨b⟩).toFunctor.obj ⟨⟨q.fst.down.as ≫ π₁⟩⟩))
          exact congrArg (fun x => (X.toSchPseudofunctor.map φb.toLoc).toFunctor.obj
              ((proj.app ⟨b⟩).toFunctor.obj ((f.app ⟨b⟩).toFunctor.obj x)))
            (ULift.ext (Discrete.ext ht.symm))) := by
      exact (hvcomp_hom (HodgeAtoms.Stack.ofPresheafHom (yoneda.map π₁)) (f ≫ proj) q.fst).trans (by
      have hpf : ((f ≫ proj).app ⟨b'⟩).toFunctor.map
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map π₁)).naturality φb.toLoc).hom.toNatTrans.app q.fst) =
          eqToHom (by
            change (proj.app ⟨b'⟩).toFunctor.obj ((f.app ⟨b'⟩).toFunctor.obj ⟨⟨(φb.unop ≫ q.fst.down.as) ≫ π₁⟩⟩) =
              (proj.app ⟨b'⟩).toFunctor.obj ((f.app ⟨b'⟩).toFunctor.obj ⟨⟨φb.unop ≫ (q.fst.down.as ≫ π₁)⟩⟩)
            exact congrArg (fun x => (proj.app ⟨b'⟩).toFunctor.obj ((f.app ⟨b'⟩).toFunctor.obj x))
              (ULift.ext (Discrete.ext (Category.assoc φb.unop q.fst.down.as π₁)))) := by
        have heq_a : ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map π₁)).app ⟨b'⟩).toFunctor.obj
              (((schemeStack S2).toSchPseudofunctor.map φb.toLoc).toFunctor.obj q.fst) =
            ((schemeStack S1).toSchPseudofunctor.map φb.toLoc).toFunctor.obj
              (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map π₁)).app ⟨b⟩).toFunctor.obj q.fst) :=
          ULift.ext (Discrete.ext (Category.assoc φb.unop q.fst.down.as π₁))
        have hd : ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map π₁)).naturality φb.toLoc).hom.toNatTrans.app q.fst =
            eqToHom heq_a := Discrete.hom_eq
        exact (congrArg ((f ≫ proj).app ⟨b'⟩).toFunctor.map hd).trans
          (hcomp_eqToHom_nat ((f ≫ proj).app ⟨b'⟩).toFunctor heq_a)
      have hpt : ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map π₁)).app ⟨b⟩).toFunctor.obj q.fst = p.fst :=
        ULift.ext (Discrete.ext ht)
      have hnat_eq : ∀ {α : (schemeStack S1).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
          {x y : (schemeStack S1).toSchPseudofunctor.obj ⟨b⟩} (h : x = y),
          (α.naturality φb.toLoc).hom.toNatTrans.app x =
            eqToHom (congrArg (fun z => (α.app ⟨b'⟩).toFunctor.obj
                (((schemeStack S1).toSchPseudofunctor.map φb.toLoc).toFunctor.obj z)) h) ≫
              (α.naturality φb.toLoc).hom.toNatTrans.app y ≫
              eqToHom (congrArg (fun z => (X.toSchPseudofunctor.map φb.toLoc).toFunctor.obj
                ((α.app ⟨b⟩).toFunctor.obj z)) h).symm := by
        rintro _ _ _ rfl; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      refine (congrArg (· ≫ _) hpf).trans ?_
      refine (congrArg (_ ≫ ·) (hnat_eq (α := f ≫ proj) hpt)).trans ?_
      exact heq_left _ _ _ _)
    rw [hL]
    exact (hfp hjp q.fst).trans ((congrArg (fun g => eqToHom _ ≫ g ≫ eqToHom _) hcomp_nat).trans (by
      have hR' : ((f ≫ proj).naturality φb.toLoc).hom.toNatTrans.app p.fst =
          (proj.app ⟨b'⟩).toFunctor.map ((f.naturality φb.toLoc).hom.toNatTrans.app p.fst) ≫
            (proj.naturality φb.toLoc).hom.toNatTrans.app ((f.app ⟨b⟩).toFunctor.obj p.fst) :=
        hvcomp_hom f proj p.fst
      refine (congrArg (fun g => eqToHom _ ≫ (eqToHom _ ≫ g ≫ eqToHom _) ≫ eqToHom _) hR').trans ?_
      refine (heq_conj _ _ _ _ _).trans ?_
      exact (congrArg (eqToHom _ ≫ ·) (Category.assoc _ _ _)).trans
        (congrArg (fun g => eqToHom _ ≫ _ ≫ _ ≫ g)
          (hcomp_eqToHom_nat (X.toSchPseudofunctor.map φb.toLoc).toFunctor _).symm)))
  have hnat_u : (proj.naturality φb.toLoc).inv.toNatTrans.app ((u.app ⟨b⟩).toFunctor.obj q.snd) ≫
      (proj.app ⟨b'⟩).toFunctor.map ((u.naturality φb.toLoc).inv.toNatTrans.app q.snd) =
      (X.toSchPseudofunctor.map φb.toLoc).toFunctor.map
        (eqToHom (hobj_u b p.snd.down.as q.snd.down.as hv).symm) ≫
      (proj.naturality φb.toLoc).inv.toNatTrans.app ((u'.app ⟨b⟩).toFunctor.obj p.snd) ≫
      (proj.app ⟨b'⟩).toFunctor.map ((u'.naturality φb.toLoc).inv.toNatTrans.app p.snd) ≫
      eqToHom (hobj_u b' (φb.unop ≫ p.snd.down.as) (φb.unop ≫ q.snd.down.as)
        (by rw [Category.assoc, hv])) := by
    have hL := (hvcomp_inv u proj q.snd).symm
    have hR := (hvcomp_inv u' proj p.snd).symm
    have hfp : ∀ {α β : (schemeStack U').toSchPseudofunctor ⟶ X.toSchPseudofunctor}
        (h : α = β) (x : (schemeStack U').toSchPseudofunctor.obj ⟨b⟩),
        (α.naturality φb.toLoc).inv.toNatTrans.app x =
          eqToHom (congrArg (fun γ => (X.toSchPseudofunctor.map φb.toLoc).toFunctor.obj
              ((γ.app ⟨b⟩).toFunctor.obj x)) h) ≫
            (β.naturality φb.toLoc).inv.toNatTrans.app x ≫
            eqToHom (congrArg (fun γ => (γ.app ⟨b'⟩).toFunctor.obj
              (((schemeStack U').toSchPseudofunctor.map φb.toLoc).toFunctor.obj x)) h).symm := by
      rintro _ _ rfl x; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    have hcomp_nat : (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map π₂)).vcomp
          (u ≫ proj)).naturality φb.toLoc).inv.toNatTrans.app p.snd =
        eqToHom (by
          change (X.toSchPseudofunctor.map φb.toLoc).toFunctor.obj
              ((proj.app ⟨b⟩).toFunctor.obj ((u.app ⟨b⟩).toFunctor.obj ⟨⟨p.snd.down.as ≫ π₂⟩⟩)) =
            (X.toSchPseudofunctor.map φb.toLoc).toFunctor.obj
              ((proj.app ⟨b⟩).toFunctor.obj ((u.app ⟨b⟩).toFunctor.obj ⟨⟨q.snd.down.as⟩⟩))
          congr 3; apply ULift.ext; apply Discrete.ext; exact hv) ≫
        ((u ≫ proj).naturality φb.toLoc).inv.toNatTrans.app q.snd ≫
        eqToHom (by
          change (proj.app ⟨b'⟩).toFunctor.obj ((u.app ⟨b'⟩).toFunctor.obj ⟨⟨φb.unop ≫ q.snd.down.as⟩⟩) =
            (proj.app ⟨b'⟩).toFunctor.obj ((u.app ⟨b'⟩).toFunctor.obj ⟨⟨(φb.unop ≫ p.snd.down.as) ≫ π₂⟩⟩)
          congr 2; apply ULift.ext; apply Discrete.ext; rw [Category.assoc, hv]) := by
      exact (hvcomp_inv (HodgeAtoms.Stack.ofPresheafHom (yoneda.map π₂)) (u ≫ proj) p.snd).trans (by
      have hpf : ((u ≫ proj).app ⟨b'⟩).toFunctor.map
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map π₂)).naturality φb.toLoc).inv.toNatTrans.app p.snd) =
          eqToHom (by
            change (proj.app ⟨b'⟩).toFunctor.obj ((u.app ⟨b'⟩).toFunctor.obj ⟨⟨φb.unop ≫ (p.snd.down.as ≫ π₂)⟩⟩) =
              (proj.app ⟨b'⟩).toFunctor.obj ((u.app ⟨b'⟩).toFunctor.obj ⟨⟨(φb.unop ≫ p.snd.down.as) ≫ π₂⟩⟩)
            exact congrArg (fun x => (proj.app ⟨b'⟩).toFunctor.obj ((u.app ⟨b'⟩).toFunctor.obj x))
              (ULift.ext (Discrete.ext (Category.assoc φb.unop p.snd.down.as π₂).symm))) := by
        have heq_a : ((schemeStack U).toSchPseudofunctor.map φb.toLoc).toFunctor.obj
              (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map π₂)).app ⟨b⟩).toFunctor.obj p.snd) =
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map π₂)).app ⟨b'⟩).toFunctor.obj
              (((schemeStack U').toSchPseudofunctor.map φb.toLoc).toFunctor.obj p.snd) :=
          ULift.ext (Discrete.ext (Category.assoc φb.unop p.snd.down.as π₂).symm)
        have hd : ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map π₂)).naturality φb.toLoc).inv.toNatTrans.app p.snd =
            eqToHom heq_a := Discrete.hom_eq
        exact (congrArg ((u ≫ proj).app ⟨b'⟩).toFunctor.map hd).trans
          (hcomp_eqToHom_nat ((u ≫ proj).app ⟨b'⟩).toFunctor heq_a)
      have hqt : ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map π₂)).app ⟨b⟩).toFunctor.obj p.snd = q.snd :=
        ULift.ext (Discrete.ext hv)
      have hnat_eq : ∀ {α : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
          {x y : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩} (h : x = y),
          (α.naturality φb.toLoc).inv.toNatTrans.app x =
            eqToHom (congrArg (fun z => (X.toSchPseudofunctor.map φb.toLoc).toFunctor.obj
                ((α.app ⟨b⟩).toFunctor.obj z)) h) ≫
              (α.naturality φb.toLoc).inv.toNatTrans.app y ≫
              eqToHom (congrArg (fun z => (α.app ⟨b'⟩).toFunctor.obj
                (((schemeStack U).toSchPseudofunctor.map φb.toLoc).toFunctor.obj z)) h).symm := by
        rintro _ _ _ rfl; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      refine (congrArg (· ≫ _) (hnat_eq (α := u ≫ proj) hqt)).trans ?_
      refine (congrArg (_ ≫ ·) hpf).trans ?_
      exact heq_right _ _ _ _)
    have hinv_u := hfp hu'p p.snd
    rw [hcomp_nat] at hinv_u
    have hsolve : ∀ {C : Type (u + 1)} [Category.{u} C]
        {a b c d e f : C} (h1 : a = b) (h2 : b = c) (h3 : d = e) (h4 : e = f)
        (A : a ⟶ f) (g : c ⟶ d),
        A = eqToHom h1 ≫ (eqToHom h2 ≫ g ≫ eqToHom h3) ≫ eqToHom h4 →
        g = eqToHom (h1.trans h2).symm ≫ A ≫ eqToHom (h3.trans h4).symm := by
      rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl A g h
      simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h.symm
    have hmid : ((u ≫ proj).naturality φb.toLoc).inv.toNatTrans.app q.snd =
        eqToHom (by
          change (X.toSchPseudofunctor.map φb.toLoc).toFunctor.obj
              ((proj.app ⟨b⟩).toFunctor.obj ((u.app ⟨b⟩).toFunctor.obj ⟨⟨q.snd.down.as⟩⟩)) =
            (X.toSchPseudofunctor.map φb.toLoc).toFunctor.obj
              ((proj.app ⟨b⟩).toFunctor.obj ((u'.app ⟨b⟩).toFunctor.obj ⟨⟨p.snd.down.as⟩⟩))
          exact congrArg (X.toSchPseudofunctor.map φb.toLoc).toFunctor.obj
            (hobj_u b p.snd.down.as q.snd.down.as hv).symm) ≫
        ((u' ≫ proj).naturality φb.toLoc).inv.toNatTrans.app p.snd ≫
        eqToHom (by
          change (proj.app ⟨b'⟩).toFunctor.obj ((u'.app ⟨b'⟩).toFunctor.obj ⟨⟨φb.unop ≫ p.snd.down.as⟩⟩) =
            (proj.app ⟨b'⟩).toFunctor.obj ((u.app ⟨b'⟩).toFunctor.obj ⟨⟨φb.unop ≫ q.snd.down.as⟩⟩)
          exact hobj_u b' (φb.unop ≫ p.snd.down.as) (φb.unop ≫ q.snd.down.as)
            (by rw [Category.assoc, hv])) :=
      hsolve _ _ _ _ _ _ hinv_u
    refine hL.trans ?_
    have hR' : ((u' ≫ proj).naturality φb.toLoc).inv.toNatTrans.app p.snd =
        (proj.naturality φb.toLoc).inv.toNatTrans.app ((u'.app ⟨b⟩).toFunctor.obj p.snd) ≫
          (proj.app ⟨b'⟩).toFunctor.map ((u'.naturality φb.toLoc).inv.toNatTrans.app p.snd) :=
      hvcomp_inv u' proj p.snd
    rw [show ((u.vcomp proj).naturality φb.toLoc).inv.toNatTrans.app q.snd =
        ((u ≫ proj).naturality φb.toLoc).inv.toNatTrans.app q.snd from rfl, hmid, hR']
    have hnat_eq := hcomp_eqToHom_nat (X.toSchPseudofunctor.map φb.toLoc).toFunctor
      (hobj_u b p.snd.down.as q.snd.down.as hv).symm
    refine (congrArg (fun x => eqToHom _ ≫ x) (Category.assoc _ _ _)).trans ?_
    exact congrArg (fun g => g ≫ _ ≫ _ ≫ _) hnat_eq.symm
  have hmid_iso :
      (proj.app ⟨b'⟩).toFunctor.map
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} j u φb).obj q).iso.hom =
      eqToHom (hobj_j b' (φb.unop ≫ q.fst.down.as) (φb.unop ≫ p.fst.down.as)
          (by rw [Category.assoc, ht])) ≫
        (proj.app ⟨b'⟩).toFunctor.map
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f u' φb).obj p).iso.hom ≫
        eqToHom (hobj_u b' (φb.unop ≫ p.snd.down.as) (φb.unop ≫ q.snd.down.as)
          (by rw [Category.assoc, hv])) := by
    change (proj.app ⟨b'⟩).toFunctor.map (TauCeti.Stack.twoFiberProduct.mapIso j u φb q).hom =
      eqToHom (hobj_j b' (φb.unop ≫ q.fst.down.as) (φb.unop ≫ p.fst.down.as)
          (by rw [Category.assoc, ht])) ≫
        (proj.app ⟨b'⟩).toFunctor.map (TauCeti.Stack.twoFiberProduct.mapIso f u' φb p).hom ≫
        eqToHom (hobj_u b' (φb.unop ≫ p.snd.down.as) (φb.unop ≫ q.snd.down.as)
          (by rw [Category.assoc, hv]))
    rw [TauCeti.Stack.twoFiberProduct.mapIso_hom, TauCeti.Stack.twoFiberProduct.mapIso_hom]
    simp only [CategoryTheory.Functor.map_comp]
    have hnat_v : (proj.app ⟨b'⟩).toFunctor.map
          ((V.toSchPseudofunctor.map φb.toLoc).toFunctor.map q.iso.hom) =
        (proj.naturality φb.toLoc).hom.toNatTrans.app ((j.app ⟨b⟩).toFunctor.obj q.fst) ≫
          (X.toSchPseudofunctor.map φb.toLoc).toFunctor.map ((proj.app ⟨b⟩).toFunctor.map q.iso.hom) ≫
          (proj.naturality φb.toLoc).inv.toNatTrans.app ((u.app ⟨b⟩).toFunctor.obj q.snd) := by
      have hn := (proj.naturality φb.toLoc).hom.toNatTrans.naturality q.iso.hom
      simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map,
        CategoryTheory.Functor.comp_obj] at hn
      have hinv := congrArg (fun τ => τ.toNatTrans.app ((u.app ⟨b⟩).toFunctor.obj q.snd))
        (proj.naturality φb.toLoc).hom_inv_id
      dsimp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map,
        CategoryTheory.Functor.comp_obj, NatTrans.comp_app, NatTrans.id_app] at hinv
      calc (proj.app ⟨b'⟩).toFunctor.map ((V.toSchPseudofunctor.map φb.toLoc).toFunctor.map q.iso.hom)
          = (proj.app ⟨b'⟩).toFunctor.map ((V.toSchPseudofunctor.map φb.toLoc).toFunctor.map q.iso.hom) ≫
              ((proj.naturality φb.toLoc).hom.toNatTrans.app ((u.app ⟨b⟩).toFunctor.obj q.snd) ≫
              (proj.naturality φb.toLoc).inv.toNatTrans.app ((u.app ⟨b⟩).toFunctor.obj q.snd)) :=
            ((congrArg (_ ≫ ·) hinv).trans (Category.comp_id _)).symm
        _ = ((proj.app ⟨b'⟩).toFunctor.map ((V.toSchPseudofunctor.map φb.toLoc).toFunctor.map q.iso.hom) ≫
              (proj.naturality φb.toLoc).hom.toNatTrans.app ((u.app ⟨b⟩).toFunctor.obj q.snd)) ≫
              (proj.naturality φb.toLoc).inv.toNatTrans.app ((u.app ⟨b⟩).toFunctor.obj q.snd) :=
            (Category.assoc _ _ _).symm
        _ = ((proj.naturality φb.toLoc).hom.toNatTrans.app ((j.app ⟨b⟩).toFunctor.obj q.fst) ≫
              (X.toSchPseudofunctor.map φb.toLoc).toFunctor.map ((proj.app ⟨b⟩).toFunctor.map q.iso.hom)) ≫
              (proj.naturality φb.toLoc).inv.toNatTrans.app ((u.app ⟨b⟩).toFunctor.obj q.snd) := by
            rw [hn]
        _ = _ := Category.assoc _ _ _
    have hnat_v' : (proj.app ⟨b'⟩).toFunctor.map
          ((V.toSchPseudofunctor.map φb.toLoc).toFunctor.map p.iso.hom) =
        (proj.naturality φb.toLoc).hom.toNatTrans.app ((f.app ⟨b⟩).toFunctor.obj p.fst) ≫
          (X.toSchPseudofunctor.map φb.toLoc).toFunctor.map ((proj.app ⟨b⟩).toFunctor.map p.iso.hom) ≫
          (proj.naturality φb.toLoc).inv.toNatTrans.app ((u'.app ⟨b⟩).toFunctor.obj p.snd) := by
      have hn := (proj.naturality φb.toLoc).hom.toNatTrans.naturality p.iso.hom
      simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map,
        CategoryTheory.Functor.comp_obj] at hn
      have hinv := congrArg (fun τ => τ.toNatTrans.app ((u'.app ⟨b⟩).toFunctor.obj p.snd))
        (proj.naturality φb.toLoc).hom_inv_id
      dsimp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map,
        CategoryTheory.Functor.comp_obj, NatTrans.comp_app, NatTrans.id_app] at hinv
      calc (proj.app ⟨b'⟩).toFunctor.map ((V.toSchPseudofunctor.map φb.toLoc).toFunctor.map p.iso.hom)
          = (proj.app ⟨b'⟩).toFunctor.map ((V.toSchPseudofunctor.map φb.toLoc).toFunctor.map p.iso.hom) ≫
              ((proj.naturality φb.toLoc).hom.toNatTrans.app ((u'.app ⟨b⟩).toFunctor.obj p.snd) ≫
              (proj.naturality φb.toLoc).inv.toNatTrans.app ((u'.app ⟨b⟩).toFunctor.obj p.snd)) :=
            ((congrArg (_ ≫ ·) hinv).trans (Category.comp_id _)).symm
        _ = ((proj.app ⟨b'⟩).toFunctor.map ((V.toSchPseudofunctor.map φb.toLoc).toFunctor.map p.iso.hom) ≫
              (proj.naturality φb.toLoc).hom.toNatTrans.app ((u'.app ⟨b⟩).toFunctor.obj p.snd)) ≫
              (proj.naturality φb.toLoc).inv.toNatTrans.app ((u'.app ⟨b⟩).toFunctor.obj p.snd) :=
            (Category.assoc _ _ _).symm
        _ = ((proj.naturality φb.toLoc).hom.toNatTrans.app ((f.app ⟨b⟩).toFunctor.obj p.fst) ≫
              (X.toSchPseudofunctor.map φb.toLoc).toFunctor.map ((proj.app ⟨b⟩).toFunctor.map p.iso.hom)) ≫
              (proj.naturality φb.toLoc).inv.toNatTrans.app ((u'.app ⟨b⟩).toFunctor.obj p.snd) := by
            rw [hn]
        _ = _ := Category.assoc _ _ _
    have hR_map : (proj.app ⟨b'⟩).toFunctor.map
          ((f.naturality φb.toLoc).hom.toNatTrans.app p.fst ≫
            (V.toSchPseudofunctor.map φb.toLoc).toFunctor.map p.iso.hom ≫
            (u'.naturality φb.toLoc).inv.toNatTrans.app p.snd) =
        (proj.app ⟨b'⟩).toFunctor.map ((f.naturality φb.toLoc).hom.toNatTrans.app p.fst) ≫
          ((proj.naturality φb.toLoc).hom.toNatTrans.app ((f.app ⟨b⟩).toFunctor.obj p.fst) ≫
            (X.toSchPseudofunctor.map φb.toLoc).toFunctor.map ((proj.app ⟨b⟩).toFunctor.map p.iso.hom) ≫
            (proj.naturality φb.toLoc).inv.toNatTrans.app ((u'.app ⟨b⟩).toFunctor.obj p.snd)) ≫
          (proj.app ⟨b'⟩).toFunctor.map ((u'.naturality φb.toLoc).inv.toNatTrans.app p.snd) := by
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hnat_v']
    have hRHS : eqToHom (hobj_j b' (φb.unop ≫ q.fst.down.as) (φb.unop ≫ p.fst.down.as)
            (by rw [Category.assoc, ht])) ≫
          (proj.app ⟨b'⟩).toFunctor.map
            ((f.naturality φb.toLoc).hom.toNatTrans.app p.fst ≫
              (V.toSchPseudofunctor.map φb.toLoc).toFunctor.map p.iso.hom ≫
              (u'.naturality φb.toLoc).inv.toNatTrans.app p.snd) ≫
          eqToHom (hobj_u b' (φb.unop ≫ p.snd.down.as) (φb.unop ≫ q.snd.down.as)
            (by rw [Category.assoc, hv])) =
        eqToHom (hobj_j b' (φb.unop ≫ q.fst.down.as) (φb.unop ≫ p.fst.down.as)
            (by rw [Category.assoc, ht])) ≫
          ((proj.app ⟨b'⟩).toFunctor.map ((f.naturality φb.toLoc).hom.toNatTrans.app p.fst) ≫
            ((proj.naturality φb.toLoc).hom.toNatTrans.app ((f.app ⟨b⟩).toFunctor.obj p.fst) ≫
              (X.toSchPseudofunctor.map φb.toLoc).toFunctor.map ((proj.app ⟨b⟩).toFunctor.map p.iso.hom) ≫
              (proj.naturality φb.toLoc).inv.toNatTrans.app ((u'.app ⟨b⟩).toFunctor.obj p.snd)) ≫
            (proj.app ⟨b'⟩).toFunctor.map ((u'.naturality φb.toLoc).inv.toNatTrans.app p.snd)) ≫
          eqToHom (hobj_u b' (φb.unop ≫ p.snd.down.as) (φb.unop ≫ q.snd.down.as)
            (by rw [Category.assoc, hv])) :=
      congrArg (fun g => eqToHom _ ≫ g ≫ eqToHom _) hR_map
    have hmap_q : (X.toSchPseudofunctor.map φb.toLoc).toFunctor.map
          ((proj.app ⟨b⟩).toFunctor.map q.iso.hom) =
        (X.toSchPseudofunctor.map φb.toLoc).toFunctor.map (eqToHom
            (hobj_j b q.fst.down.as p.fst.down.as ht)) ≫
          (X.toSchPseudofunctor.map φb.toLoc).toFunctor.map
            ((proj.app ⟨b⟩).toFunctor.map p.iso.hom) ≫
          (X.toSchPseudofunctor.map φb.toLoc).toFunctor.map (eqToHom
            (hobj_u b p.snd.down.as q.snd.down.as hv)) :=
      (congrArg (X.toSchPseudofunctor.map φb.toLoc).toFunctor.map hq_proj).trans
        ((CategoryTheory.Functor.map_comp _ _ _).trans
          (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_comp _ _ _)))
    refine Eq.trans ?_ hRHS.symm
    rw [hnat_v, hmap_q]
    simp only [Category.assoc]
    rw [← Category.assoc ((proj.app ⟨b'⟩).toFunctor.map _), hnat_j]
    have hreassoc : ∀ {C : Type (u + 1)} [Category.{u, u + 1} C]
        {a b c d e f g h i j : C}
        (x1 : a ⟶ b) (x2 : b ⟶ c) (x3 : c ⟶ d) (x4 : d ⟶ e)
        (x5 : e ⟶ f) (x6 : f ⟶ g) (x7 : g ⟶ h) (x8 : h ⟶ i) (x9 : i ⟶ j),
        (x1 ≫ x2 ≫ x3 ≫ x4) ≫ (((x5 ≫ x6 ≫ x7) ≫ x8) ≫ x9) =
        x1 ≫ x2 ≫ x3 ≫ (x4 ≫ x5) ≫ x6 ≫ x7 ≫ (x8 ≫ x9) := by
      intros; simp only [Category.assoc]
    refine (hreassoc _ _ _ _ _ _ _ _ _).trans ?_
    rw [hnat_u]
    have hkill_eq : ∀ {C D : Type (u + 1)} [Category.{u, u + 1} C] [Category.{u, u + 1} D]
        (G : C ⥤ D) {a b c d : C} {z0 z1 : D}
        (h1 : a = b) (h2 : b = a) (h3 : c = d) (h4 : d = c)
        (x1 : z0 ⟶ G.obj a) (x2 : G.obj a ⟶ G.obj c) (x3 : G.obj c ⟶ z1),
        x1 ≫ (G.map (eqToHom h1) ≫ G.map (eqToHom h2)) ≫ x2 ≫
          G.map (eqToHom h3) ≫ G.map (eqToHom h4) ≫ x3 =
        x1 ≫ x2 ≫ x3 := by
      rintro _ _ _ _ G _ _ _ _ _ _ rfl _ rfl _ x1 x2 x3
      simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
    exact congrArg (fun g => eqToHom _ ≫ (proj.app ⟨b'⟩).toFunctor.map _ ≫ g)
      (hkill_eq (X.toSchPseudofunctor.map φb.toLoc).toFunctor _ _ _ _ _ _ _)
  rw [hq'_proj, hmid_iso]
  exact (heq_conj _ _ _ _ _).symm

/-- If two ring homs `f₁ : R₁ →+* S` and `f₂ : R₂ →+* S` agree on the base ring `K` and on
tuples `x₁, x₂ : Fin m → Rᵢ`, then they agree on `MvPolynomial.aeval xᵢ p` for every `p`. -/
private lemma ringHom_aeval_eq
    {K : Type u} [CommRing K] {m : ℕ}
    {R₁ R₂ S : Type u} [CommRing R₁] [CommRing R₂] [CommRing S]
    [Algebra K R₁] [Algebra K R₂]
    (f₁ : R₁ →+* S) (f₂ : R₂ →+* S)
    (hBase : ∀ c : K, f₁ (algebraMap K R₁ c) = f₂ (algebraMap K R₂ c))
    (x₁ : Fin m → R₁) (x₂ : Fin m → R₂)
    (hx : ∀ j, f₁ (x₁ j) = f₂ (x₂ j))
    (p : MvPolynomial (Fin m) K) :
    f₁ (MvPolynomial.aeval x₁ p) = f₂ (MvPolynomial.aeval x₂ p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.aeval_C]; exact hBase c
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq, ← map_add]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.aeval_X, hp, hx]

/-- Forward/backward coordinate compatibility under a `K`-algebra automorphism of a
polynomial ring: if `yᵢ = aeval xᵢ (e (X i))` and `f₁, f₂` agree on `K` and on `xᵢ`, then
they agree on `yᵢ` (and conversely via `e.symm`). -/
private lemma ringHom_aeval_equiv_eq
    {K : Type u} [CommRing K] {m : ℕ}
    {R₁ R₂ S : Type u} [CommRing R₁] [CommRing R₂] [CommRing S]
    [Algebra K R₁] [Algebra K R₂]
    (f₁ : R₁ →+* S) (f₂ : R₂ →+* S)
    (hBase : ∀ c : K, f₁ (algebraMap K R₁ c) = f₂ (algebraMap K R₂ c))
    (e : MvPolynomial (Fin m) K ≃ₐ[K] MvPolynomial (Fin m) K)
    (x₁ : Fin m → R₁) (x₂ : Fin m → R₂)
    (hx : ∀ j, f₁ (x₁ j) = f₂ (x₂ j))
    (y₁ : Fin m → R₁) (y₂ : Fin m → R₂)
    (hy₁ : ∀ i, y₁ i = MvPolynomial.aeval x₁ (e (MvPolynomial.X i)))
    (hy₂ : ∀ i, y₂ i = MvPolynomial.aeval x₂ (e (MvPolynomial.X i)))
    (i : Fin m) :
    f₁ (y₁ i) = f₂ (y₂ i) := by
  rw [hy₁ i, hy₂ i]
  exact ringHom_aeval_eq f₁ f₂ hBase x₁ x₂ hx (e (MvPolynomial.X i))

/-- Recovering `xᵢ = aeval yᵢ (e.symm (X i))` from `yᵢ = aeval xᵢ (e (X i))`. -/
private lemma aeval_symm_of_aeval_equiv
    {K : Type u} [CommRing K] {m : ℕ}
    {R : Type u} [CommRing R] [Algebra K R]
    (e : MvPolynomial (Fin m) K ≃ₐ[K] MvPolynomial (Fin m) K)
    (x y : Fin m → R)
    (hy : ∀ i, y i = MvPolynomial.aeval x (e (MvPolynomial.X i)))
    (j : Fin m) :
    x j = MvPolynomial.aeval y (e.symm (MvPolynomial.X j)) := by
  have h1 : MvPolynomial.aeval y = (MvPolynomial.aeval x).comp e.toAlgHom := by
    ext i; simp [hy i]
  have h2 : MvPolynomial.aeval x = (MvPolynomial.aeval y).comp e.symm.toAlgHom := by
    ext i
    rw [AlgHom.comp_apply, h1, AlgHom.comp_apply]
    change _ = MvPolynomial.aeval x (e (e.symm (MvPolynomial.X i)))
    rw [e.apply_symm_apply, MvPolynomial.aeval_X]
  simpa using congrFun (congrArg DFunLike.coe h2) (MvPolynomial.X j)

/-- Restricting the lifted bundle morphism `j` along a section `z` of `πT` recovers `f` up to
strong-transformation isomorphism whenever `z^*(w) = g`. -/
private theorem belowRankTranslationRealization_hjiso
    {K : Type u} [Field K] {n : ℕ}
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X)
    (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX (n + 1) E)
    (eSec : ((bundleSectionSheaf X.X E).obj ⋙ CategoryTheory.forget AddCommGrpCat) ≅
      (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid).obj ⋙
        CategoryTheory.forget CommRingCat ⋙
        Stacks.CategoryTheory.FunctorToTypes.pow (𝟭 (Type u)) (n + 1))
    (N T : Scheme.{u})
    (πT : T ⟶ N) (z : N ⟶ T) (hzπ : z ≫ πT = 𝟙 N)
    (f : (schemeStack N).toSchPseudofunctor ⟶ bundle.total.toSchPseudofunctor)
    (w : Fin (n + 1) → Γ(T, ⊤))
    (hz_w : ∀ i : Fin (n + 1), z.appTop.hom (w i) =
      let yN : Pseudofunctor.CoGrothendieck (schemeStack N).toSchPseudofunctor :=
        ⟨N, ULift.up (Discrete.mk (𝟙 N))⟩
      let xN := cartesianBundleSectionStack_base (bundleSectionSheaf X.X E) f yN
      let sN_id := cartesianBundleSectionStack_sec (bundleSectionSheaf X.X E) f yN
      (eqToHom (show Scheme.Γ.obj (op xN.base) = Γ(N, ⊤) from by
        rw [cartesianBundleSectionStack_base_base]; rfl)).hom
        ((eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
          X.X.isGroupoid xN)).hom (eSec.hom.app (op xN) sN_id i)))
    (sT : ∀ y : Pseudofunctor.CoGrothendieck (schemeStack T).toSchPseudofunctor,
      ((bundleSectionSheaf X.X E).obj ⋙ CategoryTheory.forget AddCommGrpCat).obj
        (op ((Pseudofunctor.CoGrothendieck.map
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map πT)).vcomp (f.vcomp bundle.proj))).obj y)))
    (hsT : ∀ {y' y : Pseudofunctor.CoGrothendieck (schemeStack T).toSchPseudofunctor} (α : y' ⟶ y),
      sT y' = ((bundleSectionSheaf X.X E).obj ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((Pseudofunctor.CoGrothendieck.map
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map πT)).vcomp (f.vcomp bundle.proj))).map α).op (sT y))
    (hsT_eq : ∀ y,
      let xy := (Pseudofunctor.CoGrothendieck.map
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map πT)).vcomp (f.vcomp bundle.proj))).obj y
      sT y = eSec.inv.app (op xy) (fun i =>
        (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
          X.X.isGroupoid xy).symm).hom (y.fiber.down.as.appTop.hom (w i))))
    (jRaw : (schemeStack T).toSchPseudofunctor ⟶ bundle.total.toSchPseudofunctor)
    (hjp : jRaw ≫ bundle.proj =
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map πT)).vcomp (f.vcomp bundle.proj))
    (hsec_j_lift : ∀ yZ,
      cartesianBundleSectionStack_sec (bundleSectionSheaf X.X E) jRaw yZ =
        ((bundleSectionSheaf X.X E).obj ⋙ CategoryTheory.forget AddCommGrpCat).map
          (eqToHom ((cartesianBundleSectionStack_base_eq (bundleSectionSheaf X.X E) jRaw yZ).trans
            (congrArg (fun q => (Pseudofunctor.CoGrothendieck.map q).obj yZ) hjp))).op (sT yZ)) :
    Nonempty (@Iso ((schemeStack N).toSchPseudofunctor ⟶ bundle.total.toSchPseudofunctor)
      CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map z)).vcomp jRaw)
      f) := by
  let M := bundleSectionSheaf X.X E
  let F := M.obj ⋙ CategoryTheory.forget AddCommGrpCat
  let zS_left : (schemeStack N).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map z)
  let πTS : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack N).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map πT)
  let pN : (schemeStack N).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := f.vcomp bundle.proj
  let pT : (schemeStack T).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := πTS.vcomp pN
  let yN : Pseudofunctor.CoGrothendieck (schemeStack N).toSchPseudofunctor :=
    ⟨N, ULift.up (Discrete.mk (𝟙 N))⟩
  let xN : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor :=
    cartesianBundleSectionStack_base M f yN
  let sN_id : F.obj (op xN) := cartesianBundleSectionStack_sec M f yN
  obtain ⟨univ, hEquiv, _, _, huniv_eq⟩ :=
    cartesianBundleSectionStack_represents_explicit X.X M
  have hzπ_fun : ∀ (B : Scheme.{u}) (y : (schemeStack N).toSchPseudofunctor.obj (.mk (op B))),
      ((zS_left.vcomp πTS).app (.mk (op B))).toFunctor.obj y = y := by
    intro B y
    apply ULift.ext
    apply Discrete.ext
    change (y.down.as ≫ z) ≫ πT = y.down.as
    have hassoc : (y.down.as ≫ z) ≫ πT = y.down.as ≫ (z ≫ πT) := Category.assoc _ _ _
    exact hassoc.trans (by
      rw [hzπ]
      exact @Category.comp_id Scheme _ _ _ y.down.as)
  let αzπ : @Iso ((schemeStack N).toSchPseudofunctor ⟶ (schemeStack N).toSchPseudofunctor)
      CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      (zS_left.vcomp πTS) (𝟙 (schemeStack N).toSchPseudofunctor) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun b => Cat.Hom.isoMk (NatIso.ofComponents
        (fun y => eqToIso (hzπ_fun b.as.unop y))
        (fun {y₁ y₂} _ => Discrete.hom_eq)))
      (fun {a b} φ => by
        apply Cat.Hom₂.ext
        apply NatTrans.ext
        funext y
        exact Discrete.hom_eq)
  have mkAlpha : ∀ {A B C D : SchPseudofunctor.{u}}
      (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : B ⟶ A) (e : A ⟶ D)
      (hbc : b.vcomp c = d.vcomp e)
      (αad : @Iso (A ⟶ A) CategoryTheory.Pseudofunctor.StrongTrans.homCategory
        (a.vcomp d) (𝟙 A)),
      @Iso (A ⟶ D) CategoryTheory.Pseudofunctor.StrongTrans.homCategory
        ((a.vcomp b).vcomp c) e :=
    fun a b c d e hbc αad =>
      (Bicategory.associator a b c) ≪≫
        Bicategory.whiskerLeftIso a (eqToIso hbc) ≪≫
        (Bicategory.associator a d e).symm ≪≫
        Bicategory.whiskerRightIso αad e ≪≫
        Bicategory.leftUnitor e
  let α : @Iso ((schemeStack N).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
      CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      ((zS_left.vcomp jRaw).vcomp bundle.proj) (f.vcomp bundle.proj) :=
    mkAlpha zS_left jRaw bundle.proj πTS pN hjp αzπ
  have hsec : ∀ (B : Scheme.{u}) (y : (schemeStack N).toSchPseudofunctor.obj (.mk (op B))),
      univ.1 (op ⟨B, ((zS_left.vcomp jRaw).app (.mk (op B))).toFunctor.obj y⟩) =
        F.map ((Pseudofunctor.CoGrothendieck.ι X.X.toSchPseudofunctor B).map
          ((α.hom.as.app (.mk (op B))).toNatTrans.app y)).op
          (univ.1 (op ⟨B, (f.app (.mk (op B))).toFunctor.obj y⟩)) := by
    intro B y
    let yObj : Pseudofunctor.CoGrothendieck (schemeStack N).toSchPseudofunctor := ⟨B, y⟩
    let yZ : Pseudofunctor.CoGrothendieck (schemeStack T).toSchPseudofunctor :=
      (Pseudofunctor.CoGrothendieck.map zS_left).obj yObj
    let φy : B ⟶ N := y.down.as
    let xL : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor :=
      (Pseudofunctor.CoGrothendieck.map ((zS_left.vcomp jRaw).vcomp bundle.proj)).obj yObj
    let xR : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor :=
      (Pseudofunctor.CoGrothendieck.map (f.vcomp bundle.proj)).obj yObj
    let xT : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor :=
      (Pseudofunctor.CoGrothendieck.map pT).obj yZ
    have hrhs : univ.1 (op ⟨B, (f.app (.mk (op B))).toFunctor.obj y⟩) =
        F.map (eqToHom ((cartesianBundleSectionStack_base_eq M f yObj).trans
          (congrArg (fun G => G.obj yObj)
            (Pseudofunctor.CoGrothendieck.map_comp_eq f bundle.proj))).symm).op
          (cartesianBundleSectionStack_sec M f yObj) :=
      huniv_eq f yObj
    have hxT_xL : xL = xT := by
      have h0 : (Pseudofunctor.CoGrothendieck.map bundle.proj).obj
          ((Pseudofunctor.CoGrothendieck.map jRaw).obj yZ) =
          (Pseudofunctor.CoGrothendieck.map (jRaw ≫ bundle.proj)).obj yZ :=
        (congrArg (fun G => G.obj yZ)
          (Pseudofunctor.CoGrothendieck.map_comp_eq jRaw bundle.proj)).symm
      have h1 : (Pseudofunctor.CoGrothendieck.map (jRaw ≫ bundle.proj)).obj yZ = xT :=
        congrArg (fun q => (Pseudofunctor.CoGrothendieck.map q).obj yZ) hjp
      have h2 : (Pseudofunctor.CoGrothendieck.map ((zS_left.vcomp jRaw) ≫ bundle.proj)).obj yObj =
          (Pseudofunctor.CoGrothendieck.map bundle.proj).obj
            ((Pseudofunctor.CoGrothendieck.map (zS_left.vcomp jRaw)).obj yObj) :=
        congrArg (fun G => G.obj yObj)
          (Pseudofunctor.CoGrothendieck.map_comp_eq (zS_left.vcomp jRaw) bundle.proj)
      have h3 : (Pseudofunctor.CoGrothendieck.map (zS_left.vcomp jRaw)).obj yObj =
          (Pseudofunctor.CoGrothendieck.map jRaw).obj yZ :=
        congrArg (fun G => G.obj yObj)
          (Pseudofunctor.CoGrothendieck.map_comp_eq zS_left jRaw)
      exact h2.trans ((congrArg (fun q =>
        (Pseudofunctor.CoGrothendieck.map bundle.proj).obj q) h3).trans (h0.trans h1))
    have hsec_z : univ.1 (op ⟨B, ((zS_left.vcomp jRaw).app (.mk (op B))).toFunctor.obj y⟩) =
        F.map (eqToHom hxT_xL).op (sT yZ) := by
      have hmap_eq : (⟨B, ((zS_left.vcomp jRaw).app (.mk (op B))).toFunctor.obj y⟩ :
          Pseudofunctor.CoGrothendieck bundle.total.toSchPseudofunctor) =
          (Pseudofunctor.CoGrothendieck.map jRaw).obj yZ :=
        congrArg (fun G => G.obj yObj)
          (Pseudofunctor.CoGrothendieck.map_comp_eq zS_left jRaw)
      have hu : univ.1 (op ((Pseudofunctor.CoGrothendieck.map jRaw).obj yZ)) =
          F.map (eqToHom ((cartesianBundleSectionStack_base_eq M jRaw yZ).trans
            (congrArg (fun G => G.obj yZ)
              (Pseudofunctor.CoGrothendieck.map_comp_eq jRaw bundle.proj))).symm).op
            (cartesianBundleSectionStack_sec M jRaw yZ) :=
        huniv_eq jRaw yZ
      have hsec_j := hsec_j_lift yZ
      have heq : univ.1 (op ⟨B, ((zS_left.vcomp jRaw).app (.mk (op B))).toFunctor.obj y⟩) =
          F.map (eqToHom (congrArg (fun q =>
            (Pseudofunctor.CoGrothendieck.map bundle.proj).obj q) hmap_eq.symm)).op
            (univ.1 (op ((Pseudofunctor.CoGrothendieck.map jRaw).obj yZ))) := by
        have h := univ.2 (eqToHom hmap_eq).op
        change F.map ((Pseudofunctor.CoGrothendieck.map bundle.proj).map
          (eqToHom hmap_eq)).op _ = _ at h
        have hmap_eqToHom : ∀ {a b : Pseudofunctor.CoGrothendieck bundle.total.toSchPseudofunctor}
            (hab : a = b),
            (Pseudofunctor.CoGrothendieck.map bundle.proj).map (eqToHom hab) =
              eqToHom (congrArg (fun q =>
                (Pseudofunctor.CoGrothendieck.map bundle.proj).obj q) hab) := by
          rintro _ _ rfl
          simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
        rw [hmap_eqToHom hmap_eq] at h
        exact h.symm
      rw [heq, hu]
      rw [show cartesianBundleSectionStack_sec M jRaw yZ =
          F.map (eqToHom ((cartesianBundleSectionStack_base_eq M jRaw yZ).trans
            (congrArg (fun q => (Pseudofunctor.CoGrothendieck.map q).obj yZ) hjp))).op (sT yZ)
        from hsec_j]
      have hcomp_eqToHom : ∀ {a b c d : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor}
          (h1 : b = a) (h2 : c = b) (h3 : d = c) (x : F.obj (op a)),
          (F.map (eqToHom h3).op) ((F.map (eqToHom h2).op) ((F.map (eqToHom h1).op) x)) =
            (F.map (eqToHom (h3.trans (h2.trans h1))).op) x := by
        rintro _ _ _ _ rfl rfl rfl x
        simp only [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
        rfl
      exact hcomp_eqToHom _ _ _ (sT yZ)
    let uN : yObj ⟶ yN :=
      { base := φy
        fiber := Discrete.eqToHom (by
          change φy = φy ≫ 𝟙 N
          exact (Category.comp_id φy).symm) }
    have hnat_f := cartesianBundleSectionStack_sec_natural M f uN
    have hα_to_Γ : ∀ (i : Fin (n + 1)),
        (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
          X.X.isGroupoid xL)).hom
          (eSec.hom.app (op xL)
            (univ.1 (op ⟨B, ((zS_left.vcomp jRaw).app (.mk (op B))).toFunctor.obj y⟩)) i) =
        (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
          X.X.isGroupoid xL)).hom
          (eSec.hom.app (op xL)
            (F.map ((Pseudofunctor.CoGrothendieck.ι X.X.toSchPseudofunctor B).map
              ((α.hom.as.app (.mk (op B))).toNatTrans.app y)).op
              (univ.1 (op ⟨B, (f.app (.mk (op B))).toFunctor.obj y⟩))) i) := by
      intro i
      have hL : (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
          X.X.isGroupoid xL)).hom
          (eSec.hom.app (op xL)
            (univ.1 (op ⟨B, ((zS_left.vcomp jRaw).app (.mk (op B))).toFunctor.obj y⟩)) i) =
          φy.appTop.hom
            ((eqToHom (show Scheme.Γ.obj (op xN.base) = Γ(N, ⊤) from by
              rw [cartesianBundleSectionStack_base_base]; rfl)).hom
              ((eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
                X.X.isGroupoid xN)).hom (eSec.hom.app (op xN) sN_id i))) := by
        rw [hsec_z, hsT_eq yZ]
        have h1 := congrFun (NatTrans.naturality_apply eSec.hom (eqToHom hxT_xL).op
          (eSec.inv.app (op xT) (fun j0 => (eqToHom (StackBigFlatSite.structureSheaf_obj_op
            X.X.toSchPseudofunctor X.X.isGroupoid xT).symm).hom
            (yZ.fiber.down.as.appTop.hom (w j0))))) i
        refine (congrArg (eqToHom (StackBigFlatSite.structureSheaf_obj_op
          X.X.toSchPseudofunctor X.X.isGroupoid xL)).hom h1).trans ?_
        dsimp [Stacks.CategoryTheory.FunctorToTypes.pow]
        let v0 := fun j0 => (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
          X.X.isGroupoid xT).symm).hom
          (yZ.fiber.down.as.appTop.hom (w j0))
        have hinv : (eSec.hom.app (op xT)) ((eSec.inv.app (op xT)) v0) = v0 :=
          congrArg (fun φ => (ConcreteCategory.hom φ) v0) (Iso.inv_hom_id_app eSec (op xT))
        refine (congrArg (fun t =>
          (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
            X.X.isGroupoid xL)).hom
            ((StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor
              X.X.isGroupoid).obj.map (eqToHom hxT_xL).op t)) (congrFun hinv i)).trans ?_
        have hmap_op := StackBigFlatSite.structureSheaf_map_op X.X.toSchPseudofunctor
          X.X.isGroupoid (eqToHom hxT_xL)
        rw [hmap_op]
        dsimp only [v0]
        have hforget_eq : ∀ {a b : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor}
            (h : a = b) (s : Scheme.Γ.obj (op b.base)),
            (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
              X.X.isGroupoid a)).hom
              ((ConcreteCategory.hom (Scheme.Γ.map ((Pseudofunctor.CoGrothendieck.forget
                X.X.toSchPseudofunctor).map (eqToHom h)).op))
                ((eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
                  X.X.isGroupoid b).symm).hom s)) =
              (eqToHom (show Scheme.Γ.obj (op b.base) = Scheme.Γ.obj (op a.base) from by
                subst h; rfl)).hom s := by
          rintro _ _ rfl s
          simp only [eqToHom_refl, CategoryTheory.Functor.map_id, op_id]
          rfl
        refine (hforget_eq hxT_xL (yZ.fiber.down.as.appTop.hom (w i))).trans ?_
        have hyZ : yZ.fiber.down.as = φy ≫ z := rfl
        change yZ.fiber.down.as.appTop.hom (w i) = _
        rw [hyZ]
        change φy.appTop.hom (z.appTop.hom (w i)) = _
        rw [hz_w i]
        rfl
      have hR : (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
          X.X.isGroupoid xL)).hom
          (eSec.hom.app (op xL)
            (F.map ((Pseudofunctor.CoGrothendieck.ι X.X.toSchPseudofunctor B).map
              ((α.hom.as.app (.mk (op B))).toNatTrans.app y)).op
              (univ.1 (op ⟨B, (f.app (.mk (op B))).toFunctor.obj y⟩))) i) =
          φy.appTop.hom
            ((eqToHom (show Scheme.Γ.obj (op xN.base) = Γ(N, ⊤) from by
              rw [cartesianBundleSectionStack_base_base]; rfl)).hom
              ((eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
                X.X.isGroupoid xN)).hom (eSec.hom.app (op xN) sN_id i))) := by
        rw [hrhs]
        have h1 := congrFun (NatTrans.naturality_apply eSec.hom
          ((Pseudofunctor.CoGrothendieck.ι X.X.toSchPseudofunctor B).map
            ((α.hom.as.app (.mk (op B))).toNatTrans.app y)).op
          (F.map (eqToHom ((cartesianBundleSectionStack_base_eq M f yObj).trans
            (congrArg (fun G => G.obj yObj)
              (Pseudofunctor.CoGrothendieck.map_comp_eq f bundle.proj))).symm).op
            (cartesianBundleSectionStack_sec M f yObj))) i
        rw [show (eSec.hom.app (op xL)) _ i = _ from h1]
        dsimp only [Stacks.CategoryTheory.FunctorToTypes.pow, Functor.id_map, Functor.comp_map]
        rw [StackBigFlatSite.structureSheaf_map_op X.X.toSchPseudofunctor X.X.isGroupoid]
        have h2 : (eSec.hom.app (op xR))
            (F.map (eqToHom ((cartesianBundleSectionStack_base_eq M f yObj).trans
              (congrArg (fun G => G.obj yObj)
                (Pseudofunctor.CoGrothendieck.map_comp_eq f bundle.proj))).symm).op
              (cartesianBundleSectionStack_sec M f yObj)) i =
            (Scheme.Γ.map ((Pseudofunctor.CoGrothendieck.forget
              X.X.toSchPseudofunctor).map
              (eqToHom ((cartesianBundleSectionStack_base_eq M f yObj).trans
                (congrArg (fun G => G.obj yObj)
                  (Pseudofunctor.CoGrothendieck.map_comp_eq f bundle.proj))).symm)).op)
              (eSec.hom.app (op (cartesianBundleSectionStack_base M f yObj))
                (cartesianBundleSectionStack_sec M f yObj) i) := by
          have := congrFun (NatTrans.naturality_apply eSec.hom
            (eqToHom ((cartesianBundleSectionStack_base_eq M f yObj).trans
              (congrArg (fun G => G.obj yObj)
                (Pseudofunctor.CoGrothendieck.map_comp_eq f bundle.proj))).symm).op
            (cartesianBundleSectionStack_sec M f yObj)) i
          dsimp only [Stacks.CategoryTheory.FunctorToTypes.pow, Functor.id_map, Functor.comp_map] at this
          rw [StackBigFlatSite.structureSheaf_map_op X.X.toSchPseudofunctor X.X.isGroupoid] at this
          exact this
        have hα_app : ∀ s : Scheme.Γ.obj (op B),
            (ConcreteCategory.hom
              (Scheme.Γ.map ((Pseudofunctor.CoGrothendieck.forget
                X.X.toSchPseudofunctor).map
                ((Pseudofunctor.CoGrothendieck.ι X.X.toSchPseudofunctor B).map
                  ((α.hom.as.app (.mk (op B))).toNatTrans.app y))).op)) s = s := by
          intro s
          have hid : (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).map
              ((Pseudofunctor.CoGrothendieck.ι X.X.toSchPseudofunctor B).map
                ((α.hom.as.app (.mk (op B))).toNatTrans.app y)) = 𝟙 B := rfl
          rw [hid]
          change (ConcreteCategory.hom (Scheme.Γ.map (𝟙 (op B)))) s = s
          rw [CategoryTheory.Functor.map_id]
          rfl
        refine (congrArg (eqToHom (StackBigFlatSite.structureSheaf_obj_op
          X.X.toSchPseudofunctor X.X.isGroupoid xL)).hom (hα_app _)).trans ?_
        change (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
          X.X.isGroupoid xL)).hom
          ((eSec.hom.app (op xR))
            (F.map (eqToHom ((cartesianBundleSectionStack_base_eq M f yObj).trans
              (congrArg (fun G => G.obj yObj)
                (Pseudofunctor.CoGrothendieck.map_comp_eq f bundle.proj))).symm).op
              (cartesianBundleSectionStack_sec M f yObj)) i) = _
        let uX : cartesianBundleSectionStack_base M f yObj ⟶
            cartesianBundleSectionStack_base M f yN :=
          eqToHom ((cartesianBundleSectionStack_base_eq M f yObj).trans
            (congrArg (fun G => G.obj yObj)
              (Pseudofunctor.CoGrothendieck.map_comp_eq f
                (cartesianBundleSectionStack X.X M).2.1))) ≫
          (Pseudofunctor.CoGrothendieck.map (cartesianBundleSectionStack X.X M).2.1).map
            ((Pseudofunctor.CoGrothendieck.map f).map uN) ≫
          eqToHom ((cartesianBundleSectionStack_base_eq M f yN).trans
            (congrArg (fun G => G.obj yN)
              (Pseudofunctor.CoGrothendieck.map_comp_eq f
                (cartesianBundleSectionStack X.X M).2.1))).symm
        have hnat_f' : cartesianBundleSectionStack_sec M f yObj =
            F.map uX.op sN_id := hnat_f
        rw [h2, hnat_f']
        have h3 : (eSec.hom.app (op (cartesianBundleSectionStack_base M f yObj)))
            (F.map uX.op sN_id) i =
            (Scheme.Γ.map ((Pseudofunctor.CoGrothendieck.forget
              X.X.toSchPseudofunctor).map uX).op)
              (eSec.hom.app (op xN) sN_id i) := by
          have := congrFun (NatTrans.naturality_apply eSec.hom uX.op sN_id) i
          dsimp only [Stacks.CategoryTheory.FunctorToTypes.pow, Functor.id_map, Functor.comp_map] at this
          rw [StackBigFlatSite.structureSheaf_map_op X.X.toSchPseudofunctor X.X.isGroupoid] at this
          exact this
        rw [h3]
        have hmerge : (ConcreteCategory.hom (Scheme.Γ.map
            ((Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).map
              (eqToHom ((cartesianBundleSectionStack_base_eq M f yObj).trans
                (congrArg (fun G => G.obj yObj)
                  (Pseudofunctor.CoGrothendieck.map_comp_eq f bundle.proj))).symm)).op))
            ((ConcreteCategory.hom (Scheme.Γ.map
              ((Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).map uX).op))
              (eSec.hom.app (op xN) sN_id i)) =
            (ConcreteCategory.hom (Scheme.Γ.map
              ((Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).map
                (eqToHom ((cartesianBundleSectionStack_base_eq M f yObj).trans
                  (congrArg (fun G => G.obj yObj)
                    (Pseudofunctor.CoGrothendieck.map_comp_eq f bundle.proj))).symm ≫
                  uX)).op))
              (eSec.hom.app (op xN) sN_id i) := by
          rw [CategoryTheory.Functor.map_comp, op_comp, CategoryTheory.Functor.map_comp]
          rfl
        have huX_eq : ∀ {a b : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor}
            (ha : a.base = B) (hb : b.base = N) (q : a ⟶ b)
            (hq : q.base = eqToHom ha ≫ φy ≫ eqToHom hb.symm)
            (s : Scheme.Γ.obj (op b.base)),
            (eqToHom (show Scheme.Γ.obj (op a.base) = Γ(B, ⊤) from by rw [ha]; rfl)).hom
              ((ConcreteCategory.hom (Scheme.Γ.map ((Pseudofunctor.CoGrothendieck.forget
                X.X.toSchPseudofunctor).map q).op)) s) =
              φy.appTop.hom
                ((eqToHom (show Scheme.Γ.obj (op b.base) = Γ(N, ⊤) from by rw [hb]; rfl)).hom s) := by
          intro a b ha hb q hq s
          have hqb : (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).map q =
              eqToHom ha ≫ φy ≫ eqToHom hb.symm := hq
          rw [hqb]
          cases a with | mk ab af =>
          cases b with | mk bb bf =>
          dsimp at ha hb hqb
          subst ha; subst hb
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          rfl
        have hf_base : (eqToHom ((cartesianBundleSectionStack_base_eq M f yObj).trans
              (congrArg (fun G => G.obj yObj)
                (Pseudofunctor.CoGrothendieck.map_comp_eq f bundle.proj))).symm ≫
              uX).base =
            eqToHom (show xR.base = B from rfl) ≫ φy ≫
              eqToHom (cartesianBundleSectionStack_base_base M f yN).symm := by
          have heq_base : ∀ {a b : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor}
              (h : a = b),
              (eqToHom h).base = eqToHom (congrArg Pseudofunctor.CoGrothendieck.base h) := by
            rintro _ _ rfl; simp
          have hcomp_b : ∀ {a b c : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor}
              (p : a ⟶ b) (q : b ⟶ c), (p ≫ q).base = p.base ≫ q.base := fun _ _ => rfl
          dsimp only [uX]
          rw [hcomp_b, hcomp_b, hcomp_b, heq_base, heq_base, heq_base]
          have hmb : ((Pseudofunctor.CoGrothendieck.map
              (cartesianBundleSectionStack X.X M).2.1).map
              ((Pseudofunctor.CoGrothendieck.map f).map uN)).base = φy := rfl
          rw [hmb, eqToHom_trans_assoc]
          rfl
        refine (congrArg (eqToHom (StackBigFlatSite.structureSheaf_obj_op
          X.X.toSchPseudofunctor X.X.isGroupoid xL)).hom hmerge).trans ?_
        exact huX_eq (show xR.base = B from rfl)
          (cartesianBundleSectionStack_base_base M f yN)
          (eqToHom ((cartesianBundleSectionStack_base_eq M f yObj).trans
            (congrArg (fun G => G.obj yObj)
              (Pseudofunctor.CoGrothendieck.map_comp_eq f bundle.proj))).symm ≫ uX)
          hf_base
          ((eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
            X.X.isGroupoid xN)).hom (eSec.hom.app (op xN) sN_id i))
      exact hL.trans hR.symm
    apply (ConcreteCategory.bijective_of_isIso (eSec.hom.app (op xL))).1
    funext i
    exact (ConcreteCategory.bijective_of_isIso
      (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
        X.X.isGroupoid xL))).1 (hα_to_Γ i)
  exact strongTrans_iso_of_represents bundle.proj F univ hEquiv (zS_left.vcomp jRaw) f α hsec

/-- Coordinates of the universal section `univ` pulled back along a morphism `k : schemeStack A ⟶ V`. -/
private theorem coord_of_stack_map
    {X : StackInGroupoids.{u}} {n : ℕ}
    (E : StackFiniteLocallyFreeModule X)
    (hX : IsDeligneMumford X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X hX (n + 1) E)
    (eSec : ((bundleSectionSheaf X E).obj ⋙ CategoryTheory.forget AddCommGrpCat) ≅
      (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid).obj ⋙
        CategoryTheory.forget CommRingCat ⋙
        Stacks.CategoryTheory.FunctorToTypes.pow (𝟭 (Type u)) (n + 1))
    (univ : ((Pseudofunctor.CoGrothendieck.map bundle.proj).op ⋙
      ((bundleSectionSheaf X E).obj ⋙ CategoryTheory.forget AddCommGrpCat)).sections)
    (huniv_eq : ∀ {B : StackInGroupoids.{u}}
      (k : B.toSchPseudofunctor ⟶ bundle.total.toSchPseudofunctor)
      (y : Pseudofunctor.CoGrothendieck B.toSchPseudofunctor),
      univ.1 (op ((Pseudofunctor.CoGrothendieck.map k).obj y)) =
        ((bundleSectionSheaf X E).obj ⋙ CategoryTheory.forget AddCommGrpCat).map
          (eqToHom ((cartesianBundleSectionStack_base_eq (bundleSectionSheaf X E) k y).trans
            (congrArg (fun G => G.obj y)
              (Pseudofunctor.CoGrothendieck.map_comp_eq k bundle.proj))).symm).op
          (cartesianBundleSectionStack_sec (bundleSectionSheaf X E) k y))
    {A : Scheme.{u}}
    (k : (schemeStack A).toSchPseudofunctor ⟶ bundle.total.toSchPseudofunctor)
    (c : Fin (n + 1) → Γ(A, ⊤))
    (hc : ∀ i : Fin (n + 1),
      (eqToHom (show Scheme.Γ.obj (op (cartesianBundleSectionStack_base (bundleSectionSheaf X E) k
          ⟨A, ULift.up (Discrete.mk (𝟙 A))⟩).base) = Γ(A, ⊤) from by
        rw [cartesianBundleSectionStack_base_base (bundleSectionSheaf X E) k
          ⟨A, ULift.up (Discrete.mk (𝟙 A))⟩]; rfl)).hom
        ((eqToHom (StackBigFlatSite.structureSheaf_obj_op X.toSchPseudofunctor
          X.isGroupoid (cartesianBundleSectionStack_base (bundleSectionSheaf X E) k
            ⟨A, ULift.up (Discrete.mk (𝟙 A))⟩))).hom
          (eSec.hom.app _ (cartesianBundleSectionStack_sec (bundleSectionSheaf X E) k
            ⟨A, ULift.up (Discrete.mk (𝟙 A))⟩) i)) = c i)
    (B : Scheme.{u}) (ψ : B ⟶ A) (i : Fin (n + 1)) :
    (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.toSchPseudofunctor
      X.isGroupoid ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj
        ⟨B, (k.app ⟨op B⟩).toFunctor.obj ⟨⟨ψ⟩⟩⟩))).hom
      (eSec.hom.app _ (univ.1 (op ⟨B, (k.app ⟨op B⟩).toFunctor.obj ⟨⟨ψ⟩⟩⟩)) i) =
      ψ.appTop.hom (c i) := by
  let M := bundleSectionSheaf X E
  let F := M.obj ⋙ CategoryTheory.forget AddCommGrpCat
  let yObj : Pseudofunctor.CoGrothendieck (schemeStack A).toSchPseudofunctor :=
    ⟨B, ULift.up (Discrete.mk ψ)⟩
  let yA : Pseudofunctor.CoGrothendieck (schemeStack A).toSchPseudofunctor :=
    ⟨A, ULift.up (Discrete.mk (𝟙 A))⟩
  let xR : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor :=
    (Pseudofunctor.CoGrothendieck.map (k.vcomp bundle.proj)).obj yObj
  let xBase := cartesianBundleSectionStack_base M k yObj
  let xA := cartesianBundleSectionStack_base M k yA
  let sA := cartesianBundleSectionStack_sec M k yA
  have hrhs : univ.1 (op ⟨B, (k.app ⟨op B⟩).toFunctor.obj ⟨⟨ψ⟩⟩⟩) =
      F.map (eqToHom ((cartesianBundleSectionStack_base_eq M k yObj).trans
        (congrArg (fun G => G.obj yObj)
          (Pseudofunctor.CoGrothendieck.map_comp_eq k bundle.proj))).symm).op
        (cartesianBundleSectionStack_sec M k yObj) :=
    huniv_eq k yObj
  rw [hrhs]
  have h2 := congrFun (NatTrans.naturality_apply eSec.hom
    (eqToHom ((cartesianBundleSectionStack_base_eq M k yObj).trans
      (congrArg (fun G => G.obj yObj)
        (Pseudofunctor.CoGrothendieck.map_comp_eq k bundle.proj))).symm).op
    (cartesianBundleSectionStack_sec M k yObj)) i
  dsimp only [Stacks.CategoryTheory.FunctorToTypes.pow, Functor.id_map, Functor.comp_map] at h2
  refine (congrArg (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.toSchPseudofunctor
    X.isGroupoid xR)).hom h2).trans ?_
  rw [StackBigFlatSite.structureSheaf_map_op X.toSchPseudofunctor X.isGroupoid]
  let uA : yObj ⟶ yA :=
    { base := ψ
      fiber := Discrete.eqToHom (by
        change ψ = ψ ≫ 𝟙 A
        exact (Category.comp_id ψ).symm) }
  let uX_k : xBase ⟶ xA :=
    eqToHom ((cartesianBundleSectionStack_base_eq M k yObj).trans
      (congrArg (fun G => G.obj yObj)
        (Pseudofunctor.CoGrothendieck.map_comp_eq k
          (cartesianBundleSectionStack X M).2.1))) ≫
    (Pseudofunctor.CoGrothendieck.map (cartesianBundleSectionStack X M).2.1).map
      ((Pseudofunctor.CoGrothendieck.map k).map uA) ≫
    eqToHom ((cartesianBundleSectionStack_base_eq M k yA).trans
      (congrArg (fun G => G.obj yA)
        (Pseudofunctor.CoGrothendieck.map_comp_eq k
          (cartesianBundleSectionStack X M).2.1))).symm
  have hnat_k := cartesianBundleSectionStack_sec_natural M k uA
  rw [show cartesianBundleSectionStack_sec M k yObj =
      (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map uX_k.op sA from hnat_k]
  have h3 := congrFun (NatTrans.naturality_apply eSec.hom uX_k.op sA) i
  dsimp only [Stacks.CategoryTheory.FunctorToTypes.pow, Functor.id_map, Functor.comp_map] at h3
  have h3_s : (ConcreteCategory.hom (eSec.hom.app (op xBase)))
      ((ConcreteCategory.hom ((M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map uX_k.op)) sA) i =
      (ConcreteCategory.hom ((StackBigFlatSite.structureSheaf X.toSchPseudofunctor
        X.isGroupoid).obj.map uX_k.op)) ((ConcreteCategory.hom (eSec.hom.app (op xA))) sA i) :=
    h3
  have h3' := congrArg (fun t =>
    (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.toSchPseudofunctor
      X.isGroupoid xR)).hom
      ((ConcreteCategory.hom (Scheme.Γ.map ((Pseudofunctor.CoGrothendieck.forget
        X.toSchPseudofunctor).map (eqToHom ((cartesianBundleSectionStack_base_eq M k yObj).trans
          (congrArg (fun G => G.obj yObj)
            (Pseudofunctor.CoGrothendieck.map_comp_eq k bundle.proj))).symm)).op)) t)) h3_s
  refine h3'.trans ?_
  have hmap_u : ((StackBigFlatSite.structureSheaf X.toSchPseudofunctor
      X.isGroupoid).obj.map uX_k.op) ((ConcreteCategory.hom (eSec.hom.app (op xA))) sA i) =
      (ConcreteCategory.hom (Scheme.Γ.map ((Pseudofunctor.CoGrothendieck.forget
        X.toSchPseudofunctor).map uX_k).op))
        ((ConcreteCategory.hom (eSec.hom.app (op xA))) sA i) := by
    rw [StackBigFlatSite.structureSheaf_map_op X.toSchPseudofunctor X.isGroupoid]
    rfl
  refine (congrArg (fun t =>
    (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.toSchPseudofunctor
      X.isGroupoid xR)).hom
      ((ConcreteCategory.hom (Scheme.Γ.map ((Pseudofunctor.CoGrothendieck.forget
        X.toSchPseudofunctor).map (eqToHom ((cartesianBundleSectionStack_base_eq M k yObj).trans
          (congrArg (fun G => G.obj yObj)
            (Pseudofunctor.CoGrothendieck.map_comp_eq k bundle.proj))).symm)).op)) t)) hmap_u).trans ?_
  have hmerge : (ConcreteCategory.hom (Scheme.Γ.map
      ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map
        (eqToHom ((cartesianBundleSectionStack_base_eq M k yObj).trans
          (congrArg (fun G => G.obj yObj)
            (Pseudofunctor.CoGrothendieck.map_comp_eq k bundle.proj))).symm)).op))
      ((ConcreteCategory.hom (Scheme.Γ.map
        ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map uX_k).op))
        (eSec.hom.app (op xA) sA i)) =
      (ConcreteCategory.hom (Scheme.Γ.map
        ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map
          (eqToHom ((cartesianBundleSectionStack_base_eq M k yObj).trans
            (congrArg (fun G => G.obj yObj)
              (Pseudofunctor.CoGrothendieck.map_comp_eq k bundle.proj))).symm ≫
            uX_k)).op))
        (eSec.hom.app (op xA) sA i) := by
    rw [CategoryTheory.Functor.map_comp, op_comp, CategoryTheory.Functor.map_comp]
    rfl
  refine (congrArg (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.toSchPseudofunctor
    X.isGroupoid xR)).hom hmerge).trans ?_
  have huX_eq : ∀ {a b : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor}
      (ha : a.base = B) (hb : b.base = A) (q : a ⟶ b)
      (hq : q.base = eqToHom ha ≫ ψ ≫ eqToHom hb.symm)
      (s : Scheme.Γ.obj (op b.base)),
      (eqToHom (show Scheme.Γ.obj (op a.base) = Γ(B, ⊤) from by rw [ha]; rfl)).hom
        ((ConcreteCategory.hom (Scheme.Γ.map ((Pseudofunctor.CoGrothendieck.forget
          X.toSchPseudofunctor).map q).op)) s) =
        ψ.appTop.hom
          ((eqToHom (show Scheme.Γ.obj (op b.base) = Γ(A, ⊤) from by rw [hb]; rfl)).hom s) := by
    intro a b ha hb q hq s
    have hqb : (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map q =
        eqToHom ha ≫ ψ ≫ eqToHom hb.symm := hq
    rw [hqb]
    cases a with | mk ab af =>
    cases b with | mk bb bf =>
    dsimp at ha hb hqb
    subst ha; subst hb
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  have hq_base : (eqToHom ((cartesianBundleSectionStack_base_eq M k yObj).trans
        (congrArg (fun G => G.obj yObj)
          (Pseudofunctor.CoGrothendieck.map_comp_eq k bundle.proj))).symm ≫
        uX_k).base =
      eqToHom (show xR.base = B from rfl) ≫ ψ ≫
        eqToHom (cartesianBundleSectionStack_base_base M k yA).symm := by
    have heq_base : ∀ {a b : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor}
        (h : a = b),
        (eqToHom h).base = eqToHom (congrArg Pseudofunctor.CoGrothendieck.base h) := by
      rintro _ _ rfl; simp
    have hcomp_b : ∀ {a b c : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor}
        (p : a ⟶ b) (q : b ⟶ c), (p ≫ q).base = p.base ≫ q.base := fun _ _ => rfl
    dsimp only [uX_k]
    rw [hcomp_b, hcomp_b, hcomp_b, heq_base, heq_base, heq_base]
    have hmb : ((Pseudofunctor.CoGrothendieck.map
        (cartesianBundleSectionStack X M).2.1).map
        ((Pseudofunctor.CoGrothendieck.map k).map uA)).base = ψ := rfl
    rw [hmb, eqToHom_trans_assoc]
    rfl
  exact (huX_eq (show xR.base = B from rfl)
    (cartesianBundleSectionStack_base_base M k yA)
    (eqToHom ((cartesianBundleSectionStack_base_eq M k yObj).trans
      (congrArg (fun G => G.obj yObj)
        (Pseudofunctor.CoGrothendieck.map_comp_eq k bundle.proj))).symm ≫ uX_k)
    hq_base
    ((eqToHom (StackBigFlatSite.structureSheaf_obj_op X.toSchPseudofunctor
      X.isGroupoid xA)).hom (eSec.hom.app (op xA) sA i))).trans (congrArg ψ.appTop.hom (hc i))

/-- Coordinates of the universal section `univ` pulled back along a `cartesianBundleSectionStack_lift`. -/
private theorem coord_of_stack_lift
    {X : StackInGroupoids.{u}} {n : ℕ}
    (E : StackFiniteLocallyFreeModule X)
    (hX : IsDeligneMumford X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X hX (n + 1) E)
    (eSec : ((bundleSectionSheaf X E).obj ⋙ CategoryTheory.forget AddCommGrpCat) ≅
      (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid).obj ⋙
        CategoryTheory.forget CommRingCat ⋙
        Stacks.CategoryTheory.FunctorToTypes.pow (𝟭 (Type u)) (n + 1))
    (univ : ((Pseudofunctor.CoGrothendieck.map bundle.proj).op ⋙
      ((bundleSectionSheaf X E).obj ⋙ CategoryTheory.forget AddCommGrpCat)).sections)
    (huniv_eq : ∀ {B : StackInGroupoids.{u}}
      (k : B.toSchPseudofunctor ⟶ bundle.total.toSchPseudofunctor)
      (y : Pseudofunctor.CoGrothendieck B.toSchPseudofunctor),
      univ.1 (op ((Pseudofunctor.CoGrothendieck.map k).obj y)) =
        ((bundleSectionSheaf X E).obj ⋙ CategoryTheory.forget AddCommGrpCat).map
          (eqToHom ((cartesianBundleSectionStack_base_eq (bundleSectionSheaf X E) k y).trans
            (congrArg (fun G => G.obj y)
              (Pseudofunctor.CoGrothendieck.map_comp_eq k bundle.proj))).symm).op
          (cartesianBundleSectionStack_sec (bundleSectionSheaf X E) k y))
    {A : Scheme.{u}}
    (pA : (schemeStack A).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (c : Fin (n + 1) → Γ(A, ⊤))
    (sA : ∀ y : Pseudofunctor.CoGrothendieck (schemeStack A).toSchPseudofunctor,
      ((bundleSectionSheaf X E).obj ⋙ CategoryTheory.forget AddCommGrpCat).obj
        (op ((Pseudofunctor.CoGrothendieck.map pA).obj y)))
    (hsA : ∀ {y' y : Pseudofunctor.CoGrothendieck (schemeStack A).toSchPseudofunctor}
      (α : y' ⟶ y),
      sA y' = ((bundleSectionSheaf X E).obj ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((Pseudofunctor.CoGrothendieck.map pA).map α).op (sA y))
    (hsA_def : ∀ y, sA y =
      eSec.inv.app _ (fun i =>
        (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.toSchPseudofunctor
          X.isGroupoid ((Pseudofunctor.CoGrothendieck.map pA).obj y)).symm).hom
          (y.fiber.down.as.appTop.hom (c i))))
    (jA : (schemeStack A).toSchPseudofunctor ⟶ bundle.total.toSchPseudofunctor)
    (hjAp : jA ≫ bundle.proj = pA)
    (hsec_j_lift : ∀ yObj,
      cartesianBundleSectionStack_sec (bundleSectionSheaf X E) jA yObj =
        ((bundleSectionSheaf X E).obj ⋙ CategoryTheory.forget AddCommGrpCat).map
          (eqToHom ((cartesianBundleSectionStack_base_eq (bundleSectionSheaf X E) jA yObj).trans
            (congrArg (fun q => (Pseudofunctor.CoGrothendieck.map q).obj yObj) hjAp))).op
          (sA yObj))
    (B : Scheme.{u}) (ψ : B ⟶ A) (i : Fin (n + 1)) :
    (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.toSchPseudofunctor
      X.isGroupoid ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj
        ⟨B, (jA.app ⟨op B⟩).toFunctor.obj ⟨⟨ψ⟩⟩⟩))).hom
      (eSec.hom.app _ (univ.1 (op ⟨B, (jA.app ⟨op B⟩).toFunctor.obj ⟨⟨ψ⟩⟩⟩)) i) =
      ψ.appTop.hom (c i) := by
  let M := bundleSectionSheaf X E
  let F := M.obj ⋙ CategoryTheory.forget AddCommGrpCat
  let yObj : Pseudofunctor.CoGrothendieck (schemeStack A).toSchPseudofunctor :=
    ⟨B, ULift.up (Discrete.mk ψ)⟩
  let xL := (Pseudofunctor.CoGrothendieck.map bundle.proj).obj
    ((Pseudofunctor.CoGrothendieck.map jA).obj yObj)
  let xP := (Pseudofunctor.CoGrothendieck.map pA).obj yObj
  have hxP_xL : xL = xP :=
    (congrArg (fun G => G.obj yObj)
      (Pseudofunctor.CoGrothendieck.map_comp_eq jA bundle.proj)).symm.trans
      (congrArg (fun q => (Pseudofunctor.CoGrothendieck.map q).obj yObj) hjAp)
  have hu := huniv_eq jA yObj
  have hsec_j := hsec_j_lift yObj
  have hcomp_eqToHom : ∀ {a b c : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor}
      (h1 : b = a) (h2 : c = b) (x : F.obj (op a)),
      (F.map (eqToHom h2).op) ((F.map (eqToHom h1).op) x) =
        (F.map (eqToHom (h2.trans h1)).op) x := by
    rintro _ _ _ rfl rfl x
    simp only [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
    rfl
  have hsec_eq : univ.1 (op ⟨B, (jA.app ⟨op B⟩).toFunctor.obj yObj.fiber⟩) =
      F.map (eqToHom hxP_xL).op (sA yObj) := by
    have hu' : univ.1 (op ⟨B, (jA.app ⟨op B⟩).toFunctor.obj yObj.fiber⟩) =
        F.map (eqToHom ((cartesianBundleSectionStack_base_eq M jA yObj).trans
          (congrArg (fun G => G.obj yObj)
            (Pseudofunctor.CoGrothendieck.map_comp_eq jA bundle.proj))).symm).op
          (cartesianBundleSectionStack_sec M jA yObj) := hu
    rw [hu', show cartesianBundleSectionStack_sec M jA yObj =
        F.map (eqToHom ((cartesianBundleSectionStack_base_eq M jA yObj).trans
          (congrArg (fun q => (Pseudofunctor.CoGrothendieck.map q).obj yObj) hjAp))).op
          (sA yObj) from hsec_j]
    exact hcomp_eqToHom _ _ (sA yObj)
  have h1 := congrFun (NatTrans.naturality_apply eSec.hom (eqToHom hxP_xL).op (sA yObj)) i
  have hsec_eq' := (congrFun (congrArg (eSec.hom.app (op xL)) hsec_eq) i).trans h1
  refine (congrArg (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.toSchPseudofunctor
    X.isGroupoid xL)).hom hsec_eq').trans ?_
  dsimp only [Stacks.CategoryTheory.FunctorToTypes.pow, Functor.id_map, Functor.comp_map]
  rw [hsA_def yObj]
  let v0 := fun j0 => (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.toSchPseudofunctor
    X.isGroupoid xP).symm).hom (ψ.appTop.hom (c j0))
  have hinv : (eSec.hom.app (op xP)) ((eSec.inv.app (op xP)) v0) = v0 :=
    congrArg (fun φ0 => (ConcreteCategory.hom φ0) v0) (Iso.inv_hom_id_app eSec (op xP))
  refine (congrArg (fun t =>
    (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.toSchPseudofunctor
      X.isGroupoid xL)).hom
      ((StackBigFlatSite.structureSheaf X.toSchPseudofunctor
        X.isGroupoid).obj.map (eqToHom hxP_xL).op t)) (congrFun hinv i)).trans ?_
  rw [StackBigFlatSite.structureSheaf_map_op X.toSchPseudofunctor X.isGroupoid]
  have hforget_eq : ∀ {a b : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor}
      (h : a = b) (s : Scheme.Γ.obj (op b.base)),
      (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.toSchPseudofunctor
        X.isGroupoid a)).hom
        ((ConcreteCategory.hom (Scheme.Γ.map ((Pseudofunctor.CoGrothendieck.forget
          X.toSchPseudofunctor).map (eqToHom h)).op))
          ((eqToHom (StackBigFlatSite.structureSheaf_obj_op X.toSchPseudofunctor
            X.isGroupoid b).symm).hom s)) =
        (eqToHom (show Scheme.Γ.obj (op b.base) = Scheme.Γ.obj (op a.base) from by
          subst h; rfl)).hom s := by
    rintro _ _ rfl s
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id, op_id]
    rfl
  exact hforget_eq hxP_xL (ψ.appTop.hom (c i))

end Helpers

open Classical in
/-- Step of `below_rank_translation_map`: relative Noether normalization in one fibre
coordinate gives a finite stack morphism from the product of the normal cover with the
affine line to the total space, extending the given cover on the zero section. -/
@[blueprint "below_rank_translation_realization"]
theorem belowRankTranslationRealization
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E)
    (htriv : E.carrier ≅
      CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor
        (fun _ : ULift.{u} (Fin r) => _root_.SheafOfModules.unit
          (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))))) :
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨bundle.total, bundle.proj.vcomp X.toBase⟩
    ∀ (hV : IsDeligneMumford V.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V)
      (m : ℤ) (hm : m < (r : ℤ))
      (W : {W : IntegralSubstack.IntegralClosedSubstack V //
        W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m})
      (N : Over (Spec (CommRingCat.of K)))
      (hNint : IsIntegral N.left) (hNnorm : IsNormalScheme N.left)
      (ι : StackOver.Hom
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom)))
        (W.1.W.toStackOver V))
      (hcover : IsFiniteSurjectiveSchemeCoverDMStack (W.1.W.toStackOver V) N ι),
      ∃ (T : Over (Spec (CommRingCat.of K)))
        (hi : IsIntegral T.left) (hn : IsNormalScheme T.left)
        (hs : IsSeparated T.hom) (hl : LocallyOfFiniteType T.hom)
        (hq : QuasiCompact T.hom) (hnoeth : IsLocallyNoetherian T.left),
        letI : IsIntegral T.left := hi
        letI : IsLocallyNoetherian T.left := hnoeth
        let S : StackOver (Spec (CommRingCat.of K)) :=
          StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom))
        ∃ (z : N.left ⟶ T.left) (η : T.left) (t : T.left.functionFieldˣ)
          (hz : AlgebraicGeometry.IsClosedImmersion z) (hzOver : z ≫ T.hom = N.hom),
          let zOver : Over.mk (AlgSpace.ofScheme.map N.hom) ⟶
              Over.mk (AlgSpace.ofScheme.map T.hom) :=
            Over.homMk (AlgSpace.ofScheme.map z) (by
              change AlgSpace.ofScheme.map z ≫ AlgSpace.ofScheme.map T.hom = _
              rw [← AlgSpace.ofScheme.map_comp, hzOver]
              rfl)
          let zS : StackOver.Hom
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))) S :=
            StackOver.ofAlgSpaceMap zOver
          ∃ j : StackOver.Hom S V,
            topologicalKrullDim T.left =
              (if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥) ∧
            (∀ y : T.left, TauCeti.AlgebraicGeometry.AlgebraicCycle.div t y =
              if y = η then 1 else 0) ∧
            closure {η} = Set.range z ∧
            IsRepresentableWith
              (fun Y _T q => Y.IsRepresentable ∧
                ∃ (S : Scheme.{u}) (e : yoneda.obj S ≅ Y),
                  IsFinite (yoneda.preimage (e.hom ≫ q))) j.left ∧
            Nonempty (@Iso ((StackOver.ofAlgSpace
                  (Over.mk (AlgSpace.ofScheme.map N.hom))).X.toSchPseudofunctor ⟶
                V.X.toSchPseudofunctor)
              CategoryTheory.Pseudofunctor.StrongTrans.homCategory
              (zS.left.vcomp j.left) (ι.left.vcomp (W.1.W.inclusionOver V).left)) := by
  intro V hV m hm W N hNint hNnorm ι hcover
  have hNdim : topologicalKrullDim N.left = WithBot.some (Int.toNat m : ℕ∞) :=
    belowRankTranslationCoverDimension hV m W.2.2 W N hNint ι hcover
  let πT : 𝔸(PUnit.{u + 1}; N.left) ⟶ N.left := 𝔸(PUnit.{u + 1}; N.left) ↘ N.left
  let T : Over (Spec (CommRingCat.of K)) := Over.mk (πT ≫ N.hom)
  let z : N.left ⟶ T.left := AffineSpace.homOfVector (𝟙 N.left) (fun _ => 0)
  obtain ⟨hi, hn, hs, hl, hq, hnoeth, η, t, hz, hzOver, hdimT, hdiv, hη⟩ :=
    belowRankTranslationScheme_explicit N hNint hNnorm hcover.2.2.2.1 hcover.2.2.2.2.1
      hcover.2.2.2.2.2.1 m W.2.2 hNdim
  letI : IsIntegral T.left := hi
  letI : IsLocallyNoetherian T.left := hnoeth
  let S : StackOver (Spec (CommRingCat.of K)) :=
    StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom))
  let zOver : Over.mk (AlgSpace.ofScheme.map N.hom) ⟶
      Over.mk (AlgSpace.ofScheme.map T.hom) :=
    Over.homMk (AlgSpace.ofScheme.map z) (by
      change AlgSpace.ofScheme.map z ≫ AlgSpace.ofScheme.map T.hom = _
      rw [← AlgSpace.ofScheme.map_comp, hzOver]
      rfl)
  let zS : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))) S :=
    StackOver.ofAlgSpaceMap zOver
  -- Write `r = n + 1` since `0 ≤ m < r`.
  have hrpos : 0 < r := by omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hrpos)
  -- The given finite representable morphism `f : S_N ⟶ V`.
  let SN : StackOver (Spec (CommRingCat.of K)) :=
    StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))
  let f : StackOver.Hom SN V :=
    Over.homMk (ι.left.vcomp (W.1.W.inclusionOver V).left) (by
      exact (Over.w (ι ≫ W.1.W.inclusionOver V)))
  -- Extract the base morphism `pN : S_N ⟶ X` and the trivialized coordinates `g : Fin (n+1) → Γ(N, ⊤)`.
  let pN : SN.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    f.left.vcomp bundle.proj
  obtain ⟨eSec0⟩ := trivialSectionsIso X.X (n + 1) E htriv
  let eSec : ((bundleSectionSheaf X.X E).obj ⋙ CategoryTheory.forget AddCommGrpCat) ≅
      (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid).obj ⋙
        CategoryTheory.forget CommRingCat ⋙
        Stacks.CategoryTheory.FunctorToTypes.pow (𝟭 (Type u)) (n + 1) :=
    Functor.isoWhiskerRight (eqToIso (bundleSectionSheaf_obj X.X E))
      (CategoryTheory.forget AddCommGrpCat) ≪≫ eSec0 ≪≫
      eqToIso (tuplePresheaf_eq_pow X.X (n + 1))
  let : Algebra K Γ(N.left, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ N.hom.appTop).hom.toAlgebra
  -- Evaluate `f` at the universal point `𝟙 N.left` and trivialize its fibre section.
  let yN : Pseudofunctor.CoGrothendieck SN.X.toSchPseudofunctor :=
    ⟨N.left, ULift.up (Discrete.mk (𝟙 N.left))⟩
  let xN : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor :=
    cartesianBundleSectionStack_base (bundleSectionSheaf X.X E) f.left yN
  let sN_id : ((bundleSectionSheaf X.X E).obj ⋙ CategoryTheory.forget AddCommGrpCat).obj (op xN) :=
    cartesianBundleSectionStack_sec (bundleSectionSheaf X.X E) f.left yN
  let g : Fin (n + 1) → Γ(N.left, ⊤) :=
    fun i =>
      let r0 : (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor
          X.X.isGroupoid).obj.obj (op xN) := eSec.hom.app (op xN) sN_id i
      let r1 : Scheme.Γ.obj (op xN.base) :=
        (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
          X.X.isGroupoid xN)).hom r0
      (eqToHom (show Scheme.Γ.obj (op xN.base) = Γ(N.left, ⊤) from by
        have hxNbase : xN.base = N.left :=
          cartesianBundleSectionStack_base_base (bundleSectionSheaf X.X E) f.left yN
        rw [hxNbase]; rfl)).hom r1
  -- Apply algebraic dependence and Nagata change of coordinates.
  obtain ⟨P, hPne, hPzero⟩ := exists_nonzero_mvPolynomial_aeval_eq_zero N hNint
    hcover.2.2.2.2.1 m.toNat (n + 1) (by omega) hNdim g
  obtain ⟨φ, Q, hQmonic, hQeval⟩ := exists_nagata_monic P hPne
  -- Define the translated coordinates on `T = 𝔸¹_N`.
  let g' : Fin (n + 1) → Γ(N.left, ⊤) :=
    fun i => MvPolynomial.aeval g (φ.symm (MvPolynomial.X i))
  let uCoord : Γ(𝔸(PUnit.{u + 1}; N.left), ⊤) := AffineSpace.coord N.left PUnit.unit
  let wTilde : Fin (n + 1) → Γ(𝔸(PUnit.{u + 1}; N.left), ⊤) :=
    Fin.cases (πT.appTop.hom (g' 0) + uCoord)
      (fun j => πT.appTop.hom (g' j.succ))
  let : Algebra K Γ(𝔸(PUnit.{u + 1}; N.left), ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ T.hom.appTop).hom.toAlgebra
  let w : Fin (n + 1) → Γ(𝔸(PUnit.{u + 1}; N.left), ⊤) :=
    fun i => MvPolynomial.aeval wTilde (φ (MvPolynomial.X i))
  -- Build the stack morphism `j : S ⟶ V` via `cartesianBundleSectionStack_lift`.
  let F := (bundleSectionSheaf X.X E).obj ⋙ CategoryTheory.forget AddCommGrpCat
  let πTS : S.X.toSchPseudofunctor ⟶ SN.X.toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map πT)
  let pT : S.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := πTS.vcomp pN
  let sT : ∀ y : Pseudofunctor.CoGrothendieck S.X.toSchPseudofunctor,
      F.obj (op ((Pseudofunctor.CoGrothendieck.map pT).obj y)) := fun y =>
    let φy : y.base ⟶ 𝔸(PUnit.{u + 1}; N.left) := y.fiber.down.as
    let xy : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor :=
      (Pseudofunctor.CoGrothendieck.map pT).obj y
    let wy : Fin (n + 1) →
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid).obj.obj (op xy) :=
      fun i => (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
        X.X.isGroupoid xy).symm).hom (φy.appTop.hom (w i))
    eSec.inv.app (op xy) wy
  have hsT : ∀ {y' y : Pseudofunctor.CoGrothendieck S.X.toSchPseudofunctor} (α : y' ⟶ y),
      sT y' = F.map ((Pseudofunctor.CoGrothendieck.map pT).map α).op (sT y) := by
    intro y' y α
    dsimp [sT]
    let xy' := (Pseudofunctor.CoGrothendieck.map pT).obj y'
    let xy := (Pseudofunctor.CoGrothendieck.map pT).obj y
    let αX : xy' ⟶ xy := (Pseudofunctor.CoGrothendieck.map pT).map α
    have hnat := NatTrans.naturality_apply eSec.inv αX.op
      (fun i => (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
        X.X.isGroupoid xy).symm).hom (y.fiber.down.as.appTop.hom (w i)))
    refine Eq.trans ?_ hnat
    congr 1
    funext i
    dsimp [Stacks.CategoryTheory.FunctorToTypes.pow]
    have hmap_op := StackBigFlatSite.structureSheaf_map_op X.X.toSchPseudofunctor
      X.X.isGroupoid αX
    have hcomm : y'.fiber.down.as.appTop.hom (w i) =
        α.base.appTop.hom (y.fiber.down.as.appTop.hom (w i)) := by
      have hα : y'.fiber.down.as = α.base ≫ y.fiber.down.as := by
        exact Discrete.eq_of_hom α.fiber
      rw [hα]
      change ((y.fiber.down.as.appTop ≫ α.base.appTop).hom (w i)) = _
      rfl
    have hsec_eq :
        (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
          X.X.isGroupoid xy')).hom (y'.fiber.down.as.appTop.hom (w i)) =
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid).obj.map αX.op
          ((eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
            X.X.isGroupoid xy).symm).hom (y.fiber.down.as.appTop.hom (w i))) := by
      rw [hmap_op, hcomm]
      rfl
    exact hsec_eq
  let jRaw : S.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor :=
    cartesianBundleSectionStack_lift (bundleSectionSheaf X.X E) pT sT hsT
  have hjOver : ∀ (B : Scheme.{u}) (x : S.X.toSchPseudofunctor.obj (.mk (op B))),
      V.str ((jRaw.app (.mk (op B))).toFunctor.obj x) = S.str x := by
    intro B x
    have hproj : jRaw ≫ bundle.proj = pT :=
      cartesianBundleSectionStack_lift_proj (bundleSectionSheaf X.X E) pT sT hsT
    have h1 : V.str ((jRaw.app (.mk (op B))).toFunctor.obj x) =
        X.str ((pT.app (.mk (op B))).toFunctor.obj x) := by
      change X.str (((jRaw ≫ bundle.proj).app (.mk (op B))).toFunctor.obj x) = _
      rw [hproj]
    have h2 : X.str ((pT.app (.mk (op B))).toFunctor.obj x) =
        SN.str ((πTS.app (.mk (op B))).toFunctor.obj x) := by
      exact StackOver.Hom.str_app f B ((πTS.app (.mk (op B))).toFunctor.obj x)
    rw [h1, h2]
    change ((x.down.as ≫ πT) ≫ N.hom) = x.down.as ≫ (πT ≫ N.hom)
    exact Category.assoc _ _ _
  let j : StackOver.Hom S V := StackOver.Hom.mk' jRaw hjOver
  -- Algebraic check: pulling back `w` along the zero section `z` recovers `g`.
  have hz_w : ∀ i : Fin (n + 1), z.appTop.hom (w i) = g i := by
    have hzπ : z ≫ πT = 𝟙 N.left := AffineSpace.homOfVector_over _ _
    have hz_uCoord : z.appTop.hom uCoord = 0 :=
      AffineSpace.homOfVector_appTop_coord (𝟙 N.left) (fun _ => 0) PUnit.unit
    have hz_wTilde : ∀ k : Fin (n + 1), z.appTop.hom (wTilde k) = g' k := by
      intro k
      cases k using Fin.cases with
      | zero =>
        change z.appTop.hom (πT.appTop.hom (g' 0) + uCoord) = g' 0
        rw [map_add, hz_uCoord, add_zero]
        have hcomp : z.appTop.hom (πT.appTop.hom (g' 0)) = (z ≫ πT).appTop.hom (g' 0) := rfl
        rw [hcomp, hzπ]
        simp
      | succ j =>
        change z.appTop.hom (πT.appTop.hom (g' j.succ)) = g' j.succ
        have hcomp : z.appTop.hom (πT.appTop.hom (g' j.succ)) = (z ≫ πT).appTop.hom (g' j.succ) := rfl
        rw [hcomp, hzπ]
        simp
    intro i
    have hcomm : z.appTop.hom (w i) = MvPolynomial.aeval (fun k => z.appTop.hom (wTilde k))
        (φ (MvPolynomial.X i)) := by
      dsimp [w]
      induction (φ (MvPolynomial.X i)) using MvPolynomial.induction_on with
      | C a =>
        simp only [MvPolynomial.aeval_C]
        change z.appTop.hom (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ T.hom.appTop).hom a) =
          ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ N.hom.appTop).hom a
        have hcomp_base : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ T.hom.appTop ≫ z.appTop =
            (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ N.hom.appTop := by
          rw [← Scheme.Hom.comp_appTop, hzOver]
        exact congrArg (fun φ0 => φ0.hom a) hcomp_base
      | add p q hp hq =>
        simp only [map_add, hp, hq]
      | mul_X p k hp =>
        simp only [map_mul, MvPolynomial.aeval_X, hp]
    rw [hcomm]
    have hfun : (fun k => z.appTop.hom (wTilde k)) = g' := funext hz_wTilde
    rw [hfun]
    have hg'eq : MvPolynomial.aeval g' = (MvPolynomial.aeval g).comp φ.symm.toAlgHom := by
      ext k
      simp [g']
    have hval := congrFun (congrArg DFunLike.coe hg'eq) (φ (MvPolynomial.X i))
    change MvPolynomial.aeval g' (φ (MvPolynomial.X i)) = g i
    rw [hval, AlgHom.comp_apply]
    change MvPolynomial.aeval g (φ.symm (φ (MvPolynomial.X i))) = g i
    rw [φ.symm_apply_apply, MvPolynomial.aeval_X]
  -- Finiteness of `j`: on any test scheme `U`, `S_T ×_V U` is isomorphic over `U` to
  -- `S_N ×_V 𝔸¹_U`, whose projection to `𝔸¹_U` is finite and whose coordinate satisfies
  -- the monic polynomial `Q(aTilde₁, ..., aTildeₙ)(T) = 0`.
  have hjfin : IsRepresentableWith
      (fun Y _T q => Y.IsRepresentable ∧
        ∃ (S : Scheme.{u}) (e : yoneda.obj S ≅ Y),
          IsFinite (yoneda.preimage (e.hom ≫ q))) j.left := by
    let M := bundleSectionSheaf X.X E
    obtain ⟨univ, hEquiv, _, _, huniv_eq⟩ :=
      cartesianBundleSectionStack_represents_explicit X.X M
    -- Step 1: `f.left = ι.left ≫ (W.1.W.inclusionOver V).left` is finite-scheme representable.
    have hι_fin : IsRepresentableWith
        (fun _ _ q => MorphismProperty.presheaf @IsFinite q) ι.left := by
      refine ⟨hcover.2.2.2.2.2.2.1.1, hcover.2.2.2.2.2.2.1.2.1, fun T0 t0 => ?_⟩
      obtain ⟨R0, _, S0, e0, hfin0⟩ := hcover.2.2.2.2.2.2.1.2.2 T0 t0
      exact ⟨R0, (IntegralSubstack.finite_presheaf_iff R0.toBase).mpr ⟨S0, e0, hfin0⟩⟩
    have hinc_fin : IsRepresentableWith
        (fun _ _ q => MorphismProperty.presheaf @IsFinite q)
        (W.1.W.inclusionOver V).left := by
      have hinc := ClosedSubstack.inclusionOver_finite V W.1.W
      refine ⟨hinc.1, hinc.2.1, fun T0 t0 => ?_⟩
      obtain ⟨R0, S0, e0, hfin0⟩ := hinc.2.2 T0 t0
      exact ⟨R0, (IntegralSubstack.finite_presheaf_iff R0.toBase).mpr ⟨S0, e0, hfin0⟩⟩
    have hf_fin : IsRepresentableWith
        (fun _ _ q => MorphismProperty.presheaf @IsFinite q) f.left :=
      isRepresentableWith_finScheme_comp ι.left (W.1.W.inclusionOver V).left hι_fin hinc_fin
    -- Step 2: test `j.left` against an arbitrary scheme `U` and `u : h_U ⟶ V`.
    refine ⟨S.X.isGroupoid, V.X.isGroupoid, fun U u => ?_⟩
    let uX : (schemeStack U).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
      u.vcomp bundle.proj
    let uBase : U ⟶ Spec (CommRingCat.of K) :=
      ((u.vcomp V.toBase).app (.mk (op U))).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 U))) |>.down.as
    let : Algebra K Γ(U, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ uBase.appTop).hom.toAlgebra
    let yU : Pseudofunctor.CoGrothendieck (schemeStack U).toSchPseudofunctor :=
      ⟨U, ULift.up (Discrete.mk (𝟙 U))⟩
    let xU : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor :=
      cartesianBundleSectionStack_base M u yU
    let sU_id : F.obj (op xU) := cartesianBundleSectionStack_sec M u yU
    let a : Fin (n + 1) → Γ(U, ⊤) := fun i =>
      let r0 : (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor
          X.X.isGroupoid).obj.obj (op xU) := eSec.hom.app (op xU) sU_id i
      let r1 : Scheme.Γ.obj (op xU.base) :=
        (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
          X.X.isGroupoid xU)).hom r0
      (eqToHom (show Scheme.Γ.obj (op xU.base) = Γ(U, ⊤) from by
        have hxUbase : xU.base = U := cartesianBundleSectionStack_base_base M u yU
        rw [hxUbase]; rfl)).hom r1
    let aTilde : Fin (n + 1) → Γ(U, ⊤) :=
      fun k => MvPolynomial.aeval a (φ.symm (MvPolynomial.X k))
    -- Build `U' = 𝔸¹_U` and the lifted morphism `u' : h_{U'} ⟶ V`.
    let U' : Scheme.{u} := 𝔸(PUnit.{u + 1}; U)
    let πU : U' ⟶ U := 𝔸(PUnit.{u + 1}; U) ↘ U
    let : Algebra K Γ(U', ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (πU ≫ uBase).appTop).hom.toAlgebra
    let sCoord : Γ(U', ⊤) := AffineSpace.coord U PUnit.unit
    let bTilde : Fin (n + 1) → Γ(U', ⊤) :=
      Fin.cases sCoord (fun k => πU.appTop.hom (aTilde k.succ))
    let b : Fin (n + 1) → Γ(U', ⊤) :=
      fun i => MvPolynomial.aeval bTilde (φ (MvPolynomial.X i))
    let πUS : (schemeStack U').toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map πU)
    let pU' : (schemeStack U').toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
      πUS.vcomp uX
    let sU' : ∀ y : Pseudofunctor.CoGrothendieck (schemeStack U').toSchPseudofunctor,
        F.obj (op ((Pseudofunctor.CoGrothendieck.map pU').obj y)) := fun y =>
      let φy : y.base ⟶ U' := y.fiber.down.as
      let xy : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor :=
        (Pseudofunctor.CoGrothendieck.map pU').obj y
      let by_ : Fin (n + 1) →
          (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid).obj.obj (op xy) :=
        fun i => (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
          X.X.isGroupoid xy).symm).hom (φy.appTop.hom (b i))
      eSec.inv.app (op xy) by_
    have hsU' : ∀ {y' y : Pseudofunctor.CoGrothendieck (schemeStack U').toSchPseudofunctor}
        (α : y' ⟶ y),
        sU' y' = F.map ((Pseudofunctor.CoGrothendieck.map pU').map α).op (sU' y) := by
      intro y' y α
      dsimp [sU']
      let xy' := (Pseudofunctor.CoGrothendieck.map pU').obj y'
      let xy := (Pseudofunctor.CoGrothendieck.map pU').obj y
      let αX : xy' ⟶ xy := (Pseudofunctor.CoGrothendieck.map pU').map α
      have hnat := NatTrans.naturality_apply eSec.inv αX.op
        (fun i => (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
          X.X.isGroupoid xy).symm).hom (y.fiber.down.as.appTop.hom (b i)))
      refine Eq.trans ?_ hnat
      congr 1
      funext i
      dsimp [Stacks.CategoryTheory.FunctorToTypes.pow]
      have hmap_op := StackBigFlatSite.structureSheaf_map_op X.X.toSchPseudofunctor
        X.X.isGroupoid αX
      have hcomm : y'.fiber.down.as.appTop.hom (b i) =
          α.base.appTop.hom (y.fiber.down.as.appTop.hom (b i)) := by
        have hα : y'.fiber.down.as = α.base ≫ y.fiber.down.as :=
          Discrete.eq_of_hom α.fiber
        rw [hα]
        change ((y.fiber.down.as.appTop ≫ α.base.appTop).hom (b i)) = _
        rfl
      rw [hmap_op, hcomm]
      rfl
    let u' : (schemeStack U').toSchPseudofunctor ⟶ V.X.toSchPseudofunctor :=
      cartesianBundleSectionStack_lift M pU' sU' hsU'
    -- Step 3: pull back `f.left` along `u'` to get a finite scheme `q' : Z' ⟶ U'`.
    obtain ⟨R', hR'_fin⟩ := hf_fin.2.2 U' u'
    obtain ⟨Z', eZ', hZ'fin⟩ := (IntegralSubstack.finite_presheaf_iff R'.toBase).mp hR'_fin
    let q' : Z' ⟶ U' := yoneda.preimage (eZ'.hom ≫ R'.toBase)
    have : IsFinite q' := hZ'fin
    -- Helper: pulling back a section along `ι.map αX` preserves global coordinates on `B`.
    have hcoord_map_ι : ∀ {B : Scheme.{u}}
        {x1 x2 : X.X.toSchPseudofunctor.obj ⟨op B⟩}
        (αX : x1 ⟶ x2) (s : F.obj (op ⟨B, x2⟩)) (i : Fin (n + 1)),
        (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
          X.X.isGroupoid ⟨B, x1⟩)).hom
          (eSec.hom.app (op ⟨B, x1⟩)
            (F.map ((Pseudofunctor.CoGrothendieck.ι X.X.toSchPseudofunctor B).map
              αX).op s) i) =
        (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
          X.X.isGroupoid ⟨B, x2⟩)).hom
          (eSec.hom.app (op ⟨B, x2⟩) s i) := by
      intro B x1 x2 αX s i
      have hnat := congrFun (NatTrans.naturality_apply eSec.hom
        ((Pseudofunctor.CoGrothendieck.ι X.X.toSchPseudofunctor B).map αX).op s) i
      rw [show (eSec.hom.app (op ⟨B, x1⟩)) _ i = _ from hnat]
      dsimp only [Stacks.CategoryTheory.FunctorToTypes.pow, Functor.id_map, Functor.comp_map]
      rw [StackBigFlatSite.structureSheaf_map_op X.X.toSchPseudofunctor X.X.isGroupoid]
      have hid : (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).map
          ((Pseudofunctor.CoGrothendieck.ι X.X.toSchPseudofunctor B).map αX) = 𝟙 B := rfl
      rw [hid]
      change (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
        X.X.isGroupoid ⟨B, x1⟩)).hom
        ((ConcreteCategory.hom (Scheme.Γ.map (𝟙 (op B)))) _) = _
      rw [CategoryTheory.Functor.map_id]
      rfl
    -- Helper: coordinates of `univ` pulled back along `k : h_A ⟶ V` equal `ψ^*(c i)`.
    -- Instantiate coordinate helpers for `f.left`, `u`, `u'`, and `j.left`.
    have hf_c := coord_of_stack_map E hX.1 bundle eSec univ huniv_eq f.left g (fun _ => rfl)
    have hu_c := coord_of_stack_map E hX.1 bundle eSec univ huniv_eq u a (fun _ => rfl)
    have hu'_c := coord_of_stack_lift E hX.1 bundle eSec univ huniv_eq pU' b sU' hsU'
      (fun _ => rfl) u'
      (cartesianBundleSectionStack_lift_proj M pU' sU' hsU')
      (cartesianBundleSectionStack_lift_sec M pU' sU' hsU')
    have hj_c := coord_of_stack_lift E hX.1 bundle eSec univ huniv_eq pT w sT hsT
      (fun _ => rfl) jRaw
      (cartesianBundleSectionStack_lift_proj M pT sT hsT)
      (cartesianBundleSectionStack_lift_sec M pT sT hsT)
    -- Step 4: helper relating fibre isomorphisms in `V` to coordinate equalities.
    have hf_coord : ∀ (B : Scheme.{u}) (nB : B ⟶ N.left) (vB' : B ⟶ U')
        (_ : (f.left.app ⟨op B⟩).toFunctor.obj ⟨⟨nB⟩⟩ ≅
          (u'.app ⟨op B⟩).toFunctor.obj ⟨⟨vB'⟩⟩),
        ∀ i : Fin (n + 1), nB.appTop.hom (g i) = vB'.appTop.hom (b i) := by
      intro B nB vB' α i
      have hsec := (section_stack_lift_hom_unique bundle.proj F univ hEquiv B _ _).2.2 α.hom
      exact (hf_c B nB i).symm.trans ((congrArg (fun s =>
        (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
          X.X.isGroupoid ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj
            ⟨B, (f.left.app ⟨op B⟩).toFunctor.obj ⟨⟨nB⟩⟩⟩))).hom
          (eSec.hom.app _ s i)) hsec).trans
        ((hcoord_map_ι ((bundle.proj.app ⟨op B⟩).toFunctor.map α.hom) _ i).trans (hu'_c B vB' i)))
    have hj_coord : ∀ (B : Scheme.{u}) (tB : B ⟶ T.left) (vB : B ⟶ U)
        (_ : (j.left.app ⟨op B⟩).toFunctor.obj ⟨⟨tB⟩⟩ ≅
          (u.app ⟨op B⟩).toFunctor.obj ⟨⟨vB⟩⟩),
        ∀ i : Fin (n + 1), tB.appTop.hom (w i) = vB.appTop.hom (a i) := by
      intro B tB vB β i
      have hsec := (section_stack_lift_hom_unique bundle.proj F univ hEquiv B _ _).2.2 β.hom
      exact (hj_c B tB i).symm.trans ((congrArg (fun s =>
        (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
          X.X.isGroupoid ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj
            ⟨B, (j.left.app ⟨op B⟩).toFunctor.obj ⟨⟨tB⟩⟩⟩))).hom
          (eSec.hom.app _ s i)) hsec).trans
        ((hcoord_map_ι ((bundle.proj.app ⟨op B⟩).toFunctor.map β.hom) _ i).trans (hu_c B vB i)))
    have hcoord_mv_symm : ∀ (B : Scheme.{u}) (nB : B ⟶ N.left) (vB' : B ⟶ U'),
        nB ≫ N.hom = vB' ≫ (πU ≫ uBase) →
        (∀ i : Fin (n + 1), nB.appTop.hom (g i) = vB'.appTop.hom (b i)) →
        ∀ k : Fin (n + 1), nB.appTop.hom (g' k) = vB'.appTop.hom (bTilde k) := by
      intro B nB vB' hBaseEq h i
      have hBase : ∀ c : K,
          nB.appTop.hom (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ N.hom.appTop).hom c) =
          vB'.appTop.hom (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (πU ≫ uBase).appTop).hom c) := by
        intro c
        have hcomp : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ N.hom.appTop ≫ nB.appTop =
            (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (πU ≫ uBase).appTop ≫ vB'.appTop := by
          rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hBaseEq]
        exact congrArg (fun φ0 => φ0.hom c) hcomp
      exact ringHom_aeval_equiv_eq nB.appTop.hom vB'.appTop.hom hBase φ.symm g b h g' bTilde
        (fun _ => rfl)
        (aeval_symm_of_aeval_equiv φ bTilde b (fun _ => rfl)) i
    -- On `Z'`, `sCoord` satisfies the monic polynomial `Q_U`, so `q' ≫ πU` is finite.
    let Q_U : Polynomial Γ(U, ⊤) :=
      Q.map (MvPolynomial.aeval (fun k : Fin n => aTilde k.succ)).toRingHom
    have hQ_U_monic : Q_U.Monic := hQmonic.map _
    have hQ_U_eval : Q_U.eval₂ (q' ≫ πU).appTop.hom (q'.appTop.hom sCoord) = 0 := by
      let p0 := (R'.equiv (op Z')).obj ⟨⟨eZ'.hom.app (op Z') (𝟙 Z')⟩⟩
      let nZ : Z' ⟶ N.left := p0.fst.down.as
      have hvZ' : p0.snd.down.as = q' := by
        have hb := SpaceRep.toBase_app R' (op Z') (eZ'.hom.app (op Z') (𝟙 Z'))
        have hm : (eZ'.hom ≫ R'.toBase).app (op Z') (𝟙 Z') = (yoneda.map q').app (op Z') (𝟙 Z') := by
          rw [show yoneda.map q' = eZ'.hom ≫ R'.toBase from yoneda.map_preimage _]
        exact hb.symm.trans (hm.trans (Category.id_comp q'))
      have hBaseZ' : nZ ≫ N.hom = q' ≫ (πU ≫ uBase) := by
        have hstr1 : V.str ((f.left.app ⟨op Z'⟩).toFunctor.obj p0.fst) = nZ ≫ N.hom :=
          StackOver.Hom.str_app f Z' p0.fst
        have hstr2 : V.str ((u'.app ⟨op Z'⟩).toFunctor.obj p0.snd) = q' ≫ (πU ≫ uBase) := by
          have hp : u' ≫ bundle.proj = pU' :=
            cartesianBundleSectionStack_lift_proj M pU' sU' hsU'
          have h1 : V.str ((u'.app ⟨op Z'⟩).toFunctor.obj p0.snd) =
              X.str ((pU'.app ⟨op Z'⟩).toFunctor.obj p0.snd) := by
            change X.str (((u' ≫ bundle.proj).app ⟨op Z'⟩).toFunctor.obj p0.snd) = _
            rw [hp]
          have h2 : X.str ((pU'.app ⟨op Z'⟩).toFunctor.obj p0.snd) =
              p0.snd.down.as ≫ (πU ≫ uBase) := by
            let vU : Z' ⟶ U := p0.snd.down.as ≫ πU
            have hnat := ((u.vcomp V.toBase).naturality vU.op.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk (𝟙 U)))
            have hsrc : (((schemeStack U).toSchPseudofunctor.map vU.op.toLoc).toFunctor.obj
                (ULift.up (Discrete.mk (𝟙 U)))) = (πUS.app ⟨op Z'⟩).toFunctor.obj p0.snd := by
              apply ULift.ext; apply Discrete.ext
              change vU ≫ 𝟙 U = p0.snd.down.as ≫ πU
              exact Category.comp_id _
            have hstr : V.str ((u.app ⟨op Z'⟩).toFunctor.obj
                (((schemeStack U).toSchPseudofunctor.map vU.op.toLoc).toFunctor.obj
                  (ULift.up (Discrete.mk (𝟙 U))))) = vU ≫ uBase :=
              Discrete.eq_of_hom hnat
            rw [hsrc] at hstr
            exact (Category.assoc p0.snd.down.as πU uBase).symm ▸ hstr
          rw [h1, h2, hvZ']
        exact hstr1.symm.trans ((Discrete.eq_of_hom ((V.toBase.app ⟨op Z'⟩).toFunctor.map
          p0.iso.hom)).trans hstr2)
      have hcoord := hcoord_mv_symm Z' nZ q' hBaseZ'
        (hf_coord Z' nZ q' (p0.iso ≪≫ (u'.app ⟨op Z'⟩).toFunctor.mapIso (eqToIso (by
          apply ULift.ext; apply Discrete.ext; exact hvZ'))))
      have h0 : nZ.appTop.hom (g' 0) = q'.appTop.hom sCoord := hcoord 0
      have hsucc : ∀ k : Fin n, nZ.appTop.hom (g' k.succ) = (q' ≫ πU).appTop.hom (aTilde k.succ) := by
        intro k
        have := hcoord k.succ
        change nZ.appTop.hom (g' k.succ) = q'.appTop.hom (πU.appTop.hom (aTilde k.succ)) at this
        exact this
      have hQ_pull : Q_U.eval₂ (q' ≫ πU).appTop.hom (q'.appTop.hom sCoord) =
          nZ.appTop.hom ((Q.map (MvPolynomial.aeval (R := K) (fun k : Fin n => g' k.succ)).toRingHom).eval
            (g' 0)) := by
        rw [← h0, Polynomial.eval_map, Polynomial.hom_eval₂]
        dsimp [Q_U]
        rw [Polynomial.eval₂_map]
        have hcomp_ring :
            (CommRingCat.Hom.hom (Scheme.Hom.app πU ⊤ ≫ Scheme.Hom.app q' ⊤)).comp
              (MvPolynomial.aeval (R := K) (fun k : Fin n => aTilde k.succ)).toRingHom =
            nZ.appTop.hom.comp
              (MvPolynomial.aeval (R := K) (fun k : Fin n => g' k.succ)).toRingHom := by
          have happ : (CommRingCat.Hom.hom (Scheme.Hom.app πU ⊤ ≫ Scheme.Hom.app q' ⊤)) =
              (CommRingCat.Hom.hom (Scheme.Hom.appTop (q' ≫ πU))) := by
            ext x
            rfl
          rw [happ]
          apply MvPolynomial.ringHom_ext
          · intro k
            have hL : ((CommRingCat.Hom.hom (Scheme.Hom.appTop (q' ≫ πU))).comp
                (MvPolynomial.aeval (R := K) (fun k : Fin n => aTilde k.succ)).toRingHom)
                (MvPolynomial.C k) =
                (q' ≫ πU).appTop.hom ((algebraMap K Γ(U, ⊤)) k) :=
              congrArg (q' ≫ πU).appTop.hom (MvPolynomial.aeval_C _ k)
            have hR : (nZ.appTop.hom.comp
                (MvPolynomial.aeval (R := K) (fun k : Fin n => g' k.succ)).toRingHom)
                (MvPolynomial.C k) =
                nZ.appTop.hom ((algebraMap K Γ(N.left, ⊤)) k) :=
              congrArg nZ.appTop.hom (MvPolynomial.aeval_C _ k)
            have hcomp : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (πU ≫ uBase).appTop ≫ q'.appTop =
                (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ N.hom.appTop ≫ nZ.appTop := by
              rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hBaseZ']
            exact hL.trans ((congrArg (fun φ0 => φ0.hom k) hcomp).trans hR.symm)
          · intro k
            have hL : ((CommRingCat.Hom.hom (Scheme.Hom.appTop (q' ≫ πU))).comp
                (MvPolynomial.aeval (R := K) (fun k : Fin n => aTilde k.succ)).toRingHom)
                (MvPolynomial.X k) =
                (q' ≫ πU).appTop.hom (aTilde k.succ) :=
              congrArg (q' ≫ πU).appTop.hom (MvPolynomial.aeval_X _ k)
            have hR : (nZ.appTop.hom.comp
                (MvPolynomial.aeval (R := K) (fun k : Fin n => g' k.succ)).toRingHom)
                (MvPolynomial.X k) =
                nZ.appTop.hom (g' k.succ) :=
              congrArg nZ.appTop.hom (MvPolynomial.aeval_X _ k)
            exact hL.trans ((hsucc k).symm.trans hR.symm)
        exact congrArg (fun ρ => Polynomial.eval₂ ρ (nZ.appTop.hom (g' 0)) Q) hcomp_ring
      rw [hQ_pull, Polynomial.eval_map, hQeval Γ(N.left, ⊤) g hPzero, map_zero]
    have hq'πU_fin : IsFinite (q' ≫ πU) :=
      isFinite_comp_affineLine_proj_of_monic_eval_eq_zero q' Q_U hQ_U_monic hQ_U_eval
    -- Step 5: represent `S_T ×_V h_U` by `R'.space` via `(n, v') ↦ (t, v)`.
    -- Helpers to translate coordinate equalities between `(g', bTilde)` and `(wTilde, aTilde)`.
    have hcoord_mv_fwd : ∀ (B : Scheme.{u}) (tB : B ⟶ T.left) (vB : B ⟶ U),
        (tB ≫ πT) ≫ N.hom = vB ≫ uBase →
        (∀ k : Fin (n + 1), tB.appTop.hom (wTilde k) = vB.appTop.hom (aTilde k)) →
        ∀ i : Fin (n + 1), tB.appTop.hom (w i) = vB.appTop.hom (a i) := by
      intro B tB vB hBaseEq h i
      have hBase : ∀ c : K,
          tB.appTop.hom (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ T.hom.appTop).hom c) =
          vB.appTop.hom (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ uBase.appTop).hom c) := by
        intro c
        have hcomp : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ T.hom.appTop ≫ tB.appTop =
            (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ uBase.appTop ≫ vB.appTop := by
          rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
          exact congrArg (fun m => (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ m.appTop)
            ((Category.assoc tB πT N.hom).symm.trans hBaseEq)
        exact congrArg (fun φ0 => φ0.hom c) hcomp
      letI : Algebra K Γ(T.left, ⊤) :=
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ T.hom.appTop).hom.toAlgebra
      exact ringHom_aeval_equiv_eq tB.appTop.hom vB.appTop.hom hBase φ wTilde aTilde h w a
        (fun _ => rfl) (aeval_symm_of_aeval_equiv φ.symm a aTilde (fun _ => rfl)) i
    have hcoord_mv_symm_inv : ∀ (B : Scheme.{u}) (tB : B ⟶ T.left) (vB : B ⟶ U),
        (tB ≫ πT) ≫ N.hom = vB ≫ uBase →
        (∀ i : Fin (n + 1), tB.appTop.hom (w i) = vB.appTop.hom (a i)) →
        ∀ k : Fin (n + 1), tB.appTop.hom (wTilde k) = vB.appTop.hom (aTilde k) := by
      intro B tB vB hBaseEq h k
      have hBase : ∀ c : K,
          tB.appTop.hom (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ T.hom.appTop).hom c) =
          vB.appTop.hom (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ uBase.appTop).hom c) := by
        intro c
        have hcomp : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ T.hom.appTop ≫ tB.appTop =
            (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ uBase.appTop ≫ vB.appTop := by
          rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
          exact congrArg (fun m => (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ m.appTop)
            ((Category.assoc tB πT N.hom).symm.trans hBaseEq)
        exact congrArg (fun φ0 => φ0.hom c) hcomp
      letI : Algebra K Γ(T.left, ⊤) :=
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ T.hom.appTop).hom.toAlgebra
      exact ringHom_aeval_equiv_eq tB.appTop.hom vB.appTop.hom hBase φ.symm w a h wTilde aTilde
        (aeval_symm_of_aeval_equiv φ wTilde w (fun _ => rfl)) (fun _ => rfl) k
    have hcoord_mv_bwd : ∀ (B : Scheme.{u}) (nB : B ⟶ N.left) (vB' : B ⟶ U'),
        nB ≫ N.hom = vB' ≫ (πU ≫ uBase) →
        (∀ k : Fin (n + 1), nB.appTop.hom (g' k) = vB'.appTop.hom (bTilde k)) →
        ∀ i : Fin (n + 1), nB.appTop.hom (g i) = vB'.appTop.hom (b i) := by
      intro B nB vB' hBaseEq h i
      have hBase : ∀ c : K,
          nB.appTop.hom (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ N.hom.appTop).hom c) =
          vB'.appTop.hom (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (πU ≫ uBase).appTop).hom c) := by
        intro c
        have hcomp : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ N.hom.appTop ≫ nB.appTop =
            (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (πU ≫ uBase).appTop ≫ vB'.appTop := by
          rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hBaseEq]
        exact congrArg (fun φ0 => φ0.hom c) hcomp
      exact ringHom_aeval_equiv_eq nB.appTop.hom vB'.appTop.hom hBase φ g' bTilde h g b
        (aeval_symm_of_aeval_equiv φ.symm g g' (fun _ => rfl)) (fun _ => rfl) i
    -- Base-equality helpers for `p ∈ CategoricalPullback`.
    have hbase_of_f_u' : ∀ (B : Scheme.{u}) (nB : B ⟶ N.left) (vB' : B ⟶ U')
        (_ : (f.left.app ⟨op B⟩).toFunctor.obj ⟨⟨nB⟩⟩ ≅
          (u'.app ⟨op B⟩).toFunctor.obj ⟨⟨vB'⟩⟩),
        nB ≫ N.hom = vB' ≫ (πU ≫ uBase) := by
      intro B nB vB' α
      have hstr1 : V.str ((f.left.app ⟨op B⟩).toFunctor.obj ⟨⟨nB⟩⟩) = nB ≫ N.hom :=
        StackOver.Hom.str_app f B ⟨⟨nB⟩⟩
      have hstr2 : V.str ((u'.app ⟨op B⟩).toFunctor.obj ⟨⟨vB'⟩⟩) = vB' ≫ (πU ≫ uBase) := by
        have hp : u' ≫ bundle.proj = pU' :=
          cartesianBundleSectionStack_lift_proj M pU' sU' hsU'
        have h1 : V.str ((u'.app ⟨op B⟩).toFunctor.obj ⟨⟨vB'⟩⟩) =
            X.str ((pU'.app ⟨op B⟩).toFunctor.obj ⟨⟨vB'⟩⟩) := by
          change X.str (((u' ≫ bundle.proj).app ⟨op B⟩).toFunctor.obj ⟨⟨vB'⟩⟩) = _
          rw [hp]
        have h2 : X.str ((pU'.app ⟨op B⟩).toFunctor.obj ⟨⟨vB'⟩⟩) = vB' ≫ (πU ≫ uBase) := by
          let vU : B ⟶ U := vB' ≫ πU
          have hnat := ((u.vcomp V.toBase).naturality vU.op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk (𝟙 U)))
          have hsrc : (((schemeStack U).toSchPseudofunctor.map vU.op.toLoc).toFunctor.obj
              (ULift.up (Discrete.mk (𝟙 U)))) = (πUS.app ⟨op B⟩).toFunctor.obj ⟨⟨vB'⟩⟩ := by
            apply ULift.ext; apply Discrete.ext
            change vU ≫ 𝟙 U = vB' ≫ πU
            exact Category.comp_id _
          have hstr : V.str ((u.app ⟨op B⟩).toFunctor.obj
              (((schemeStack U).toSchPseudofunctor.map vU.op.toLoc).toFunctor.obj
                (ULift.up (Discrete.mk (𝟙 U))))) = vU ≫ uBase :=
            Discrete.eq_of_hom hnat
          rw [hsrc] at hstr
          exact (Category.assoc vB' πU uBase).symm ▸ hstr
        rw [h1, h2]
      exact hstr1.symm.trans ((Discrete.eq_of_hom ((V.toBase.app ⟨op B⟩).toFunctor.map
        α.hom)).trans hstr2)
    have hbase_of_j_u : ∀ (B : Scheme.{u}) (tB : B ⟶ T.left) (vB : B ⟶ U)
        (_ : (j.left.app ⟨op B⟩).toFunctor.obj ⟨⟨tB⟩⟩ ≅
          (u.app ⟨op B⟩).toFunctor.obj ⟨⟨vB⟩⟩),
        (tB ≫ πT) ≫ N.hom = vB ≫ uBase := by
      intro B tB vB β
      have hstr1 : V.str ((j.left.app ⟨op B⟩).toFunctor.obj ⟨⟨tB⟩⟩) = (tB ≫ πT) ≫ N.hom := by
        have h := StackOver.Hom.str_app j B ⟨⟨tB⟩⟩
        exact h.trans (Category.assoc tB πT N.hom).symm
      have hstr2 : V.str ((u.app ⟨op B⟩).toFunctor.obj ⟨⟨vB⟩⟩) = vB ≫ uBase := by
        have hnat := ((u.vcomp V.toBase).naturality vB.op.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (𝟙 U)))
        have hsrc : (((schemeStack U).toSchPseudofunctor.map vB.op.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 U)))) = (⟨⟨vB⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨op B⟩) := by
          apply ULift.ext; apply Discrete.ext
          change vB ≫ 𝟙 U = vB
          exact Category.comp_id _
        have hstr : V.str ((u.app ⟨op B⟩).toFunctor.obj
            (((schemeStack U).toSchPseudofunctor.map vB.op.toLoc).toFunctor.obj
              (ULift.up (Discrete.mk (𝟙 U))))) = vB ≫ uBase :=
          Discrete.eq_of_hom hnat
        rw [hsrc] at hstr
        exact hstr
      exact hstr1.symm.trans ((Discrete.eq_of_hom ((V.toBase.app ⟨op B⟩).toFunctor.map
        β.hom)).trans hstr2)
    -- Object-level bijection between `CategoricalPullback (f_b, u'_b)` and `CategoricalPullback (j_b, u_b)`.
    have hjp : j.left ≫ bundle.proj = pT :=
      cartesianBundleSectionStack_lift_proj M pT sT hsT
    have hu'p : u' ≫ bundle.proj = pU' :=
      cartesianBundleSectionStack_lift_proj M pU' sU' hsU'
    have hobj_j_eq : ∀ (B : Scheme.{u}) (tB : B ⟶ T.left) (nB : B ⟶ N.left),
        tB ≫ πT = nB →
        (bundle.proj.app ⟨op B⟩).toFunctor.obj ((j.left.app ⟨op B⟩).toFunctor.obj ⟨⟨tB⟩⟩) =
          (bundle.proj.app ⟨op B⟩).toFunctor.obj ((f.left.app ⟨op B⟩).toFunctor.obj ⟨⟨nB⟩⟩) := by
      intro B tB nB ht
      have h1 : (bundle.proj.app ⟨op B⟩).toFunctor.obj ((j.left.app ⟨op B⟩).toFunctor.obj ⟨⟨tB⟩⟩) =
          (pT.app ⟨op B⟩).toFunctor.obj ⟨⟨tB⟩⟩ :=
        congrArg (fun q => (q.app ⟨op B⟩).toFunctor.obj ⟨⟨tB⟩⟩) hjp
      have h2 : (pT.app ⟨op B⟩).toFunctor.obj ⟨⟨tB⟩⟩ =
          (pN.app ⟨op B⟩).toFunctor.obj ⟨⟨tB ≫ πT⟩⟩ := rfl
      rw [h1, h2, ht]
      rfl
    have hobj_u_eq : ∀ (B : Scheme.{u}) (vB' : B ⟶ U') (vB : B ⟶ U),
        vB' ≫ πU = vB →
        (bundle.proj.app ⟨op B⟩).toFunctor.obj ((u'.app ⟨op B⟩).toFunctor.obj ⟨⟨vB'⟩⟩) =
          (bundle.proj.app ⟨op B⟩).toFunctor.obj ((u.app ⟨op B⟩).toFunctor.obj ⟨⟨vB⟩⟩) := by
      intro B vB' vB hv
      have h1 : (bundle.proj.app ⟨op B⟩).toFunctor.obj ((u'.app ⟨op B⟩).toFunctor.obj ⟨⟨vB'⟩⟩) =
          (pU'.app ⟨op B⟩).toFunctor.obj ⟨⟨vB'⟩⟩ :=
        congrArg (fun q => (q.app ⟨op B⟩).toFunctor.obj ⟨⟨vB'⟩⟩) hu'p
      have h2 : (pU'.app ⟨op B⟩).toFunctor.obj ⟨⟨vB'⟩⟩ =
          (uX.app ⟨op B⟩).toFunctor.obj ⟨⟨vB' ≫ πU⟩⟩ := rfl
      rw [h1, h2, hv]
      rfl
    let ψ_sub : ∀ (bo : Scheme.{u}ᵒᵖ)
        (p : Limits.CategoricalPullback (f.left.app ⟨bo⟩).toFunctor (u'.app ⟨bo⟩).toFunctor),
        let B := bo.unop
        let nB : B ⟶ N.left := p.fst.down.as
        let vB' : B ⟶ U' := p.snd.down.as
        let vB : B ⟶ U := vB' ≫ πU
        let tB : B ⟶ T.left := AffineSpace.homOfVector nB
          (fun _ => vB.appTop.hom (aTilde 0) - nB.appTop.hom (g' 0))
        { q : Limits.CategoricalPullback (j.left.app ⟨bo⟩).toFunctor (u.app ⟨bo⟩).toFunctor //
          q.fst = ⟨⟨tB⟩⟩ ∧ q.snd = ⟨⟨vB⟩⟩ ∧
          ∀ (h1 : q.fst = ⟨⟨tB⟩⟩) (h2 : q.snd = ⟨⟨vB⟩⟩),
          (bundle.proj.app ⟨bo⟩).toFunctor.map q.iso.hom =
            eqToHom (congrArg (fun x => (bundle.proj.app ⟨bo⟩).toFunctor.obj ((j.left.app ⟨bo⟩).toFunctor.obj x)) h1) ≫
            eqToHom (hobj_j_eq B tB nB (AffineSpace.homOfVector_over _ _)) ≫
            (bundle.proj.app ⟨bo⟩).toFunctor.map p.iso.hom ≫
            eqToHom (hobj_u_eq B vB' vB rfl) ≫
            eqToHom (congrArg (fun x => (bundle.proj.app ⟨bo⟩).toFunctor.obj ((u.app ⟨bo⟩).toFunctor.obj x)) h2).symm } := fun bo p =>
      let B := bo.unop
      let nB : B ⟶ N.left := p.fst.down.as
      let vB' : B ⟶ U' := p.snd.down.as
      let vB : B ⟶ U := vB' ≫ πU
      let tB : B ⟶ T.left := AffineSpace.homOfVector nB
        (fun _ => vB.appTop.hom (aTilde 0) - nB.appTop.hom (g' 0))
      have ht_over : tB ≫ πT = nB := AffineSpace.homOfVector_over _ _
      have hBaseEq : nB ≫ N.hom = vB' ≫ (πU ≫ uBase) := hbase_of_f_u' B nB vB' p.iso
      have hcoord_g' := hcoord_mv_symm B nB vB' hBaseEq (hf_coord B nB vB' p.iso)
      have hwTilde_eq : ∀ k : Fin (n + 1), tB.appTop.hom (wTilde k) = vB.appTop.hom (aTilde k) := by
        intro k
        refine Fin.cases ?_ ?_ k
        · change tB.appTop.hom (πT.appTop.hom (g' 0) + uCoord) = vB.appTop.hom (aTilde 0)
          rw [map_add]
          have hu_val : tB.appTop.hom uCoord = vB.appTop.hom (aTilde 0) - nB.appTop.hom (g' 0) :=
            AffineSpace.homOfVector_appTop_coord _ _ _
          have hg_val : tB.appTop.hom (πT.appTop.hom (g' 0)) = nB.appTop.hom (g' 0) := by
            change (tB ≫ πT).appTop.hom (g' 0) = _
            rw [ht_over]
          rw [hg_val, hu_val, add_sub_cancel]
        · intro k'
          change tB.appTop.hom (πT.appTop.hom (g' k'.succ)) = vB.appTop.hom (aTilde k'.succ)
          have hg_val : tB.appTop.hom (πT.appTop.hom (g' k'.succ)) = nB.appTop.hom (g' k'.succ) := by
            change (tB ≫ πT).appTop.hom (g' k'.succ) = _
            rw [ht_over]
          rw [hg_val, hcoord_g' k'.succ]
          rfl
      have hw_eq : ∀ i : Fin (n + 1), tB.appTop.hom (w i) = vB.appTop.hom (a i) :=
        hcoord_mv_fwd B tB vB (by rw [ht_over, hBaseEq, Category.assoc]) hwTilde_eq
      let kX : (bundle.proj.app ⟨bo⟩).toFunctor.obj ((j.left.app ⟨bo⟩).toFunctor.obj ⟨⟨tB⟩⟩) ⟶
          (bundle.proj.app ⟨bo⟩).toFunctor.obj ((u.app ⟨bo⟩).toFunctor.obj ⟨⟨vB⟩⟩) :=
        eqToHom (hobj_j_eq B tB nB ht_over) ≫
          (bundle.proj.app ⟨bo⟩).toFunctor.map p.iso.hom ≫
          eqToHom (hobj_u_eq B vB' vB rfl)
      have hsec_eq : univ.1 (op ⟨B, (j.left.app ⟨bo⟩).toFunctor.obj ⟨⟨tB⟩⟩⟩) =
          F.map ((Pseudofunctor.CoGrothendieck.ι X.X.toSchPseudofunctor B).map kX).op
            (univ.1 (op ⟨B, (u.app ⟨bo⟩).toFunctor.obj ⟨⟨vB⟩⟩⟩)) := by
        apply (ConcreteCategory.bijective_of_isIso (eSec.hom.app _)).1
        funext i
        apply (ConcreteCategory.bijective_of_isIso
          (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
            X.X.isGroupoid _))).1
        exact (hj_c B tB i).trans ((hw_eq i).trans
          ((hcoord_map_ι kX _ i).trans (hu_c B vB i)).symm)
      let hex := (section_stack_lift_hom_unique bundle.proj F univ hEquiv B _ _).2.1 kX hsec_eq
      let lift := Classical.choose hex
      have hlift_spec : (bundle.proj.app ⟨bo⟩).toFunctor.map lift = kX := Classical.choose_spec hex
      let hlift_iso : IsIso lift := (V.X.isGroupoid B).all_isIso lift
      ⟨{ fst := ⟨⟨tB⟩⟩, snd := ⟨⟨vB⟩⟩, iso := @asIso _ _ _ _ lift hlift_iso }, rfl, rfl, fun _ _ => by
        dsimp only [asIso]
        rw [hlift_spec]
        dsimp only [kX]
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]⟩
    let ψ_obj := fun bo p => (ψ_sub bo p).1
    have hψ_proj : ∀ (bo : Scheme.{u}ᵒᵖ)
        (p : Limits.CategoricalPullback (f.left.app ⟨bo⟩).toFunctor (u'.app ⟨bo⟩).toFunctor),
        (bundle.proj.app ⟨bo⟩).toFunctor.map (ψ_obj bo p).iso.hom =
          eqToHom (hobj_j_eq bo.unop (ψ_obj bo p).fst.down.as p.fst.down.as
              (AffineSpace.homOfVector_over _ _)) ≫
            (bundle.proj.app ⟨bo⟩).toFunctor.map p.iso.hom ≫
            eqToHom (hobj_u_eq bo.unop p.snd.down.as (ψ_obj bo p).snd.down.as rfl) := fun bo p => by
      simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
        (ψ_sub bo p).2.2.2 (ψ_sub bo p).2.1 (ψ_sub bo p).2.2.1
    let ψ_inv_sub : ∀ (bo : Scheme.{u}ᵒᵖ)
        (q : Limits.CategoricalPullback (j.left.app ⟨bo⟩).toFunctor (u.app ⟨bo⟩).toFunctor),
        let B := bo.unop
        let tB : B ⟶ T.left := q.fst.down.as
        let vB : B ⟶ U := q.snd.down.as
        let nB : B ⟶ N.left := tB ≫ πT
        let vB' : B ⟶ U' := AffineSpace.homOfVector vB (fun _ => nB.appTop.hom (g' 0))
        { p : Limits.CategoricalPullback (f.left.app ⟨bo⟩).toFunctor (u'.app ⟨bo⟩).toFunctor //
          p.fst = ⟨⟨nB⟩⟩ ∧ p.snd = ⟨⟨vB'⟩⟩ ∧
          ∀ (h1 : p.fst = ⟨⟨nB⟩⟩) (h2 : p.snd = ⟨⟨vB'⟩⟩),
          (bundle.proj.app ⟨bo⟩).toFunctor.map p.iso.hom =
            eqToHom (congrArg (fun x => (bundle.proj.app ⟨bo⟩).toFunctor.obj ((f.left.app ⟨bo⟩).toFunctor.obj x)) h1) ≫
            eqToHom (hobj_j_eq B tB nB rfl).symm ≫
            (bundle.proj.app ⟨bo⟩).toFunctor.map q.iso.hom ≫
            eqToHom (hobj_u_eq B vB' vB (AffineSpace.homOfVector_over _ _)).symm ≫
            eqToHom (congrArg (fun x => (bundle.proj.app ⟨bo⟩).toFunctor.obj ((u'.app ⟨bo⟩).toFunctor.obj x)) h2).symm } := fun bo q =>
      let B := bo.unop
      let tB : B ⟶ T.left := q.fst.down.as
      let vB : B ⟶ U := q.snd.down.as
      let nB : B ⟶ N.left := tB ≫ πT
      let vB' : B ⟶ U' := AffineSpace.homOfVector vB (fun _ => nB.appTop.hom (g' 0))
      have hv_over : vB' ≫ πU = vB := AffineSpace.homOfVector_over _ _
      have hBaseEq : (tB ≫ πT) ≫ N.hom = vB ≫ uBase := hbase_of_j_u B tB vB q.iso
      have hcoord_wTilde := hcoord_mv_symm_inv B tB vB hBaseEq (hj_coord B tB vB q.iso)
      have hg'_eq : ∀ k : Fin (n + 1), nB.appTop.hom (g' k) = vB'.appTop.hom (bTilde k) := by
        intro k
        refine Fin.cases ?_ ?_ k
        · change nB.appTop.hom (g' 0) = vB'.appTop.hom sCoord
          have hs_val : vB'.appTop.hom sCoord = nB.appTop.hom (g' 0) :=
            AffineSpace.homOfVector_appTop_coord vB (fun _ => nB.appTop.hom (g' 0)) PUnit.unit
          exact hs_val.symm
        · intro k'
          change (tB ≫ πT).appTop.hom (g' k'.succ) = vB'.appTop.hom (πU.appTop.hom (aTilde k'.succ))
          have hv_val : vB'.appTop.hom (πU.appTop.hom (aTilde k'.succ)) = vB.appTop.hom (aTilde k'.succ) := by
            change (vB' ≫ πU).appTop.hom (aTilde k'.succ) = _
            rw [hv_over]
          rw [hv_val]
          exact hcoord_wTilde k'.succ
      have hg_eq : ∀ i : Fin (n + 1), nB.appTop.hom (g i) = vB'.appTop.hom (b i) :=
        hcoord_mv_bwd B nB vB' (by rw [hBaseEq, ← Category.assoc, hv_over]) hg'_eq
      let kX : (bundle.proj.app ⟨bo⟩).toFunctor.obj ((f.left.app ⟨bo⟩).toFunctor.obj ⟨⟨nB⟩⟩) ⟶
          (bundle.proj.app ⟨bo⟩).toFunctor.obj ((u'.app ⟨bo⟩).toFunctor.obj ⟨⟨vB'⟩⟩) :=
        eqToHom (hobj_j_eq B tB nB rfl).symm ≫
          (bundle.proj.app ⟨bo⟩).toFunctor.map q.iso.hom ≫
          eqToHom (hobj_u_eq B vB' vB hv_over).symm
      have hsec_eq : univ.1 (op ⟨B, (f.left.app ⟨bo⟩).toFunctor.obj ⟨⟨nB⟩⟩⟩) =
          F.map ((Pseudofunctor.CoGrothendieck.ι X.X.toSchPseudofunctor B).map kX).op
            (univ.1 (op ⟨B, (u'.app ⟨bo⟩).toFunctor.obj ⟨⟨vB'⟩⟩⟩)) := by
        apply (ConcreteCategory.bijective_of_isIso (eSec.hom.app _)).1
        funext i
        apply (ConcreteCategory.bijective_of_isIso
          (eqToHom (StackBigFlatSite.structureSheaf_obj_op X.X.toSchPseudofunctor
            X.X.isGroupoid _))).1
        exact (hf_c B nB i).trans ((hg_eq i).trans
          ((hcoord_map_ι kX _ i).trans (hu'_c B vB' i)).symm)
      let hex := (section_stack_lift_hom_unique bundle.proj F univ hEquiv B _ _).2.1 kX hsec_eq
      let lift := Classical.choose hex
      have hlift_spec : (bundle.proj.app ⟨bo⟩).toFunctor.map lift = kX := Classical.choose_spec hex
      let hlift_iso : IsIso lift := (V.X.isGroupoid B).all_isIso lift
      ⟨{ fst := ⟨⟨nB⟩⟩, snd := ⟨⟨vB'⟩⟩, iso := @asIso _ _ _ _ lift hlift_iso }, rfl, rfl, fun _ _ => by
        dsimp only [asIso]
        rw [hlift_spec]
        dsimp only [kX]
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]⟩
    let ψ_inv_obj := fun bo q => (ψ_inv_sub bo q).1
    have hψ_inv_proj : ∀ (bo : Scheme.{u}ᵒᵖ)
        (q : Limits.CategoricalPullback (j.left.app ⟨bo⟩).toFunctor (u.app ⟨bo⟩).toFunctor),
        (bundle.proj.app ⟨bo⟩).toFunctor.map (ψ_inv_obj bo q).iso.hom =
          eqToHom (hobj_j_eq bo.unop q.fst.down.as (ψ_inv_obj bo q).fst.down.as rfl).symm ≫
            (bundle.proj.app ⟨bo⟩).toFunctor.map q.iso.hom ≫
            eqToHom (hobj_u_eq bo.unop (ψ_inv_obj bo q).snd.down.as q.snd.down.as
              (AffineSpace.homOfVector_over _ _)).symm := fun bo q => by
      simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
        (ψ_inv_sub bo q).2.2.2 (ψ_inv_sub bo q).2.1 (ψ_inv_sub bo q).2.2.1
    have hpull_eq_of_fst_snd : ∀ {bo : Scheme.{u}ᵒᵖ}
        {A B : SchPseudofunctor.{u}}
        (f1 : A ⟶ V.X.toSchPseudofunctor) (f2 : B ⟶ V.X.toSchPseudofunctor)
        {p₁ p₂ : Limits.CategoricalPullback (f1.app ⟨bo⟩).toFunctor (f2.app ⟨bo⟩).toFunctor}
        (h1 : p₁.fst = p₂.fst) (h2 : p₁.snd = p₂.snd),
        (bundle.proj.app ⟨bo⟩).toFunctor.map p₁.iso.hom =
          (eqToHom (congrArg (fun x => (bundle.proj.app ⟨bo⟩).toFunctor.obj ((f1.app ⟨bo⟩).toFunctor.obj x)) h1) ≫
            (bundle.proj.app ⟨bo⟩).toFunctor.map p₂.iso.hom ≫
            eqToHom (congrArg (fun x => (bundle.proj.app ⟨bo⟩).toFunctor.obj ((f2.app ⟨bo⟩).toFunctor.obj x)) h2).symm) →
        p₁ = p₂ := by
      intro bo A B f1 f2 p₁ p₂ h1 h2 hproj
      cases p₁ with | mk x1 y1 i1 =>
      cases p₂ with | mk x2 y2 i2 =>
      dsimp at h1 h2 hproj
      subst h1; subst h2
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hproj
      congr 1; apply Iso.ext
      exact (section_stack_lift_hom_unique bundle.proj F univ hEquiv bo.unop _ _).1 i1.hom i2.hom hproj
    let mkPullCat : ∀ {A B C : SchPseudofunctor.{u}} (f1 : A ⟶ B) (g1 : C ⟶ B) (bo : Scheme.{u}ᵒᵖ),
        Category.{u, u + 1} (Limits.CategoricalPullback (f1.app ⟨bo⟩).toFunctor (g1.app ⟨bo⟩).toFunctor) :=
      fun _ _ _ => inferInstance
    letI (bo : Scheme.{u}ᵒᵖ) :
        Category.{u, u + 1} (Limits.CategoricalPullback (f.left.app ⟨bo⟩).toFunctor (u'.app ⟨bo⟩).toFunctor) :=
      mkPullCat f.left u' bo
    letI (bo : Scheme.{u}ᵒᵖ) :
        Category.{u, u + 1} (Limits.CategoricalPullback (j.left.app ⟨bo⟩).toFunctor (u.app ⟨bo⟩).toFunctor) :=
      mkPullCat j.left u bo
    have hunit_fst : ∀ bo p, (ψ_inv_obj bo (ψ_obj bo p)).fst = p.fst := fun bo p => by
      apply ULift.ext; apply Discrete.ext
      dsimp [ψ_inv_obj, ψ_obj]
      exact AffineSpace.homOfVector_over _ _
    have hunit_snd : ∀ bo p, (ψ_inv_obj bo (ψ_obj bo p)).snd = p.snd := fun bo p => by
      apply ULift.ext; apply Discrete.ext
      let nB := p.fst.down.as
      let vB' := p.snd.down.as
      have hBaseEq : nB ≫ N.hom = vB' ≫ (πU ≫ uBase) := hbase_of_f_u' bo.unop nB vB' p.iso
      have hcoord_g' := hcoord_mv_symm bo.unop nB vB' hBaseEq (hf_coord bo.unop nB vB' p.iso)
      dsimp [ψ_inv_obj, ψ_obj]
      apply AffineSpace.hom_ext
      · exact AffineSpace.homOfVector_over _ _
      · intro k; cases k
        rw [AffineSpace.homOfVector_appTop_coord]
        have ht_over : (AffineSpace.homOfVector nB
            (fun _ => (vB' ≫ πU).appTop.hom (aTilde 0) - nB.appTop.hom (g' 0))) ≫ πT = nB :=
          AffineSpace.homOfVector_over _ _
        have hleft : (CommRingCat.Hom.hom (Scheme.Hom.app πT ⊤ ≫
            Scheme.Hom.app (AffineSpace.homOfVector nB
              (fun _ => (vB' ≫ πU).appTop.hom (aTilde 0) - nB.appTop.hom (g' 0))) ⊤)) (g' 0) =
            nB.appTop.hom (g' 0) := by
          change ((AffineSpace.homOfVector nB
            (fun _ => (vB' ≫ πU).appTop.hom (aTilde 0) - nB.appTop.hom (g' 0))) ≫ πT).appTop.hom (g' 0) = _
          rw [ht_over]
        exact hleft.trans (by
          have hg := hcoord_g' 0
          dsimp [bTilde, sCoord] at hg
          exact hg)
    have hcounit_snd : ∀ bo q, (ψ_obj bo (ψ_inv_obj bo q)).snd = q.snd := fun bo q => by
      apply ULift.ext; apply Discrete.ext
      dsimp [ψ_inv_obj, ψ_obj]
      exact AffineSpace.homOfVector_over _ _
    have hcounit_fst : ∀ bo q, (ψ_obj bo (ψ_inv_obj bo q)).fst = q.fst := fun bo q => by
      apply ULift.ext; apply Discrete.ext
      let tB := q.fst.down.as
      let vB := q.snd.down.as
      have hBaseEq : (tB ≫ πT) ≫ N.hom = vB ≫ uBase := hbase_of_j_u bo.unop tB vB q.iso
      have hcoord_wTilde := hcoord_mv_symm_inv bo.unop tB vB hBaseEq (hj_coord bo.unop tB vB q.iso)
      dsimp [ψ_inv_obj, ψ_obj]
      apply AffineSpace.hom_ext
      · exact AffineSpace.homOfVector_over _ _
      · intro k; cases k
        rw [AffineSpace.homOfVector_appTop_coord]
        have hv_over : (AffineSpace.homOfVector vB
            (fun _ => (tB ≫ πT).appTop.hom (g' 0))) ≫ πU = vB :=
          AffineSpace.homOfVector_over _ _
        have hleft : (CommRingCat.Hom.hom (Scheme.Hom.app πU ⊤ ≫
            Scheme.Hom.app (AffineSpace.homOfVector vB
              (fun _ => (tB ≫ πT).appTop.hom (g' 0))) ⊤)) (aTilde 0) =
            vB.appTop.hom (aTilde 0) := by
          change ((AffineSpace.homOfVector vB
            (fun _ => (tB ≫ πT).appTop.hom (g' 0))) ≫ πU).appTop.hom (aTilde 0) = _
          rw [hv_over]
        have h2 : vB.appTop.hom (aTilde 0) = tB.appTop.hom (wTilde 0) := (hcoord_wTilde 0).symm
        have h3 : tB.appTop.hom (wTilde 0) = (tB ≫ πT).appTop.hom (g' 0) + tB.appTop.hom uCoord :=
          map_add _ _ _
        exact (congrArg (· - (tB ≫ πT).appTop.hom (g' 0)) (hleft.trans (h2.trans h3))).trans
          (add_sub_cancel_left _ _)
    have hnat_fst : ∀ {b b' : Scheme.{u}ᵒᵖ} (φb : b ⟶ b')
        (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R'.space).obj ⟨b⟩),
        (ψ_obj b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
            f.left u' φb).obj ((R'.equiv b).obj x))).fst =
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
            j.left u φb).obj (ψ_obj b ((R'.equiv b).obj x))).fst := fun {b b'} φb x => by
      rw [(ψ_sub b' _).2.1, show ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
          j.left u φb).obj (ψ_obj b ((R'.equiv b).obj x))).fst =
          ⟨⟨φb.unop ≫ (ψ_obj b ((R'.equiv b).obj x)).fst.down.as⟩⟩ from rfl,
        (ψ_sub b _).2.1]
      apply ULift.ext; apply Discrete.ext
      let p := (R'.equiv b).obj x
      let nB := p.fst.down.as
      let vB' := p.snd.down.as
      let vB := vB' ≫ πU
      let φm : b'.unop ⟶ b.unop := φb.unop
      apply AffineSpace.hom_ext
      · exact (AffineSpace.homOfVector_over _ _).trans
          (congrArg (φm ≫ ·) (AffineSpace.homOfVector_over _ _).symm)
      · intro k; cases k
        have hL : (AffineSpace.homOfVector (φm ≫ nB)
            (fun _ => (φm ≫ vB).appTop.hom (aTilde 0) -
              (φm ≫ nB).appTop.hom (g' 0))).appTop.hom uCoord =
            φm.appTop.hom (vB.appTop.hom (aTilde 0) - nB.appTop.hom (g' 0)) := by
          rw [AffineSpace.homOfVector_appTop_coord, map_sub]; rfl
        have hR : (φm ≫ AffineSpace.homOfVector nB
            (fun _ => vB.appTop.hom (aTilde 0) - nB.appTop.hom (g' 0))).appTop.hom
            uCoord =
            φm.appTop.hom (vB.appTop.hom (aTilde 0) - nB.appTop.hom (g' 0)) := by
          change φm.appTop.hom ((AffineSpace.homOfVector nB _).appTop.hom uCoord) = _
          exact congrArg φm.appTop.hom
            (AffineSpace.homOfVector_appTop_coord nB _ PUnit.unit)
        exact hL.trans hR.symm
    have hnat_snd : ∀ {b b' : Scheme.{u}ᵒᵖ} (φb : b ⟶ b')
        (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R'.space).obj ⟨b⟩),
        (ψ_obj b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
            f.left u' φb).obj ((R'.equiv b).obj x))).snd =
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
            j.left u φb).obj (ψ_obj b ((R'.equiv b).obj x))).snd := fun _ _ => by
      apply ULift.ext; apply Discrete.ext
      exact Category.assoc _ _ _
    have hcomp_eqToHom_conj : ∀ {C : Type (u + 1)} [Category.{u} C]
        {a b c d e f : C} (h1 : a = b) (h2 : b = c) (h3 : d = e) (h4 : e = f)
        (g : c ⟶ d),
        eqToHom h1 ≫ (eqToHom h2 ≫ g ≫ eqToHom h3) ≫ eqToHom h4 =
          eqToHom (h1.trans h2) ≫ g ≫ eqToHom (h3.trans h4) := by
      rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl g
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    let R_sub := spaceRep_of_pullback_bij bundle.proj
      (fun B v w a b hab => (section_stack_lift_hom_unique bundle.proj F univ hEquiv B v w).1 a b hab)
      f.left j.left u' u R' πU ψ_obj ψ_inv_obj
      (fun bo p => by rw [(ψ_sub bo p).2.2.1])
      hunit_fst hunit_snd
      (fun bo p => by
        rw [hψ_inv_proj bo (ψ_obj bo p)]
        exact (congrArg (fun g => eqToHom _ ≫ g ≫ eqToHom _) (hψ_proj bo p)).trans
          (hcomp_eqToHom_conj _ _ _ _ ((bundle.proj.app ⟨bo⟩).toFunctor.map p.iso.hom)))
      hcounit_fst hcounit_snd
      (fun bo q => by
        rw [hψ_proj bo (ψ_inv_obj bo q)]
        exact (congrArg (fun g => eqToHom _ ≫ g ≫ eqToHom _) (hψ_inv_proj bo q)).trans
          (hcomp_eqToHom_conj _ _ _ _ ((bundle.proj.app ⟨bo⟩).toFunctor.map q.iso.hom)))
      hnat_fst hnat_snd
      (fun {b b'} φb x => by
        let p := (R'.equiv b).obj x
        let q := ψ_obj b p
        let p' := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f.left u' φb).obj p
        let q' := ψ_obj b' p'
        have ht : q.fst.down.as ≫ πT = p.fst.down.as := by
          rw [(ψ_sub b p).2.1]
          exact AffineSpace.homOfVector_over _ _
        have hv : p.snd.down.as ≫ πU = q.snd.down.as := by
          rw [(ψ_sub b p).2.2.1]
        have ht' : q'.fst.down.as = φb.unop ≫ q.fst.down.as :=
          congrArg (fun y => y.down.as) (hnat_fst φb x)
        have hv' : q'.snd.down.as = φb.unop ≫ q.snd.down.as :=
          congrArg (fun y => y.down.as) (hnat_snd φb x)
        exact proj_map_twoFiberProduct_map_eq bundle.proj f.left j.left u' u πT πU hjp hu'p φb
          p q q' ht hv ht' hv'
          (fun bo tB nB ht => hobj_j_eq bo.unop tB nB ht)
          (fun bo vB' vB hv => hobj_u_eq bo.unop vB' vB hv)
          (hψ_proj b p) (hψ_proj b' p'))
    let R : SpaceRep j.left u := R_sub.1
    obtain ⟨hRspace, hRtoBase_app⟩ := R_sub.2
    let eZR : yoneda.obj Z' ≅ R.space := eZ' ≪≫ eqToIso hRspace.symm
    have hpre : yoneda.preimage (eZR.hom ≫ R.toBase) = q' ≫ πU := by
      have heq : eZR.hom ≫ R.toBase = eZ'.hom ≫ R'.toBase ≫ yoneda.map πU := by
        ext b s
        have := hRtoBase_app b (eZ'.hom.app b s)
        exact this
      rw [heq, ← Category.assoc, ← yoneda.map_preimage (eZ'.hom ≫ R'.toBase),
        ← yoneda.map_comp, Functor.preimage_map]
    refine ⟨R, ⟨Z', ⟨Functor.representableByEquiv.symm eZR⟩⟩, Z', eZR, ?_⟩
    rw [hpre]
    exact hq'πU_fin
  -- Restriction along `zS` agrees with `f` because `z ≫ πT = 𝟙 N` and `z^*(w) = g`.
  have hjiso : Nonempty (@Iso (SN.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor)
      CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      (zS.left.vcomp j.left) (ι.left.vcomp (W.1.W.inclusionOver V).left)) := by
    have hzS_left : zS.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map z) :=
      StackOver.ofAlgSpaceMap_left zOver
    rw [hzS_left]
    exact belowRankTranslationRealization_hjiso X hX.1 E bundle eSec N.left T.left πT z
      (AffineSpace.homOfVector_over _ _) f.left w hz_w sT hsT (fun _ => rfl) jRaw
      (cartesianBundleSectionStack_lift_proj (bundleSectionSheaf X.X E) pT sT hsT)
      (cartesianBundleSectionStack_lift_sec (bundleSectionSheaf X.X E) pT sT hsT)
  exact ⟨T, hi, hn, hs, hl, hq, hnoeth, z, η, t, hz, hzOver, j, hdimT, hdiv, hη, hjfin, hjiso⟩

end HodgeAtoms.Stack

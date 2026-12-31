module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.holds_via_some_strong_trans_id
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.atlas_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.scheme_stack_smooth_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.smooth_scheme_stack_has_dimension_at
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.section_divisor_descent
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import Mathlib.RingTheory.MvPolynomial.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_pullback_space_rep

import StacksFrontier.AlgebraicGeometry.Flatness.FiniteOverSmooth
import StacksFrontier.AlgebraicGeometry.Smooth.SmoothLocusAffine
import StacksFrontier.AlgebraicGeometry.Variety.SmoothOverField.IntegerSlicePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.cartesian_comp_equiv
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.finite_product_locally_finite_type

public noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

variable {K : Type} [Field K]

/-- The affine line over `K` as a scheme: `Spec K[t]` with `t = X 0`. -/
abbrev arrowHomotopyA1 (K : Type) [Field K] : Scheme.{0} :=
  Spec (CommRingCat.of (MvPolynomial (Fin 1) K))

/-- The structure morphism `A¹ → Spec K`. -/
def arrowHomotopyA1Struct (K : Type) [Field K] :
    arrowHomotopyA1 K ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 1) K)))

instance arrowHomotopyA1Struct_smoothOfRelativeDimension :
    SmoothOfRelativeDimension 1 (arrowHomotopyA1Struct K) := by
  show SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom
    (algebraMap K (MvPolynomial (Fin 1) K))))
  rw [MvPolynomial.algebraMap_eq]
  exact Stacks.Flatness.smoothOfRelativeDimension_SpecMap_C (CommRingCat.of K) 1

/-- The point stack `Spec K` over `Spec K`. -/
def arrowHomotopyPtStack : StackOver (Spec (CommRingCat.of K)) :=
  ⟨schemeStack (Spec (CommRingCat.of K)), schemeStackMap (𝟙 (Spec (CommRingCat.of K)))⟩

/-- The affine line as a stack over `Spec K`. -/
def arrowHomotopyA1Stack : StackOver (Spec (CommRingCat.of K)) :=
  ⟨schemeStack (arrowHomotopyA1 K), schemeStackMap (arrowHomotopyA1Struct K)⟩

theorem arrowHomotopyA1Stack_isSeparatedDMFiniteType :
    IsSeparatedDMFiniteType (arrowHomotopyA1Stack (K := K)) := by
  haveI : IsSeparated (arrowHomotopyA1Struct K) := by
    show IsSeparated (Spec.map (CommRingCat.ofHom
      (algebraMap K (MvPolynomial (Fin 1) K))))
    infer_instance
  haveI : LocallyOfFiniteType (arrowHomotopyA1Struct K) := by
    show LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (algebraMap K (MvPolynomial (Fin 1) K))))
    infer_instance
  haveI : QuasiCompact (arrowHomotopyA1Struct K) := by
    show QuasiCompact (Spec.map (CommRingCat.ofHom
      (algebraMap K (MvPolynomial (Fin 1) K))))
    infer_instance
  haveI : IsSeparated (Over.mk (arrowHomotopyA1Struct K)).hom := by
    show IsSeparated (arrowHomotopyA1Struct K)
    infer_instance
  haveI : LocallyOfFiniteType (Over.mk (arrowHomotopyA1Struct K)).hom := by
    show LocallyOfFiniteType (arrowHomotopyA1Struct K)
    infer_instance
  haveI : QuasiCompact (Over.mk (arrowHomotopyA1Struct K)).hom := by
    show QuasiCompact (arrowHomotopyA1Struct K)
    infer_instance
  exact schemeStackOver_dm_ft (Over.mk (arrowHomotopyA1Struct K))

theorem arrowHomotopyPtStack_isSeparatedDMFiniteType :
    IsSeparatedDMFiniteType (arrowHomotopyPtStack (K := K)) := by
  haveI : IsSeparated (𝟙 (Spec (CommRingCat.of K)) :
      Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K)) := inferInstance
  haveI : LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of K)) :
      Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K)) := inferInstance
  haveI : QuasiCompact (𝟙 (Spec (CommRingCat.of K)) :
      Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K)) := inferInstance
  haveI : IsSeparated (Over.mk (𝟙 (Spec (CommRingCat.of K)) :
      Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K))).hom := by
    show IsSeparated (𝟙 (Spec (CommRingCat.of K)) :
      Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K))
    infer_instance
  haveI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (CommRingCat.of K)) :
      Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K))).hom := by
    show LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of K)) :
      Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K))
    infer_instance
  haveI : QuasiCompact (Over.mk (𝟙 (Spec (CommRingCat.of K)) :
      Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K))).hom := by
    show QuasiCompact (𝟙 (Spec (CommRingCat.of K)) :
      Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K))
    infer_instance
  exact schemeStackOver_dm_ft (Over.mk (𝟙 (Spec (CommRingCat.of K))))

theorem arrowHomotopyA1Stack_smoothAlgebraicStackOfDimension :
    SmoothAlgebraicStackOfDimension (arrowHomotopyA1Stack (K := K)) 1 :=
  ⟨schemeStack_isAlgebraicStack _,
    schemeStack_smoothOver _ (SmoothOfRelativeDimension.smooth 1 _),
    fun x => smoothSchemeStack_hasDimensionAt (arrowHomotopyA1Struct K) inferInstance x⟩

/-- Space representation of the affine-line structure morphism over a scheme point. -/
theorem arrowHomotopyA1_toBase_spaceRep {U : Scheme.{0}} (φ : U ⟶ Spec (CommRingCat.of K)) :
    ∃ (R : SpaceRep (arrowHomotopyA1Stack (K := K)).toBase (schemeStackMap φ))
      (e : yoneda.obj (Limits.pullback (arrowHomotopyA1Struct K) φ) ≅ R.space),
      yoneda.preimage (e.hom ≫ R.toBase) =
        Limits.pullback.snd (arrowHomotopyA1Struct K) φ := by
  obtain ⟨R, e, he⟩ := spaceRep_schemePullback (arrowHomotopyA1Struct K) φ
  exact ⟨R, e, he⟩

/-- The identity smooth atlas of a scheme stack. -/
abbrev arrowHomotopySchemeStackAtlas (Y : Scheme.{0}) :
    SmoothAtlas (schemeStack Y).toSchPseudofunctor :=
  ⟨Y, Pseudofunctor.StrongTrans.id _,
    isRepresentableWith_strongTrans_id (fun W => inferInstance),
    (schemeStack_id_isRepresentableWith Y).2⟩

/-- The point `0` of `A¹`. -/
def arrowHomotopyPt0A1 : Spec (CommRingCat.of K) ⟶ arrowHomotopyA1 K :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ => (0 : K))))

/-- The point `1` of `A¹`. -/
def arrowHomotopyPt1A1 : Spec (CommRingCat.of K) ⟶ arrowHomotopyA1 K :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ => (1 : K))))

instance arrowHomotopyPt0A1_isClosedImmersion :
    AlgebraicGeometry.IsClosedImmersion (arrowHomotopyPt0A1 (K := K)) := by
  show AlgebraicGeometry.IsClosedImmersion (Spec.map (CommRingCat.ofHom
    (MvPolynomial.eval (fun _ => (0 : K)))))
  exact AlgebraicGeometry.IsClosedImmersion.spec_of_surjective _
    (fun y => ⟨MvPolynomial.C y, by simp⟩)

instance arrowHomotopyPt1A1_isClosedImmersion :
    AlgebraicGeometry.IsClosedImmersion (arrowHomotopyPt1A1 (K := K)) := by
  show AlgebraicGeometry.IsClosedImmersion (Spec.map (CommRingCat.ofHom
    (MvPolynomial.eval (fun _ => (1 : K)))))
  exact AlgebraicGeometry.IsClosedImmersion.spec_of_surjective _
    (fun y => ⟨MvPolynomial.C y, by simp⟩)

/-- The point `0` of `A¹` as a morphism of stacks over `Spec K`. -/
def arrowHomotopyPt0A1Stack :
    StackOver.Hom (arrowHomotopyPtStack (K := K)) (arrowHomotopyA1Stack (K := K)) :=
  Over.homMk (schemeStackMap (arrowHomotopyPt0A1 (K := K))) (by
    change (schemeStackMap (arrowHomotopyPt0A1 (K := K)) ≫
        schemeStackMap (arrowHomotopyA1Struct K) :
      (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor ⟶
        (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor) =
      schemeStackMap (𝟙 (Spec (CommRingCat.of K)))
    calc (schemeStackMap (arrowHomotopyPt0A1 (K := K)) ≫
          schemeStackMap (arrowHomotopyA1Struct K) :
        (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor ⟶
          (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor)
        = (schemeStackMap (arrowHomotopyPt0A1 (K := K))).vcomp
            (schemeStackMap (arrowHomotopyA1Struct K)) := rfl
      _ = schemeStackMap (arrowHomotopyPt0A1 (K := K) ≫ arrowHomotopyA1Struct K) :=
          (schemeStackMap_comp_eq _ _).symm
      _ = schemeStackMap (𝟙 (Spec (CommRingCat.of K))) := by
          congr 1
          show Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ => (0 : K)))) ≫
              Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 1) K))) = 𝟙 _
          rw [← Spec.map_comp, ← AlgebraicGeometry.Spec.map_id]
          congr 1
          rw [← CommRingCat.ofHom_comp]
          congr 1
          ext y
          simp [MvPolynomial.algebraMap_eq])

/-- The point `1` of `A¹` as a morphism of stacks over `Spec K`. -/
def arrowHomotopyPt1A1Stack :
    StackOver.Hom (arrowHomotopyPtStack (K := K)) (arrowHomotopyA1Stack (K := K)) :=
  Over.homMk (schemeStackMap (arrowHomotopyPt1A1 (K := K))) (by
    change (schemeStackMap (arrowHomotopyPt1A1 (K := K)) ≫
        schemeStackMap (arrowHomotopyA1Struct K) :
      (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor ⟶
        (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor) =
      schemeStackMap (𝟙 (Spec (CommRingCat.of K)))
    calc (schemeStackMap (arrowHomotopyPt1A1 (K := K)) ≫
          schemeStackMap (arrowHomotopyA1Struct K) :
        (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor ⟶
          (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor)
        = (schemeStackMap (arrowHomotopyPt1A1 (K := K))).vcomp
            (schemeStackMap (arrowHomotopyA1Struct K)) := rfl
      _ = schemeStackMap (arrowHomotopyPt1A1 (K := K) ≫ arrowHomotopyA1Struct K) :=
          (schemeStackMap_comp_eq _ _).symm
      _ = schemeStackMap (𝟙 (Spec (CommRingCat.of K))) := by
          congr 1
          show Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ => (1 : K)))) ≫
              Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 1) K))) = 𝟙 _
          rw [← Spec.map_comp, ← AlgebraicGeometry.Spec.map_id]
          congr 1
          rw [← CommRingCat.ofHom_comp]
          congr 1
          ext y
          simp [MvPolynomial.algebraMap_eq])

theorem arrowHomotopyEvalKer_isEffectiveCartier (τ : K) :
    (Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin 1 => τ)))).ker.IsEffectiveCartier := by
  have hne : MvPolynomial.X 0 - MvPolynomial.C τ ≠ (0 : MvPolynomial (Fin 1) K) := by
    intro h
    have h2 := congrArg (MvPolynomial.eval (fun _ : Fin 1 => τ + 1)) h
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero] at h2
    rw [add_sub_cancel_left] at h2
    exact one_ne_zero h2
  haveI : AlgebraicGeometry.IsAffine (arrowHomotopyA1 K) := by
    show AlgebraicGeometry.IsAffine (Spec (CommRingCat.of (MvPolynomial (Fin 1) K)))
    infer_instance
  rw [AlgebraicGeometry.Scheme.IdealSheafData.isEffectiveCartier_iff]
  intro x
  have hinjM : Function.Injective (AlgebraicGeometry.Scheme.ΓSpecIso
      (CommRingCat.of (MvPolynomial (Fin 1) K))).hom.hom :=
    Function.LeftInverse.injective (g := (AlgebraicGeometry.Scheme.ΓSpecIso
      (CommRingCat.of (MvPolynomial (Fin 1) K))).inv.hom)
      (fun x => (AlgebraicGeometry.Scheme.ΓSpecIso _).hom_inv_id_apply x)
  have hinjK : Function.Injective (AlgebraicGeometry.Scheme.ΓSpecIso
      (CommRingCat.of K)).hom.hom :=
    Function.LeftInverse.injective (g := (AlgebraicGeometry.Scheme.ΓSpecIso
      (CommRingCat.of K)).inv.hom)
      (fun x => (AlgebraicGeometry.Scheme.ΓSpecIso _).hom_inv_id_apply x)
  refine ⟨(⟨⊤, AlgebraicGeometry.isAffineOpen_top (arrowHomotopyA1 K)⟩ : (arrowHomotopyA1 K).affineOpens), Set.mem_univ x,
    (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) K))).inv.hom
      (MvPolynomial.X 0 - MvPolynomial.C τ), ?_, ?_⟩
  · intro b₁ b₂ hb
    apply hinjM
    have hb' : (AlgebraicGeometry.Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (Fin 1) K))).inv.hom (MvPolynomial.X 0 - MvPolynomial.C τ) * b₁ =
        (AlgebraicGeometry.Scheme.ΓSpecIso
          (CommRingCat.of (MvPolynomial (Fin 1) K))).inv.hom (MvPolynomial.X 0 - MvPolynomial.C τ) * b₂ := hb
    have h2 := congrArg (AlgebraicGeometry.Scheme.ΓSpecIso
      (CommRingCat.of (MvPolynomial (Fin 1) K))).hom.hom hb'
    simp only [map_mul, CategoryTheory.Iso.inv_hom_id_apply] at h2
    exact mul_left_cancel₀ hne h2
  · have hconj : ∀ y : Γ(arrowHomotopyA1 K, ⊤),
        (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
            ((Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin 1 => τ)))).appTop.hom y) =
          MvPolynomial.eval (fun _ : Fin 1 => τ)
            ((AlgebraicGeometry.Scheme.ΓSpecIso
              (CommRingCat.of (MvPolynomial (Fin 1) K))).hom.hom y) := by
      intro y
      have h := CategoryTheory.ConcreteCategory.congr_hom
        (AlgebraicGeometry.Scheme.ΓSpecIso_naturality
          (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin 1 => τ)))) y
      simp only [CategoryTheory.ConcreteCategory.comp_apply, CommRingCat.ofHom_apply] at h
      exact h
    rw [AlgebraicGeometry.Scheme.Hom.ker_apply]
    ext y
    simp only [RingHom.mem_ker]
    constructor
    · intro hy
      have hy' : (Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin 1 => τ)))).appTop.hom y = 0 := hy
      have hev : MvPolynomial.eval (fun _ : Fin 1 => τ)
          ((AlgebraicGeometry.Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (Fin 1) K))).hom.hom y) = 0 := by
        rw [← hconj y, hy']
        simp
      have hmem : (AlgebraicGeometry.Scheme.ΓSpecIso
          (CommRingCat.of (MvPolynomial (Fin 1) K))).hom.hom y ∈
          Ideal.span {MvPolynomial.X 0 - MvPolynomial.C τ} := by
        have hmem' := RingHom.mem_ker.mpr hev
        rw [Stacks.MvPolynomial.ker_eval_eq_span] at hmem'
        have hrange : Set.range (fun i : Fin 1 => MvPolynomial.X i -
            MvPolynomial.C ((fun _ : Fin 1 => τ) i)) = {MvPolynomial.X 0 - MvPolynomial.C τ} := by
          ext z
          constructor
          · rintro ⟨i, rfl⟩
            have hi : i = 0 := Subsingleton.elim i 0
            simp [hi]
          · intro hz
            exact ⟨0, by simpa using hz.symm⟩
        rw [hrange] at hmem'
        exact hmem'
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
      refine Ideal.mem_span_singleton.mpr
        ⟨(AlgebraicGeometry.Scheme.ΓSpecIso
          (CommRingCat.of (MvPolynomial (Fin 1) K))).inv.hom r, ?_⟩
      apply hinjM
      simpa [map_mul] using hr
    · intro hy
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hy
      have ha0 : (Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin 1 => τ)))).appTop.hom
          ((AlgebraicGeometry.Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (Fin 1) K))).inv.hom (MvPolynomial.X 0 - MvPolynomial.C τ)) = 0 := by
        apply hinjK
        rw [hconj, map_zero]
        simp
      have h1 : (Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin 1 => τ)))).app (⟨⊤, AlgebraicGeometry.isAffineOpen_top (arrowHomotopyA1 K)⟩ : (arrowHomotopyA1 K).affineOpens) =
          (Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin 1 => τ)))).appTop := by rfl
      rw [h1, hr]
      apply hinjK
      calc (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
            ((Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin 1 => τ)))).appTop.hom
              ((AlgebraicGeometry.Scheme.ΓSpecIso
                (CommRingCat.of (MvPolynomial (Fin 1) K))).inv.hom (MvPolynomial.X 0 - MvPolynomial.C τ) * r)) =
          MvPolynomial.eval (fun _ : Fin 1 => τ)
            ((AlgebraicGeometry.Scheme.ΓSpecIso
              (CommRingCat.of (MvPolynomial (Fin 1) K))).hom.hom
              ((AlgebraicGeometry.Scheme.ΓSpecIso
                (CommRingCat.of (MvPolynomial (Fin 1) K))).inv.hom (MvPolynomial.X 0 - MvPolynomial.C τ) * r)) :=
          hconj _
        _ = 0 := by simp [map_mul]
        _ = (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom 0 :=
            (map_zero _).symm

theorem arrowHomotopyPt0A1_ker_isEffectiveCartier :
    (arrowHomotopyPt0A1 (K := K)).ker.IsEffectiveCartier :=
  arrowHomotopyEvalKer_isEffectiveCartier (K := K) 0

theorem arrowHomotopyPt1A1_ker_isEffectiveCartier :
    (arrowHomotopyPt1A1 (K := K)).ker.IsEffectiveCartier :=
  arrowHomotopyEvalKer_isEffectiveCartier (K := K) 1



/-- Vertical composition with the identity strong transformation is the identity. -/
theorem arrowHomotopyStrongTransVcompId {Y Z : Scheme.{0}}
    (π : (schemeStack Y).toSchPseudofunctor ⟶ (schemeStack Z).toSchPseudofunctor) :
    Pseudofunctor.StrongTrans.vcomp π (𝟙 (schemeStack Z).toSchPseudofunctor) = π := by
  obtain ⟨fapp, fnat, -, -, -⟩ := π
  simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
    CategoryTheory.Oplax.StrongTrans.vcomp]
  congr 1
  funext a
  simp [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
    CategoryTheory.Oplax.StrongTrans.vcomp, CategoryTheory.Oplax.OplaxTrans.vcomp,
    Pseudofunctor.StrongTrans.toOplax, CategoryTheory.Oplax.StrongTrans.toOplax,
    Pseudofunctor.StrongTrans.id, CategoryTheory.Oplax.StrongTrans.id,
    CategoryTheory.Oplax.StrongTrans.mkOfOplax]
  funext b f
  apply CategoryTheory.Iso.ext
  ext x
  simp
  aesop_cat

/-- The identity square over a morphism of schemes is 2-Cartesian. -/
theorem arrowHomotopySchemeStackIdSquare {Y Z : Scheme.{0}} (f : Y ⟶ Z) :
    IsTwoCartesian (𝟙 (schemeStack Y).toSchPseudofunctor)
      (schemeStackMap f) ((schemeStackMap f).vcomp (𝟙 (schemeStack Z).toSchPseudofunctor))
      (𝟙 (schemeStack Z).toSchPseudofunctor) := by
  haveI : ∀ a : LocallyDiscrete Scheme.{0}ᵒᵖ,
      ((Pseudofunctor.StrongTrans.id (schemeStack Z).toSchPseudofunctor).app a).toFunctor.IsEquivalence :=
    fun a => inferInstanceAs (CategoryTheory.Functor.IsEquivalence
      (𝟭 ((schemeStack Z).toSchPseudofunctor.obj a)))
  exact isTwoCartesian_id_comp_equiv (schemeStackMap f)
    (𝟙 (schemeStack Z).toSchPseudofunctor)

theorem arrowHomotopyPt0A1Stack_regular :
    IsStackRegularClosedImmersionOfCodimension 1
      (arrowHomotopyPt0A1Stack (K := K)).left := by
  haveI : ∀ a : LocallyDiscrete Scheme.{0}ᵒᵖ,
      ((Pseudofunctor.StrongTrans.id (schemeStack (arrowHomotopyA1 K)).toSchPseudofunctor).app a).toFunctor.IsEquivalence :=
    fun a => inferInstanceAs (CategoryTheory.Functor.IsEquivalence
      (𝟭 ((schemeStack (arrowHomotopyA1 K)).toSchPseudofunctor.obj a)))
  haveI : AlgebraicGeometry.IsClosedImmersion (arrowHomotopyPt0A1 (K := K)) :=
    arrowHomotopyPt0A1_isClosedImmersion (K := K)
  have hsq : IsTwoCartesian (𝟙 (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor)
      (schemeStackMap (arrowHomotopyPt0A1 (K := K)))
      (arrowHomotopyPt0A1Stack (K := K)).left
      (arrowHomotopySchemeStackAtlas (arrowHomotopyA1 K)).map := by
    have heq1 : (arrowHomotopyPt0A1Stack (K := K)).left =
        (schemeStackMap (arrowHomotopyPt0A1 (K := K))).vcomp
          (𝟙 (schemeStack (arrowHomotopyA1 K)).toSchPseudofunctor) := by
      show schemeStackMap (arrowHomotopyPt0A1 (K := K)) =
        (schemeStackMap (arrowHomotopyPt0A1 (K := K))).vcomp
          (𝟙 (schemeStack (arrowHomotopyA1 K)).toSchPseudofunctor)
      exact (arrowHomotopyStrongTransVcompId _).symm
    have heq2 : (arrowHomotopySchemeStackAtlas (arrowHomotopyA1 K)).map =
        𝟙 (schemeStack (arrowHomotopyA1 K)).toSchPseudofunctor := rfl
    rw [heq1, heq2]
    exact arrowHomotopySchemeStackIdSquare (arrowHomotopyPt0A1 (K := K))
  exact isStackRegularClosedImmersionOfCodimension_of_smoothAtlas_square
    (arrowHomotopySchemeStackAtlas (arrowHomotopyA1 K)) (arrowHomotopyPt0A1 (K := K))
    (𝟙 (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor)
    hsq
    (isLocallyRegular_one_of_isEffectiveCartier _
      arrowHomotopyPt0A1_ker_isEffectiveCartier)
    (fun a => isLocallyNoetherian_smoothAtlas_of_isFiniteTypeStack
      arrowHomotopyA1Stack_isSeparatedDMFiniteType.2.2 a)

theorem arrowHomotopyPt1A1Stack_regular :
    IsStackRegularClosedImmersionOfCodimension 1
      (arrowHomotopyPt1A1Stack (K := K)).left := by
  haveI : ∀ a : LocallyDiscrete Scheme.{0}ᵒᵖ,
      ((Pseudofunctor.StrongTrans.id (schemeStack (arrowHomotopyA1 K)).toSchPseudofunctor).app a).toFunctor.IsEquivalence :=
    fun a => inferInstanceAs (CategoryTheory.Functor.IsEquivalence
      (𝟭 ((schemeStack (arrowHomotopyA1 K)).toSchPseudofunctor.obj a)))
  haveI : AlgebraicGeometry.IsClosedImmersion (arrowHomotopyPt1A1 (K := K)) :=
    arrowHomotopyPt1A1_isClosedImmersion (K := K)
  have hsq : IsTwoCartesian (𝟙 (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor)
      (schemeStackMap (arrowHomotopyPt1A1 (K := K)))
      (arrowHomotopyPt1A1Stack (K := K)).left
      (arrowHomotopySchemeStackAtlas (arrowHomotopyA1 K)).map := by
    have heq1 : (arrowHomotopyPt1A1Stack (K := K)).left =
        (schemeStackMap (arrowHomotopyPt1A1 (K := K))).vcomp
          (𝟙 (schemeStack (arrowHomotopyA1 K)).toSchPseudofunctor) := by
      show schemeStackMap (arrowHomotopyPt1A1 (K := K)) =
        (schemeStackMap (arrowHomotopyPt1A1 (K := K))).vcomp
          (𝟙 (schemeStack (arrowHomotopyA1 K)).toSchPseudofunctor)
      exact (arrowHomotopyStrongTransVcompId _).symm
    have heq2 : (arrowHomotopySchemeStackAtlas (arrowHomotopyA1 K)).map =
        𝟙 (schemeStack (arrowHomotopyA1 K)).toSchPseudofunctor := rfl
    rw [heq1, heq2]
    exact arrowHomotopySchemeStackIdSquare (arrowHomotopyPt1A1 (K := K))
  exact isStackRegularClosedImmersionOfCodimension_of_smoothAtlas_square
    (arrowHomotopySchemeStackAtlas (arrowHomotopyA1 K)) (arrowHomotopyPt1A1 (K := K))
    (𝟙 (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor)
    hsq
    (isLocallyRegular_one_of_isEffectiveCartier _
      arrowHomotopyPt1A1_ker_isEffectiveCartier)
    (fun a => isLocallyNoetherian_smoothAtlas_of_isFiniteTypeStack
      arrowHomotopyA1Stack_isSeparatedDMFiniteType.2.2 a)

end HodgeAtoms.Stack

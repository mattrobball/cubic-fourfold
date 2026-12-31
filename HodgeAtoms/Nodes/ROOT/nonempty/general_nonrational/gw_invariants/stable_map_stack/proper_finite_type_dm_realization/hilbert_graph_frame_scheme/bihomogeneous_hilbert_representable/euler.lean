module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.bihomogeneous_hilbert_functor
public import HodgeAtoms.Nodes.«def».concept.relatively_ample_invertible_sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.RepresentedBy
import TauCeti.CategoryTheory.Monoidal.Braided.TensorPow
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import TauCeti.Topology.Sheaves.Cohomology.Instances
import Mathlib.Algebra.MvPolynomial.Funext
import StacksFrontier.AlgebraicGeometry.TwistedSheaf.EulerPolynomialProper
import StacksFrontier.AlgebraicGeometry.TopDegreeCoherentFiniteness.Scalars
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.GaCohomologyAddEquiv
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingExtension
import StacksFrontier.AlgebraicGeometry.ClosurePointDimension.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPower
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Monoidal
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerBridge
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
import StacksFrontier.AlgebraicGeometry.CohomologyZeroLinear.Basic
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.AlgebraicGeometry.Cohomology.Basic
import TauCeti.Algebra.Polynomial.Decomposition
import TauCeti.Algebra.MvPolynomial.AevalConstX
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Ample
import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.SchemeRepresentation
import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuotClosedSubschemeBaseChange
import StacksFrontier.AlgebraicGeometry.Quot.HilbertFunctorClosedImmersionLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.LocallyBounded
import StacksFrontier.AlgebraicGeometry.RelativeSerreVanishing.Basic
import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveClosedImmersionFibreHilbert
import TauCeti.AlgebraicGeometry.Sites.Big.OpenRepresentability
import TauCeti.AlgebraicGeometry.IdealSheaf.Gluing
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FpqcDescent
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_condition_base_change
import StacksFrontier.AlgebraicGeometry.Stacks.ObjectPropertyClosedLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.Functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.reduced_dimension_one_affine_section_basis.stacks_ampleness_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible
import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import HodgeAtoms.Nodes.«def».concept.relatively_ample_invertible_sheaf.api
import Hironaka.Scheme.ProjectiveBundle.Proper
import StacksFrontier.AlgebraicGeometry.Topologies.Ph.ChowConsumption
public section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open CategoryTheory.Limits Opposite

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- On the diagonal `m₁ = m₂ = m`, the bihomogeneous twist by `L₁` and `L₂` is the
ordinary twist by the `m`th tensor power of `L₁ ⊗ L₂`. -/
noncomputable def bihomogeneousTwist_diagonal_iso (X : Scheme.{u}) (F : X.Modules)
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (m : ℕ) :
    HodgeAtoms.bihomogeneousTwist X F L₁ L₂ m m ≅
      TauCeti.SheafOfModules.tensorProduct X.sheaf F
        (TauCeti.tensorPow (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂)
          m).obj := by
  have hTP : ∀ M N : X.Modules,
      TauCeti.SheafOfModules.tensorProduct X.sheaf M N ≅ M ⊗ N := fun M N =>
    TauCeti.SheafOfModules.tensorProductIso X.sheaf M N ≪≫
      (SheafOfModules.tensorUnderlyingIso M N).symm
  have hPowIso : ∀ {A B : X.Modules} (e : A ≅ B) (k : ℕ),
      TauCeti.tensorPow A k ≅ TauCeti.tensorPow B k := fun e k =>
    ⟨TauCeti.tensorPowMap e.hom k, TauCeti.tensorPowMap e.inv k,
      by rw [← TauCeti.tensorPowMap_comp, Iso.hom_inv_id, TauCeti.tensorPowMap_id],
      by rw [← TauCeti.tensorPowMap_comp, Iso.inv_hom_id, TauCeti.tensorPowMap_id]⟩
  have h1 : TauCeti.tensorPow L₁.obj m ≅ (TauCeti.tensorPow L₁ m).obj :=
    eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorPow_obj L₁ m).symm
  have h2 : TauCeti.tensorPow L₂.obj m ≅ (TauCeti.tensorPow L₂ m).obj :=
    eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorPow_obj L₂ m).symm
  have hPow : (TauCeti.tensorPow
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂) m).obj ≅
      TauCeti.tensorPow L₁.obj m ⊗ TauCeti.tensorPow L₂.obj m :=
    eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorPow_obj _ m) ≪≫
      eqToIso (congrArg (fun M : X.Modules => TauCeti.tensorPow M m)
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct_obj L₁ L₂)) ≪≫
      hPowIso (hTP L₁.obj L₂.obj) m ≪≫
      TauCeti.tensorPowTensorIso L₁.obj L₂.obj m
  have e1 : HodgeAtoms.bihomogeneousTwist X F L₁ L₂ m m ≅
      (F ⊗ (TauCeti.tensorPow L₁ m).obj) ⊗ (TauCeti.tensorPow L₂ m).obj :=
    hTP _ _ ≪≫ tensorIso (hTP F _) (Iso.refl _)
  have e2 : (F ⊗ (TauCeti.tensorPow L₁ m).obj) ⊗ (TauCeti.tensorPow L₂ m).obj ≅
      F ⊗ ((TauCeti.tensorPow L₁ m).obj ⊗ (TauCeti.tensorPow L₂ m).obj) :=
    MonoidalCategory.associator F _ _
  have e3 : F ⊗ ((TauCeti.tensorPow L₁ m).obj ⊗ (TauCeti.tensorPow L₂ m).obj) ≅
      F ⊗ (TauCeti.tensorPow L₁.obj m ⊗ TauCeti.tensorPow L₂.obj m) :=
    tensorIso (Iso.refl F) (tensorIso h1.symm h2.symm)
  have e4 : F ⊗ (TauCeti.tensorPow L₁.obj m ⊗ TauCeti.tensorPow L₂.obj m) ≅
      TauCeti.SheafOfModules.tensorProduct X.sheaf F
        (TauCeti.tensorPow
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂) m).obj :=
    tensorIso (Iso.refl F) hPow.symm ≪≫ (hTP F _).symm
  exact e1 ≪≫ e2 ≪≫ e3 ≪≫ e4

/-- Specialising a bihomogeneous Hilbert polynomial on the diagonal `m₁ = m₂ = m` gives the
ordinary eventual Euler-characteristic formula for the twists by `(L₁ ⊗ L₂)^m`. -/
theorem hasBihomogeneousHilbertPolynomial_diagonal_euler
    (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [IsGrothendieckProjective (X ↘ Spec (.of K))]
    (F : X.Modules)
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (P : MvPolynomial (Fin 2) ℚ)
    (h : HodgeAtoms.HasBihomogeneousHilbertPolynomial K X F L₁ L₂ P) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ n : ℕ,
      (∀ i : ℕ,
        @FiniteDimensional K
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
            (TauCeti.SheafOfModules.tensorProduct X.sheaf F
              (TauCeti.tensorPow
                (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂) m).obj) i)
          inferInstance inferInstance
          (AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule K X
            (TauCeti.SheafOfModules.tensorProduct X.sheaf F
              (TauCeti.tensorPow
                (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂) m).obj) i)) ∧
      (∀ i : ℕ, n ≤ i →
        Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (TauCeti.SheafOfModules.tensorProduct X.sheaf F
            (TauCeti.tensorPow
              (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂) m).obj) i)) ∧
      P.eval ![(m : ℚ), (m : ℚ)] =
        (AlgebraicGeometry.Scheme.Modules.eulerCharBelow K X
          (TauCeti.SheafOfModules.tensorProduct X.sheaf F
            (TauCeti.tensorPow
              (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂) m).obj) n : ℚ) := by
  obtain ⟨_hc, N, hN⟩ := h
  refine ⟨N, fun m hm => ?_⟩
  obtain ⟨n, hfin, hvan, heval⟩ := hN m m hm hm
  let e := bihomogeneousTwist_diagonal_iso X F L₁ L₂ m
  refine ⟨n, fun i => ?_, fun i hi => ?_, ?_⟩
  · have := hfin i
    letI : Module K (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (TauCeti.SheafOfModules.tensorProduct X.sheaf F
          (TauCeti.tensorPow
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂) m).obj) i) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule K X _ i
    exact (AlgebraicGeometry.Scheme.Modules.cohomologyBaseLinearEquivOfIso K e i).finiteDimensional
  · have := hvan i hi
    exact (AlgebraicGeometry.Scheme.Modules.cohomologyBaseLinearEquivOfIso K e i).symm.injective.subsingleton
  · rw [heval, AlgebraicGeometry.Scheme.Modules.eulerCharBelow_congr K e n]

/-- The underlying module of a TauCeti invertible sheaf is invertible in the Stacks
(`AlgebraicGeometry`) sense. -/
instance stacksIsInvertibleInvertibleSheafObj (X : Scheme.{u})
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) :
    Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property
      L.obj :=
  Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry
    X.presheaf X.ringCatSheaf.property L.obj
    (HodgeAtoms.BlowupCoefficientRings.invertibleSheafStacksIsInvertible L)

/-- Two polynomials in two rational variables that agree on all sufficiently large
natural inputs are equal. -/
private theorem mvPolynomial_eq_of_eval_eq_nat_ge (P Q : MvPolynomial (Fin 2) ℚ) (N : ℕ)
    (h : ∀ a b : ℕ, N ≤ a → N ≤ b →
      P.eval ![(a : ℚ), (b : ℚ)] = Q.eval ![(a : ℚ), (b : ℚ)]) : P = Q := by
  have hinj : Function.Injective (fun n : ℕ => ((N + n : ℕ) : ℚ)) := by
    intro a b h
    simp only [Nat.cast_add, add_left_cancel_iff, Nat.cast_inj] at h
    exact h
  refine MvPolynomial.funext_set (fun _ => Set.range (fun n : ℕ => ((N + n : ℕ) : ℚ)))
    (fun _ => Set.infinite_range_of_injective hinj) fun x hx => ?_
  obtain ⟨a, hax⟩ := hx 0 (Set.mem_univ 0)
  obtain ⟨b, hbx⟩ := hx 1 (Set.mem_univ 1)
  have hx0 : x 0 = ((N + a : ℕ) : ℚ) := hax.symm
  have hx1 : x 1 = ((N + b : ℕ) : ℚ) := hbx.symm
  have hxx : x = ![((N + a : ℕ) : ℚ), ((N + b : ℕ) : ℚ)] := by
    funext i
    fin_cases i
    · simpa using hx0
    · simpa using hx1
  rw [hxx]
  exact h (N + a) (N + b) (Nat.le_add_right N a) (Nat.le_add_right N b)

/-- Scalar endomorphisms from global sections agree in the two spellings. -/
private theorem scalarEndo_eq (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (M : X.Modules) (r : Γ(X, ⊤)) :
    Stacks.AlgebraicGeometry.CohomologyScalars.scalarEndo M r =
      M.globalSectionsSmul r := by
  ext U s
  simp only [Stacks.AlgebraicGeometry.CohomologyScalars.scalarEndo,
    Scheme.Modules.globalSectionsSmul_app]
  rfl

/-- The field scalar action through the structure morphism agrees with the base-ring
action in the TauCeti spelling. -/
private theorem fieldScalar_eq (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (a : K) :
    Stacks.AlgebraicGeometry.CohomologyScalars.fieldScalar K (X ↘ Spec (.of K)) a =
      Scheme.Modules.baseRingToGlobalSections K X a := by
  have happ : (X ↘ Spec (.of K)).appLE ⊤ ⊤ (by simp) = (X ↘ Spec (.of K)).appTop :=
    (congrArg (fun φ : Γ(X, (X ↘ Spec (.of K)) ⁻¹ᵁ (⊤ : (Spec (.of K)).Opens)) ⟶ Γ(X, ⊤) ↦
      (X ↘ Spec (.of K)).app ⊤ ≫ φ)
      (X.presheaf.map_id (Opposite.op (⊤ : X.Opens)))).trans (Category.comp_id _)
  simp only [Stacks.AlgebraicGeometry.CohomologyScalars.fieldScalar,
    Scheme.Modules.baseRingToGlobalSections_apply, CommRingCat.hom_comp, RingHom.comp_apply]
  rw [happ]

/-- Degree-zero cohomology over a field, identified with TauCeti cohomology. -/
private noncomputable def cohomologyOverFieldLinearEquivZero (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] (F : X.Modules) :
    Stacks.AlgebraicGeometry.cohomologyOverField K (X ↘ Spec (.of K)) F 0 ≃ₗ[K]
      TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 0 := by
  let eΓ : (↑((Stacks.AlgebraicGeometry.restrictScalarsOverBase K (X ↘ Spec (.of K))).obj
        ((SheafOfModules.evaluation X.ringCatSheaf (Opposite.op (⊤ : X.Opens))).obj F)) :
        Type u) ≃ₗ[K] Γ(F, ⊤) :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun a s => by
        show (Stacks.AlgebraicGeometry.CohomologyScalars.fieldScalar K
            (X ↘ Spec (.of K)) a) • s =
          (Scheme.Modules.baseRingToGlobalSections K X a) • s
        rw [fieldScalar_eq] }
  exact (Stacks.AlgebraicGeometry.cohomologyOverFieldZeroLinearIso K
    (X ↘ Spec (.of K)) F).toLinearEquiv.trans
      (eΓ.trans (AlgebraicGeometry.Scheme.Modules.cohomologyZeroBaseLinearEquiv
        K X F).symm)

/-- Positive-degree cohomology over a field, identified with TauCeti cohomology. -/
private noncomputable def cohomologyOverFieldLinearEquivSucc (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] (F : X.Modules) (n : ℕ) :
    Stacks.AlgebraicGeometry.cohomologyOverField K (X ↘ Spec (.of K)) F (n + 1) ≃ₗ[K]
      TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F (n + 1) := by
  let eH : ∀ M : X.Modules, (Stacks.Hgroup X.ringCatSheaf ⊤ (n + 1) M : Type u) ≃+
      TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M (n + 1) := fun M =>
    (((Stacks.AlgebraicGeometry.hgroupNatIso (X := X) ⊤ n).app M).addCommGroupIsoToAddEquiv).trans
      ((TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyOnTopIso M (n + 1)).addCommGroupIsoToAddEquiv)
  have eH_map : ∀ (M : X.Modules) (φ : M ⟶ M)
      (y : Stacks.Hgroup X.ringCatSheaf ⊤ (n + 1) M),
      eH M ((Stacks.Hfunctor X.ringCatSheaf ⊤ (n + 1)).map φ y) =
        (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor X (n + 1)).map φ (eH M y) := by
    intro M φ y
    have h1 := CategoryTheory.NatTrans.naturality_apply
      (Stacks.AlgebraicGeometry.hgroupNatIso (X := X) ⊤ n).hom φ y
    have h2 := AlgebraicGeometry.Scheme.Modules.cohomologyOnTopIso_hom_cohomologyOnMap
      (X := X) (M := M) (N := M) φ (n + 1)
      (((Stacks.AlgebraicGeometry.hgroupNatIso (X := X) ⊤ n).app M).hom y)
    exact (congrArg _ h1).trans h2
  let eLin : Stacks.AlgebraicGeometry.cohomologyOverField K (X ↘ Spec (.of K)) F (n + 1) ≃ₗ[K]
      TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F (n + 1) :=
    { toAddEquiv := (Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup K
          (X ↘ Spec (.of K)) F (n + 1)).trans (eH F)
      map_smul' := fun a x => by
        have hφ : Stacks.AlgebraicGeometry.CohomologyScalars.scalarEndo F
            (Stacks.AlgebraicGeometry.CohomologyScalars.fieldScalar K
              (X ↘ Spec (.of K)) a) =
            F.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections K X a) := by
          rw [scalarEndo_eq K X, fieldScalar_eq K X]
        have step1 : (eH F) (Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup K
              (X ↘ Spec (.of K)) F (n + 1) (a • x)) =
            (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor X (n + 1)).map
              (F.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections K X a))
              ((eH F) (Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup K
                (X ↘ Spec (.of K)) F (n + 1) x)) := by
          rw [Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup_smul, hφ]
          exact eH_map F _ _
        change (eH F) (Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup K
            (X ↘ Spec (.of K)) F (n + 1) (a • x)) =
          a • ((eH F) (Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup K
            (X ↘ Spec (.of K)) F (n + 1) x))
        rw [step1, ← AlgebraicGeometry.Scheme.Modules.cohomology_smul,
          ← AlgebraicGeometry.Scheme.Modules.base_smul_cohomology] }
  exact eLin

/-- Cohomology over a field is linearly equivalent to TauCeti cohomology, in every
degree. -/
private noncomputable def cohomologyOverFieldLinearEquiv (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] (F : X.Modules) (n : ℕ) :
    Stacks.AlgebraicGeometry.cohomologyOverField K (X ↘ Spec (.of K)) F n ≃ₗ[K]
      TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F n :=
  match n with
  | 0 => cohomologyOverFieldLinearEquivZero K X F
  | n + 1 => cohomologyOverFieldLinearEquivSucc K X F n

/-- On a Grothendieck-projective scheme over a field, the Stacks Euler characteristic
of a coherent sheaf is the TauCeti truncated Euler characteristic at a large cutoff,
with finite-dimensional cohomology in every degree vanishing above the cutoff. -/
theorem eulerCharacteristic_eq_eulerCharBelow (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [IsGrothendieckProjective (X ↘ Spec (.of K))]
    [IsProper (X ↘ Spec (.of K))] (F : X.Modules)
    [Stacks.Root.SheafOfModules.IsCoherent F] :
    ∃ n0 : ℕ, Stacks.AlgebraicGeometry.eulerCharacteristic K (X ↘ Spec (.of K)) F =
        Scheme.Modules.eulerCharBelow K X F n0 ∧
      (∀ i : ℕ, FiniteDimensional K
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F i)) ∧
      (∀ i : ℕ, n0 ≤ i → Subsingleton
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F i)) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, topologicalKrullDim X ≤ (d : WithBot ℕ∞) := by
    by_cases hbot : topologicalKrullDim X = ⊥
    · refine ⟨0, ?_⟩
      rw [hbot]
      exact bot_le
    · obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp hbot
      have hm' : m ≠ ⊤ := by
        rintro rfl
        exact Stacks.AlgebraicGeometry.topologicalKrullDim_ne_top_of_isProper
          K (X ↘ Spec (.of K)) hm.symm
      refine ⟨m.toNat, le_of_eq ?_⟩
      rw [← hm]
      exact congrArg _ (ENat.natCast_toNat hm').symm
  have hfin : ∀ i : ℕ, FiniteDimensional K
      (Stacks.AlgebraicGeometry.cohomologyOverField K (X ↘ Spec (.of K)) F i) :=
    Stacks.AlgebraicGeometry.forall_finiteDimensional_cohomologyOverField_of_isProper
      K (X ↘ Spec (.of K)) F inferInstance
  have hvan : ∀ i : ℕ, d < i → Limits.IsZero
      (Stacks.AlgebraicGeometry.cohomologyOverField K (X ↘ Spec (.of K)) F i) :=
    fun i hi => Stacks.AlgebraicGeometry.isZero_cohomologyOverField_of_topologicalKrullDim_le
      K (X ↘ Spec (.of K)) F hd hi
  refine ⟨d + 1, ?_, fun i => ?_, fun i hi => ?_⟩
  · have hsupp : Function.support (fun n : ℕ => (-1 : ℤ) ^ n *
        (Module.finrank K (Stacks.AlgebraicGeometry.cohomologyOverField K
          (X ↘ Spec (.of K)) F n) : ℤ)) ⊆ Finset.range (d + 1) := by
      intro n hn
      by_contra hmem
      have hnd : d < n := by
        by_contra hle
        push_neg at hle
        exact hmem (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
      apply hn
      have hz0 : Module.finrank K (Stacks.AlgebraicGeometry.cohomologyOverField K
          (X ↘ Spec (.of K)) F n) = 0 :=
        ModuleCat.finrank_eq_zero_of_isZero (hvan n hnd)
      simp only [hz0]
      simp
    unfold Stacks.AlgebraicGeometry.eulerCharacteristic
    rw [finsum_eq_sum_of_support_subset _ hsupp, Scheme.Modules.eulerCharBelow_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(cohomologyOverFieldLinearEquiv K X F i).finrank_eq]
  · haveI := hfin i
    exact (cohomologyOverFieldLinearEquiv K X F i).finiteDimensional
  · haveI := ModuleCat.subsingleton_of_isZero (hvan i (by omega))
    exact (cohomologyOverFieldLinearEquiv K X F i).symm.injective.subsingleton

/-- The tensor product sheaf of Stacks is TauCeti's tensor product. -/
private noncomputable def sheafTensorObjIsoTensorProduct (X : Scheme.{u})
    (A B : X.Modules) :
    ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
        (forget₂ CommRingCat RingCat) X.ringCatSheaf.property⟩).obj A).obj B ≅
      TauCeti.SheafOfModules.tensorProduct X.sheaf A B :=
  Stacks.SheafOfModules.Tensor.sheafTensorObjIso _ A B ≪≫
    (TauCeti.SheafOfModules.tensorProductIso X.sheaf A B).symm

/-- Stacks' integer tensor power of an invertible sheaf at a natural exponent is
the monoidal tensor power. -/
private noncomputable def tensorPowerNatIso (X : Scheme.{u})
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (m : ℕ) :
    Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.property
        L.obj (m : ℤ) ≅ (TauCeti.tensorPow L m).obj := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, Stacks.SheafOfModules.Invertible.tensorPower_zero]
    exact eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorPow_obj L 0).symm
  | succ m ih =>
    have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
    rw [hcast]
    exact (Stacks.SheafOfModules.Invertible.tensorPowerSuccIso X.presheaf
        X.ringCatSheaf.property L.obj (m : ℤ)).symm ≪≫
      sheafTensorObjIsoTensorProduct X _ _ ≪≫
        TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf ih ≪≫
          (TauCeti.SheafOfModules.tensorProductIso X.sheaf
              (TauCeti.tensorPow L m).obj L.obj ≪≫
            (SheafOfModules.tensorUnderlyingIso (TauCeti.tensorPow L m).obj L.obj).symm) ≪≫
            eqToIso (congrArg (· ⊗ L.obj)
              (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorPow_obj L m)) ≪≫
              TauCeti.tensorPowSuccIso L.obj m ≪≫
              eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorPow_obj L (m + 1)).symm

/-- Invertibility instance for a pair of invertible sheaves, for `twistedSheaf`. -/
instance stacksIsInvertiblePair (X : Scheme.{u})
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf X) :
    ∀ i, Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
      X.ringCatSheaf.property (![L₁.obj, L₂.obj] i) :=
  fun i => by
    fin_cases i
    · exact stacksIsInvertibleInvertibleSheafObj X L₁
    · exact stacksIsInvertibleInvertibleSheafObj X L₂

/-- At natural exponents, Stacks' twisted sheaf by two invertible sheaves is the
bihomogeneous twist. -/
noncomputable def twistedSheafNatIso (X : Scheme.{u}) (F : X.Modules)
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (m₁ m₂ : ℕ) :
    Stacks.AlgebraicGeometry.twistedSheaf F ![L₁.obj, L₂.obj]
        ![((m₁ : ℤ)), ((m₂ : ℤ))] ≅
      HodgeAtoms.bihomogeneousTwist X F L₁ L₂ m₁ m₂ := by
  have hfold : Stacks.AlgebraicGeometry.twistedSheaf F ![L₁.obj, L₂.obj]
        ![((m₁ : ℤ)), ((m₂ : ℤ))] =
      ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
          (forget₂ CommRingCat RingCat) X.ringCatSheaf.property⟩).obj
        (((Stacks.SheafOfModules.Tensor.sheafTensor
          ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
            (forget₂ CommRingCat RingCat) X.ringCatSheaf.property⟩).obj F).obj
          (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf
            X.ringCatSheaf.property L₁.obj (m₁ : ℤ)))).obj
        (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf
          X.ringCatSheaf.property L₂.obj (m₂ : ℤ)) := by
    simp only [Stacks.AlgebraicGeometry.twistedSheaf, List.finRange_succ, List.finRange_zero,
      List.map_cons, List.map_nil, List.foldl_nil]
    rfl
  rw [hfold]
  exact sheafTensorObjIsoTensorProduct X _ _ ≪≫
    TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf
      (sheafTensorObjIsoTensorProduct X _ _ ≪≫
        TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf
          (tensorPowerNatIso X L₁ m₁)) ≪≫
    TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf
      (tensorPowerNatIso X L₂ m₂)

/-- The truncated Euler characteristic is unchanged by raising the cutoff past the
vanishing threshold. -/
private theorem eulerCharBelow_eq_of_le (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (F : X.Modules) {m n : ℕ} (hmn : m ≤ n)
    (hvan : ∀ i : ℕ, m ≤ i → Subsingleton
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F i)) :
    Scheme.Modules.eulerCharBelow K X F m =
      Scheme.Modules.eulerCharBelow K X F n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simp
  | succ k ih =>
    haveI : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F (m + k)) :=
      hvan (m + k) (Nat.le_add_right m k)
    have hfin0 : Module.finrank K
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F (m + k)) = 0 := by
      rw [Module.finrank_eq_zero_iff]
      intro x
      exact ⟨1, one_ne_zero, by simp [Subsingleton.elim x 0]⟩
    rw [Nat.add_succ, Scheme.Modules.eulerCharBelow_succ, ih (Nat.le_add_right m k), hfin0]
    simp

/-- A coherent sheaf on a projective scheme over a field has bihomogeneous Hilbert
polynomial `P` for two invertible sheaves exactly when `P` takes the twisted Euler
characteristic values at every integer exponent. -/
theorem hasBihomogeneousHilbertPolynomial_iff_forall_twistedEuler
    (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [IsGrothendieckProjective (X ↘ Spec (.of K))]
    [IsProper (X ↘ Spec (.of K))]
    (F : X.Modules) [Stacks.Root.SheafOfModules.IsCoherent F]
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (P : MvPolynomial (Fin 2) ℚ) :
    HodgeAtoms.HasBihomogeneousHilbertPolynomial K X F L₁ L₂ P ↔
      ∀ n : Fin 2 → ℤ, P.eval (fun j => ((n j : ℚ))) =
        (@Stacks.AlgebraicGeometry.eulerCharacteristic K _ X (X ↘ Spec (.of K)) _
          (Stacks.AlgebraicGeometry.twistedSheaf F ![L₁.obj, L₂.obj] n)
          (Stacks.AlgebraicGeometry.twistedSheaf_isCoherent F ![L₁.obj, L₂.obj] n) : ℚ) := by
  constructor
  · intro h n
    obtain ⟨Q, _hQdeg, hQ⟩ :=
      Stacks.AlgebraicGeometry.exists_eulerPolynomial_twistedSheaf_of_isProper
        K (X ↘ Spec (.of K)) ![L₁.obj, L₂.obj] F inferInstance
    obtain ⟨_hc, N, hN⟩ := h
    have hPQ : P = Q := by
      refine mvPolynomial_eq_of_eval_eq_nat_ge P Q N fun a b ha hb => ?_
      obtain ⟨n1, _hfin1, hvan1, heval1⟩ := hN a b ha hb
      haveI : Stacks.Root.SheafOfModules.IsCoherent
          (Stacks.AlgebraicGeometry.twistedSheaf F ![L₁.obj, L₂.obj]
            ![((a : ℤ)), ((b : ℤ))]) :=
        Stacks.AlgebraicGeometry.twistedSheaf_isCoherent F ![L₁.obj, L₂.obj] _
      obtain ⟨n0, hχ, _hfinT, hvanT⟩ :=
        eulerCharacteristic_eq_eulerCharBelow K X
          (Stacks.AlgebraicGeometry.twistedSheaf F ![L₁.obj, L₂.obj]
            ![((a : ℤ)), ((b : ℤ))])
      have e := twistedSheafNatIso X F L₁ L₂ a b
      have hBelow : Scheme.Modules.eulerCharBelow K X
            (HodgeAtoms.bihomogeneousTwist X F L₁ L₂ a b) n0 =
          Scheme.Modules.eulerCharBelow K X
            (HodgeAtoms.bihomogeneousTwist X F L₁ L₂ a b) n1 := by
        rcases le_total n0 n1 with hle | hle
        · exact eulerCharBelow_eq_of_le K X _ hle fun i hi => by
            haveI : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
                (Stacks.AlgebraicGeometry.twistedSheaf F ![L₁.obj, L₂.obj]
                  ![((a : ℤ)), ((b : ℤ))]) i) := hvanT i hi
            exact (AlgebraicGeometry.Scheme.Modules.cohomologyBaseLinearEquivOfIso
              K e i).symm.injective.subsingleton
        · exact (eulerCharBelow_eq_of_le K X _ hle fun i hi =>
            hvan1 i hi).symm
      have hcast : Q.eval ![(a : ℚ), (b : ℚ)] =
          (@Stacks.AlgebraicGeometry.eulerCharacteristic K _ X (X ↘ Spec (.of K)) _
            (Stacks.AlgebraicGeometry.twistedSheaf F ![L₁.obj, L₂.obj]
              ![((a : ℤ)), ((b : ℤ))])
            (Stacks.AlgebraicGeometry.twistedSheaf_isCoherent F ![L₁.obj, L₂.obj] _) : ℚ) := by
        have h1 := hQ ![((a : ℤ)), ((b : ℤ))]
        have hfun : (fun j => ((![((a : ℤ)), ((b : ℤ))] j : ℚ))) =
            ![(a : ℚ), (b : ℚ)] := by
          funext j
          fin_cases j <;> simp
        rw [hfun] at h1
        exact h1
      rw [heval1, ← hBelow, ← Scheme.Modules.eulerCharBelow_congr K e n0, ← hχ]
      exact hcast.symm
    rw [hPQ]
    exact hQ n
  · intro h
    have hcoh : SheafOfModules.IsCoherent F := by
      constructor
      · exact Stacks.Root.SheafOfModules.IsCoherent.isFiniteType
      · intro X I _ φ
        exact Stacks.Root.SheafOfModules.IsCoherent.kernel_isFiniteType
          X I inferInstance φ
    refine ⟨hcoh, 0, fun a b _ _ => ?_⟩
    haveI : Stacks.Root.SheafOfModules.IsCoherent
        (Stacks.AlgebraicGeometry.twistedSheaf F ![L₁.obj, L₂.obj]
          ![((a : ℤ)), ((b : ℤ))]) :=
      Stacks.AlgebraicGeometry.twistedSheaf_isCoherent F ![L₁.obj, L₂.obj] _
    obtain ⟨n0, hχ, hfinT, hvanT⟩ :=
      eulerCharacteristic_eq_eulerCharBelow K X
        (Stacks.AlgebraicGeometry.twistedSheaf F ![L₁.obj, L₂.obj]
          ![((a : ℤ)), ((b : ℤ))])
    have e := twistedSheafNatIso X F L₁ L₂ a b
    refine ⟨n0, fun i =>
      (Scheme.Modules.finiteDimensional_cohomology_congr K e i).mp (hfinT i),
      fun i hi => ?_, ?_⟩
    · haveI : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
          (Stacks.AlgebraicGeometry.twistedSheaf F ![L₁.obj, L₂.obj]
            ![((a : ℤ)), ((b : ℤ))]) i) := hvanT i hi
      exact (AlgebraicGeometry.Scheme.Modules.cohomologyBaseLinearEquivOfIso
        K e i).symm.injective.subsingleton
    · have h1 := h ![((a : ℤ)), ((b : ℤ))]
      have hfun : (fun j => ((![((a : ℤ)), ((b : ℤ))] j : ℚ))) =
          ![(a : ℚ), (b : ℚ)] := by
        funext j
        fin_cases j <;> simp
      rw [hfun] at h1
      rw [h1, hχ, Scheme.Modules.eulerCharBelow_congr K e n0]

end HodgeAtoms.BihomogeneousHilbert

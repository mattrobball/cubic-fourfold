module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.numerics
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.fibre_inputs
public import HodgeAtoms.Nodes.«def».concept.bihomogeneous_hilbert_functor
public import HodgeAtoms.Nodes.«def».concept.bihomogeneous_hilbert_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme_finite_type.projective_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme_finite_type.proper_transport
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatRankOpenUniversal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible
import Mathlib.Topology.KrullDimension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import Hironaka.Scheme.ProjectiveBundle.Proper

public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open Stacks.AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- **The fibre criterion, single geometric point.** For a flat, proper, locally finitely
presented family over `H`, the two-variable Snapper polynomial of a geometric fibre over a point
of `T` has total degree bounded by the relative dimension, and the bihomogeneous Hilbert
polynomial of that fibre is determined by the fibre Euler characteristics at the point. -/
theorem exists_polynomial_of_geometricPoint {S : Scheme.{u}} (W : Scheme.{u}) (w : W ⟶ S)
    [IsGrothendieckProjective w] (L₁ L₂ : InvertibleSheaf W)
    (N : ℕ) (hN : ∀ (K : Type u) [Field K] (σ : Spec (.of K) ⟶ S),
      topologicalKrullDim (pullback w σ : Scheme.{u}) ≤ (N : WithBot ℕ∞))
    (H : Over S) (I : (pullback H.hom w).IdealSheafData)
    [Flat (I.subschemeι ≫ pullback.fst H.hom w)]
    [LocallyOfFinitePresentation (I.subschemeι ≫ pullback.fst H.hom w)]
    [IsProper (I.subschemeι ≫ pullback.fst H.hom w)]
    (T : Over S) (a : T ⟶ H) (K : Type u) [Field K]
    (s : Spec (.of K) ⟶ T.left) (pt : Spec (.of K)) :
    let I' := I.comap ((Over.pullback w).map a).left
    let σ : Spec (.of K) ⟶ S := s ≫ T.hom
    let WK := pullback w σ
    let z := I'.subschemeι ≫ pullback.fst T.hom w
    let Z := pullback z s
    let e : Z ⟶ WK := pullback.lift
      (pullback.fst z s ≫ I'.subschemeι ≫ pullback.snd T.hom w)
      (pullback.snd z s)
      (by
        rw [Category.assoc, Category.assoc, ← pullback.condition]
        change pullback.fst z s ≫ z ≫ T.hom = _
        rw [pullback.condition_assoc])
    ∃ Q : MvPolynomial (Fin 2) ℚ, Q.totalDegree ≤ N ∧
      (∀ b c : ℕ, MvPolynomial.eval ![(b : ℚ), (c : ℚ)] Q =
        (fibreCoherentEulerCharacteristic (I.subschemeι ≫ pullback.fst H.hom w)
          (InvertibleSheaf.tensorProduct
            (TauCeti.tensorPow ((InvertibleSheaf.pullback
              (I.subschemeι ≫ pullback.snd H.hom w)).obj L₁) b)
            (TauCeti.tensorPow ((InvertibleSheaf.pullback
              (I.subschemeι ≫ pullback.snd H.hom w)).obj L₂) c)).obj (a.left (s pt)) : ℚ)) ∧
      ∀ poly : MvPolynomial (Fin 2) ℚ,
        (∃ (h : IsGrothendieckProjective (pullback.snd w σ)),
          @HodgeAtoms.HasBihomogeneousHilbertPolynomial K _ WK ⟨pullback.snd w σ⟩ h
            ((Scheme.Modules.pushforward e).obj (SheafOfModules.unit Z.ringCatSheaf))
            ((InvertibleSheaf.pullback (pullback.fst w σ)).obj L₁)
            ((InvertibleSheaf.pullback (pullback.fst w σ)).obj L₂) poly) ↔
        Q = poly := by
  let σ : Spec (.of K) ⟶ S := s ≫ T.hom
  have hproj : IsGrothendieckProjective (pullback.snd w σ) :=
    isGrothendieckProjective_pullback_snd w σ
  let : (pullback w σ).Over (Spec (.of K)) := ⟨pullback.snd w σ⟩
  have hgp : IsGrothendieckProjective ((pullback w σ) ↘ Spec (.of K)) := hproj
  let I' := I.comap ((Over.pullback w).map a).left
  let z := I'.subschemeι ≫ pullback.fst T.hom w
  let e : pullback z s ⟶ pullback w σ := pullback.lift
    (pullback.fst z s ≫ I'.subschemeι ≫ pullback.snd T.hom w)
    (pullback.snd z s)
    (by
      rw [Category.assoc, Category.assoc, ← pullback.condition]
      change pullback.fst z s ≫ z ≫ T.hom = _
      rw [pullback.condition_assoc])
  have he : IsClosedImmersion e :=
    isClosedImmersion_fibreMap w T.hom I' K s e (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have P₂ := I.isPullback_subschemeMap_comap (pullback.fst H.hom w)
    (CategoryTheory.Over.isPullback_pullback_map_left w a)
  have P₁₂ := (IsPullback.of_hasPullback z s).paste_horiz P₂
  have hmlift : ((Over.pullback w).map a).left =
      pullback.lift (pullback.fst T.hom w ≫ a.left) (pullback.snd T.hom w)
        (by
          rw [Category.assoc, Over.w a, pullback.condition]) :=
    CategoryTheory.Over.pullback_map_left w T
  have hm : ((Over.pullback w).map a).left ≫ pullback.snd H.hom w = pullback.snd T.hom w := by
    rw [hmlift]
    exact pullback.lift_snd _ _ _
  have hpb : IsPullback (pullback.fst z s ≫ I'.subschemeMap I ((Over.pullback w).map a).left
      (I.le_map_comap ((Over.pullback w).map a).left))
      (e ≫ (pullback w σ ↘ Spec (.of K))) (I.subschemeι ≫ pullback.fst H.hom w) (s ≫ a.left) := by
    rw [show e ≫ (pullback w σ ↘ Spec (.of K)) = pullback.snd z s from pullback.lift_snd _ _ _]
    exact P₁₂
  have hq : e ≫ pullback.fst w σ =
      (pullback.fst z s ≫ I'.subschemeMap I ((Over.pullback w).map a).left
        (I.le_map_comap ((Over.pullback w).map a).left)) ≫
          (I.subschemeι ≫ pullback.snd H.hom w) := by
    have key : I'.subschemeι ≫ pullback.snd T.hom w =
        (I'.subschemeMap I ((Over.pullback w).map a).left
          (I.le_map_comap ((Over.pullback w).map a).left) ≫ I.subschemeι) ≫
            pullback.snd H.hom w := by
      rw [Scheme.IdealSheafData.subschemeMap_subschemeι, Category.assoc, hm]
    rw [pullback.lift_fst, key]
    simp only [Category.assoc]
  obtain ⟨Q, hdeg, hQvalues, hQiff⟩ :=
    exists_fibrePolynomial (I.subschemeι ≫ pullback.fst H.hom w)
      (I.subschemeι ≫ pullback.snd H.hom w) L₁ L₂ K (s ≫ a.left) e (pullback.fst w σ)
      (pullback.fst z s ≫ I'.subschemeMap I ((Over.pullback w).map a).left
        (I.le_map_comap ((Over.pullback w).map a).left))
      hpb hq N (hN K σ) pt
  have hcomp : (s ≫ a.left) pt = a.left (s pt) := Scheme.Hom.comp_apply s a.left pt
  refine ⟨Q, hdeg, fun b c => ?_, fun poly => ⟨fun ⟨_, hh⟩ => (hQiff poly).mp hh,
    fun hpq => ⟨hproj, (hQiff poly).mpr hpq⟩⟩⟩
  rw [hcomp] at hQvalues
  exact hQvalues b c

section

/-- **The fibre criterion.** For a flat, proper, locally finitely presented family over `H`,
membership in the bihomogeneous Hilbert subfunctor is equivalent to the fibre Euler
characteristics at every point of the test scheme being the values of `poly`. -/
theorem hilbertFiberCondition_comap_iff {S : Scheme.{u}} (W : Scheme.{u}) (w : W ⟶ S)
    [IsGrothendieckProjective w] (L₁ L₂ : InvertibleSheaf W) (poly : MvPolynomial (Fin 2) ℚ)
    (N : ℕ) (hN : ∀ (K : Type u) [Field K] (σ : Spec (.of K) ⟶ S),
      topologicalKrullDim (pullback w σ : Scheme.{u}) ≤ (N : WithBot ℕ∞))
    (H : Over S) (I : (pullback H.hom w).IdealSheafData)
    [Flat (I.subschemeι ≫ pullback.fst H.hom w)]
    [LocallyOfFinitePresentation (I.subschemeι ≫ pullback.fst H.hom w)]
    [IsProper (I.subschemeι ≫ pullback.fst H.hom w)] (T : Over S) (a : T ⟶ H) :
    hilbertFiberCondition W w L₁ L₂ poly T (I.comap ((Over.pullback w).map a).left) ↔
      ∀ (x : T.left) (b c : ℕ), MvPolynomial.eval ![(b : ℚ), (c : ℚ)] poly =
        (fibreCoherentEulerCharacteristic (I.subschemeι ≫ pullback.fst H.hom w)
          (InvertibleSheaf.tensorProduct
            (TauCeti.tensorPow ((InvertibleSheaf.pullback
              (I.subschemeι ≫ pullback.snd H.hom w)).obj L₁) b)
            (TauCeti.tensorPow ((InvertibleSheaf.pullback
              (I.subschemeι ≫ pullback.snd H.hom w)).obj L₂) c)).obj (a.left x) : ℚ) := by
  constructor
  · intro hcond x b c
    let φ : T.left.residueField x ⟶
        CommRingCat.of (AlgebraicClosure ↥(T.left.residueField x)) :=
      CommRingCat.ofHom
        (algebraMap ↥(T.left.residueField x) (AlgebraicClosure ↥(T.left.residueField x)))
    let s : Spec (.of (AlgebraicClosure ↥(T.left.residueField x))) ⟶ T.left :=
      (Scheme.SpecToEquivOfField (AlgebraicClosure ↥(T.left.residueField x)) T.left).symm ⟨x, φ⟩
    let pt : Spec (.of (AlgebraicClosure ↥(T.left.residueField x))) := ⟨⊥, inferInstance⟩
    obtain ⟨Q, -, hQe, hQiff⟩ :=
      exists_polynomial_of_geometricPoint W w L₁ L₂ N hN H I T a _ s pt
    have h2 := hcond.2.2 (AlgebraicClosure ↥(T.left.residueField x)) s
    obtain ⟨h, hh⟩ := h2
    have hQx : Q = poly := (hQiff poly).mp ⟨h, hh⟩
    have hspt : s pt = x := by
      show (Scheme.SpecToEquivOfField _ T.left).symm ⟨x, φ⟩ pt = x
      rw [Scheme.SpecToEquivOfField_symm_apply, Scheme.Hom.comp_apply,
        Scheme.fromSpecResidueField_apply]
    rw [← hspt, ← hQx]
    exact hQe b c
  · intro hval
    have hflat : Flat ((I.comap ((Over.pullback w).map a).left).subschemeι ≫ pullback.fst T.hom w) :=
      AlgebraicGeometry.Scheme.IdealSheafData.flat_comap_subschemeι_comp_of_isPullback I
        (CategoryTheory.Over.isPullback_pullback_map_left w a)
    have hlfp : LocallyOfFinitePresentation
        ((I.comap ((Over.pullback w).map a).left).subschemeι ≫ pullback.fst T.hom w) :=
      AlgebraicGeometry.Scheme.IdealSheafData.locallyOfFinitePresentation_comap_subschemeι_comp_of_isPullback
        I (CategoryTheory.Over.isPullback_pullback_map_left w a)
    refine ⟨hflat, hlfp, fun K _ _ s => ?_⟩
    let pt : Spec (.of K) := ⟨⊥, inferInstance⟩
    obtain ⟨Q, -, hQe, hQiff⟩ := exists_polynomial_of_geometricPoint W w L₁ L₂ N hN H I T a K s pt
    have hQpoly : Q = poly := mvPolynomial_eq_of_nat Q poly fun b c => by
      rw [hQe b c, hval (s pt) b c]
    exact (hQiff poly).mpr hQpoly

/-- **Clopenness of the numerical locus.** The set of points of `H` at which the fibre Euler
characteristics of all the line bundles `L₁^{⊗b} ⊗ L₂^{⊗c}` equal the values of `poly` is
open and closed. -/
theorem isClopen_numericalLocus {S : Scheme.{u}} (W : Scheme.{u}) (w : W ⟶ S)
    [IsGrothendieckProjective w] (L₁ L₂ : InvertibleSheaf W) (poly : MvPolynomial (Fin 2) ℚ)
    (N : ℕ) (hN : ∀ (K : Type u) [Field K] (σ : Spec (.of K) ⟶ S),
      topologicalKrullDim (pullback w σ : Scheme.{u}) ≤ (N : WithBot ℕ∞))
    (H : Over S) (I : (pullback H.hom w).IdealSheafData)
    [Flat (I.subschemeι ≫ pullback.fst H.hom w)]
    [LocallyOfFinitePresentation (I.subschemeι ≫ pullback.fst H.hom w)]
    [IsProper (I.subschemeι ≫ pullback.fst H.hom w)] :
    IsClopen {x : H.left | ∀ b c : ℕ, MvPolynomial.eval ![(b : ℚ), (c : ℚ)] poly =
        (fibreCoherentEulerCharacteristic (I.subschemeι ≫ pullback.fst H.hom w)
          (InvertibleSheaf.tensorProduct
            (TauCeti.tensorPow ((InvertibleSheaf.pullback
              (I.subschemeι ≫ pullback.snd H.hom w)).obj L₁) b)
            (TauCeti.tensorPow ((InvertibleSheaf.pullback
              (I.subschemeι ≫ pullback.snd H.hom w)).obj L₂) c)).obj x : ℚ)} := by
  have hχ : ∀ b c : ℕ, IsLocallyConstant (fun x =>
      fibreCoherentEulerCharacteristic (I.subschemeι ≫ pullback.fst H.hom w)
        (InvertibleSheaf.tensorProduct
          (TauCeti.tensorPow ((InvertibleSheaf.pullback (I.subschemeι ≫ pullback.snd H.hom w)).obj L₁) b)
          (TauCeti.tensorPow ((InvertibleSheaf.pullback (I.subschemeι ≫ pullback.snd H.hom w)).obj L₂) c)).obj x) := by
    intro b c
    have hfp : Stacks.AlgebraicGeometry.FinitePresentation (I.subschemeι ≫ pullback.fst H.hom w) :=
      ⟨inferInstance, (locallyOfFiniteType_and_quasiCompact_of_isProper ‹_›).2, inferInstance⟩
    set M := InvertibleSheaf.tensorProduct
      (TauCeti.tensorPow ((InvertibleSheaf.pullback (I.subschemeι ≫ pullback.snd H.hom w)).obj L₁) b)
      (TauCeti.tensorPow ((InvertibleSheaf.pullback (I.subschemeι ≫ pullback.snd H.hom w)).obj L₂) c)
    obtain ⟨hMfp, hMflat⟩ :=
      Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.isFinitePresentation_and_isFlatOver_of_isInvertible
        (I.subschemeι ≫ pullback.fst H.hom w) M.obj
        (HodgeAtoms.BlowupCoefficientRings.invertibleSheafStacksIsInvertible M)
    exact
      (@Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.isLocallyConstant_fibreCoherentEulerCharacteristic_and_baseChange
        _ _ _ _ hfp M.obj hMfp hMflat).1
  have hQ : ∀ x, ∃ Q : MvPolynomial (Fin 2) ℚ, Q.totalDegree ≤ N ∧
      ∀ a b : ℕ, MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q =
        (fibreCoherentEulerCharacteristic (I.subschemeι ≫ pullback.fst H.hom w)
          (InvertibleSheaf.tensorProduct
            (TauCeti.tensorPow ((InvertibleSheaf.pullback
              (I.subschemeι ≫ pullback.snd H.hom w)).obj L₁) a)
            (TauCeti.tensorPow ((InvertibleSheaf.pullback
              (I.subschemeι ≫ pullback.snd H.hom w)).obj L₂) b)).obj x : ℚ) := by
    intro x
    let s : Spec (.of ↥(H.left.residueField x)) ⟶ H.left := H.left.fromSpecResidueField x
    let pt : Spec (.of ↥(H.left.residueField x)) := ⟨⊥, inferInstance⟩
    obtain ⟨Q, hdeg, hQe, -⟩ :=
      exists_polynomial_of_geometricPoint W w L₁ L₂ N hN H I H (𝟙 H) _ s pt
    refine ⟨Q, hdeg, fun a b => ?_⟩
    have h1 := hQe a b
    rw [CategoryTheory.Over.id_left, Scheme.fromSpecResidueField_apply x pt] at h1
    simpa using h1
  exact isClopen_setOf_eval_eq _ hχ N hQ poly

end

end HodgeAtoms.BihomogeneousHilbert

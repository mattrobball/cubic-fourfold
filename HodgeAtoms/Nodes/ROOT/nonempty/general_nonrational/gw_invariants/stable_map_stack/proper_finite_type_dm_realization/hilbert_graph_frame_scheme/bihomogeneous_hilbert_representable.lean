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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.assembly
@[expose] public section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open CategoryTheory.Limits Opposite

universe u

open HodgeAtoms.BihomogeneousHilbert

/-- The diagonal specialization of a two-variable polynomial, as a one-variable
rational polynomial. -/
private noncomputable def diagPolynomial (P : MvPolynomial (Fin 2) ℚ) : Polynomial ℚ :=
  MvPolynomial.aeval (Function.const (Fin 2) Polynomial.X) P

/-- Evaluating the diagonal specialization at `m` is evaluating `P` at `(m, m)`. -/
private theorem diagPolynomial_eval (P : MvPolynomial (Fin 2) ℚ) (m : ℚ) :
    (diagPolynomial P).eval m = P.eval ![m, m] := by
  have hconst : ![m, m] = Function.const (Fin 2) m := by
    funext i
    fin_cases i <;> simp [Function.const]
  rw [hconst, diagPolynomial]
  exact MvPolynomial.eval_aeval_const_X m P

/-- The forward difference `p(X+1) - p(X)` of a rational polynomial of degree at
most `d+1` has degree at most `d`. -/
private theorem natDegree_comp_X_add_one_sub_le {p : Polynomial ℚ} {d : ℕ}
    (hp : p.natDegree ≤ d + 1) :
    (p.comp (Polynomial.X + 1) - p).natDegree ≤ d := by
  by_cases h0 : p.natDegree = 0
  · have hpC : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_natDegree_le_zero (p := p) (by omega)
    rw [hpC]
    simp [Polynomial.C_comp]
  · have hpos : 0 < p.natDegree := Nat.pos_of_ne_zero h0
    have hdeg1 : (Polynomial.X + 1 : Polynomial ℚ).natDegree = 1 := by compute_degree!
    have hmonic1 : (Polynomial.X + 1 : Polynomial ℚ).Monic := by
      have h1 : (Polynomial.X + 1 : Polynomial ℚ) = Polynomial.X + Polynomial.C 1 := by simp
      rw [h1]
      exact Polynomial.monic_X_add_C 1
    have hne : (Polynomial.X + 1 : Polynomial ℚ) ≠ Polynomial.X := by
      intro h
      have h0 := congrArg (fun q : Polynomial ℚ => q.coeff 0) h
      simp at h0
    have hsub : ((Polynomial.X + 1 : Polynomial ℚ) - Polynomial.X) = 1 := by ring
    have hEq := Polynomial.natDegree_comp_sub_comp_of_monic hpos hmonic1
      Polynomial.monic_X (by rw [hdeg1, Polynomial.natDegree_X]) hne
    rw [Polynomial.comp_X, hdeg1, hsub, Polynomial.natDegree_one, mul_one, add_zero] at hEq
    rw [hEq]
    omega

/-- A rational polynomial taking integer values at all natural numbers takes integer
values at every integer. -/
private theorem polynomial_eval_intCast_exists_of_natDegree_le :
    ∀ (d : ℕ) (p : Polynomial ℚ), p.natDegree ≤ d →
      (∀ m : ℕ, ∃ z : ℤ, p.eval (m : ℚ) = (z : ℚ)) →
      ∀ n : ℤ, ∃ z : ℤ, p.eval (n : ℚ) = (z : ℚ) := by
  intro d
  induction d with
  | zero =>
    intro p hp hnat n
    have hpC : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_natDegree_le_zero hp
    obtain ⟨z, hz⟩ := hnat 0
    have hz' : p.eval (0 : ℚ) = (z : ℚ) := by simpa using hz
    have h0 : p.eval (0 : ℚ) = p.coeff 0 := by rw [hpC]; simp
    refine ⟨z, ?_⟩
    rw [hpC]
    simp only [Polynomial.eval_C]
    rw [← h0]
    exact hz'
  | succ d ih =>
    intro p hp hnat
    set Δp := p.comp (Polynomial.X + 1) - p with hΔ
    have hΔnat : ∀ m : ℕ, ∃ z : ℤ, Δp.eval (m : ℚ) = (z : ℚ) := by
      intro m
      obtain ⟨z1, hz1⟩ := hnat (m + 1)
      obtain ⟨z2, hz2⟩ := hnat m
      refine ⟨z1 - z2, ?_⟩
      rw [hΔ]
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
      have e : ((m : ℚ) + 1) = ((m + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [e, hz1, hz2]
      push_cast
      ring
    have hΔdeg : Δp.natDegree ≤ d := natDegree_comp_X_add_one_sub_le hp
    have hΔall := ih Δp hΔdeg hΔnat
    have key : ∀ k : ℕ, ∃ z : ℤ, p.eval (-(k : ℚ)) = (z : ℚ) := by
      intro k
      induction k with
      | zero =>
        obtain ⟨z, hz⟩ := hnat 0
        exact ⟨z, by simpa using hz⟩
      | succ k ihk =>
        obtain ⟨z1, hz1⟩ := ihk
        obtain ⟨z2, hz2⟩ := hΔall (-(k : ℤ) - 1)
        refine ⟨z1 - z2, ?_⟩
        have hΔeval : Δp.eval (-(k : ℚ) - 1) = (z2 : ℚ) := by
          have e : ((-(k : ℤ) - 1 : ℤ) : ℚ) = -(k : ℚ) - 1 := by push_cast; ring
          rw [e] at hz2
          exact hz2
        have hstep : p.eval (-(((k + 1 : ℕ)) : ℚ)) =
            p.eval (-(k : ℚ)) - Δp.eval (-(k : ℚ) - 1) := by
          rw [hΔ]
          simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_one]
          have e2 : (-(k : ℚ) - 1) + 1 = -(k : ℚ) := by ring
          have e3 : (-(((k + 1 : ℕ)) : ℚ)) = -(k : ℚ) - 1 := by push_cast; ring
          rw [e2, e3]
          ring
        rw [hstep, hz1, hΔeval]
        push_cast
        ring
    intro n
    by_cases hn : 0 ≤ n
    · obtain ⟨z, hz⟩ := hnat n.toNat
      refine ⟨z, ?_⟩
      have e : ((n.toNat : ℕ) : ℚ) = (n : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hn
      rw [e] at hz
      exact hz
    · obtain ⟨z, hz⟩ := key (-n).toNat
      refine ⟨z, ?_⟩
      have e : (-(((-n).toNat : ℚ))) = (n : ℚ) := by
        have h1 : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
        have h2 : (((-n).toNat : ℚ)) = ((-n : ℤ) : ℚ) := by exact_mod_cast h1
        rw [h2]
        push_cast
        ring
      rw [← e]
      exact hz

/-- A rational polynomial taking integer values at all sufficiently large natural
numbers takes integer values at every integer. -/
private theorem polynomial_eval_intCast_exists_of_eventual (p : Polynomial ℚ) (N : ℕ)
    (h : ∀ m : ℕ, N ≤ m → ∃ z : ℤ, p.eval (m : ℚ) = (z : ℚ)) (n : ℤ) :
    ∃ z : ℤ, p.eval (n : ℚ) = (z : ℚ) := by
  set q := p.comp (Polynomial.X + Polynomial.C (N : ℚ)) with hq
  have hqnat : ∀ m : ℕ, ∃ z : ℤ, q.eval (m : ℚ) = (z : ℚ) := by
    intro m
    obtain ⟨z, hz⟩ := h (m + N) (by omega)
    refine ⟨z, ?_⟩
    rw [hq]
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    push_cast at hz ⊢
    exact hz
  obtain ⟨z, hz⟩ :=
    polynomial_eval_intCast_exists_of_natDegree_le q.natDegree q le_rfl hqnat (n - (N : ℤ))
  refine ⟨z, ?_⟩
  rw [hq] at hz
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    at hz
  have e : ((n - (N : ℤ) : ℤ) : ℚ) + (N : ℚ) = (n : ℚ) := by push_cast; ring
  rw [e] at hz
  exact hz

/-- On a scheme with no points, there is only one ideal sheaf data. -/
private theorem subsingleton_idealSheafData_of_isEmpty {X : Scheme.{u}} [IsEmpty X] :
    Subsingleton X.IdealSheafData := by
  refine ⟨fun I J => ?_⟩
  apply Scheme.IdealSheafData.ext
  funext U
  have hU : U.val = ⊥ := by
    ext x
    exact (IsEmpty.false x).elim
  have hsub : Subsingleton Γ(X, U.val) := by
    rw [hU]
    infer_instance
  apply Ideal.ext
  intro x
  have hx : x = 0 := Subsingleton.elim x 0
  simp [hx]

/-- A morphism from a scheme with no points is flat. -/
private theorem flat_of_isEmpty_source {X Y : Scheme.{u}} [IsEmpty X] (f : X ⟶ Y) :
    Flat f := by
  rw [AlgebraicGeometry.Flat.iff_flat_stalkMap]
  intro x
  exact (IsEmpty.false x).elim

/-- A ring homomorphism into a subsingleton ring is of finite presentation. -/
private theorem ringHomFinitePresentation_of_subsingleton {A B : Type u} [CommRing A]
    [CommRing B] [Subsingleton B] (φ : A →+* B) : φ.FinitePresentation := by
  apply RingHom.FinitePresentation.of_surjective φ
  · intro b
    exact ⟨0, Subsingleton.elim _ _⟩
  · have hker : RingHom.ker φ = ⊤ := by
      ext a
      simp [RingHom.mem_ker, Subsingleton.elim (φ a) 0]
    rw [hker]
    exact ⟨{1}, by simp⟩

/-- A morphism from a scheme with no points is locally of finite presentation. -/
private theorem locallyOfFinitePresentation_of_isEmpty_source {X Y : Scheme.{u}} [IsEmpty X]
    (f : X ⟶ Y) : LocallyOfFinitePresentation f := by
  constructor
  intro U _ V _ _
  have hV : V = ⊥ := by
    ext x
    exact (IsEmpty.false x).elim
  subst hV
  haveI : Subsingleton Γ(X, (⊥ : X.Opens)) := inferInstance
  exact ringHomFinitePresentation_of_subsingleton _

/-- When the diagonal specialization of `poly` takes a non-integer value at some
integer, the bihomogeneous Hilbert functor is empty on every nonempty test scheme,
hence representable by the empty scheme over `S`. -/
private theorem isRepresentable_of_diagPolynomial_not_numerical {S : Scheme.{u}} (W : Scheme.{u})
    (w : W ⟶ S) [IsGrothendieckProjective w] [LocallyOfFinitePresentation w]
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf W)
    (hA : HodgeAtoms.IsSheafRelativelyAmple w
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂))
    (poly : MvPolynomial (Fin 2) ℚ)
    (hm : ∃ n : ℤ, ∀ z : ℤ, (diagPolynomial poly).eval (n : ℚ) ≠ (z : ℚ)) :
    (∀ (T : Over S), Nonempty T.left →
      IsEmpty ((bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor.obj
        (Opposite.op T))) ∧
    Nonempty ((bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor.RepresentableBy
      (Over.mk (AlgebraicGeometry.Scheme.emptyTo S))) := by
  obtain ⟨n₀, hn₀⟩ := hm
  have hempty_of_nonempty : ∀ (T : Over S), Nonempty T.left →
      IsEmpty ((bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor.obj
        (Opposite.op T)) := by
    intro T hT
    refine ⟨fun I => ?_⟩
    obtain ⟨x⟩ := hT
    obtain ⟨I, hI⟩ := I
    obtain ⟨_, _, hfiber⟩ := hI
    set s : Spec (.of (AlgebraicClosure (T.left.residueField x))) ⟶ T.left :=
      Spec.map (CommRingCat.ofHom (algebraMap (T.left.residueField x)
        (AlgebraicClosure (T.left.residueField x)))) ≫
        T.left.fromSpecResidueField x with hs
    obtain ⟨hproj, hpoly⟩ := hfiber (AlgebraicClosure (T.left.residueField x)) s
    obtain ⟨N, hN⟩ := @hasBihomogeneousHilbertPolynomial_diagonal_euler
      (AlgebraicClosure (T.left.residueField x)) _
      (Limits.pullback w (s ≫ T.hom) : Scheme.{u})
      ⟨Limits.pullback.snd w (s ≫ T.hom)⟩ hproj _ _ _ _ hpoly
    have hev : ∀ m : ℕ, N ≤ m → ∃ z : ℤ, (diagPolynomial poly).eval (m : ℚ) = (z : ℚ) := by
      intro m hm
      obtain ⟨n, _, _, heval⟩ := hN m hm
      exact ⟨_, (diagPolynomial_eval poly (m : ℚ)).trans heval⟩
    obtain ⟨z, hz⟩ := polynomial_eval_intCast_exists_of_eventual (diagPolynomial poly) N hev n₀
    exact hn₀ z hz
  have hFsub : ∀ T : Over S, Subsingleton
      ((bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor.obj (Opposite.op T)) := by
    intro T
    by_cases hT : Nonempty T.left
    · haveI := hempty_of_nonempty T hT
      infer_instance
    · haveI : IsEmpty T.left := not_nonempty_iff.mp hT
      haveI : IsEmpty (Limits.pullback T.hom w : Scheme.{u}) :=
        ⟨fun x => IsEmpty.false (Limits.pullback.fst T.hom w x)⟩
      haveI := subsingleton_idealSheafData_of_isEmpty
        (X := (Limits.pullback T.hom w : Scheme.{u}))
      refine ⟨fun a b => Subtype.ext
        (@Subsingleton.elim _ (subsingleton_idealSheafData_of_isEmpty
          (X := (Limits.pullback T.hom w : Scheme.{u}))) a.1 b.1)⟩
  have hhomsub : ∀ T : Over S, Subsingleton (T ⟶ Over.mk (AlgebraicGeometry.Scheme.emptyTo S)) := by
    intro T
    refine ⟨fun a b => ?_⟩
    haveI : IsEmpty (Over.mk (AlgebraicGeometry.Scheme.emptyTo S)).left :=
      inferInstanceAs (IsEmpty ↥(∅ : Scheme.{u}))
    haveI : IsEmpty T.left := ⟨fun t => isEmptyElim (a.left t)⟩
    obtain ⟨al, aw, aw'⟩ := a
    obtain ⟨bl, bw, bw'⟩ := b
    have hll : al = bl := AlgebraicGeometry.isInitialOfIsEmpty.hom_ext _ _
    subst hll
    have hrr : aw = bw := Subsingleton.elim _ _
    subst hrr
    rfl
  refine ⟨hempty_of_nonempty, ⟨?_⟩⟩
  refine { homEquiv := ?_, homEquiv_comp := ?_ }
  · intro T
    refine @equivOfSubsingletonOfSubsingleton _ _ (hhomsub T) (hFsub T) (fun f => ?_) (fun I => ?_)
    · haveI : IsEmpty (Over.mk (AlgebraicGeometry.Scheme.emptyTo S)).left :=
        inferInstanceAs (IsEmpty ↥(∅ : Scheme.{u}))
      haveI : IsEmpty T.left := ⟨fun t => isEmptyElim (f.left t)⟩
      haveI : IsEmpty ((⊤ : (Limits.pullback T.hom w : Scheme.{u}).IdealSheafData).subscheme) :=
        ⟨fun x => IsEmpty.false
          (Limits.pullback.fst T.hom w
            ((⊤ : (Limits.pullback T.hom w : Scheme.{u}).IdealSheafData).subschemeι x))⟩
      refine ⟨⊤, ?_, ?_, ?_⟩
      · exact flat_of_isEmpty_source _
      · exact locallyOfFinitePresentation_of_isEmpty_source _
      · intro K _ _ s
        exact (IsEmpty.false (s (⟨⊥, inferInstance⟩ : Spec (.of K)))).elim
    · obtain ⟨I, hI⟩ := I
      haveI : IsEmpty T.left := by
        by_contra hne
        have hne' : Nonempty T.left := not_isEmpty_iff.mp hne
        exact (hempty_of_nonempty T hne').false ⟨I, hI⟩
      exact Over.homMk (AlgebraicGeometry.isInitialOfIsEmpty.to _)
        (AlgebraicGeometry.isInitialOfIsEmpty.hom_ext _ _)
  · intro X X' f g
    haveI := hFsub X
    exact Subsingleton.elim _ _

open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)

private theorem stacksIsAmple_of_tauCetiIsAmple' {X : Scheme.{u}} (L : InvertibleSheaf X)
    [Stacks.Ample.IsInvertibleModule X L.obj]
    (hL : (LineBundleClass.mk L).IsAmple) : Stacks.Ample.IsAmple X L.obj := by
  have hTauInv : ∀ (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M],
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M := by
    intro M _
    have hloc : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
        Nonempty (M.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V)) :=
      fun x => Stacks.InvertibleRankOneScheme.exists_mem_isoUnit_over X M x
    choose V hxV he using hloc
    let τ : TauCeti.SheafOfModules.LocalTrivializations.{u, u, u} M :=
      TauCeti.AlgebraicGeometry.SheafOfModules.LocalTrivializations.ofForallMem X V hxV
        (fun x => (Classical.choice (he x)).symm)
    exact τ.isInvertible
  have hPowClass : ∀ n : ℕ,
      ∃ (hK : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
          (Stacks.Ample.tensorPowModule X L.obj (n : ℤ))),
        LineBundleClass.mk ⟨Stacks.Ample.tensorPowModule X L.obj (n : ℤ), hK⟩ =
          (LineBundleClass.mk L) ^ n := by
    intro n
    induction n with
    | zero =>
      have h0 : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
          (Stacks.Ample.tensorPowModule X L.obj 0) := hTauInv _
      refine ⟨h0, ?_⟩
      rw [pow_zero]
      exact (TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_one_iff).mpr
        ⟨Stacks.Ample.tensorPowModuleZeroIso X L.obj⟩
    | succ k ih =>
      obtain ⟨hk, hk_eq⟩ := ih
      have hs : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
          (Stacks.Ample.tensorPowModule X L.obj ((k + 1 : ℕ) : ℤ)) := hTauInv _
      refine ⟨hs, ?_⟩
      let e1 : TauCeti.SheafOfModules.tensorProduct X.sheaf
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ)) L.obj ≅
          TauCeti.SheafOfModules.tensorProduct X.sheaf
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ))
            (Stacks.Ample.tensorPowModule X L.obj 1) :=
        TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf
          (Stacks.Ample.tensorPowModuleOneIso X L.obj).symm
      let e2 : TauCeti.SheafOfModules.tensorProduct X.sheaf
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ))
            (Stacks.Ample.tensorPowModule X L.obj 1) ≅
          Stacks.Ample.tensorPowModule X L.obj ((k : ℤ) + 1) := by
        letI := Stacks.SheafInternalHom.schemeMonoidalCategory X
        let e1' : (Stacks.Ample.tensorPowModule X L.obj (k : ℤ) ⊗
            Stacks.Ample.tensorPowModule X L.obj 1) ≅
            ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
              Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
                (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X)⟩).obj
              (Stacks.Ample.tensorPowModule X L.obj (k : ℤ))).obj
              (Stacks.Ample.tensorPowModule X L.obj 1) :=
          (Stacks.SheafInternalHom.tensorLeftIso X.presheaf
            (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) _).app _
        let e2' : ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
              Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
                (forget₂ CommRingCat RingCat)
                (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X)⟩).obj
              (Stacks.Ample.tensorPowModule X L.obj (k : ℤ))).obj
              (Stacks.Ample.tensorPowModule X L.obj 1) ≅
            (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
              ((Stacks.Ample.tensorPowModule X L.obj (k : ℤ)).val ⊗
                (Stacks.Ample.tensorPowModule X L.obj 1).val) :=
          eqToIso (by
            change (Stacks.SheafOfModules.Tensor.sheafification _).obj
              (Stacks.PresheafOfModules.tensorObj _ _) = _
            rw [Stacks.SheafOfModules.Tensor.sheafification_def]
            rfl)
        exact (e1' ≪≫ e2' ≪≫
          (TauCeti.SheafOfModules.tensorProductIso X.sheaf _ _).symm).symm ≪≫
          (Stacks.SheafInternalHom.tensorLeftIso X.presheaf
            (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) _).app _ ≪≫
          Stacks.Ample.tensorPowModuleAddIso X L.obj (k : ℤ) 1
      let e3 : Stacks.Ample.tensorPowModule X L.obj ((k : ℤ) + 1) ≅
          Stacks.Ample.tensorPowModule X L.obj ((k + 1 : ℕ) : ℤ) :=
        eqToIso (by congr 1)
      let eTau : (InvertibleSheaf.tensorProduct
            ⟨Stacks.Ample.tensorPowModule X L.obj (k : ℤ), hk⟩ L).obj ≅
          TauCeti.SheafOfModules.tensorProduct X.sheaf
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ)) L.obj :=
        InvertibleSheaf.tensorProductObjIso
            ⟨Stacks.Ample.tensorPowModule X L.obj (k : ℤ), hk⟩ L ≪≫
          SheafOfModules.tensorUnderlyingIso
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ)) L.obj ≪≫
          (TauCeti.SheafOfModules.tensorProductIso X.sheaf
            (Stacks.Ample.tensorPowModule X L.obj (k : ℤ)) L.obj).symm
      rw [pow_succ, ← hk_eq, ← TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorProduct]
      exact ((TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff).mpr
        ⟨eTau ≪≫ e1 ≪≫ e2 ≪≫ e3⟩).symm
  refine (Stacks.Ample.isAmple_iff X L.obj).mpr ⟨hL.compactSpace, fun x => ?_⟩
  obtain ⟨n, hn, hforall⟩ := hL.exists_pos_forall_mk_eq x
  obtain ⟨s, hx, haff⟩ := hforall (L.objTensorPow n)
    (TauCeti.AlgebraicGeometry.LineBundleClass.mk_objTensorPow L n)
  obtain ⟨hK, hKeq⟩ := hPowClass n
  haveI : Stacks.Ample.IsInvertibleModule X (L.objTensorPow n).obj :=
    HodgeAtoms.BlowupCoefficientRings.invertibleSheafStacksIsInvertible _
  obtain ⟨ep⟩ := (TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff).mp
    (show LineBundleClass.mk (L.objTensorPow n) =
      LineBundleClass.mk ⟨Stacks.Ample.tensorPowModule X L.obj (n : ℤ), hK⟩ by
      rw [TauCeti.AlgebraicGeometry.LineBundleClass.mk_objTensorPow, hKeq])
  refine ⟨n, hn, ep.hom.app ⊤ s, (L.objTensorPow n).obj.nonvanishingLocus s, ?_, hx, haff⟩
  rw [Stacks.Ample.nonvanishingLocus_congr ep s]
  obtain ⟨h', hlocus⟩ :=
    HodgeAtoms.stacksInvertible_exists_tauCetiInvertible_and_nonvanishingLocus_eq
      X (L.objTensorPow n).obj
  rw [← hlocus s]

/-- Near every point of the base there is an affine open over which the tensor product of
the two invertible sheaves is ample in the Stacks sense. -/
private theorem exists_isAmple_opens {S : Scheme.{u}} (W : Scheme.{u}) (w : W ⟶ S)
    [IsGrothendieckProjective w] [LocallyOfFinitePresentation w]
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf W)
    (hA : HodgeAtoms.IsSheafRelativelyAmple w
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂)) (s : S) :
    ∃ (V : S.Opens) (_ : IsAffineOpen V), s ∈ V ∧
      Stacks.Ample.IsAmple (w ⁻¹ᵁ V).toScheme
        (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂)).obj) := by
  obtain ⟨_hqc, hlocal⟩ := (HodgeAtoms.isSheafRelativelyAmple_iff w
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂)).mp hA
  obtain ⟨V, hsV, m, hm, F, hF, j, hj, hcomm, ⟨e⟩⟩ := hlocal s
  set Λ := TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂ with hΛdef
  set Λ' := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj Λ with hΛ'def
  set A := ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra (V : Scheme.{u})).obj F).obj with hAdef
  have hgen : CategoryTheory.CommMon.IsGeneratedInDegreeOne A :=
    TauCeti.AlgebraicGeometry.isGeneratedInDegreeOne_gradedSymmetricAlgebra F
  haveI : F.obj.IsFinitePresentation := hF.2
  haveI : (A.X 1).IsFiniteType := by
    rw [TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X]
    obtain ⟨σ, hσ⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData F.obj
    refine ⟨⟨σ.I, σ.X, σ.coversTop, fun i =>
      SheafOfModules.GeneratingSections.equivOfIso
        ((SheafOfModules.overFunctor _ (σ.X i)).mapIso
          ((SheafOfModules.symmetricPowerOneIso (V : Scheme.{u}).sheaf).app F.obj)).symm
        (σ.generators i)⟩, ⟨fun i => ?_⟩⟩
    haveI := SheafOfModules.LocalGeneratorsData.IsFiniteType.isFiniteType (p := σ) i
    infer_instance
  have hO1 : (TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ⟨A.relativeProjTwistingSheaf 1,
          A.isInvertible_relativeProjTwistingSheaf hgen 1⟩).IsRelativelyAmple
        A.relativeProjToBase :=
    (A.isRelativelyAmple_relativeProjTwistingSheaf_iff hgen one_pos).mpr (by
      haveI := A.isProper_relativeProjToBase_of_isGeneratedInDegreeOne hgen
      infer_instance)
  haveI : AlgebraicGeometry.IsProper w :=
    AlgebraicGeometry.IsGrothendieckProjective.isProper w
  haveI : AlgebraicGeometry.IsProper (morphismRestrict w V) := inferInstance
  haveI : AlgebraicGeometry.IsProper j := by
    haveI : AlgebraicGeometry.IsProper (j ≫ A.relativeProjToBase) := by
      rw [hcomm]; infer_instance
    exact AlgebraicGeometry.IsProper.of_comp j A.relativeProjToBase
  haveI : AlgebraicGeometry.IsImmersion j := hj
  have hjclosed : AlgebraicGeometry.IsClosedImmersion j :=
    Stacks.AlgebraicGeometry.isClosedImmersion_of_isImmersion_of_isProper j
  haveI : AlgebraicGeometry.IsAffineHom j := inferInstance
  have hclass : (TauCeti.AlgebraicGeometry.LineBundleClass.mk Λ') ^ m =
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback j
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ⟨A.relativeProjTwistingSheaf 1,
            A.isInvertible_relativeProjTwistingSheaf hgen 1⟩) := by
    rw [← TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
    exact (TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff).mpr ⟨e⟩
  have hΛ'pow : ((TauCeti.AlgebraicGeometry.LineBundleClass.mk Λ') ^ m).IsRelativelyAmple
      (morphismRestrict w V) := by
    rw [hclass, ← hcomm]
    exact hO1.pullback j
  have hΛ' : (TauCeti.AlgebraicGeometry.LineBundleClass.mk Λ').IsRelativelyAmple
      (morphismRestrict w V) :=
    TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.of_pow hm hΛ'pow
  obtain ⟨V₀ᵥ, hV₀ᵥaff, hsV₀ᵥ, -⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset
      (U := (⊤ : (V : Scheme.{u}).Opens)) (x := (⟨s, hsV⟩ : (V : Scheme.{u})))
      (TopologicalSpace.Opens.mem_top _)
  refine ⟨V.ι ''ᵁ V₀ᵥ, hV₀ᵥaff.image_of_isOpenImmersion V.ι, ?_, ?_⟩
  · exact ⟨⟨s, hsV⟩, hsV₀ᵥ, rfl⟩
  · set Λ₀ := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (w ⁻¹ᵁ (V.ι ''ᵁ V₀ᵥ)).ι).obj Λ with hΛ₀def
    haveI : Stacks.Ample.IsInvertibleModule (w ⁻¹ᵁ (V.ι ''ᵁ V₀ᵥ)).toScheme Λ₀.obj :=
      HodgeAtoms.BlowupCoefficientRings.invertibleSheafStacksIsInvertible Λ₀
    apply stacksIsAmple_of_tauCetiIsAmple' Λ₀
    have hrange : Set.range (((morphismRestrict w V) ⁻¹ᵁ V₀ᵥ).ι ≫ (w ⁻¹ᵁ V).ι) =
        Set.range (w ⁻¹ᵁ (V.ι ''ᵁ V₀ᵥ)).ι := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        rw [Scheme.Opens.range_ι]
        show w ((w ⁻¹ᵁ V).ι (((morphismRestrict w V) ⁻¹ᵁ V₀ᵥ).ι y)) ∈ V.ι ''ᵁ V₀ᵥ
        have hpt : w ((w ⁻¹ᵁ V).ι (((morphismRestrict w V) ⁻¹ᵁ V₀ᵥ).ι y)) =
            V.ι (morphismRestrict w V (((morphismRestrict w V) ⁻¹ᵁ V₀ᵥ).ι y)) := by
          rw [← AlgebraicGeometry.Scheme.Hom.comp_apply, ← morphismRestrict_ι,
            AlgebraicGeometry.Scheme.Hom.comp_apply]
        rw [hpt]
        exact ⟨_, y.2, rfl⟩
      · intro hx
        rw [Scheme.Opens.range_ι] at hx
        have hx' : w x ∈ V.ι ''ᵁ V₀ᵥ := hx
        obtain ⟨y, hy, hyx⟩ := hx'
        have hxV : x ∈ w ⁻¹ᵁ V := by
          have h2 : w x ∈ V := by
            rw [← hyx]
            exact y.2
          exact h2
        refine ⟨⟨(⟨x, hxV⟩ : (w ⁻¹ᵁ V).toScheme), ?_⟩, rfl⟩
        show morphismRestrict w V (⟨x, hxV⟩ : (w ⁻¹ᵁ V).toScheme) ∈ V₀ᵥ
        have h2 : V.ι (morphismRestrict w V (⟨x, hxV⟩ : (w ⁻¹ᵁ V).toScheme)) = V.ι y := by
          have hpt : ((w ⁻¹ᵁ V).ι ≫ w) (⟨x, hxV⟩ : (w ⁻¹ᵁ V).toScheme) =
              (morphismRestrict w V ≫ V.ι) (⟨x, hxV⟩ : (w ⁻¹ᵁ V).toScheme) := by
            rw [morphismRestrict_ι]
          exact hpt.symm.trans hyx.symm
        have h3 : morphismRestrict w V (⟨x, hxV⟩ : (w ⁻¹ᵁ V).toScheme) = y :=
          Subtype.ext h2
        rw [h3]
        exact hy
    let e₀ := IsOpenImmersion.isoOfRangeEq
      (((morphismRestrict w V) ⁻¹ᵁ V₀ᵥ).ι ≫ (w ⁻¹ᵁ V).ι) (w ⁻¹ᵁ (V.ι ''ᵁ V₀ᵥ)).ι hrange
    have hample1 : (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
        ((morphismRestrict w V) ⁻¹ᵁ V₀ᵥ).ι
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk Λ')).IsAmple :=
      hΛ'.isAmple_pullback V₀ᵥ hV₀ᵥaff
    have hfac : e₀.hom ≫ (w ⁻¹ᵁ (V.ι ''ᵁ V₀ᵥ)).ι =
        ((morphismRestrict w V) ⁻¹ᵁ V₀ᵥ).ι ≫ (w ⁻¹ᵁ V).ι :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange
    have hmkΛ₀ : TauCeti.AlgebraicGeometry.LineBundleClass.mk Λ₀ =
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback e₀.inv
          (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
            ((morphismRestrict w V) ⁻¹ᵁ V₀ᵥ).ι
            (TauCeti.AlgebraicGeometry.LineBundleClass.mk Λ')) := by
      calc TauCeti.AlgebraicGeometry.LineBundleClass.mk Λ₀ =
            TauCeti.AlgebraicGeometry.LineBundleClass.pullback
              (w ⁻¹ᵁ (V.ι ''ᵁ V₀ᵥ)).ι
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk Λ) := by
            rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
        _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback
              (e₀.inv ≫ (((morphismRestrict w V) ⁻¹ᵁ V₀ᵥ).ι ≫ (w ⁻¹ᵁ V).ι))
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk Λ) := by
            rw [← hfac, CategoryTheory.Iso.inv_hom_id_assoc]
        _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback e₀.inv
              (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
                (((morphismRestrict w V) ⁻¹ᵁ V₀ᵥ).ι ≫ (w ⁻¹ᵁ V).ι)
                (TauCeti.AlgebraicGeometry.LineBundleClass.mk Λ)) :=
            (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp _ _ _).symm
        _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback e₀.inv
              (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
                ((morphismRestrict w V) ⁻¹ᵁ V₀ᵥ).ι
                (TauCeti.AlgebraicGeometry.LineBundleClass.mk Λ')) := by
            congr 1
            rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp,
              TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
    rw [hmkΛ₀]
    exact (TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_pullback_iff_of_isIso
      e₀.inv _).mpr hample1

/-- An ample invertible sheaf on a proper scheme over a base admits a closed immersion
into a relative projective space pulling `𝒪(1)` back to a positive tensor power. -/
private theorem exists_closedImmersion_projectiveSpaceOver_of_isAmple' {V Wv : Scheme.{u}}
    (wv : Wv ⟶ V) [IsProper wv]
    (Λv : TauCeti.AlgebraicGeometry.InvertibleSheaf Wv)
    (hΛ : Stacks.Ample.IsAmple Wv Λv.obj) :
    ∃ (n d : ℕ), 0 < d ∧ ∃ (i : Wv ⟶ Stacks.AlgebraicGeometry.projectiveSpaceOver n V),
      IsClosedImmersion i ∧ i ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n V ↘ V) = wv ∧
      Nonempty ((TauCeti.tensorPow Λv d).obj ≅
        (Scheme.Modules.pullback i).obj
          (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n V)) := by
  haveI : Stacks.Ample.IsInvertibleModule Wv Λv.obj :=
    HodgeAtoms.BlowupCoefficientRings.invertibleSheafStacksIsInvertible Λv
  obtain ⟨d₀, hd₀, h⟩ :=
    Stacks.AlgebraicGeometry.RelativeSerreVanishing.exists_isClosedImmersion_projectiveSpaceOver_of_isAmple
      wv Λv.obj hΛ
  obtain ⟨n, i, hi, hcomm, ⟨e⟩⟩ := h d₀ le_rfl
  refine ⟨n, d₀, hd₀, i, hi, hcomm, ?_⟩
  obtain ⟨hK, hKeq⟩ := HodgeAtoms.tensorPowModule_mk_eq_pow Wv Λv d₀
  obtain ⟨f⟩ := (TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff).mp
    (show LineBundleClass.mk
        (⟨Stacks.Ample.tensorPowModule Wv Λv.obj (d₀ : ℤ), hK⟩ :
          TauCeti.AlgebraicGeometry.InvertibleSheaf Wv) =
      LineBundleClass.mk (TauCeti.tensorPow Λv d₀) by
      rw [hKeq, TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow])
  exact ⟨f.symm ≪≫ e⟩

private theorem projHilbertRepresentableBy (V : Scheme.{u}) (n : ℕ) (Q : Polynomial ℚ) :
    ∃ H : Over V, Nonempty (((Over.forget V).op ⋙
      Stacks.AlgebraicGeometry.ProjectiveQuot.hilbertFunctor n 1 Q).RepresentableBy H) := by
  obtain ⟨X, _, ⟨e⟩⟩ :=
    Stacks.AlgebraicGeometry.ProjectiveQuot.exists_isProper_iso_hilbertFunctor n 1 le_rfl Q
  refine ⟨Over.mk (Limits.pullback.snd (Limits.terminal.from X) (Limits.terminal.from V)), ⟨?_⟩⟩
  refine { homEquiv := ?_, homEquiv_comp := ?_ }
  · intro T
    refine ⟨fun g => (e.app (Opposite.op T.left)).inv
        (ULift.up (g.left ≫ Limits.pullback.fst (Limits.terminal.from X) (Limits.terminal.from V))),
      fun K => Over.homMk
        (Limits.pullback.lift ((e.hom.app (Opposite.op T.left)) K).down T.hom
          (Limits.terminal.hom_ext _ _)) (Limits.pullback.lift_snd _ _ _), fun g => ?_, fun K => ?_⟩
    · ext
      show Limits.pullback.lift ((e.hom.app (Opposite.op T.left))
          ((e.app (Opposite.op T.left)).inv
            (ULift.up (g.left ≫ Limits.pullback.fst (Limits.terminal.from X) (Limits.terminal.from V))))).down
          T.hom (Limits.terminal.hom_ext _ _) = g.left
      have h1 : (e.hom.app (Opposite.op T.left))
          ((e.app (Opposite.op T.left)).inv
            (ULift.up (g.left ≫ Limits.pullback.fst (Limits.terminal.from X) (Limits.terminal.from V)))) =
          ULift.up (g.left ≫ Limits.pullback.fst (Limits.terminal.from X) (Limits.terminal.from V)) :=
        (e.app (Opposite.op T.left)).inv_hom_id_apply _
      rw [h1]
      simp only [ULift.down_up]
      apply Limits.pullback.hom_ext
      · rw [Limits.pullback.lift_fst]
      · rw [Limits.pullback.lift_snd]
        exact g.w.symm
    · have h1 : (e.app (Opposite.op T.left)).inv
          (ULift.up ((Limits.pullback.lift ((e.hom.app (Opposite.op T.left)) K).down T.hom
            (Limits.terminal.hom_ext _ _)) ≫
              Limits.pullback.fst (Limits.terminal.from X) (Limits.terminal.from V))) = K := by
        rw [Limits.pullback.lift_fst]
        simp only [ULift.up_down]
        exact (e.app (Opposite.op T.left)).hom_inv_id_apply K
      exact h1
  · intro T T' f g
    apply (e.app (Opposite.op T.left)).toEquiv.injective
    have hnat := NatTrans.naturality_apply e.hom
      (show Opposite.op T'.left ⟶ Opposite.op T.left from Opposite.op f.left)
      ((e.app (Opposite.op T'.left)).inv
        (ULift.up (g.left ≫ Limits.pullback.fst (Limits.terminal.from X) (Limits.terminal.from V))))
    simp only [Functor.comp_obj, Functor.comp_map] at hnat
    calc (e.app (Opposite.op T.left)).toEquiv
          ((e.app (Opposite.op T.left)).inv
            (ULift.up ((f ≫ g).left ≫ Limits.pullback.fst (Limits.terminal.from X) (Limits.terminal.from V))))
        = ULift.up ((f ≫ g).left ≫ Limits.pullback.fst (Limits.terminal.from X) (Limits.terminal.from V)) :=
          (e.app (Opposite.op T.left)).inv_hom_id_apply _
      _ = (yoneda.obj X ⋙ uliftFunctor.{u + 1, u}).map
            (show Opposite.op T'.left ⟶ Opposite.op T.left from Opposite.op f.left)
            (ULift.up (g.left ≫ Limits.pullback.fst (Limits.terminal.from X) (Limits.terminal.from V))) := rfl
      _ = (yoneda.obj X ⋙ uliftFunctor.{u + 1, u}).map
            (show Opposite.op T'.left ⟶ Opposite.op T.left from Opposite.op f.left)
            ((e.hom.app (Opposite.op T'.left))
              ((e.app (Opposite.op T'.left)).inv
                (ULift.up (g.left ≫ Limits.pullback.fst (Limits.terminal.from X) (Limits.terminal.from V))))) := by
          congr 1
          exact ((e.app (Opposite.op T'.left)).inv_hom_id_apply _).symm
      _ = (e.app (Opposite.op T.left)).toEquiv
            (((Over.forget V).op ⋙
              Stacks.AlgebraicGeometry.ProjectiveQuot.hilbertFunctor n 1 Q).map f.op
              ((e.app (Opposite.op T'.left)).inv
                (ULift.up (g.left ≫ Limits.pullback.fst (Limits.terminal.from X) (Limits.terminal.from V))))) :=
          hnat.symm

/-- There is a scheme proper over `S` representing the bihomogeneous Hilbert functor. -/
theorem bihomogeneousHilbert_exists_isProper_representableBy {S : Scheme.{u}} (W : Scheme.{u})
    (w : W ⟶ S) [IsGrothendieckProjective w] [LocallyOfFinitePresentation w]
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf W)
    (hA : HodgeAtoms.IsSheafRelativelyAmple w
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂))
    (poly : MvPolynomial (Fin 2) ℚ) :
    ∃ H : Over S, IsProper H.hom ∧
      Nonempty ((bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor.RepresentableBy H) := by
  refine exists_isProper_representableBy_of_local_embedding W w L₁ L₂ poly ?_
  intro s
  obtain ⟨V, -, hsV, hamp⟩ := exists_isAmple_opens W w L₁ L₂ hA s
  haveI : IsProper w := AlgebraicGeometry.IsGrothendieckProjective.isProper w
  haveI : IsProper (w ∣_ V) := inferInstance
  obtain ⟨n, d, -, i, hi, hcomm, ⟨e⟩⟩ :=
    exists_closedImmersion_projectiveSpaceOver_of_isAmple' (w ∣_ V)
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂)) hamp
  refine ⟨V, hsV, n, d, i, hi, hcomm, ?_⟩
  exact ⟨(ObjectProperty.ι _).mapIso (TauCeti.tensorPowMapIso
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackTensorProductIso
      (w ⁻¹ᵁ V).ι L₁ L₂).symm d) ≪≫ e⟩

/-- For a projective, locally finitely presented morphism, flat locally finitely presented closed subschemes with fixed geometric fiber bihomogeneous Hilbert polynomial form a representable functor when the tensor product of the two invertible sheaves is relatively ample. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable"]
theorem bihomogeneousHilbertRepresentable {S : Scheme.{u}} (W : Scheme.{u}) (w : W ⟶ S)
    [IsGrothendieckProjective w] [LocallyOfFinitePresentation w]
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf W)
    (hA : HodgeAtoms.IsSheafRelativelyAmple w
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂))
    (poly : MvPolynomial (Fin 2) ℚ) :
    (bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor.IsRepresentable := by
  by_cases hnum : ∀ n : ℤ, ∃ z : ℤ, (diagPolynomial poly).eval (n : ℚ) = (z : ℚ)
  · obtain ⟨H, -, ⟨r⟩⟩ :=
      bihomogeneousHilbert_exists_isProper_representableBy W w L₁ L₂ hA poly
    exact r.isRepresentable
  · push_neg at hnum
    obtain ⟨_, ⟨hrep⟩⟩ := isRepresentable_of_diagPolynomial_not_numerical W w L₁ L₂ hA poly hnum
    exact hrep.isRepresentable


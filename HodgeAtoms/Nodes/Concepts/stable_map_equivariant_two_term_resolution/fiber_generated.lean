module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.«def».concept.very_ample_line_bundle
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.TensorProduct
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_point_finite
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_h1_finite
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_acyclic_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_pushforward_constant_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pol_hilbert_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.stable_map_polarization_euler_degree_tensor_add

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- A very ample line bundle is globally generated. -/
theorem isGloballyGenerated_of_isVeryAmple {K : Type} [Field K] {X : Scheme.{0}}
    [X.Over (Spec (.of K))] {L : InvertibleSheaf X} (hL : IsVeryAmple K X L) :
    L.IsGloballyGenerated := by
  obtain ⟨r, s, j, -, -, hchart⟩ := hL
  refine InvertibleSheaf.isGloballyGenerated_iff.mpr fun y => ?_
  have htop : (⨆ i, Proj.basicOpen _ (MvPolynomial.X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top _ MvPolynomial.X
      (MvPolynomial.irrelevant_eq_span_X (Fin (r + 1)) K).le
  have hmem : j y ∈ ⨆ i, Proj.basicOpen _ (MvPolynomial.X i) := by
    rw [htop]
    exact TopologicalSpace.Opens.mem_top _
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp hmem
  obtain ⟨t, ht, -⟩ := hchart a
  have h := Scheme.Modules.nonvanishingLocus_map (M := L.obj) (U := ⊤)
    ((j ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X a)).leTop) (s a)
  rw [ht, Scheme.Modules.nonvanishingLocus_trivializationGenerator] at h
  exact ⟨s a, inf_eq_left.mp h.symm ((Scheme.Hom.mem_preimage j).mpr ha)⟩

/-- A globally generated line bundle on a geometric fibre of a prestable family has nonnegative
degree on the normalization of every component. -/
theorem eulerDegree_component_nonneg_of_isGloballyGenerated {C S : Scheme.{0}} (π : C ⟶ S)
    [PrestableFamily π] {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
    (L : InvertibleSheaf (pullback π s)) (hL : L.IsGloballyGenerated)
    (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)) :
    let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
    0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj L) := by
  intro g ν
  let : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
  have : IsFinite ν := HodgeAtoms.isFinite_fromNormalization_fromSpecResidueField K
    (pullback.snd π s) hv.1.genericPoint
  have : IsProper (g.normalization ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (ν ≫ pullback.snd π s))
  have : RelativeDimensionLE 0 ν := inferInstance
  have : RelativeDimensionLE 1 (pullback.snd π s) := inferInstance
  have : RelativeDimensionLE 1 (g.normalization ↘ Spec (.of K)) :=
    RelativeDimensionLE.comp (d := 0) (e := 1) ν (pullback.snd π s)
  have : FiniteDimensional K (Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial g.normalization).obj 1) :=
    HodgeAtoms.finiteDimensional_cohomology_one_normalization_fromSpecResidueField K
      (pullback.snd π s) hv.1.genericPoint
  have : FiniteDimensional K (Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial g.normalization).obj 0) :=
    HodgeAtoms.finiteDimensional_cohomology_of_isProper K _ _ 0
  obtain ⟨a, ha⟩ := (InvertibleSheaf.isGloballyGenerated_iff.mp (hL.pullback ν))
    (genericPoint g.normalization)
  refine InvertibleSheaf.eulerDegree_nonneg_of_ne_zero K _ a ?_
  intro h0
  rw [h0] at ha
  simp at ha

/-- On every geometric fibre of a pointed prestable family the line bundle is globally generated
and has the given degree. -/
def IsFiberGenerated {S : Scheme.{0}} {n : ℕ} (P : PointedPrestableFamily S n)
    (A : InvertibleSheaf P.total) (e : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
    letI : (pullback P.toBase s).Over (Spec (.of K)) := ⟨pullback.snd P.toBase s⟩
    ((InvertibleSheaf.pullback (pullback.fst P.toBase s)).obj A).IsGloballyGenerated ∧
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (pullback.fst P.toBase s)).obj A) = (e : ℤ)

/-- The definition of fibrewise generation in degree `e`. -/
theorem isFiberGenerated_iff {S : Scheme.{0}} {n : ℕ} (P : PointedPrestableFamily S n)
    (A : InvertibleSheaf P.total) (e : ℕ) : IsFiberGenerated P A e ↔
      ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
        letI : (pullback P.toBase s).Over (Spec (.of K)) := ⟨pullback.snd P.toBase s⟩
        ((InvertibleSheaf.pullback (pullback.fst P.toBase s)).obj A).IsGloballyGenerated ∧
          InvertibleSheaf.eulerDegree K
            ((InvertibleSheaf.pullback (pullback.fst P.toBase s)).obj A) = (e : ℤ) :=
  Iff.rfl

/-- Degrees of fibrewise generated line bundles add under tensor products. -/
theorem IsFiberGenerated.tensorProduct {S : Scheme.{0}} {n : ℕ} {P : PointedPrestableFamily S n}
    {A A' : InvertibleSheaf P.total} {e e' : ℕ} (h : IsFiberGenerated P A e)
    (h' : IsFiberGenerated P A' e') : IsFiberGenerated P (A.tensorProduct A') (e + e') := by
  intro K _ _ s
  let : (pullback P.toBase s).Over (Spec (.of K)) := ⟨pullback.snd P.toBase s⟩
  have i := (ObjectProperty.ι _).mapIso
    (InvertibleSheaf.pullbackTensorProductIso (pullback.fst P.toBase s) A A')
  refine ⟨(InvertibleSheaf.isGloballyGenerated_iff_of_iso i).mpr
    ((h K s).1.tensorProduct (h' K s).1), ?_⟩
  rw [InvertibleSheaf.eulerDegree_congr K i]
  refine (HodgeAtoms.stableMapPolarization_eulerDegree_tensorAdd K n (P.pullback s) _ _).trans ?_
  rw [Nat.cast_add]
  exact congrArg₂ (· + ·) (h K s).2 (h' K s).2

/-- Degrees of fibrewise generated line bundles multiply under tensor powers. -/
theorem IsFiberGenerated.tensorPow {S : Scheme.{0}} {n : ℕ} {P : PointedPrestableFamily S n}
    {A : InvertibleSheaf P.total} {e : ℕ} (h : IsFiberGenerated P A e) (r : ℕ) :
    IsFiberGenerated P (TauCeti.tensorPow A r) (r * e) := by
  intro K _ _ s
  let : (pullback P.toBase s).Over (Spec (.of K)) := ⟨pullback.snd P.toBase s⟩
  have i := (ObjectProperty.ι _).mapIso
    ((InvertibleSheaf.pullback (pullback.fst P.toBase s)).mapTensorPowIso A r)
  refine ⟨(InvertibleSheaf.isGloballyGenerated_iff_of_iso i).mpr ((h K s).1.tensorPow r), ?_⟩
  rw [InvertibleSheaf.eulerDegree_congr K i]
  refine (HodgeAtoms.HilbertGraph.eulerDegree_tensorPow (P.pullback s) _ r).trans ?_
  rw [Nat.cast_mul]
  exact congrArg (fun k => (r : ℤ) * k) (h K s).2

/-- The direct image of a fibrewise generated line bundle of degree `e` on a genus-zero pointed
prestable family is finite locally free of rank `e + 1` and commutes with every base change. -/
theorem IsFiberGenerated.pushforward {S : Scheme.{0}} {n : ℕ} {P : PointedPrestableFamily S n}
    (hgenus : Stack.GenusZero P.toBase) {A : InvertibleSheaf P.total} {e : ℕ}
    (h : IsFiberGenerated P A e) :
    (∃ hF : Scheme.Modules.isFiniteLocallyFree S ((Scheme.Modules.pushforward P.toBase).obj A.obj),
      FiniteLocallyFreeSheaf.isConstantRank S (e + 1) ⟨_, hF⟩) ∧
      ∀ (T : Scheme.{0}) (g : T ⟶ S), IsIso ((Scheme.Modules.pushforwardBaseChange
        (CommSq.mk (pullback.condition (f := P.toBase) (g := g)))).app A.obj) := by
  have : PrestableFamily P.toBase := P.prestableFamily
  obtain ⟨hF, hbc⟩ := genusZero_acyclic_pushforward P.toBase hgenus A fun K _ _ s v hv =>
    eulerDegree_component_nonneg_of_isGloballyGenerated P.toBase s _ (h K s).1 v hv
  refine ⟨⟨hF, genusZero_pushforward_isConstantRank P.toBase A e hF (fun T g => hbc g) ?_⟩,
    fun T g => hbc g⟩
  intro s
  let π := P.toBase
  let : (π.fiber s).Over (Spec (.of ↥(S.residueField s))) := ⟨π.fiberToSpecResidueField s⟩
  let K := AlgebraicClosure (S.residueField s)
  let φ : Spec (.of K) ⟶ Spec (.of ↥(S.residueField s)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) K))
  let g : Spec (.of K) ⟶ S := φ ≫ S.fromSpecResidueField s
  let p : pullback π g ⟶ P.total := pullback.fst π g
  let : (pullback π g).Over (Spec (.of K)) := ⟨pullback.snd π g⟩
  have hFib : IsPullback (π.fiberι s) (π.fiberToSpecResidueField s) π (S.fromSpecResidueField s) :=
    IsPullback.of_hasPullback π (S.fromSpecResidueField s)
  have hTot : IsPullback p (pullback.snd π g) π (φ ≫ S.fromSpecResidueField s) :=
    IsPullback.of_hasPullback π g
  let q : pullback π g ⟶ π.fiber s :=
    hFib.lift p (pullback.snd π g ≫ φ) (by simpa [Category.assoc] using hTot.w)
  have hq₁ : q ≫ π.fiberι s = p := hFib.lift_fst _ _ _
  have hq₂ : q ≫ π.fiberToSpecResidueField s = pullback.snd π g ≫ φ := hFib.lift_snd _ _ _
  have hPB : IsPullback q (pullback.snd π g) (π.fiberToSpecResidueField s) φ :=
    IsPullback.of_right (by simpa [hq₁] using hTot) hq₂ hFib
  have : A.obj.IsQuasicoherent := InvertibleSheaf.isQuasicoherent_obj A
  have : ((Scheme.Modules.pullback (π.fiberι s)).obj A.obj).IsQuasicoherent := inferInstance
  have : CompactSpace (π.fiber s) :=
    QuasiCompact.compactSpace_of_compactSpace (π.fiberToSpecResidueField s)
  have : QuasiSeparatedSpace (π.fiber s) :=
    quasiSeparatedSpace_of_quasiSeparated (π.fiberToSpecResidueField s)
  have eBC := cohomologyBaseChangeLinearEquiv (R := S.residueField s) (R' := K) hPB
    ((Scheme.Modules.pullback (π.fiberι s)).obj A.obj) 0
  have eCoeff : (Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback (π.fiberι s)).obj A.obj) ≅
      ((InvertibleSheaf.pullback p).obj A).obj :=
    (Scheme.Modules.pullbackComp q (π.fiberι s)).app A.obj ≪≫
      (Scheme.Modules.pullbackCongr hq₁).app A.obj ≪≫
        eqToIso (InvertibleSheaf.pullback_obj_obj p _).symm
  have eIso := Scheme.Modules.cohomologyBaseLinearEquivOfIso K eCoeff 0
  have h₁ := (eBC.trans eIso).finrank_eq
  rw [Module.finrank_baseChange] at h₁
  refine h₁.trans ?_
  have : PrestableFamily (pullback π g ↘ Spec (.of K)) := (P.pullback g).prestableFamily
  have h₂ := genusZeroCurve_cohomology_of_componentDegree_nonneg (K := K) (X := pullback π g)
    (Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback π g) hgenus)
    ((InvertibleSheaf.pullback p).obj A) fun v hv =>
      eulerDegree_component_nonneg_of_isGloballyGenerated π g _ (h K g).1 v hv
  have h₃ := h₂.2.trans (congrArg (· + 1) (h K g).2)
  exact_mod_cast h₃

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.chern_class_isomorphism.transition_class_injective.analytic_bundle_iso_evaluation_overlap
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Evaluation of a regular section of an invertible sheaf gives a holomorphic section of
the evaluated analytic line bundle over the inverse image open, whose coordinate in every
frame is the evaluated algebraic coordinate. -/
@[blueprint "analytic_bundle_iso_evaluation_section"]
theorem generalAnalyticLineBundle_evaluateSection
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat)
    (ha : ∀ z, a z = Point.underlying (Point.map (𝟙 Y) z))
    [hSite : (Opens.map a).IsContinuous
      (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (ComplexPoint Y))]
    (φ : Y.left.ringCatSheaf ⟶
      ((Opens.map a).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (ComplexPoint Y))).obj
          ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))))
    (hφ : ∀ (U : Y.left.Opens) (s : Γ(Y.left, U))
      (z : ComplexPoint Y) (hz : a z ∈ U),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) _ (op ((Opens.map a).obj U))
        (φ.hom.app (op U) s) ⟨z, hz⟩ = Point.evaluate U s (Point.map (𝟙 Y) z))
    (U : Y.left.Opens) (s : Γ(N.obj, U)) :
    letI : (generalAnalyticLineBundle Y N).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      (algebraicLineBundleCore_isHolomorphic Y N).1 d
    ∃ σ : (z : ((Opens.map a).obj U)) → (generalAnalyticLineBundle Y N).Fiber z.1,
      ContMDiff 𝓘(ℂ, Fin d → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω
        (fun z => Bundle.TotalSpace.mk' ℂ z.1 (σ z)) ∧
      ∀ (i : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).I)
        (z : ((Opens.map a).obj U))
        (_hi : z.1 ∈ (generalAnalyticLineBundle Y N).baseSet i),
        (((generalAnalyticLineBundle Y N).localTriv i)
          (Bundle.TotalSpace.mk' ℂ z.1 (σ z))).2 =
        Point.evaluate
          (U ⊓ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i)
          (Scheme.Modules.trivializationCoordinate N.obj
            ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso i)
            (infLERight U
              ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i))
            (N.obj.presheaf.map
              (infLELeft U
                ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i)).op s))
          (Point.map (𝟙 Y) z.1) := by
  letI : (generalAnalyticLineBundle Y N).IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic Y N).1 d
  set t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj with ht
  -- The overlap opens `W i = a⁻¹(U ⊓ X i)` and the algebraic coordinates of `s`.
  let W : ∀ i : t.I, TopologicalSpace.Opens (TopCat.of (ComplexPoint Y)) :=
    fun i => (Opens.map a).obj (U ⊓ t.X i)
  let alg : ∀ i : t.I, Γ(Y.left, U ⊓ t.X i) := fun i =>
    Scheme.Modules.trivializationCoordinate N.obj (t.iso i) (infLERight U (t.X i))
      (N.obj.presheaf.map (infLELeft U (t.X i)).op s)
  -- The holomorphic functions obtained from the algebraic coordinates via `φ`.
  let hfun : ∀ i : t.I, ↥(W i) → ℂ := fun i =>
    TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) _ (op (W i))
      (φ.hom.app (op (U ⊓ t.X i)) (alg i))
  have hW : ∀ (i : t.I) (z : ComplexPoint Y),
      z ∈ W i ↔ a z ∈ U ∧ z.underlying ∈ t.X i := by
    intro i z
    have hzU : z ∈ W i ↔ a z ∈ U ⊓ t.X i := Iff.rfl
    rw [hzU]
    constructor
    · intro hz
      refine ⟨hz.1, ?_⟩
      have hz2 := hz.2
      rwa [ha, Point.map_id] at hz2
    · intro hz
      refine ⟨hz.1, ?_⟩
      rw [ha, Point.map_id]
      exact hz.2
  have hφeval : ∀ (i : t.I) (z : ↥(W i)),
      hfun i z = Point.evaluate (U ⊓ t.X i) (alg i) (Point.map (𝟙 Y) z.1) := by
    intro i z
    have hz2 : a z.1 ∈ t.X i := by
      rw [ha, Point.map_id]
      exact ((hW i z.1).mp z.2).2
    have hz : a z.1 ∈ U ⊓ t.X i :=
      TopologicalSpace.Opens.mem_inf.mpr ⟨((hW i z.1).mp z.2).1, hz2⟩
    exact hφ (U ⊓ t.X i) (alg i) z.1 hz
  have hbase : ∀ (i : t.I) (z : ComplexPoint Y),
      z ∈ (generalAnalyticLineBundle Y N).baseSet i ↔ z.underlying ∈ t.X i := by
    intro i z
    rw [generalAnalyticLineBundle_baseSet]
    exact Iff.rfl
  -- The local sections read in the frame `i`.
  let σloc : ∀ i : t.I, (z : ↥(W i)) → (generalAnalyticLineBundle Y N).Fiber z.1 :=
    fun i z => ((generalAnalyticLineBundle Y N).localTriv i).symm z.1 (hfun i z)
  have hloc : ∀ i : t.I,
      ContMDiff 𝓘(ℂ, Fin d → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω
        (fun z : ↥(W i) => Bundle.TotalSpace.mk' ℂ z.1 (σloc i z)) := by
    intro i z
    have hzbase : z.1 ∈ (generalAnalyticLineBundle Y N).baseSet i :=
      (hbase i z.1).mpr ((hW i z.1).mp z.2).2
    have hmem : Bundle.TotalSpace.mk' ℂ z.1 (σloc i z) ∈
        ((generalAnalyticLineBundle Y N).localTriv i).source :=
      (Bundle.Trivialization.mem_source _).mpr hzbase
    refine (Bundle.Trivialization.contMDiffAt_iff
      (f := fun z : ↥(W i) => Bundle.TotalSpace.mk' ℂ z.1 (σloc i z)) hmem).mpr ⟨?_, ?_⟩
    · show ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
        (Subtype.val : ↥(W i) → ComplexPoint Y) z
      exact contMDiff_subtypeVal.contMDiffAt
    · have hcoord : (fun x : ↥(W i) =>
          (((generalAnalyticLineBundle Y N).localTriv i)
            (Bundle.TotalSpace.mk' ℂ x.1 (σloc i x))).2) = hfun i := by
        funext x
        have hxbase : x.1 ∈ (generalAnalyticLineBundle Y N).baseSet i :=
          (hbase i x.1).mpr ((hW i x.1).mp x.2).2
        exact congrArg Prod.snd
          (((generalAnalyticLineBundle Y N).localTriv i).apply_mk_symm hxbase (hfun i x))
      rw [hcoord]
      exact (TauCeti.holomorphicStructureSheaf.contMDiff
        (φ.hom.app (op (U ⊓ t.X i)) (alg i))).contMDiffAt
  -- The local sections as sections of the holomorphic section sheaf.
  let sloc : ∀ i : t.I,
      (TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ
        (generalAnalyticLineBundle Y N).Fiber).obj.obj (op (W i)) :=
    fun i => TauCeti.holomorphicSectionSheaf.ofContMDiff (σloc i) (hloc i)
  have happly_loc : ∀ (i : t.I) (x : ↥(W i)), sloc i x = σloc i x :=
    fun i x => TauCeti.holomorphicSectionSheaf.ofContMDiff_apply (σloc i) (hloc i) x
  have hagree : ∀ (i j : t.I) (x : ComplexPoint Y) (hi : x ∈ W i) (hj : x ∈ W j),
      sloc i ⟨x, hi⟩ = sloc j ⟨x, hj⟩ := by
    intro i j x hi hj
    rw [happly_loc i ⟨x, hi⟩, happly_loc j ⟨x, hj⟩]
    have hxU : x.underlying ∈ U := by
      have hax : a x ∈ U := ((hW i x).mp hi).1
      rwa [ha, Point.map_id] at hax
    have hxi : x.underlying ∈ t.X i := ((hW i x).mp hi).2
    have hxj : x.underlying ∈ t.X j := ((hW j x).mp hj).2
    have hbasei : x ∈ (generalAnalyticLineBundle Y N).baseSet i := (hbase i x).mpr hxi
    have hbasej : x ∈ (generalAnalyticLineBundle Y N).baseSet j := (hbase j x).mpr hxj
    have happly :
        ((generalAnalyticLineBundle Y N).localTriv j)
            (Bundle.TotalSpace.mk' ℂ x (σloc i ⟨x, hi⟩)) =
          ((generalAnalyticLineBundle Y N).localTriv j)
            (Bundle.TotalSpace.mk' ℂ x (σloc j ⟨x, hj⟩)) := by
      have hRHS : ((generalAnalyticLineBundle Y N).localTriv j)
            (Bundle.TotalSpace.mk' ℂ x (σloc j ⟨x, hj⟩)) = (x, hfun j ⟨x, hj⟩) :=
        ((generalAnalyticLineBundle Y N).localTriv j).apply_mk_symm hbasej _
      rw [hRHS]
      have hLHS : ((generalAnalyticLineBundle Y N).localTriv j)
            (Bundle.TotalSpace.mk' ℂ x (σloc i ⟨x, hi⟩)) =
          (x, ((generalAnalyticLineBundle Y N).localTriv i).coordChangeL ℂ
            ((generalAnalyticLineBundle Y N).localTriv j) x (hfun i ⟨x, hi⟩)) := by
        have hmk : Bundle.TotalSpace.mk' ℂ x (σloc i ⟨x, hi⟩) =
            ((generalAnalyticLineBundle Y N).localTriv i).toOpenPartialHomeomorph.symm
              (x, hfun i ⟨x, hi⟩) :=
          ((generalAnalyticLineBundle Y N).localTriv i).mk_symm hbasei _
        rw [hmk]
        exact ((generalAnalyticLineBundle Y N).localTriv i).apply_symm_apply_eq_coordChangeL
          ((generalAnalyticLineBundle Y N).localTriv j) ⟨hbasei, hbasej⟩ _
      rw [hLHS]
      congr 1
      rw [((generalAnalyticLineBundle Y N).localTriv_coordChange_eq i j ⟨hbasei, hbasej⟩),
        hφeval i ⟨x, hi⟩, hφeval j ⟨x, hj⟩]
      have hov := generalAnalyticLineBundle_evaluate_trivializationCoordinate_change
        Y N U s i j x hxU hxi hxj
      rw [Point.map_id] at hov
      exact hov.symm
    have hmem_i : Bundle.TotalSpace.mk' ℂ x (σloc i ⟨x, hi⟩) ∈
        ((generalAnalyticLineBundle Y N).localTriv j).source :=
      (Bundle.Trivialization.mem_source _).mpr hbasej
    have hmem_j : Bundle.TotalSpace.mk' ℂ x (σloc j ⟨x, hj⟩) ∈
        ((generalAnalyticLineBundle Y N).localTriv j).source :=
      (Bundle.Trivialization.mem_source _).mpr hbasej
    have htot : Bundle.TotalSpace.mk' ℂ x (σloc i ⟨x, hi⟩) =
        Bundle.TotalSpace.mk' ℂ x (σloc j ⟨x, hj⟩) :=
      ((generalAnalyticLineBundle Y N).localTriv j).toOpenPartialHomeomorph.injOn
        hmem_i hmem_j happly
    exact congrArg Bundle.TotalSpace.snd htot
  have hle : (Opens.map a).obj U ≤ iSup W := by
    intro z hz
    rw [TopologicalSpace.Opens.mem_iSup]
    have hzU : a z ∈ U := hz
    obtain ⟨i, hi⟩ := ((Opens.coversTop_iff (Y.left : Type) t.X).mp t.coversTop).exists_mem
      (Point.underlying (Point.map (𝟙 Y) z))
    have hpt : z.underlying = Point.underlying (Point.map (𝟙 Y) z) := by
      rw [Point.map_id]
    exact ⟨i, (hW i z).mpr ⟨hzU, hpt ▸ hi⟩⟩
  obtain ⟨σsec, htsec⟩ :=
    TauCeti.holomorphicSectionSheaf.exists_gluing_of_le W sloc hagree hle
  refine ⟨fun z => σsec z, ?_, ?_⟩
  · exact TauCeti.holomorphicSectionSheaf.contMDiff σsec
  · intro i z hi
    dsimp only
    have hzU : a z.1 ∈ U := z.2
    have hzWi : z.1 ∈ W i :=
      (hW i z.1).mpr ⟨hzU, (hbase i z.1).mp hi⟩
    have hσz : σsec z = σloc i ⟨z.1, hzWi⟩ := by
      have h1 := htsec i z.1 z.2 hzWi
      rwa [happly_loc i ⟨z.1, hzWi⟩] at h1
    rw [hσz]
    have hcoord : (((generalAnalyticLineBundle Y N).localTriv i)
          (Bundle.TotalSpace.mk' ℂ z.1 (σloc i ⟨z.1, hzWi⟩))).2 =
        hfun i ⟨z.1, hzWi⟩ :=
      congrArg Prod.snd
        (((generalAnalyticLineBundle Y N).localTriv i).apply_mk_symm hi _)
    rw [hcoord]
    exact hφeval i ⟨z.1, hzWi⟩

end HodgeAtoms

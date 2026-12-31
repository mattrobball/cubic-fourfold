module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Geometry.Manifold.Diffeomorph
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import Mathlib.Geometry.Manifold.Algebra.Structures
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
attribute [local instance 2000] ModuleCat.Algebra.instLinear
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
@[blueprint "analytic_pullback_bundle_iso_holomorphic_global_inverse"]
theorem analytic_pullback_bundle_iso_holomorphic_global_inverse
    (A B : Over (Spec ↧ℂ)) (g : A ⟶ B)
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf B.left) :
    let gM : TauCeti.AlgebraicGeometry.InvertibleSheaf A.left :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M
    let LB := generalAnalyticLineBundle B M
    let LA := generalAnalyticLineBundle A gM
    let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj
    let t' := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible gM.obj
    let N := (Scheme.Modules.pullback g.left).obj M.obj
    let u := (Scheme.Modules.pullbackPushforwardAdjunction g.left).unit.app M.obj
    let coefficient : ∀ (i : t.I) (j : t'.I), Γ(A.left, g.left ⁻¹ᵁ t.X i ⊓ t'.X j) :=
      fun i j =>
        Scheme.Modules.trivializationCoordinate N (t'.iso j)
          (infLERight (g.left ⁻¹ᵁ t.X i) (t'.X j))
          (N.presheaf.map (infLELeft (g.left ⁻¹ᵁ t.X i) (t'.X j)).op
            (u.app (t.X i) (Scheme.Modules.trivializationGenerator M.obj (t.iso i))))
    ∀ (e_fiber : ∀ x : ComplexPoint A,
        LA.Fiber x ≃L[ℂ]
          ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber) x),
      (∀ (i : t.I) (j : t'.I) (x : ComplexPoint A),
        Point.map g x ∈ LB.baseSet i → x ∈ LA.baseSet j → ∀ v : ℂ,
        LA.coordChange (LA.indexAt x) j x ((e_fiber x).symm v) =
          Point.evaluate (g.left ⁻¹ᵁ t.X i ⊓ t'.X j) (coefficient i j) x *
            LB.coordChange (LB.indexAt (Point.map g x)) i (Point.map g x) v) →
      ∀ (e : ℕ) [SmoothOfRelativeDimension e A.hom],
        letI : LA.IsContMDiff 𝓘(ℂ, Fin e → ℂ) ω :=
          (algebraicLineBundleCore_isHolomorphic A gM).1 e
        letI : ContMDiffVectorBundle ω ℂ
            ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber)
            𝓘(ℂ, Fin e → ℂ) :=
          (algebraicLineBundleCore_isHolomorphic B M).2 A g e
        ContMDiff ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ω
          (fun q : Bundle.TotalSpace ℂ ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber) =>
            (⟨q.proj, (e_fiber q.proj).symm q.snd⟩ :
              Bundle.TotalSpace ℂ LA.Fiber)) := by
  intro gM LB LA t t' N u coefficient e_fiber hcoord e smoothA q₀
  let E := (Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ LB.Fiber
  have : LA.IsContMDiff 𝓘(ℂ, Fin e → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic A gM).1 e
  have : ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin e → ℂ) :=
    (algebraicLineBundleCore_isHolomorphic B M).2 A g e
  let φ : Bundle.TotalSpace ℂ E → Bundle.TotalSpace ℂ LA.Fiber :=
    fun q => ⟨q.proj, (e_fiber q.proj).symm q.snd⟩
  change ContMDiffAt ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ))
    ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ω φ q₀
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨?_, ?_⟩
  · simpa [φ] using Bundle.contMDiffAt_proj (p := q₀) E
  · let i := LB.indexAt (Point.map g q₀.proj)
    let j := LA.indexAt q₀.proj
    have htrivE : trivializationAt ℂ E q₀.proj =
        (LB.localTriv i).pullback (Point.continuousMap g) := rfl
    have hsrc : q₀ ∈ (trivializationAt ℂ E q₀.proj).source :=
      (trivializationAt ℂ E q₀.proj).mem_source.mpr
        (mem_baseSet_trivializationAt ℂ E q₀.proj)
    have hsnd : ContMDiffAt ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) 𝓘(ℂ) ω
        (fun q => ((trivializationAt ℂ E q₀.proj) q).2) q₀ := by
      have hchart : ContMDiffAt ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ))
          ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) ω (trivializationAt ℂ E q₀.proj) q₀ :=
        (trivializationAt ℂ E q₀.proj).contMDiffAt hsrc
      exact (contMDiffAt_snd (p := (trivializationAt ℂ E q₀.proj) q₀)).comp q₀ hchart
    let W : A.left.Opens := g.left ⁻¹ᵁ t.X i ⊓ t'.X j
    have hbaseLB : LB.baseSet i = Point.overOpen (t.X i) := by
      simp only [LB, generalAnalyticLineBundle_eq]; rfl
    have hbaseLA : LA.baseSet j = Point.overOpen (t'.X j) := by
      simp only [LA, generalAnalyticLineBundle_eq]; rfl
    have hqW : q₀.proj ∈ Point.overOpen W := by
      refine ⟨?_, ?_⟩
      · have hmem : Point.map g q₀.proj ∈ LB.baseSet i :=
          LB.mem_baseSet_at (Point.map g q₀.proj)
        rw [hbaseLB] at hmem
        rw [Point.mem_overOpen_map_iff] at hmem
        simpa [Point.overOpen] using hmem
      · have hmem : q₀.proj ∈ LA.baseSet j := LA.mem_baseSet_at q₀.proj
        rw [hbaseLA] at hmem
        simpa [Point.overOpen] using hmem
    have hc : ContMDiffAt 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ) ω
        (fun x : ComplexPoint A => Point.evaluate W (coefficient i j) x) q₀.proj := by
      rw [contMDiffAt_iff_source]
      have hzsource := ComplexPoint.mem_localChart_source A e q₀.proj
      have ha := ComplexPoint.analyticAt_localChart_symm_evaluate A e q₀.proj
        ((ComplexPoint.localChart A e q₀.proj).map_source hzsource) W (coefficient i j)
        (by
          rw [OpenPartialHomeomorph.left_inv _ hzsource]
          exact hqW)
      have hm : ContMDiffAt 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ) ω
          (fun v => Point.evaluate W (coefficient i j)
            ((ComplexPoint.localChart A e q₀.proj).symm v))
          (ComplexPoint.localChart A e q₀.proj q₀.proj) :=
        ha.contDiffAt.contMDiffAt
      have hchart : extChartAt 𝓘(ℂ, Fin e → ℂ) q₀.proj =
          (ComplexPoint.localChart A e q₀.proj).toPartialEquiv := by
        simp only [extChartAt, OpenPartialHomeomorph.extend,
          modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl]
        rfl
      rw [hchart]
      exact hm.contMDiffWithinAt
    have hproj : ContMDiffAt ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) 𝓘(ℂ, Fin e → ℂ) ω
        (fun q : Bundle.TotalSpace ℂ E => q.proj) q₀ :=
      Bundle.contMDiffAt_proj (p := q₀) E
    have hprod : ContMDiffAt ((𝓘(ℂ, Fin e → ℂ)).prod 𝓘(ℂ)) 𝓘(ℂ) ω
        (fun q => Point.evaluate W (coefficient i j) q.proj *
          ((trivializationAt ℂ E q₀.proj) q).2) q₀ :=
      (hc.comp q₀ hproj).mul hsnd
    refine hprod.congr_of_eventuallyEq ?_
    have hopen : IsOpen ((Bundle.TotalSpace.proj (F := ℂ) (E := E)) ⁻¹'
        ((Point.map g) ⁻¹' LB.baseSet i ∩ LA.baseSet j)) :=
      (FiberBundle.continuous_proj ℂ E).isOpen_preimage _
        (((LB.isOpen_baseSet i).preimage (Point.continuousMap g).continuous).inter
          (LA.isOpen_baseSet j))
    have hq₀mem : q₀ ∈ (Bundle.TotalSpace.proj (F := ℂ) (E := E)) ⁻¹'
        ((Point.map g) ⁻¹' LB.baseSet i ∩ LA.baseSet j) :=
      ⟨LB.mem_baseSet_at (Point.map g q₀.proj), LA.mem_baseSet_at q₀.proj⟩
    filter_upwards [hopen.mem_nhds hq₀mem] with q hq
    have hgi : Point.map g q.proj ∈ LB.baseSet i := hq.1
    have hgj : q.proj ∈ LA.baseSet j := hq.2
    have hread : (LA.localTriv j (φ q)).2 =
        LA.coordChange (LA.indexAt (φ q).proj) j (φ q).proj (φ q).snd := rfl
    rw [show trivializationAt ℂ LA.Fiber q₀.proj = LA.localTriv j from
      (LA.trivializationAt q₀.proj).trans (LA.localTrivAt_def q₀.proj).symm]
    rw [hread]
    rw [show (φ q).proj = q.proj from rfl]
    rw [show (φ q).snd = (e_fiber q.proj).symm q.snd from rfl]
    rw [hcoord i j q.proj hgi hgj q.snd]
    rw [htrivE, Bundle.Trivialization.pullback_apply]
    rw [show Bundle.Pullback.lift (Point.continuousMap g) q =
      ⟨Point.map g q.proj, q.snd⟩ from rfl]
    simp only [W, VectorBundleCore.localTriv_apply]

end HodgeAtoms

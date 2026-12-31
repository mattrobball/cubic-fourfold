module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_bundle_iso
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pullback_analytification_natural_isomorphism.holomorphy
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.Topology.VectorBundle.Constructions

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory Bundle MonoidalCategory
open scoped Bundle Topology

/-- If the pulled-back invertible sheaf is algebraically trivial (its module is
isomorphic to the structure sheaf), then its analytic pullback is continuously
trivial: fibrewise continuous linear equivalences to `ℂ`, continuous on total
spaces. -/
@[blueprint "analytic_pullback_trivialization_of_iso"]
theorem analyticPullbackTrivializationOfIso (A B : Over (Spec ↧ℂ)) (g : A ⟶ B)
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf B.left)
    (φ : Nonempty (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M).obj ≅
      𝟙_ A.left.Modules)) :
    ∃ e : ∀ x : ComplexPoint A,
        ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ
          (generalAnalyticLineBundle B M).Fiber) x ≃L[ℂ] ℂ,
      Continuous (fun p : Bundle.TotalSpace ℂ
            ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ
              (generalAnalyticLineBundle B M).Fiber) => e p.proj p.snd) := by
  classical
  obtain ⟨φiso⟩ := φ
  obtain ⟨e_pull, Φ_pull, hΦ1, hΦ2, -, -⟩ := analytic_pullback_bundle_iso A B g M
  let gM : TauCeti.AlgebraicGeometry.InvertibleSheaf A.left :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g.left).obj M
  let LA : VectorBundleCore ℂ (ComplexPoint A) ℂ
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible gM.obj).I :=
    generalAnalyticLineBundle A gM
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible gM.obj
  let r : ∀ i : t.I, Γ(A.left, t.X i) := fun i =>
    φiso.hom.app (t.X i) (Scheme.Modules.trivializationGenerator gM.obj (t.iso i))
  let coeff : ∀ i : t.I, ComplexPoint A → ℂ := fun i x =>
    Point.evaluate (t.X i) (r i) x
  have hbase : ∀ i, LA.baseSet i = Point.overOpen (t.X i) := fun i =>
    generalAnalyticLineBundle_baseSet A gM i
  -- The evaluated isomorphism applied to a frame generator is a unit section.
  have hr_mul : ∀ i, ∃ c : Γ(A.left, t.X i), c * r i = 1 := by
    intro i
    let s1 : Γ(gM.obj, t.X i) :=
      φiso.inv.app (t.X i) (1 : Γ(A.left, t.X i))
    refine ⟨Scheme.Modules.trivializationCoordinate gM.obj (t.iso i)
      (homOfLE le_rfl) s1, ?_⟩
    have hs1 : s1 = Scheme.Modules.trivializationCoordinate gM.obj (t.iso i)
        (homOfLE le_rfl) s1 •
        Scheme.Modules.trivializationGenerator gM.obj (t.iso i) := by
      have h := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
        gM.obj (t.iso i) (homOfLE le_rfl) s1
      simpa using h
    have hφ : φiso.hom.app (t.X i) s1 = (1 : Γ(A.left, t.X i)) := by
      have h2 : (φiso.inv ≫ φiso.hom).app (t.X i) (1 : Γ(A.left, t.X i)) =
          (1 : Γ(A.left, t.X i)) := by
        rw [φiso.inv_hom_id]
        rfl
      exact h2
    have h3 := congrArg (fun y => φiso.hom.app (t.X i) y) hs1
    rw [Scheme.Modules.Hom.app_smul, hφ] at h3
    have h3' : (1 : Γ(A.left, t.X i)) =
        Scheme.Modules.trivializationCoordinate gM.obj (t.iso i) (homOfLE le_rfl) s1 *
          r i := h3
    exact h3'.symm
  have hne : ∀ i x, x ∈ LA.baseSet i → coeff i x ≠ 0 := by
    intro i x hi
    rw [hbase i] at hi
    obtain ⟨c, hc⟩ := hr_mul i
    have hunit : IsUnit (r i) := by
      refine ⟨⟨r i, c, ?_, hc⟩, rfl⟩
      rw [mul_comm]
      exact hc
    have hxeval : IsUnit (coeff i x) := by
      have h := hunit.map (Point.evaluationHom (t.X i) ⟨x, hi⟩).hom
      rwa [Point.evaluationHom_apply] at h
    exact hxeval.ne_zero
  -- Compatibility of coefficients under the frame change of the analytified pullback.
  have hrel : ∀ (i i' : t.I) (x : ComplexPoint A), x ∈ LA.baseSet i →
      x ∈ LA.baseSet i' → coeff i x =
        Point.evaluate (t.X i ⊓ t.X i')
          (Scheme.Modules.trivializationCoordinate gM.obj (t.iso i')
            ((t.X i).infLERight (t.X i'))
            (gM.obj.presheaf.map ((t.X i).infLELeft (t.X i')).op
              (Scheme.Modules.trivializationGenerator gM.obj (t.iso i)))) x *
          coeff i' x := by
    intro i i' x hi hi'
    rw [hbase i] at hi
    rw [hbase i'] at hi'
    set W := t.X i ⊓ t.X i' with hW
    set gsec : Γ(A.left, W) := Scheme.Modules.trivializationCoordinate gM.obj (t.iso i')
      ((t.X i).infLERight (t.X i'))
      (gM.obj.presheaf.map ((t.X i).infLELeft (t.X i')).op
        (Scheme.Modules.trivializationGenerator gM.obj (t.iso i))) with hgsec
    have hgen : gM.obj.presheaf.map ((t.X i).infLELeft (t.X i')).op
          (Scheme.Modules.trivializationGenerator gM.obj (t.iso i)) =
        gsec • gM.obj.presheaf.map ((t.X i).infLERight (t.X i')).op
          (Scheme.Modules.trivializationGenerator gM.obj (t.iso i')) :=
      Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
        gM.obj (t.iso i') ((t.X i).infLERight (t.X i')) _
    have hφgen := congrArg (fun y => φiso.hom.app W y) hgen
    rw [Scheme.Modules.Hom.app_smul] at hφgen
    have hnat : ∀ {V U : A.left.Opens} (k : V ⟶ U)
        (s : Γ(gM.obj, U)), φiso.hom.app V (gM.obj.presheaf.map k.op s) =
        (𝟙_ A.left.Modules).presheaf.map k.op (φiso.hom.app U s) := by
      intro V U k s
      have h := CategoryTheory.ConcreteCategory.congr_hom
        (φiso.hom.mapPresheaf.naturality k.op) s
      simpa using h
    rw [hnat, hnat] at hφgen
    have hxW : x ∈ Point.overOpen W := ⟨hi, hi'⟩
    have hev := congrArg (fun s : Γ(𝟙_ A.left.Modules, W) =>
      Point.evaluate W s x) hφgen
    have hres1 : Point.evaluate W ((𝟙_ A.left.Modules).presheaf.map
          ((t.X i).infLELeft (t.X i')).op (r i)) x = coeff i x :=
      (Point.evaluate_res inf_le_left (r i) x hxW).symm
    have hres2 : Point.evaluate W ((𝟙_ A.left.Modules).presheaf.map
          ((t.X i).infLERight (t.X i')).op (r i')) x = coeff i' x :=
      (Point.evaluate_res inf_le_right (r i') x hxW).symm
    rw [hres1] at hev
    have hmul_ev : Point.evaluate W (gsec • ((𝟙_ A.left.Modules).presheaf.map
          ((t.X i).infLERight (t.X i')).op (r i'))) x =
        Point.evaluate W gsec x * coeff i' x := by
      rw [← hres2]
      have h1 : Point.evaluate W (gsec • ((𝟙_ A.left.Modules).presheaf.map
            ((t.X i).infLERight (t.X i')).op (r i'))) x =
          (Point.evaluationHom W ⟨x, hxW⟩).hom
            (gsec • ((𝟙_ A.left.Modules).presheaf.map
              ((t.X i).infLERight (t.X i')).op (r i'))) :=
        (Point.evaluationHom_apply W ⟨x, hxW⟩ _).symm
      rw [h1]
      have h2 : (Point.evaluationHom W ⟨x, hxW⟩).hom
            (gsec • ((𝟙_ A.left.Modules).presheaf.map
              ((t.X i).infLERight (t.X i')).op (r i'))) =
          (Point.evaluationHom W ⟨x, hxW⟩).hom gsec *
            (Point.evaluationHom W ⟨x, hxW⟩).hom
              ((𝟙_ A.left.Modules).presheaf.map
                ((t.X i).infLERight (t.X i')).op (r i')) :=
        map_mul _ _ _
      rw [h2]
      congr 1
      · exact Point.evaluationHom_apply W ⟨x, hxW⟩ _
      · exact Point.evaluationHom_apply W ⟨x, hxW⟩ _
    rw [hmul_ev] at hev
    exact hev
  have hcont : ∀ i, ContinuousOn (coeff i) (LA.baseSet i) := by
    intro i
    rw [hbase i, continuousOn_iff']
    intro V hV
    refine ⟨Point.overOpen (t.X i) ∩ (coeff i) ⁻¹' V,
      Point.isOpen_overOpen_inter_preimage (t.X i) (r i) V hV, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Point.overOpen,
      Set.mem_ofPred_eq, coeff]
    tauto
  let Triv : VectorBundleCore ℂ (ComplexPoint A) ℂ PUnit.{1} :=
    trivialVectorBundleCore ℂ (ComplexPoint A) ℂ PUnit.{1}
  have hcapTriv : ∀ (i : t.I) (j : PUnit.{1}), LA.baseSet i ∩ Triv.baseSet j =
      LA.baseSet i := by
    intro i j
    have hU : Triv.baseSet j = Set.univ := rfl
    rw [hU, Set.inter_univ]
  have hcapTriv' : ∀ (j : PUnit.{1}) (i : t.I), Triv.baseSet j ∩ LA.baseSet i =
      LA.baseSet i := by
    intro j i
    have hU : Triv.baseSet j = Set.univ := rfl
    rw [hU, Set.univ_inter]
  have hsmulA : ∀ (i : t.I) (j : PUnit.{1}), ContinuousOn
      (fun x => coeff i x • ContinuousLinearMap.id ℂ ℂ) (LA.baseSet i ∩ Triv.baseSet j) := by
    intro i j
    rw [hcapTriv i j]
    exact (hcont i).smul continuousOn_const
  have hsmulB : ∀ (j : PUnit.{1}) (i : t.I), ContinuousOn
      (fun x => (coeff i x)⁻¹ • ContinuousLinearMap.id ℂ ℂ) (Triv.baseSet j ∩ LA.baseSet i) := by
    intro j i
    rw [hcapTriv' j i]
    exact ((hcont i).inv₀ (fun x hx => hne i x hx)).smul continuousOn_const
  have hcompatA : ∀ (i i' : t.I) (j j' : PUnit.{1}) (x : ComplexPoint A),
      x ∈ LA.baseSet i → x ∈ LA.baseSet i' → x ∈ Triv.baseSet j →
      x ∈ Triv.baseSet j' → ∀ v : ℂ,
        Triv.coordChange j j' x (coeff i x • v) =
          coeff i' x • (LA.coordChange i i' x v) := by
    intro i i' j j' x hi hi' _ _ v
    have hcc : LA.coordChange i i' x =
        Point.evaluate (t.X i ⊓ t.X i')
          (Scheme.Modules.trivializationCoordinate gM.obj (t.iso i')
            ((t.X i).infLERight (t.X i'))
            (gM.obj.presheaf.map ((t.X i).infLELeft (t.X i')).op
              (Scheme.Modules.trivializationGenerator gM.obj (t.iso i)))) x •
          ContinuousLinearMap.id ℂ ℂ := by
      exact generalAnalyticLineBundle_coordChange_eq A gM i i' x
    show (coeff i x • ContinuousLinearMap.id ℂ ℂ) v =
      coeff i' x • (LA.coordChange i i' x v)
    rw [hcc]
    simp only [smul_apply, ContinuousLinearMap.id_apply]
    rw [hrel i i' x hi hi', smul_smul, mul_comm]
  have hcompatB : ∀ (j j' : PUnit.{1}) (i i' : t.I) (x : ComplexPoint A),
      x ∈ Triv.baseSet j → x ∈ Triv.baseSet j' → x ∈ LA.baseSet i →
      x ∈ LA.baseSet i' → ∀ v : ℂ,
        LA.coordChange i i' x ((coeff i x)⁻¹ • v) =
          (coeff i' x)⁻¹ • (Triv.coordChange j j' x v) := by
    intro j j' i i' x _ _ hi hi' v
    have hcc : LA.coordChange i i' x =
        Point.evaluate (t.X i ⊓ t.X i')
          (Scheme.Modules.trivializationCoordinate gM.obj (t.iso i')
            ((t.X i).infLERight (t.X i'))
            (gM.obj.presheaf.map ((t.X i).infLELeft (t.X i')).op
              (Scheme.Modules.trivializationGenerator gM.obj (t.iso i)))) x •
          ContinuousLinearMap.id ℂ ℂ := by
      exact generalAnalyticLineBundle_coordChange_eq A gM i i' x
    have hne_i := hne i x hi
    have hne_i' := hne i' x hi'
    have hev_ne : Point.evaluate (t.X i ⊓ t.X i')
        (Scheme.Modules.trivializationCoordinate gM.obj (t.iso i')
          ((t.X i).infLERight (t.X i'))
          (gM.obj.presheaf.map ((t.X i).infLELeft (t.X i')).op
            (Scheme.Modules.trivializationGenerator gM.obj (t.iso i)))) x ≠ 0 := by
      intro h0
      rw [hrel i i' x hi hi', h0, zero_mul] at hne_i
      exact hne_i rfl
    show LA.coordChange i i' x ((coeff i x)⁻¹ • v) =
      (coeff i' x)⁻¹ • (ContinuousLinearMap.id ℂ ℂ) v
    rw [hcc]
    simp only [smul_apply, ContinuousLinearMap.id_apply]
    rw [smul_smul, hrel i i' x hi hi']
    congr 1
    field_simp
  let a : VectorBundleCore.CoordinateHom LA Triv :=
    { operator := fun i j =>
        ⟨(LA.baseSet i ∩ Triv.baseSet j).domRestrict
          (fun x => coeff i x • ContinuousLinearMap.id ℂ ℂ),
         (hsmulA i j).domRestrict⟩,
      compatible := fun i i' j j' x hi hi' hj hj' v =>
        hcompatA i i' j j' x hi hi' hj hj' v }
  let b : VectorBundleCore.CoordinateHom Triv LA :=
    { operator := fun j i =>
        ⟨(Triv.baseSet j ∩ LA.baseSet i).domRestrict
          (fun x => (coeff i x)⁻¹ • ContinuousLinearMap.id ℂ ℂ),
         (hsmulB j i).domRestrict⟩,
      compatible := fun j j' i i' x hj hj' hi hi' v =>
        hcompatB j j' i i' x hj hj' hi hi' v }
  have ha_bij : ∀ x, Function.Bijective (a.fiberMap x) := by
    intro x
    have hne' := hne (LA.indexAt x) x (LA.mem_baseSet_at x)
    have hfm : a.fiberMap x =
        coeff (LA.indexAt x) x • ContinuousLinearMap.id ℂ ℂ := by
      rw [VectorBundleCore.CoordinateHom.fiberMap_def]
      rfl
    rw [hfm]
    have hScale : (⇑(coeff (LA.indexAt x) x • ContinuousLinearMap.id ℂ ℂ) : ℂ → ℂ) =
        ⇑(LinearEquiv.smulOfNeZero ℂ ℂ _ hne') := by
      funext v
      simp only [smul_apply, ContinuousLinearMap.id_apply,
        LinearEquiv.smulOfNeZero_apply]
    rw [hScale]
    exact (LinearEquiv.smulOfNeZero ℂ ℂ _ hne').bijective
  let eLA : ∀ x : ComplexPoint A, LA.Fiber x ≃L[ℂ] ℂ := fun x =>
    a.fiberEquiv ha_bij x
  let e : ∀ x : ComplexPoint A,
      ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ
        (generalAnalyticLineBundle B M).Fiber) x ≃L[ℂ] ℂ := fun x =>
    (e_pull x).symm.trans (eLA x)
  refine ⟨e, ?_⟩
  have hTrivSnd : Continuous (fun p : Triv.TotalSpace => p.snd) := by
    refine continuous_iff_continuousAt.mpr ?_
    intro p₀
    have hsrc : p₀ ∈ (Triv.localTriv PUnit.unit).source := by
      rw [Bundle.Trivialization.mem_source]
      exact Set.mem_univ _
    have hopen : (Triv.localTriv PUnit.unit).source ∈ 𝓝 p₀ :=
      (Triv.localTriv PUnit.unit).open_source.mem_nhds hsrc
    have hcontOn : ContinuousOn (fun p => ((Triv.localTriv PUnit.unit) p).2)
        (Triv.localTriv PUnit.unit).source :=
      continuous_snd.comp_continuousOn (Triv.localTriv PUnit.unit).continuousOn
    have heq : (fun p : Triv.TotalSpace => ((Triv.localTriv PUnit.unit) p).2) =
        (fun p : Triv.TotalSpace => p.snd) := by
      funext p
      rfl
    rw [← heq]
    exact hcontOn.continuousAt hopen
  have hcomp : (fun p : Bundle.TotalSpace ℂ
        ((Point.continuousMap g : ComplexPoint A → ComplexPoint B) *ᵖ
          (generalAnalyticLineBundle B M).Fiber) => e p.proj p.snd) =
      (fun p : Triv.TotalSpace => p.snd) ∘ a.totalSpaceMap ∘ Φ_pull.symm := by
    funext p
    obtain ⟨x, v⟩ := p
    have h1 : Φ_pull.symm ⟨x, v⟩ = ⟨x, (e_pull x).symm v⟩ := hΦ2 ⟨x, v⟩
    have h2 : a.totalSpaceMap (Φ_pull.symm ⟨x, v⟩) =
        ⟨x, a.fiberMap x ((e_pull x).symm v)⟩ := by
      rw [h1]
      exact VectorBundleCore.CoordinateHom.totalSpaceMap_mk a x _
    have h3 : e x v = (a.totalSpaceMap (Φ_pull.symm ⟨x, v⟩)).snd := by
      rw [h2]
      show eLA x ((e_pull x).symm v) = a.fiberMap x ((e_pull x).symm v)
      exact VectorBundleCore.CoordinateHom.fiberEquiv_apply a ha_bij x _
    exact h3
  rw [hcomp]
  have hcomp_cont : Continuous (a.totalSpaceMap ∘ Φ_pull.symm) := by
    apply Continuous.comp _ Φ_pull.symm.continuous
    exact a.continuous_totalSpaceMap
  exact hTrivSnd.comp hcomp_cont

end HodgeAtoms

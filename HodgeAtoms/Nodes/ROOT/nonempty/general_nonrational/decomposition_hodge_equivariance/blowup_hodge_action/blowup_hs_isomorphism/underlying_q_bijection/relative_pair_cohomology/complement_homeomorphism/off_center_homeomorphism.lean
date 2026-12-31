module
public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import Hironaka.Scheme.BlowUp.Glue.Global
import Hironaka.Scheme.BlowUp.Glue.Trivial
import Hironaka.Scheme.BlowUp.ProductCenter
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.IdealSheafData

namespace HodgeAtoms

/-- A blow-up induces a homeomorphism on complex points away from its center. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.relative_pair_cohomology.complement_homeomorphism.off_center_homeomorphism"]
theorem relative_pair_cohomology_complement_homeomorphism_off_center

    {B X : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ))}
    (φ : B ⟶ X)
    (I : X.left.IdealSheafData)

    (hblowup : AlgebraicGeometry.IsBlowUp I φ.left) :

    let Z : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
      Over.mk (I.subschemeι ≫ X.hom)
    let i : Z ⟶ X := Over.homMk I.subschemeι rfl
    let zPoints : Set (AlgebraicGeometry.ComplexPoint X) :=
      Set.range (AlgebraicGeometry.Point.map i)
    let dPoints : Set (AlgebraicGeometry.ComplexPoint B) :=
      (AlgebraicGeometry.Point.map φ) ⁻¹' zPoints

    ∃ e : ↥dPointsᶜ ≃ₜ ↥zPointsᶜ,
      ∀ x : ↥dPointsᶜ, ((e x : AlgebraicGeometry.ComplexPoint X)) =
        AlgebraicGeometry.Point.map φ (x : AlgebraicGeometry.ComplexPoint B) := by
  intro Z i zPoints dPoints
  have hstd : IsBlowUp I (blowUpπ I) := blowUp.isBlowUp (I := I)
  obtain ⟨e, he, -⟩ := IsBlowUp.exists_iso hblowup hstd
  have hiso : IsIso (blowUpπ I ∣_ I.support.compl) :=
    blowUp.isIso_π_restrict_compl_support I
  have hz : ∀ z : ComplexPoint X,
      z ∈ zPoints ↔ Point.underlying z ∈ (I.support : Set X.left) := by
    intro z
    constructor
    · rintro ⟨w, rfl⟩
      rw [Point.underlying_map]
      simp only [Over.Hom.left, i, Over.homMk_left, ← range_subschemeι]
      exact ⟨Point.underlying w, rfl⟩
    · intro hzsup
      have hker : I.subschemeι.ker ≤ z.left.ker := by
        rw [ker_subschemeι]
        have hdom : (Over.mk (𝟙 (Spec ↧ℂ))).left = Spec ↧ℂ := Over.mk_left _
        have : Finite ((Over.mk (𝟙 (Spec ↧ℂ))).left) := by
          rw [hdom]
          infer_instance
        have : QuasiCompact z.left :=
          ⟨fun V _ _ => (Set.finite_univ.subset (Set.subset_univ _)).isCompact⟩
        have hunder : Point.underlying z = z.left (IsLocalRing.closedPoint ℂ) := rfl
        have hsup : z.left.ker.support ≤ I.support := by
          rw [← SetLike.coe_subset_coe, Scheme.Hom.support_ker]
          refine closure_minimal ?_ I.support.isClosed'
          rintro _ ⟨p, rfl⟩
          have : Subsingleton ((Over.mk (𝟙 (Spec ↧ℂ))).left) := by
            rw [hdom]
            infer_instance
          have hp : p = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
          simpa [hp, hunder] using hzsup
        have hrad : I ≤ z.left.ker.radical := by
          rw [← vanishingIdeal_support]
          exact (le_support_iff_le_vanishingIdeal).mp hsup
        refine hrad.trans ?_
        rw [le_def]
        intro U
        have hredS : IsReduced (Spec ↧ℂ) := inferInstance
        have hred : IsReduced ((Over.mk (𝟙 (Spec ↧ℂ))).left) := hdom.symm ▸ hredS
        simp only [radical_ideal, Scheme.Hom.ker_apply z.left U]
        intro s hs
        rw [Ideal.mem_radical_iff] at hs
        obtain ⟨n, hn⟩ := hs
        rw [RingHom.mem_ker] at hn ⊢
        exact (hred.component_reduced _).eq_zero _
          ⟨n, by simpa [map_pow] using hn⟩
      let wLift : Spec ↧ℂ ⟶ I.subscheme :=
        IsClosedImmersion.lift I.subschemeι z.left hker
      have hw : wLift ≫ I.subschemeι ≫ X.hom = 𝟙 (Spec ↧ℂ) := by
        rw [IsClosedImmersion.lift_fac_assoc]
        exact z.w
      refine ⟨Over.homMk wLift hw, ?_⟩
      apply Over.OverMorphism.ext
      simp only [Point.map, i, wLift, Over.comp_left, Over.Hom.left, Over.homMk_left,
        IsClosedImmersion.lift_fac]
  have hd : ∀ b : ComplexPoint B,
      b ∈ dPoints ↔ Point.underlying (Point.map φ b) ∈ (I.support : Set X.left) := by
    intro b
    change b ∈ Point.map φ ⁻¹' zPoints ↔ _
    simp only [Set.mem_preimage]
    exact hz _
  let W : X.left.Opens := I.support.compl
  let Bl : Over (Spec ↧ℂ) := Over.mk (blowUpπ I ≫ X.hom)
  let πOver : Bl ⟶ X := Over.homMk (blowUpπ I) (by simp [Bl, Over.mk_hom])
  let V : Bl.left.Opens := blowUpπ I ⁻¹ᵁ W
  let eOver : B ≅ Bl := Over.isoMk e (by
    simp only [Bl, Over.mk_hom]
    rw [← Category.assoc, he]
    exact φ.w)
  let hB : ComplexPoint B ≃ₜ ComplexPoint Bl := Point.isoMapHomeomorph eOver
  let eRes : ComplexPoint.openScheme Bl V ≅ ComplexPoint.openScheme X W :=
    Over.isoMk (asIso (blowUpπ I ∣_ W)) (by
      simp [ComplexPoint.openScheme, Bl, V, morphismRestrict_ι_assoc])
  let eOpen : ComplexPoint (ComplexPoint.openScheme Bl V) ≃ₜ
      ComplexPoint (ComplexPoint.openScheme X W) :=
    Point.isoMapHomeomorph eRes
  let eStd : {b : ComplexPoint Bl // b ∈ Point.overOpen V} ≃ₜ
      {z : ComplexPoint X // z ∈ Point.overOpen W} :=
    (ComplexPoint.openHomeomorph Bl V).symm.trans
      (eOpen.trans (ComplexPoint.openHomeomorph X W))
  have hWmem (x : X.left) : x ∈ W ↔ x ∉ (I.support : Set X.left) := by
    rw [← SetLike.mem_coe]
    rw [show (W : Set X.left) = (I.support : Set X.left)ᶜ from rfl, Set.mem_compl_iff]
  have hzc : zPointsᶜ = Point.overOpen W := by
    ext z
    rw [Set.mem_compl_iff, hz, Point.overOpen]
    change Point.underlying z ∉ (I.support : Set X.left) ↔ Point.underlying z ∈ W
    exact (hWmem _).symm
  have hdc : dPointsᶜ = Point.overOpen (φ.left ⁻¹ᵁ W) := by
    ext b
    rw [Set.mem_compl_iff, hd]
    have hmem : ¬ Point.underlying (Point.map φ b) ∈ (I.support : Set X.left) ↔
        Point.map φ b ∈ Point.overOpen W := by
      simpa [Set.mem_compl_iff, hz] using (Set.ext_iff.mp hzc (Point.map φ b))
    rw [hmem]
    exact (Point.mem_overOpen_map_iff φ b W).symm
  have hpull : eOver.hom.left ⁻¹ᵁ V = φ.left ⁻¹ᵁ W := by
    simp only [V, ← Scheme.Hom.comp_preimage]
    have hcomp : eOver.hom.left ≫ blowUpπ I = φ.left := by
      simp [eOver, he]
    rw [hcomp]
  have hpre : Point.overOpen (φ.left ⁻¹ᵁ W) = hB ⁻¹' Point.overOpen V := by
    ext b
    rw [Set.mem_preimage, show hB b = Point.map eOver.hom b from rfl,
      Point.mem_overOpen_map_iff, hpull]
  let eOff : {b : ComplexPoint B // b ∈ Point.overOpen (φ.left ⁻¹ᵁ W)} ≃ₜ
      {z : ComplexPoint X // z ∈ Point.overOpen W} :=
    (hB.sets hpre).trans eStd
  have hcoe {α : Type} [TopologicalSpace α] {s t : Set α} (h : s = t) (a : s) :
      ((Homeomorph.setCongr h a : t) : α) = (a : α) := by
    simp [Homeomorph.setCongr, Set.equivOfEq_apply]
  have hStd (y : {b : ComplexPoint Bl // b ∈ Point.overOpen V}) :
      (eStd y : ComplexPoint X) = Point.map πOver y.1 := by
    have hstep : eStd y =
        (ComplexPoint.openHomeomorph X W)
          (eOpen ((ComplexPoint.openHomeomorph Bl V).symm y)) := by
      simp [eStd, Homeomorph.trans_apply]
    rw [hstep]
    have hcoeOpen : ((ComplexPoint.openHomeomorph X W)
        (eOpen ((ComplexPoint.openHomeomorph Bl V).symm y)) : ComplexPoint X) =
        Point.map (ComplexPoint.openInclusion X W)
          (eOpen ((ComplexPoint.openHomeomorph Bl V).symm y)) := by
      simp [ComplexPoint.openHomeomorph, ComplexPoint.openEquiv_coe]
    rw [hcoeOpen]
    rw [show eOpen ((ComplexPoint.openHomeomorph Bl V).symm y) =
        Point.map eRes.hom ((ComplexPoint.openHomeomorph Bl V).symm y) from rfl]
    rw [← Point.map_comp_apply]
    have hfac : eRes.hom ≫ ComplexPoint.openInclusion X W =
        ComplexPoint.openInclusion Bl V ≫ πOver := by
      apply Over.OverMorphism.ext
      simp [eRes, ComplexPoint.openInclusion, πOver, morphismRestrict_ι, Bl, V]
    rw [hfac, Point.map_comp_apply]
    congr 1
    simp only [ComplexPoint.openHomeomorph]
    rw [← ComplexPoint.openEquiv_coe]
    exact congrArg Subtype.val ((ComplexPoint.openEquiv Bl V).right_inv y)
  have hoff (b : {b : ComplexPoint B // b ∈ Point.overOpen (φ.left ⁻¹ᵁ W)}) :
      (eOff b : ComplexPoint X) = Point.map φ b.1 := by
    have hbimg : (hB.sets hpre b : ComplexPoint Bl) = hB b.1 := by
      simp [Homeomorph.sets, Homeomorph.subtype, Equiv.subtypeEquiv_apply]
    have hstep : eOff b = eStd (hB.sets hpre b) := by
      simp [eOff, Homeomorph.trans_apply]
    rw [hstep, hStd, hbimg]
    rw [show hB b.1 = Point.map eOver.hom b.1 from rfl, ← Point.map_comp_apply]
    congr 1
    apply Over.OverMorphism.ext
    simp [eOver, πOver, he]
  refine ⟨(Homeomorph.setCongr hdc).trans (eOff.trans (Homeomorph.setCongr hzc.symm)), ?_⟩
  intro x
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply]
  calc
    ((Homeomorph.setCongr hzc.symm (eOff (Homeomorph.setCongr hdc x)) : _) :
        ComplexPoint X) =
      (eOff (Homeomorph.setCongr hdc x) : ComplexPoint X) :=
        hcoe hzc.symm _
    _ = Point.map φ (Homeomorph.setCongr hdc x : ComplexPoint B) :=
        hoff _
    _ = Point.map φ (x : ComplexPoint B) :=
        congrArg (Point.map φ) (hcoe hdc x)

end HodgeAtoms

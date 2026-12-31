module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.iff.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.postcomp_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
import HodgeAtoms.Nodes.«def».qrr_flow.grr.stable_point_iso
import HodgeAtoms.Nodes.«def».qrr_flow.tautological_point.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.vertical_slice_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.section_pairing
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stabilization_projection
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "D(" Y "," n "," β ")" => (degreeStableMapProperty Y n β).fullsubcategory

variable {Y A : SmoothProjectiveComplexVariety} {β : H₂(Y)} {δ : H₂(A)}
  {n : ℕ} {j : Y.over ⟶ A.over}

local notation "d(" F "," n "," β "," s ")" => (actualStabilizationStableRange F n β s).2.val
local notation "pt(" Y "," n "," β "," T "," ξ ")" =>
  SliceExtension.mk (F := D(Y,n,β)) (Comma.hom T) ξ

/-- If the contraction carries the extra point to an old marking, the corresponding point on the universal curve is that marking. -/
theorem qrrStabilizationMarked (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    (h : β ≠ 0 ∨ 3 ≤ n) (i : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let a := d(Y,n,β,h)
    ∀ (T : Over B₀) (ξ : D(Y,n+1,β).obj ⟨op T⟩),
      let z := (a.2.2.1.app ⟨op T⟩).toFunctor.obj ξ
      ξ.obj.of.obj.curve.marking 0 ≫ a.2.2.2 T ξ =
        ((a.1.app ⟨op T⟩).toFunctor.obj ξ).obj.of.obj.curve.marking i →
      yoneda.preimage (z.snd.val.section_.hom ≫ z.iso.inv.hom.iso.hom.1.left.hom) =
        z.fst.obj.of.obj.curve.marking i := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro a T ξ z hξ
  have spec : (actualStabilizationStableRange Y n β h).1 a :=
    (actualStabilizationStableRange Y n β h).2.property
  rw [actualStabilizationStableRange_spec] at spec
  unfold actualStabilizationStableRangeSpec project7Spec at spec
  obtain ⟨_, θ, _, _, _, _, _, sectionEq, _⟩ := spec
  let u := ((θ.hom.as.app ⟨op T⟩).toNatTrans.app ξ).down.hom.iso
  let l := u.hom.hom.curve
  have hl : l.hom ≫ u.inv.hom.curve.hom = 𝟙 _ := congrArg (fun f => f.hom.curve.hom) u.hom_inv_id
  have eq := (sectionEq T ξ).trans (hξ.trans (l.marking_comp_hom i).symm)
  have aux {B C E : Scheme.{0}} (x y : B ⟶ C) (l : C ⟶ E) (m : E ⟶ C)
      (he : l ≫ m = 𝟙 C) (e : x ≫ l = y ≫ l) : x = y := by
    simpa only [Category.assoc, he, Category.comp_id] using congrArg (· ≫ m) e
  exact aux _ _ _ _ hl eq

/-- Two stable maps whose extra points contract to the same marking are isomorphic whenever their stabilizations are isomorphic. -/
theorem qrrStabilizationIso (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    (h : β ≠ 0 ∨ 3 ≤ n) (i : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let a := d(Y,n,β,h)
    ∀ (T : Over B₀) (ξ η : D(Y,n+1,β).obj ⟨op T⟩),
      let F := (a.1.app ⟨op T⟩).toFunctor.obj ξ
      let G := (a.1.app ⟨op T⟩).toFunctor.obj η
      ξ.obj.of.obj.curve.marking 0 ≫ a.2.2.2 T ξ = F.obj.of.obj.curve.marking i →
      η.obj.of.obj.curve.marking 0 ≫ a.2.2.2 T η = G.obj.of.obj.curve.marking i →
      (F.obj.of.obj ≅ G.obj.of.obj) → Nonempty (ξ ≅ η) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro a T ξ η F G hξ hη e
  have spec : (actualStabilizationStableRange Y n β h).1 a :=
    (actualStabilizationStableRange Y n β h).2.property
  rw [actualStabilizationStableRange_spec] at spec
  unfold actualStabilizationStableRangeSpec project7Spec at spec
  obtain ⟨_, θ, _⟩ := spec
  let j : F.obj.of ≅ G.obj.of := ObjectProperty.isoMk _ e
  let k : F ≅ G := ObjectProperty.isoMk _ (Core.isoMk j)
  let U := (a.2.2.1.app ⟨op T⟩).toFunctor
  let x := U.obj ξ
  let y := U.obj η
  let t := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op T⟩)
  let u : x.fst ≅ y.fst := (t.app ξ) ≪≫ (ULiftHom.up : _ ⥤ ULiftHom.{1} _).mapIso k ≪≫ (t.app η).symm
  have hx := qrrStabilizationMarked Y n β h i T ξ hξ
  have hy := qrrStabilizationMarked Y n β h i T η hη
  obtain ⟨l,_⟩ := tautologicalCurve_iso_of_point Y n β T x y u
    ((congrArg (· ≫ u.hom.down.hom.iso.hom.hom.curve.hom) hx).trans
      ((u.hom.down.hom.iso.hom.hom.curve.marking_comp_hom i).trans hy.symm))
  have : U.IsEquivalence := actualStabilizationStableRange_eFirst_isEquivalence Y n β h T
  let m := U.preimageIso l
  exact ⟨⟨m.hom.down,m.inv.down,congrArg (fun f => f.down) m.hom_inv_id,
    congrArg (fun f => f.down) m.inv_hom_id⟩⟩

/-- The slice representative of a marked section stabilizes to the original family, with the extra point sent to the chosen marking. -/
theorem qrrSectionSlice (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    (h : β ≠ 0 ∨ 3 ≤ n) (i : Fin n) (s : ForgettingMarkedSection Y n β h i) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let a := d(Y,n,β,h)
    ∀ (T : Over B₀) (ξ : D(Y,n,β).obj ⟨op T⟩),
      ∃ η : D(Y,n+1,β).obj ⟨op T⟩,
        Nonempty ((s.hom.left.app ⟨op T.left⟩).toFunctor.obj pt(Y,n,β,T,ξ) ≅ pt(Y,n+1,β,T,η)) ∧
        Nonempty (((a.1.app ⟨op T⟩).toFunctor.obj η).obj.of.obj ≅ ξ.obj.of.obj) ∧
        η.obj.of.obj.curve.marking 0 ≫ a.2.2.2 T η =
          ((a.1.app ⟨op T⟩).toFunctor.obj η).obj.of.obj.curve.marking i := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro a T ξ
  obtain ⟨σ,⟨e⟩,k⟩ := forgettingMarkedSection_sliceLift Y n β h i s
  obtain ⟨u⟩ := k T.left T.hom
  obtain ⟨_,v,_,_,r,_⟩ := section_family_contraction_spec Y n β h i σ e T ξ
  exact ⟨_,⟨u.app ξ⟩,v,r⟩

/-- On a test scheme a closed embedding of targets carries a stable map with a duplicated marking to the same marked section of the postcomposed map. -/
theorem qrrSectionTransport 
    [AlgebraicGeometry.IsClosedImmersion j.left]
    (hy : β ≠ 0 ∨ 3 ≤ n) (ha : δ ≠ 0 ∨ 3 ≤ n) (i : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    letI := degreeStableMapProperty_isClosed A n δ
    letI := degreeStableMapProperty_isClosed A (n+1) δ
    let a := d(Y,n,β,hy)
    let b := d(A,n,δ,ha)
    ∀ (T : Over B₀) (ξ : D(Y,n,β).obj ⟨op T⟩) (η : D(Y,n+1,β).obj ⟨op T⟩)
      (χ : D(A,n,δ).obj ⟨op T⟩) (ψ ζ : D(A,n+1,δ).obj ⟨op T⟩),
      let G := ((a.1.app ⟨op T⟩).toFunctor.obj η).obj.of.obj
      let H := ((b.1.app ⟨op T⟩).toFunctor.obj ψ).obj.of.obj
      let u := qrrPostcompTarget Y A j T
      let hu := qrrPostcompTarget_snd Y A j T
      (G ≅ ξ.obj.of.obj) → η.obj.of.obj.curve.marking 0 ≫ a.2.2.2 T η = G.curve.marking i →
      (H ≅ χ.obj.of.obj) → ψ.obj.of.obj.curve.marking 0 ≫ b.2.2.2 T ψ = H.curve.marking i →
      (χ.obj.of.obj ≅ ξ.obj.of.obj.postcomp u hu) →
      (ζ.obj.of.obj ≅ η.obj.of.obj.postcomp u hu) → Nonempty (ζ ≅ ψ) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  have := degreeStableMapProperty_isClosed A n δ
  have := degreeStableMapProperty_isClosed A (n+1) δ
  intro a b T ξ η χ ψ ζ G H u hu g hg k hk c e
  have : AlgebraicGeometry.IsClosedImmersion u := qrrPostcompTarget_isClosedImmersion Y A j T
  obtain ⟨l,hl,_⟩ := mixedForgetVertical_sliceIso Y A n β δ hy ha T η ζ u hu
    (asIso e.hom.curve.hom) e.hom.curve.hom_comp_toBase e.hom.curve.marking_comp_hom e.hom.hom_comp_map
  let K := ((b.1.app ⟨op T⟩).toFunctor.obj ζ).obj.of.obj
  refine qrrStabilizationIso A n δ ha i T ζ ψ ?_ hk
    (l ≪≫ (PrestableMap.postcompFunctor u hu).mapIso g ≪≫ c.symm ≪≫ k.symm)
  have inj : Mono l.hom.curve.hom := by infer_instance
  have e0 : ζ.obj.of.obj.curve.marking 0 ≫ e.hom.curve.hom = η.obj.of.obj.curve.marking 0 :=
    e.hom.curve.marking_comp_hom 0
  apply (cancel_mono l.hom.curve.hom).mp
  exact (Category.assoc _ _ _).trans ((congrArg (ζ.obj.of.obj.curve.marking 0 ≫ ·) hl).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.2.2.2 T η) e0).trans
      (hg.trans (l.hom.curve.marking_comp_hom i).symm))))

/-- A marked section of the forgetful morphism commutes with postcomposition along a closed embedding of targets. -/
theorem qrrSectionPostcomp 
    [AlgebraicGeometry.IsClosedImmersion j.left]
    {hy : β ≠ 0 ∨ 3 ≤ n} {ha : δ ≠ 0 ∨ 3 ≤ n} {i : Fin n}
    (s : ForgettingMarkedSection Y n β hy i) (t : ForgettingMarkedSection A n δ ha i)
    {p : StackOver.Hom M(Y,n,β) M(A,n,δ)}
    {q : StackOver.Hom M(Y,n+1,β) M(A,n+1,δ)}
    (hp : QrrFlowGRRPostcomp j p) (hq : QrrFlowGRRPostcomp j q) :
    Nonempty ((s.hom.left ≫ q.left : M(Y,n,β).X.toSchPseudofunctor ⟶
      M(A,n+1,δ).X.toSchPseudofunctor) ≅ p.left ≫ t.hom.left) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  have := degreeStableMapProperty_isClosed A n δ
  have := degreeStableMapProperty_isClosed A (n+1) δ
  apply qrrStableSliceIso (stableMapDMRealization_dm A (n+1) δ)
  intro T ξ
  obtain ⟨χ,hχ,⟨c⟩⟩ := qrrSlicePostcomp hp T ξ
  obtain ⟨η,⟨v⟩,⟨g⟩,hg⟩ := qrrSectionSlice Y n β hy i s T ξ
  obtain ⟨ψ,⟨w⟩,⟨k⟩,hk⟩ := qrrSectionSlice A n δ ha i t T χ
  obtain ⟨ζ,hζ,⟨e⟩⟩ := qrrSlicePostcomp hq T η
  obtain ⟨f⟩ := qrrSectionTransport (j := j) hy ha i T ξ η χ ψ ζ g hg k hk c e
  exact ⟨(q.left.app ⟨op T.left⟩).toFunctor.mapIso v ≪≫ eqToIso hζ ≪≫
    (inclFibre (F := D(A,n+1,δ)) T.left T.hom).mapIso f ≪≫ w.symm ≪≫
    (t.hom.left.app ⟨op T.left⟩).toFunctor.mapIso (eqToIso hχ.symm)⟩

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_degree.contraction_descent_curve_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_degree.contraction_descent_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_degree.contraction_descent_map_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_degree.contraction_descent_preimage_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_degree.contraction_descent_section
public import StacksFrontier.AlgebraicGeometry.SegreProdIso.AwayGeom
public import StacksFrontier.AlgebraicGeometry.Flatness.Compactification.ProperSections
public import Mathlib.AlgebraicGeometry.Noetherian
public import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImage.RestrictionSupport
public import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CompositionPushPull
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.WeightedTrace.FibreIntegralBaseChange
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.BaseChange
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.AmpleRestrict
public import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImage.ProperRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.finite_type_model_existence
public import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.spec_map_factors_fg_subalgebra
public import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.exists_map_descends_fg_subalgebra
public import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.sections_descend_common_stage
public import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.spec_isLimit_fg_subalgebras
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
public import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CompletelyDecomposedCover
public import StacksFrontier.AlgebraicGeometry.Perfect.BaseChangeFour.ClosedImmersionBaseChangeOffImage
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

noncomputable abbrev baseFieldOver (K : Type) [Field K] [Algebra ℂ K] :
    Over (Spec (.of ℂ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ K)))

noncomputable abbrev subalgebraOver (K : Type) [Field K] [Algebra ℂ K]
    (B : Subalgebra ℂ K) : Over (Spec (.of ℂ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ B)))

noncomputable abbrev fieldToSubalgebraOver (K : Type) [Field K] [Algebra ℂ K]
    (B : Subalgebra ℂ K) : baseFieldOver K ⟶ subalgebraOver K B :=
  Over.homMk (Spec.map (CommRingCat.ofHom B.val.toRingHom))
    (by
      show Spec.map (CommRingCat.ofHom B.val.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ K))
      rw [← Spec.map_comp]
      congr 2)

/-- The base change to `S'` of the restriction of a morphism `r : X ⟶ Y` over `S` to the preimage
of an open `U ⊆ Y` is an isomorphism precisely when the restriction over `U` after base change is
an isomorphism. -/
theorem isIso_baseChange_open_pullback_iff
    {S S' X Y : Scheme.{u}} (b : S' ⟶ S)
    (πX : X ⟶ S) (πY : Y ⟶ S) (r : X ⟶ Y) (hr : r ≫ πY = πX)
    (U : Y.Opens) :
    let X' := pullback πX b
    let Y' := pullback πY b
    let r' : X' ⟶ Y' := pullback.map πX b πY b r (𝟙 S') (𝟙 S)
      (by simpa using hr.symm) (by simp)
    let U' : Y'.Opens := pullback.fst πY b ⁻¹ᵁ U
    IsIso (pullback.map b (pullback.fst r U.ι ≫ πX) b (U.ι ≫ πY)
        (𝟙 S') (pullback.snd r U.ι) (𝟙 S)
        (by simp)
        (by
          simp only [Category.comp_id]
          rw [← hr, ← Category.assoc, pullback.condition, Category.assoc])) ↔
      IsIso (pullback.snd r' U'.ι) := by
  classical
  intro X' Y' r' U'
  let P := pullback r U.ι
  let p1 : P ⟶ X := pullback.fst r U.ι
  let p2 : P ⟶ U := pullback.snd r U.ι
  have hp : p1 ≫ r = p2 ≫ U.ι := pullback.condition
  let W := pullback b (p1 ≫ πX)
  let w1 : W ⟶ S' := pullback.fst b (p1 ≫ πX)
  let w2 : W ⟶ P := pullback.snd b (p1 ≫ πX)
  have hw : w2 ≫ (p1 ≫ πX) = w1 ≫ b := pullback.condition.symm
  let Q := pullback b (U.ι ≫ πY)
  let q1 : Q ⟶ S' := pullback.fst b (U.ι ≫ πY)
  let q2 : Q ⟶ U := pullback.snd b (U.ι ≫ πY)
  have hq : q2 ≫ (U.ι ≫ πY) = q1 ≫ b := pullback.condition.symm
  have hπP : p1 ≫ πX = p2 ≫ (U.ι ≫ πY) := by
    calc p1 ≫ πX = p1 ≫ (r ≫ πY) := by rw [hr]
      _ = (p1 ≫ r) ≫ πY := (Category.assoc _ _ _).symm
      _ = (p2 ≫ U.ι) ≫ πY := by rw [hp]
      _ = p2 ≫ (U.ι ≫ πY) := Category.assoc _ _ _
  let a : W ⟶ Q := pullback.map b (p1 ≫ πX) b (U.ι ≫ πY)
    (𝟙 S') (pullback.snd r U.ι) (𝟙 S) (by simp)
    (by
      simp only [Category.comp_id]
      rw [← hr, ← Category.assoc, pullback.condition, Category.assoc])
  have ha1 : a ≫ q1 = w1 := by
    change pullback.map b (p1 ≫ πX) b (U.ι ≫ πY)
      (𝟙 S') (pullback.snd r U.ι) (𝟙 S) _ _ ≫ pullback.fst b (U.ι ≫ πY) = w1
    rw [Stacks.CategoryTheory.Limits.pullback.map_fst]
    simp [w1]
  have ha2 : a ≫ q2 = w2 ≫ p2 := by
    change pullback.map b (p1 ≫ πX) b (U.ι ≫ πY)
      (𝟙 S') (pullback.snd r U.ι) (𝟙 S) _ _ ≫ pullback.snd b (U.ι ≫ πY) = w2 ≫ p2
    rw [Stacks.CategoryTheory.Limits.pullback.map_snd]
  let x1 : X' ⟶ X := pullback.fst πX b
  let x2 : X' ⟶ S' := pullback.snd πX b
  have hx : x1 ≫ πX = x2 ≫ b := pullback.condition
  let y1 : Y' ⟶ Y := pullback.fst πY b
  let y2 : Y' ⟶ S' := pullback.snd πY b
  have hy : y1 ≫ πY = y2 ≫ b := pullback.condition
  have hr1 : r' ≫ y1 = x1 ≫ r := by
    change pullback.map πX b πY b r (𝟙 S') (𝟙 S) _ _ ≫ pullback.fst πY b =
      pullback.fst πX b ≫ r
    rw [Stacks.CategoryTheory.Limits.pullback.map_fst]
  have hr2 : r' ≫ y2 = x2 := by
    change pullback.map πX b πY b r (𝟙 S') (𝟙 S) _ _ ≫ pullback.snd πY b =
      pullback.snd πX b
    rw [Stacks.CategoryTheory.Limits.pullback.map_snd]
    simp
  let sqY : IsPullback y1 y2 πY b := IsPullback.of_hasPullback πY b
  have hQop : IsPullback (y1 ∣_ U) (U'.ι ≫ y2) (U.ι ≫ πY) b := by
    simpa [U'] using Stacks.AlgebraicGeometry.isPullback_morphismRestrict_comp sqY U
  let eCod : Q ≅ U' :=
    (pullbackSymmetry b (U.ι ≫ πY)).trans hQop.isoPullback.symm
  have heCod_fst : eCod.hom ≫ (y1 ∣_ U) = q2 := by
    change ((pullbackSymmetry b (U.ι ≫ πY)).hom ≫ hQop.isoPullback.inv) ≫ (y1 ∣_ U) = q2
    rw [Category.assoc, hQop.isoPullback_inv_fst, pullbackSymmetry_hom_comp_fst]
  have heCod_snd : eCod.hom ≫ (U'.ι ≫ y2) = q1 := by
    change ((pullbackSymmetry b (U.ι ≫ πY)).hom ≫ hQop.isoPullback.inv) ≫ (U'.ι ≫ y2) = q1
    rw [Category.assoc, hQop.isoPullback_inv_snd, pullbackSymmetry_hom_comp_snd]
  have heCod_ι_y1 : eCod.hom ≫ U'.ι ≫ y1 = q2 ≫ U.ι := by
    have h := morphismRestrict_ι y1 U
    calc eCod.hom ≫ U'.ι ≫ y1
        = eCod.hom ≫ ((y1 ∣_ U) ≫ U.ι) := by rw [h]
      _ = (eCod.hom ≫ (y1 ∣_ U)) ≫ U.ι := (Category.assoc _ _ _).symm
      _ = q2 ≫ U.ι := by rw [heCod_fst]
  let wX : W ⟶ X' := pullback.lift (w2 ≫ p1) w1 (by
    change (pullback.snd b (p1 ≫ πX) ≫ p1) ≫ πX =
      pullback.fst b (p1 ≫ πX) ≫ b
    rw [Category.assoc]
    exact hw)
  have hwX1 : wX ≫ x1 = w2 ≫ p1 := pullback.lift_fst _ _ _
  have hwX2 : wX ≫ x2 = w1 := pullback.lift_snd _ _ _
  let wU : W ⟶ U' := a ≫ eCod.hom
  have hsq : wX ≫ r' = wU ≫ U'.ι := by
    apply pullback.hom_ext (f := πY) (g := b)
    · change (wX ≫ r') ≫ y1 = (wU ≫ U'.ι) ≫ y1
      calc (wX ≫ r') ≫ y1 = (wX ≫ x1) ≫ r := by simp only [Category.assoc, hr1]
        _ = (w2 ≫ p1) ≫ r := by rw [hwX1]
        _ = (w2 ≫ p2) ≫ U.ι := by simp only [Category.assoc, hp]
        _ = (a ≫ q2) ≫ U.ι := by rw [← ha2]
        _ = a ≫ (q2 ≫ U.ι) := Category.assoc _ _ _
        _ = a ≫ (eCod.hom ≫ U'.ι ≫ y1) := by rw [heCod_ι_y1]
        _ = (wU ≫ U'.ι) ≫ y1 := by simp only [wU, Category.assoc]
    · change (wX ≫ r') ≫ y2 = (wU ≫ U'.ι) ≫ y2
      calc (wX ≫ r') ≫ y2 = wX ≫ x2 := by rw [Category.assoc, hr2]
        _ = w1 := hwX2
        _ = a ≫ q1 := ha1.symm
        _ = a ≫ (eCod.hom ≫ (U'.ι ≫ y2)) := by rw [heCod_snd]
        _ = (wU ≫ U'.ι) ≫ y2 := by simp only [wU, Category.assoc]
  have hIsoDom : IsIso (pullback.lift wX wU hsq) := by
    apply Stacks.AlgebraicGeometry.isIso_pullback_lift_of_isPullback
    refine IsPullback.mk' hsq ?_ ?_
    · intro T φ ψ hφ hψ
      apply pullback.hom_ext (f := b) (g := p1 ≫ πX)
      · change (φ ≫ w1) = (ψ ≫ w1)
        have := congrArg (fun k => k ≫ x2) hφ
        simpa only [Category.assoc, hwX2] using this
      · apply pullback.hom_ext (f := r) (g := U.ι)
        · change (φ ≫ w2) ≫ p1 = (ψ ≫ w2) ≫ p1
          have := congrArg (fun k => k ≫ x1) hφ
          simpa only [Category.assoc, hwX1] using this
        · change (φ ≫ w2) ≫ p2 = (ψ ≫ w2) ≫ p2
          have hwU : wU ≫ (y1 ∣_ U) = w2 ≫ p2 := by
            change (a ≫ eCod.hom) ≫ (y1 ∣_ U) = w2 ≫ p2
            rw [Category.assoc, heCod_fst, ha2]
          have h1 := congrArg (fun k => k ≫ (y1 ∣_ U)) hψ
          simp only [Category.assoc] at h1
          rw [hwU] at h1
          simpa only [Category.assoc] using h1
    · intro T a1 b1 hab
      let bQ : T ⟶ Q := b1 ≫ eCod.inv
      have hb1 : b1 = bQ ≫ eCod.hom := by
        dsimp [bQ]
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hproj : a1 ≫ r' = b1 ≫ U'.ι := hab
      have hS' : a1 ≫ x2 = bQ ≫ q1 := by
        calc a1 ≫ x2 = (a1 ≫ r') ≫ y2 := by rw [Category.assoc, hr2]
          _ = (b1 ≫ U'.ι) ≫ y2 := by rw [hproj]
          _ = ((bQ ≫ eCod.hom) ≫ U'.ι) ≫ y2 := by rw [hb1]
          _ = bQ ≫ (eCod.hom ≫ U'.ι ≫ y2) := by simp only [Category.assoc]
          _ = bQ ≫ q1 := by rw [heCod_snd]
      have hPcond : (a1 ≫ x1) ≫ r = (bQ ≫ q2) ≫ U.ι := by
        calc (a1 ≫ x1) ≫ r = a1 ≫ (x1 ≫ r) := Category.assoc _ _ _
          _ = a1 ≫ (r' ≫ y1) := by rw [hr1]
          _ = (a1 ≫ r') ≫ y1 := (Category.assoc _ _ _).symm
          _ = (b1 ≫ U'.ι) ≫ y1 := by rw [hproj]
          _ = ((bQ ≫ eCod.hom) ≫ U'.ι) ≫ y1 := by rw [hb1]
          _ = bQ ≫ (eCod.hom ≫ U'.ι ≫ y1) := by simp only [Category.assoc]
          _ = bQ ≫ (q2 ≫ U.ι) := by rw [heCod_ι_y1]
          _ = (bQ ≫ q2) ≫ U.ι := (Category.assoc _ _ _).symm
      let w2map : T ⟶ P := pullback.lift (a1 ≫ x1) (bQ ≫ q2) hPcond
      have hw2map1 : w2map ≫ p1 = a1 ≫ x1 := pullback.lift_fst _ _ _
      have hw2map2 : w2map ≫ p2 = bQ ≫ q2 := pullback.lift_snd _ _ _
      have hl_cond : (bQ ≫ q1) ≫ b = w2map ≫ (p1 ≫ πX) := by
        calc (bQ ≫ q1) ≫ b = (a1 ≫ x2) ≫ b := by rw [← hS']
          _ = a1 ≫ (x2 ≫ b) := Category.assoc _ _ _
          _ = a1 ≫ (x1 ≫ πX) := by rw [← hx]
          _ = (a1 ≫ x1) ≫ πX := (Category.assoc _ _ _).symm
          _ = (w2map ≫ p1) ≫ πX := by rw [hw2map1]
          _ = w2map ≫ (p1 ≫ πX) := Category.assoc _ _ _
      let l : T ⟶ W := pullback.lift (bQ ≫ q1) w2map hl_cond
      have hl1 : l ≫ w1 = bQ ≫ q1 := pullback.lift_fst _ _ _
      have hl2 : l ≫ w2 = w2map := pullback.lift_snd _ _ _
      refine ⟨l, ?_, ?_⟩
      · apply pullback.hom_ext (f := πX) (g := b)
        · change (l ≫ wX) ≫ x1 = a1 ≫ x1
          rw [Category.assoc, hwX1, ← Category.assoc, hl2, hw2map1]
        · change (l ≫ wX) ≫ x2 = a1 ≫ x2
          rw [Category.assoc, hwX2, hl1, hS']
      · have hwQ : l ≫ a = bQ := by
          apply pullback.hom_ext (f := b) (g := U.ι ≫ πY)
          · change (l ≫ a) ≫ q1 = bQ ≫ q1
            rw [Category.assoc, ha1, hl1]
          · change (l ≫ a) ≫ q2 = bQ ≫ q2
            rw [Category.assoc, ha2, ← Category.assoc, hl2, hw2map2]
        have hlU : l ≫ wU = bQ ≫ eCod.hom := by
          change l ≫ (a ≫ eCod.hom) = bQ ≫ eCod.hom
          rw [← Category.assoc, hwQ]
        have h1 : (l ≫ wU) ≫ eCod.inv = b1 ≫ eCod.inv := by
          rw [hlU]
          have hleft : (bQ ≫ eCod.hom) ≫ eCod.inv = bQ := by
            rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          have hright : (b1 ≫ eCod.inv) = bQ := by
            rw [hb1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          rw [hleft, hright]
        exact (cancel_mono eCod.inv).mp h1
  let eDom : W ≅ pullback r' U'.ι :=
    @asIso _ _ _ _ (pullback.lift wX wU hsq) hIsoDom
  have hcomm : a ≫ eCod.hom = eDom.hom ≫ pullback.snd r' U'.ι := by
    change a ≫ eCod.hom = pullback.lift wX wU hsq ≫ pullback.snd r' U'.ι
    rw [pullback.lift_snd]
  constructor
  · intro ha
    have hq_eq : pullback.snd r' U'.ι = eDom.inv ≫ a ≫ eCod.hom := by
      calc pullback.snd r' U'.ι = eDom.inv ≫ (eDom.hom ≫ pullback.snd r' U'.ι) := by
            rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        _ = eDom.inv ≫ (a ≫ eCod.hom) := by rw [hcomm]
        _ = eDom.inv ≫ a ≫ eCod.hom := rfl
    rw [hq_eq]
    infer_instance
  · intro hq
    change IsIso a
    have ha_eq : a = eDom.hom ≫ (pullback.snd r' U'.ι) ≫ eCod.inv := by
      calc a = (a ≫ eCod.hom) ≫ eCod.inv := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        _ = (eDom.hom ≫ pullback.snd r' U'.ι) ≫ eCod.inv := by rw [hcomm]
        _ = eDom.hom ≫ pullback.snd r' U'.ι ≫ eCod.inv := Category.assoc _ _ _
    rw [ha_eq]
    infer_instance

/-- Conjugating a morphism and an open immersion by isomorphisms preserves whether the second
projection of their pullback is an isomorphism. -/
theorem isIso_pullback_snd_of_isos
    {X' X Y' Y U' U : Scheme.{u}}
    (r' : X' ⟶ Y') (r : X ⟶ Y) (U'ι : U' ⟶ Y') (Uι : U ⟶ Y)
    (eX : X' ≅ X) (eY : Y' ≅ Y) (eU : U' ≅ U)
    (hr : r' ≫ eY.hom = eX.hom ≫ r)
    (hU : U'ι ≫ eY.hom = eU.hom ≫ Uι) :
    IsIso (pullback.snd r' U'ι) ↔ IsIso (pullback.snd r Uι) := by
  classical
  let a := pullback.map r' U'ι r Uι eX.hom eU.hom eY.hom hr hU
  let eA : pullback r' U'ι ≅ pullback r Uι :=
    @asIso _ _ _ _ a (by dsimp [a]; infer_instance)
  have ha : eA.hom ≫ pullback.snd r Uι = pullback.snd r' U'ι ≫ eU.hom := by
    change pullback.map r' U'ι r Uι eX.hom eU.hom eY.hom hr hU ≫
      pullback.snd r Uι = pullback.snd r' U'ι ≫ eU.hom
    rw [Stacks.CategoryTheory.Limits.pullback.map_snd]
  constructor
  · intro hq
    have h1 : IsIso (pullback.snd r' U'ι ≫ eU.hom) := inferInstance
    have hm : pullback.snd r Uι =
        eA.inv ≫ (pullback.snd r' U'ι ≫ eU.hom) := by
      rw [← ha, ← Category.assoc, eA.inv_hom_id, Category.id_comp]
    rw [hm]
    infer_instance
  · intro hm
    have hq : pullback.snd r' U'ι = eA.hom ≫ pullback.snd r Uι ≫ eU.inv := by
      calc pullback.snd r' U'ι
          = (pullback.snd r' U'ι ≫ eU.hom) ≫ eU.inv := by
              rw [Category.assoc, eU.hom_inv_id, Category.comp_id]
        _ = (eA.hom ≫ pullback.snd r Uι) ≫ eU.inv := by rw [← ha]
        _ = eA.hom ≫ pullback.snd r Uι ≫ eU.inv := Category.assoc _ _ _
    rw [hq]
    infer_instance

/-- Having descended the contraction morphism to a stage `A₃` and knowing the isomorphism over the
complement of the section after base change to `Spec K`, descend this to a further finite-type
stage `A₄`, keeping the contraction an isomorphism over the complement of the descended section. -/
theorem descend_stage4
    {K : Type u} [Field K] [Algebra ℂ K]
    (B0 : Subalgebra ℂ K) (hB0 : B0.FG)
    (A₃ : Subalgebra B0 K) (hA₃ : A₃.FG)
    (C₃ Y₃ : Scheme.{u})
    (πC₃ : C₃ ⟶ Spec (.of A₃)) (πY₃ : Y₃ ⟶ Spec (.of A₃))
    [AlgebraicGeometry.IsProper πY₃] [AlgebraicGeometry.IsProper πC₃]
    [LocallyOfFinitePresentation πC₃]
    (r₃ : C₃ ⟶ Y₃) (hr₃_snd : r₃ ≫ πY₃ = πC₃)
    (U₃ : Y₃.Opens)
    (XK YK : Scheme.{u}) (rK : XK ⟶ YK) (U_K : YK.Opens)
    (hIsoK : IsIso (pullback.snd rK U_K.ι))
    (eC3 : pullback πC₃ (Spec.map (CommRingCat.ofHom A₃.val.toRingHom)) ≅ XK)
    (eY3K : pullback πY₃ (Spec.map (CommRingCat.ofHom A₃.val.toRingHom)) ≅ YK)
    (r₃K : pullback πC₃ (Spec.map (CommRingCat.ofHom A₃.val.toRingHom)) ⟶
      pullback πY₃ (Spec.map (CommRingCat.ofHom A₃.val.toRingHom)))
    (hr₃K_eq : r₃K = pullback.map πC₃ (Spec.map (CommRingCat.ofHom A₃.val.toRingHom))
      πY₃ (Spec.map (CommRingCat.ofHom A₃.val.toRingHom)) r₃
      (𝟙 (Spec (.of K))) (𝟙 (Spec (.of A₃)))
      (by rw [Category.comp_id, hr₃_snd]) (by simp))
    (hcompat₃ : r₃K ≫ eY3K.hom = eC3.hom ≫ rK)
    (hUeq_open : (pullback.fst πY₃ (Spec.map (CommRingCat.ofHom A₃.val.toRingHom))) ⁻¹ᵁ U₃ =
      eY3K.hom ⁻¹ᵁ U_K) :
    ∃ (A₄ : Subalgebra B0 K) (hA₄ : A₄.FG) (hle34 : A₃ ≤ A₄),
      let rel₄ : Spec (.of A₄) ⟶ Spec (.of A₃) :=
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle34).toRingHom)
      let C₄ : Scheme := pullback πC₃ rel₄
      let Y₄ : Scheme := pullback πY₃ rel₄
      let r₄ : C₄ ⟶ Y₄ :=
        pullback.map πC₃ rel₄ πY₃ rel₄ r₃ (𝟙 (Spec (.of A₄))) (𝟙 (Spec (.of A₃)))
          (by rw [Category.comp_id, hr₃_snd]) (by simp)
      let U₄ : Y₄.Opens := pullback.fst πY₃ rel₄ ⁻¹ᵁ U₃
      IsIso (pullback.snd r₄ U₄.ι) := by
  classical
  let φ₃ : Spec (.of K) ⟶ Spec (.of A₃) :=
    Spec.map (CommRingCat.ofHom A₃.val.toRingHom)
  let U₃K : (pullback πY₃ φ₃).Opens := pullback.fst πY₃ φ₃ ⁻¹ᵁ U₃
  have hU₃K_eq : U₃K = eY3K.hom ⁻¹ᵁ U_K := hUeq_open
  let eU : U₃K.toScheme ≅ U_K.toScheme :=
    (Scheme.isoOfEq (pullback πY₃ φ₃) hU₃K_eq).trans (eY3K.hom.preimageIso U_K)
  have heU_ι : eU.hom ≫ U_K.ι = U₃K.ι ≫ eY3K.hom := by
    change ((Scheme.isoOfEq (pullback πY₃ φ₃) hU₃K_eq).hom ≫
      (eY3K.hom.preimageIso U_K).hom) ≫ U_K.ι = U₃K.ι ≫ eY3K.hom
    rw [Category.assoc, Scheme.Hom.preimageIso_hom_ι, ← Category.assoc,
      Scheme.isoOfEq_hom_ι]
  have hIso₃K : IsIso (pullback.snd r₃K U₃K.ι) :=
    (isIso_pullback_snd_of_isos r₃K rK U₃K.ι U_K.ι eC3 eY3K eU
      hcompat₃ heU_ι.symm).mpr hIsoK
  have hIsoKmap : IsIso (pullback.map φ₃
      (pullback.fst r₃ U₃.ι ≫ πC₃) φ₃ (U₃.ι ≫ πY₃)
      (𝟙 (Spec (.of K))) (pullback.snd r₃ U₃.ι) (𝟙 (Spec (.of A₃)))
      (by rw [Category.comp_id, Category.id_comp])
      (by
        calc (pullback.fst r₃ U₃.ι ≫ πC₃) ≫ 𝟙 (Spec (.of A₃))
            = pullback.fst r₃ U₃.ι ≫ πC₃ := Category.comp_id _
          _ = pullback.fst r₃ U₃.ι ≫ (r₃ ≫ πY₃) := by rw [hr₃_snd]
          _ = (pullback.fst r₃ U₃.ι ≫ r₃) ≫ πY₃ := (Category.assoc _ _ _).symm
          _ = (pullback.snd r₃ U₃.ι ≫ U₃.ι) ≫ πY₃ := by
              rw [pullback.condition]
          _ = pullback.snd r₃ U₃.ι ≫ (U₃.ι ≫ πY₃) := Category.assoc _ _ _)) := by
    refine (isIso_baseChange_open_pullback_iff (b := φ₃) (πX := πC₃)
      (πY := πY₃) (r := r₃) hr₃_snd U₃).mpr ?_
    rw [← hr₃K_eq]
    exact hIso₃K
  have hftB0 : Algebra.FiniteType ℂ B0 := (Subalgebra.fg_iff_finiteType B0).1 hB0
  have hftA₃ : Algebra.FiniteType B0 A₃ := (Subalgebra.fg_iff_finiteType A₃).1 hA₃
  have hftA₃C : Algebra.FiniteType ℂ A₃ := Algebra.FiniteType.trans hftB0 hftA₃
  haveI : IsNoetherianRing A₃ := Algebra.FiniteType.isNoetherianRing ℂ A₃
  haveI : AlgebraicGeometry.IsNoetherian (Spec (.of A₃)) := inferInstance
  haveI hNoethY₃ : AlgebraicGeometry.IsNoetherian Y₃ :=
    Stacks.Compactification.isNoetherian_of_isProper πY₃
  haveI hNoethC₃ : AlgebraicGeometry.IsNoetherian C₃ :=
    Stacks.Compactification.isNoetherian_of_isProper πC₃
  haveI : CompactSpace ↥Y₃ := hNoethY₃.toCompactSpace
  haveI : QuasiSeparatedSpace ↥Y₃ :=
    hNoethY₃.toIsLocallyNoetherian.quasiSeparatedSpace
  haveI : CompactSpace ↥C₃ := hNoethC₃.toCompactSpace
  haveI : QuasiSeparatedSpace ↥C₃ :=
    hNoethC₃.toIsLocallyNoetherian.quasiSeparatedSpace
  haveI : AlgebraicGeometry.IsNoetherian U₃.toScheme :=
    Stacks.AmpleRestrict.isNoetherian_opens_toScheme U₃
  haveI : CompactSpace ↥U₃.toScheme :=
    Stacks.AmpleRestrict.compactSpace_opens_toScheme U₃
  haveI : QuasiSeparatedSpace ↥U₃.toScheme :=
    (Stacks.AmpleRestrict.isNoetherian_opens_toScheme U₃).toIsLocallyNoetherian.quasiSeparatedSpace
  haveI : AlgebraicGeometry.IsNoetherian (pullback r₃ U₃.ι) :=
    Stacks.Duality.isNoetherian_of_isOpenImmersion (pullback.fst r₃ U₃.ι)
  haveI : CompactSpace ↥(pullback r₃ U₃.ι) :=
    (inferInstance : AlgebraicGeometry.IsNoetherian (pullback r₃ U₃.ι)).toCompactSpace
  haveI : QuasiSeparatedSpace ↥(pullback r₃ U₃.ι) :=
    (inferInstance : AlgebraicGeometry.IsNoetherian (pullback r₃ U₃.ι)).toIsLocallyNoetherian.quasiSeparatedSpace
  have heq_lft : pullback.snd r₃ U₃.ι ≫ (U₃.ι ≫ πY₃) =
      pullback.fst r₃ U₃.ι ≫ πC₃ := by
    calc pullback.snd r₃ U₃.ι ≫ (U₃.ι ≫ πY₃)
        = (pullback.snd r₃ U₃.ι ≫ U₃.ι) ≫ πY₃ := (Category.assoc _ _ _).symm
      _ = (pullback.fst r₃ U₃.ι ≫ r₃) ≫ πY₃ := by rw [← pullback.condition]
      _ = pullback.fst r₃ U₃.ι ≫ πC₃ := by rw [Category.assoc, hr₃_snd]
  haveI : LocallyOfFiniteType (pullback.fst r₃ U₃.ι ≫ πC₃) := inferInstance
  haveI : LocallyOfFiniteType (pullback.snd r₃ U₃.ι ≫ (U₃.ι ≫ πY₃)) := by
    rw [heq_lft]
    infer_instance
  haveI : LocallyOfFiniteType (pullback.snd r₃ U₃.ι) :=
    AlgebraicGeometry.locallyOfFiniteType_of_comp (pullback.snd r₃ U₃.ι) (U₃.ι ≫ πY₃)
  haveI : LocallyOfFinitePresentation (pullback.snd r₃ U₃.ι) :=
    (AlgebraicGeometry.LocallyOfFinitePresentation.iff_locallyOfFiniteType).mpr inferInstance
  obtain ⟨A₄, hA₄, hle34, hIsoStage⟩ :=
    descendIsoPullbackMap B0 K A₃ hA₃ C₃ Y₃ πC₃ πY₃ r₃ hr₃_snd U₃ hIsoKmap
  let rel₄ : Spec (.of A₄) ⟶ Spec (.of A₃) :=
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle34).toRingHom)
  let C₄ : Scheme := pullback πC₃ rel₄
  let Y₄ : Scheme := pullback πY₃ rel₄
  let r₄ : C₄ ⟶ Y₄ :=
    pullback.map πC₃ rel₄ πY₃ rel₄ r₃ (𝟙 (Spec (.of A₄))) (𝟙 (Spec (.of A₃)))
      (by rw [Category.comp_id, hr₃_snd]) (by simp)
  let U₄ : Y₄.Opens := pullback.fst πY₃ rel₄ ⁻¹ᵁ U₃
  have hIso₄ : IsIso (pullback.snd r₄ U₄.ι) := by
    refine (isIso_baseChange_open_pullback_iff (b := rel₄) (πX := πC₃)
      (πY := πY₃) (r := r₃) hr₃_snd U₃).mp ?_
    simpa only [rel₄] using hIsoStage
  exact ⟨A₄, hA₄, hle34, hIso₄⟩


universe u

noncomputable abbrev specIncl {K : Type u} [Field K] [Algebra ℂ K] {B0 : Subalgebra ℂ K}
    {A B : Subalgebra B0 K} (h : A ≤ B) : Spec (.of B) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h).toRingHom)

noncomputable abbrev specAlg {K : Type u} [Field K] [Algebra ℂ K] (B0 : Subalgebra ℂ K)
    (A : Subalgebra B0 K) : Spec (.of A) ⟶ Spec (.of B0) :=
  Spec.map (CommRingCat.ofHom (algebraMap B0 A))

noncomputable abbrev chC1 {X0 S0 S1 : Scheme.{u}} (πX : X0 ⟶ S0) (φ : S1 ⟶ S0) : Scheme.{u} :=
  pullback πX φ

noncomputable abbrev chπC1 {X0 S0 S1 : Scheme.{u}} (πX : X0 ⟶ S0) (φ : S1 ⟶ S0) :
    chC1 πX φ ⟶ S1 := pullback.snd πX φ

noncomputable abbrev chC2 {X0 S0 S1 S2 : Scheme.{u}} (πX : X0 ⟶ S0) (φ : S1 ⟶ S0)
    (rel₂ : S2 ⟶ S1) : Scheme.{u} := pullback (chπC1 πX φ) rel₂

noncomputable abbrev chπC2 {X0 S0 S1 S2 : Scheme.{u}} (πX : X0 ⟶ S0) (φ : S1 ⟶ S0)
    (rel₂ : S2 ⟶ S1) : chC2 πX φ rel₂ ⟶ S2 := pullback.snd (chπC1 πX φ) rel₂

noncomputable abbrev chC3 {X0 S0 S1 S2 S3 : Scheme.{u}} (πX : X0 ⟶ S0) (φ : S1 ⟶ S0)
    (rel₂ : S2 ⟶ S1) (rel₃ : S3 ⟶ S2) : Scheme.{u} := pullback (chπC2 πX φ rel₂) rel₃

noncomputable abbrev chπC3 {X0 S0 S1 S2 S3 : Scheme.{u}} (πX : X0 ⟶ S0) (φ : S1 ⟶ S0)
    (rel₂ : S2 ⟶ S1) (rel₃ : S3 ⟶ S2) : chC3 πX φ rel₂ rel₃ ⟶ S3 :=
  pullback.snd (chπC2 πX φ rel₂) rel₃

def HMapC2Prop {S₀ S₁ S₂ X0 Y0 Z : Scheme.{u}}
    (πX : X0 ⟶ S₀) (φ : S₁ ⟶ S₀) (rel₂ : S₂ ⟶ S₁)
    (f₁ : chC1 πX φ ⟶ Y0) (mξ0 : X0 ⟶ Z) (mζ0 : Y0 ⟶ Z) : Prop :=
  pullback.fst (chπC1 πX φ) rel₂ ≫ f₁ ≫ mζ0 =
    pullback.fst (chπC1 πX φ) rel₂ ≫ pullback.fst πX φ ≫ mξ0

/-- Once the contraction has been descended to `A₄` with the isomorphism over the complement of
the section, reconstruct the final finite-type model over `(A₄).restrictScalars ℂ`. -/
theorem finish_stage4
    (V : AlgebraicGeometry.SmoothProjectiveComplexVariety) (n n' : ℕ)
    (K : Type) [Field K] [Algebra ℂ K]
    (ξK : (Stack.markedMapSlicePseudofunctor V.structureMap n).obj
      (LocallyDiscrete.mk (op (baseFieldOver K))))
    (ζK : (Stack.markedMapSlicePseudofunctor V.structureMap n').obj
      (LocallyDiscrete.mk (op (baseFieldOver K))))
    (B0 : Subalgebra ℂ K) (hB0 : B0.FG)
    (ξ0 : (Stack.markedMapSlicePseudofunctor V.structureMap n).obj
      (LocallyDiscrete.mk (op (subalgebraOver K B0))))
    (ζ0 : (Stack.markedMapSlicePseudofunctor V.structureMap n').obj
      (LocallyDiscrete.mk (op (subalgebraOver K B0))))
    (eξ0 : ((Stack.markedMapSlicePseudofunctor V.structureMap n).map
        ((fieldToSubalgebraOver K B0).op.toLoc)).toFunctor.obj ξ0 ≅ ξK)
    (eζ0 : ((Stack.markedMapSlicePseudofunctor V.structureMap n').map
        ((fieldToSubalgebraOver K B0).op.toLoc)).toFunctor.obj ζ0 ≅ ζK)
    (isoSpec : Spec (.of (⊥ : Subalgebra B0 K)) ≅ Spec (.of B0))
    (πX : ξ0.of.obj.curve.total ⟶ Spec (.of (⊥ : Subalgebra B0 K)))
    (heqP1' : πX ≫ isoSpec.hom = ξ0.of.obj.curve.toBase)
    (A₁ : Subalgebra B0 K)
    (φ₁inc : Spec (.of A₁) ⟶ Spec (.of (⊥ : Subalgebra B0 K)))
    (hφ₁inc_t : φ₁inc ≫ isoSpec.hom = specAlg B0 A₁)
    (f₁ : chC1 πX φ₁inc ⟶ ζ0.of.obj.curve.total)
    (hf₁base : f₁ ≫ ζ0.of.obj.curve.toBase = chπC1 πX φ₁inc ≫ specAlg B0 A₁)
    (A₂ : Subalgebra B0 K) (hle12 : A₁ ≤ A₂)
    (hmapC2 : HMapC2Prop πX φ₁inc (specIncl hle12) f₁
      (ξ0.of.obj.map ≫ pullback.fst V.structureMap (subalgebraOver K B0).hom)
      (ζ0.of.obj.map ≫ pullback.fst V.structureMap (subalgebraOver K B0).hom))
    (A₃ : Subalgebra B0 K) (hA₃ : A₃.FG) (hle23 : A₂ ≤ A₃)
    (r₁ : chC1 πX φ₁inc ⟶ chC1 ζ0.of.obj.curve.toBase (specAlg B0 A₁))
    (hr₁_fst : r₁ ≫ pullback.fst ζ0.of.obj.curve.toBase (specAlg B0 A₁) = f₁)
    (r₂ : chC2 πX φ₁inc (specIncl hle12) ⟶
      chC2 ζ0.of.obj.curve.toBase (specAlg B0 A₁) (specIncl hle12))
    (hr₂_fst : r₂ ≫ pullback.fst (chπC1 ζ0.of.obj.curve.toBase (specAlg B0 A₁))
        (specIncl hle12) =
      pullback.fst (chπC1 πX φ₁inc) (specIncl hle12) ≫ r₁)
    (r₃ : chC3 πX φ₁inc (specIncl hle12) (specIncl hle23) ⟶
      chC3 ζ0.of.obj.curve.toBase (specAlg B0 A₁) (specIncl hle12) (specIncl hle23))
    (hr₃_snd : r₃ ≫ chπC3 ζ0.of.obj.curve.toBase (specAlg B0 A₁)
        (specIncl hle12) (specIncl hle23) =
      chπC3 πX φ₁inc (specIncl hle12) (specIncl hle23))
    (hr₃_fst : r₃ ≫ pullback.fst (chπC2 ζ0.of.obj.curve.toBase (specAlg B0 A₁)
        (specIncl hle12)) (specIncl hle23) =
      pullback.fst (chπC2 πX φ₁inc (specIncl hle12)) (specIncl hle23) ≫ r₂)
    (p₃ : Spec (.of A₃) ⟶ chC3 ζ0.of.obj.curve.toBase (specAlg B0 A₁)
      (specIncl hle12) (specIncl hle23))
    (hp₃ : p₃ ≫ chπC3 ζ0.of.obj.curve.toBase (specAlg B0 A₁)
        (specIncl hle12) (specIncl hle23) = 𝟙 (Spec (.of A₃)))
    (U₃ : (chC3 ζ0.of.obj.curve.toBase (specAlg B0 A₁)
      (specIncl hle12) (specIncl hle23)).Opens)
    (hU₃ : (U₃ : Set (chC3 ζ0.of.obj.curve.toBase (specAlg B0 A₁)
      (specIncl hle12) (specIncl hle23))) = (Set.range p₃)ᶜ)
    (A₄ : Subalgebra B0 K) (hA₄ : A₄.FG) (hle34 : A₃ ≤ A₄)
    (hIso₄ : IsIso (pullback.snd
      (pullback.map (chπC3 πX φ₁inc (specIncl hle12) (specIncl hle23))
        (specIncl hle34)
        (chπC3 ζ0.of.obj.curve.toBase (specAlg B0 A₁) (specIncl hle12) (specIncl hle23))
        (specIncl hle34) r₃ (𝟙 (Spec (.of A₄))) (𝟙 (Spec (.of A₃)))
        (by rw [Category.comp_id, hr₃_snd]) (by simp))
      (pullback.fst
        (chπC3 ζ0.of.obj.curve.toBase (specAlg B0 A₁) (specIncl hle12) (specIncl hle23))
        (specIncl hle34) ⁻¹ᵁ U₃).ι)) :
    ∃ (B : Subalgebra ℂ K) (_ : B.FG),
      let TB : Over (Spec (.of ℂ)) :=
        Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ B)))
      let ι : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ K))) ⟶ TB :=
        Over.homMk (Spec.map (CommRingCat.ofHom B.val.toRingHom))
          (by
            show Spec.map (CommRingCat.ofHom B.val.toRingHom) ≫
                Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) =
              Spec.map (CommRingCat.ofHom (algebraMap ℂ K))
            rw [← Spec.map_comp]
            congr 2)
      ∃ (ξB : (Stack.markedMapSlicePseudofunctor V.structureMap n).obj
            (LocallyDiscrete.mk (op TB)))
        (ζB : (Stack.markedMapSlicePseudofunctor V.structureMap n').obj
            (LocallyDiscrete.mk (op TB))),
        Nonempty (((Stack.markedMapSlicePseudofunctor V.structureMap n).map
            ι.op.toLoc).toFunctor.obj ξB ≅ ξK) ∧
        Nonempty (((Stack.markedMapSlicePseudofunctor V.structureMap n').map
            ι.op.toLoc).toFunctor.obj ζB ≅ ζK) ∧
        ∃ (rB : ξB.of.obj.curve.total ⟶ ζB.of.obj.curve.total)
          (hbaseB : rB ≫ ζB.of.obj.curve.toBase = ξB.of.obj.curve.toBase)
          (_hmapB : rB ≫ ζB.of.obj.map ≫ pullback.fst V.structureMap TB.hom =
            ξB.of.obj.map ≫ pullback.fst V.structureMap TB.hom)
          (pB : TB.left ⟶ ζB.of.obj.curve.total)
          (hpB : pB ≫ ζB.of.obj.curve.toBase = 𝟙 TB.left),
          ∃ U_B : ζB.of.obj.curve.total.Opens,
            (U_B : Set ζB.of.obj.curve.total) = (Set.range pB)ᶜ ∧
            IsIso (pullback.snd rB U_B.ι) := by
  classical
  let Fξ := Stack.markedMapSlicePseudofunctor V.structureMap n
  let Fζ := Stack.markedMapSlicePseudofunctor V.structureMap n'
  let SK : Over (Spec (.of ℂ)) := baseFieldOver K
  let TB0 : Over (Spec (.of ℂ)) := subalgebraOver K B0
  let X0 : Scheme := ξ0.of.obj.curve.total
  let Y0 : Scheme := ζ0.of.obj.curve.total
  let πX0 : X0 ⟶ Spec (.of B0) := ξ0.of.obj.curve.toBase
  let πY0 : Y0 ⟶ Spec (.of B0) := ζ0.of.obj.curve.toBase
  let t₁ : Spec (.of A₁) ⟶ Spec (.of B0) := specAlg B0 A₁
  let C₁ : Scheme := pullback πX φ₁inc
  let πC₁ : C₁ ⟶ Spec (.of A₁) := pullback.snd πX φ₁inc
  let Y₁ : Scheme := pullback πY0 t₁
  let πY₁ : Y₁ ⟶ Spec (.of A₁) := pullback.snd πY0 t₁
  let rel₂ : Spec (.of A₂) ⟶ Spec (.of A₁) := specIncl hle12
  let C₂ : Scheme := pullback πC₁ rel₂
  let πC₂ : C₂ ⟶ Spec (.of A₂) := pullback.snd πC₁ rel₂
  let Y₂ : Scheme := pullback πY₁ rel₂
  let πY₂ : Y₂ ⟶ Spec (.of A₂) := pullback.snd πY₁ rel₂
  let rel₃ : Spec (.of A₃) ⟶ Spec (.of A₂) := specIncl hle23
  let C₃ : Scheme := pullback πC₂ rel₃
  let πC₃ : C₃ ⟶ Spec (.of A₃) := pullback.snd πC₂ rel₃
  let Y₃ : Scheme := pullback πY₂ rel₃
  let πY₃ : Y₃ ⟶ Spec (.of A₃) := pullback.snd πY₂ rel₃
  let rel₄ : Spec (.of A₄) ⟶ Spec (.of A₃) := specIncl hle34
  let C₄ : Scheme := pullback πC₃ rel₄
  let πC₄ : C₄ ⟶ Spec (.of A₄) := pullback.snd πC₃ rel₄
  let Y₄ : Scheme := pullback πY₃ rel₄
  let πY₄ : Y₄ ⟶ Spec (.of A₄) := pullback.snd πY₃ rel₄
  let r₄ : C₄ ⟶ Y₄ :=
    pullback.map πC₃ rel₄ πY₃ rel₄ r₃ (𝟙 (Spec (.of A₄))) (𝟙 (Spec (.of A₃)))
      (by rw [Category.comp_id, hr₃_snd]) (by simp)
  have hr₄_snd : r₄ ≫ πY₄ = πC₄ := by
    change pullback.map πC₃ rel₄ πY₃ rel₄ r₃ (𝟙 (Spec (.of A₄))) (𝟙 (Spec (.of A₃)))
      _ _ ≫ pullback.snd πY₃ rel₄ = pullback.snd πC₃ rel₄
    rw [Stacks.CategoryTheory.Limits.pullback.map_snd]
    simp
  let U₄ : Y₄.Opens := pullback.fst πY₃ rel₄ ⁻¹ᵁ U₃
  have hp₃' : p₃ ≫ πY₃ = 𝟙 (Spec (.of A₃)) := hp₃
  let p₄ : Spec (.of A₄) ⟶ Y₄ :=
    pullback.lift (rel₄ ≫ p₃) (𝟙 (Spec (.of A₄)))
      (by simp only [Category.assoc, hp₃', Category.comp_id, Category.id_comp])
  have hp₄ : p₄ ≫ πY₄ = 𝟙 (Spec (.of A₄)) := pullback.lift_snd _ _ _
  have hU₄ : (U₄ : Set Y₄) = (Set.range p₄)ᶜ := by
    have h := preimage_complement_range_section B0 K A₃ hA₃ A₄ hA₄ hle34
      Y₃ πY₃ p₃ hp₃ U₃ hU₃
    simpa [specIncl, rel₄, Y₄, p₄, U₄] using h
  let B : Subalgebra ℂ K := A₄.restrictScalars ℂ
  have hB : B.FG := by
    rw [Subalgebra.fg_def] at hB0 hA₄
    obtain ⟨t0, ht0fin, ht0⟩ := hB0
    obtain ⟨t1, ht1fin, ht1⟩ := hA₄
    rw [Subalgebra.fg_def]
    refine ⟨t0 ∪ t1, ht0fin.union ht1fin, ?_⟩
    rw [Algebra.adjoin_union_eq_adjoin_adjoin]
    rw [ht0, ht1]
  have hB0leB : B0 ≤ B := by
    intro x hx
    change x ∈ A₄
    have hx' : algebraMap B0 K ⟨x, hx⟩ = x := rfl
    rw [← hx']
    exact A₄.algebraMap_mem ⟨x, hx⟩
  let inclB0 : B0 →+* B := (Subalgebra.inclusion hB0leB).toRingHom
  let TB : Over (Spec (.of ℂ)) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ B)))
  let ιB0 : SK ⟶ TB0 := fieldToSubalgebraOver K B0
  let ιK : SK ⟶ TB :=
    Over.homMk (Spec.map (CommRingCat.ofHom B.val.toRingHom))
      (by
        show Spec.map (CommRingCat.ofHom B.val.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ K))
        rw [← Spec.map_comp]
        congr 2)
  let tBleft : Spec (.of A₄) ⟶ Spec (.of B0) :=
    Spec.map (CommRingCat.ofHom inclB0)
  let tB : TB ⟶ TB0 :=
    Over.homMk tBleft
      (by
        show tBleft ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B0)) =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ B))
        dsimp only [tBleft, inclB0]
        rw [← Spec.map_comp]
        congr 2)
  have hcompBt : ιK ≫ tB = ιB0 := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom B.val.toRingHom) ≫
        Spec.map (CommRingCat.ofHom inclB0) =
      Spec.map (CommRingCat.ofHom B0.val.toRingHom)
    rw [← Spec.map_comp]
    congr 2
  let ξB : Fξ.obj (LocallyDiscrete.mk (op TB)) :=
    (Fξ.map tB.op.toLoc).toFunctor.obj ξ0
  let ζB : Fζ.obj (LocallyDiscrete.mk (op TB)) :=
    (Fζ.map tB.op.toLoc).toFunctor.obj ζ0
  let eξB : (Fξ.map ιK.op.toLoc).toFunctor.obj ξB ≅ ξK :=
    asIso ((Fξ.mapComp tB.op.toLoc ιK.op.toLoc).symm.hom.toNatTrans.app ξ0) ≪≫
      eqToIso (congrArg (fun q : SK ⟶ TB0 =>
        (Fξ.map q.op.toLoc).toFunctor.obj ξ0) hcompBt) ≪≫ eξ0
  let eζB : (Fζ.map ιK.op.toLoc).toFunctor.obj ζB ≅ ζK :=
    asIso ((Fζ.mapComp tB.op.toLoc ιK.op.toLoc).symm.hom.toNatTrans.app ζ0) ≪≫
      eqToIso (congrArg (fun q : SK ⟶ TB0 =>
        (Fζ.map q.op.toLoc).toFunctor.obj ζ0) hcompBt) ≪≫ eζ0
  have hs4t1 : ((rel₄ ≫ rel₃) ≫ rel₂) ≫ t₁ = tBleft := by
    dsimp [rel₄, rel₃, rel₂, t₁, tBleft, inclB0, specIncl, specAlg]
    simp only [← Spec.map_comp]
    congr 1
  have hr₄_fst : r₄ ≫ pullback.fst πY₃ rel₄ =
      pullback.fst πC₃ rel₄ ≫ r₃ := by
    change pullback.map πC₃ rel₄ πY₃ rel₄ r₃ (𝟙 (Spec (.of A₄))) (𝟙 (Spec (.of A₃)))
      _ _ ≫ pullback.fst πY₃ rel₄ = pullback.fst πC₃ rel₄ ≫ r₃
    rw [Stacks.CategoryTheory.Limits.pullback.map_fst]
  let s₄ : Spec (.of A₄) ⟶ Spec (.of A₁) := (rel₄ ≫ rel₃) ≫ rel₂
  let eX4a := pullbackLeftPullbackSndIso πC₂ rel₃ rel₄
  let eX4b := pullbackLeftPullbackSndIso πC₁ rel₂ (rel₄ ≫ rel₃)
  let eX4c := pullbackLeftPullbackSndIso πX φ₁inc s₄
  let eXspecHom : pullback πX (s₄ ≫ φ₁inc) ⟶ pullback πX0 (s₄ ≫ t₁) :=
    pullback.map πX (s₄ ≫ φ₁inc) πX0 (s₄ ≫ t₁)
      (𝟙 X0) (𝟙 (Spec (.of A₄))) isoSpec.hom
      (by simpa only [Category.id_comp, X0, πX0] using heqP1')
      (by
        calc (s₄ ≫ φ₁inc) ≫ isoSpec.hom
            = s₄ ≫ (φ₁inc ≫ isoSpec.hom) := Category.assoc _ _ _
          _ = s₄ ≫ t₁ := by rw [hφ₁inc_t]
          _ = 𝟙 (Spec (.of A₄)) ≫ (s₄ ≫ t₁) := (Category.id_comp _).symm)
  have hXspecIso : IsIso eXspecHom := by
    dsimp only [eXspecHom]
    exact CategoryTheory.Limits.pullback.map_isIso _ _ _ _ _ _ _
      (by simpa only [Category.id_comp, X0, πX0] using heqP1')
      (by
        calc (s₄ ≫ φ₁inc) ≫ isoSpec.hom
            = s₄ ≫ (φ₁inc ≫ isoSpec.hom) := Category.assoc _ _ _
          _ = s₄ ≫ t₁ := by rw [hφ₁inc_t]
          _ = 𝟙 (Spec (.of A₄)) ≫ (s₄ ≫ t₁) := (Category.id_comp _).symm)
  let eXspec : pullback πX (s₄ ≫ φ₁inc) ≅ pullback πX0 (s₄ ≫ t₁) :=
    @asIso _ _ _ _ eXspecHom hXspecIso
  let eXcongr := pullback.congrHom (rfl : πX0 = πX0) hs4t1
  let eXB : C₄ ≅ pullback πX0 tBleft :=
    eX4a.trans (eX4b.trans (eX4c.trans (eXspec.trans eXcongr)))
  let eY4a := pullbackLeftPullbackSndIso πY₂ rel₃ rel₄
  let eY4b := pullbackLeftPullbackSndIso πY₁ rel₂ (rel₄ ≫ rel₃)
  let eY4c := pullbackLeftPullbackSndIso πY0 t₁ s₄
  let eYcongr := pullback.congrHom (rfl : πY0 = πY0) hs4t1
  let eYB : Y₄ ≅ pullback πY0 tBleft :=
    eY4a.trans (eY4b.trans (eY4c.trans eYcongr))
  have heX4a_snd : eX4a.hom ≫ pullback.snd πC₂ (rel₄ ≫ rel₃) = πC₄ := by
    dsimp only [eX4a]
    exact pullbackLeftPullbackSndIso_hom_snd πC₂ rel₃ rel₄
  have heX4b_snd : eX4b.hom ≫ pullback.snd πC₁ s₄ =
      pullback.snd πC₂ (rel₄ ≫ rel₃) := by
    dsimp only [eX4b]
    exact pullbackLeftPullbackSndIso_hom_snd πC₁ rel₂ (rel₄ ≫ rel₃)
  have heX4c_snd : eX4c.hom ≫ pullback.snd πX (s₄ ≫ φ₁inc) =
      pullback.snd πC₁ s₄ := by
    dsimp only [eX4c]
    exact pullbackLeftPullbackSndIso_hom_snd πX φ₁inc s₄
  have heXspec_snd : eXspec.hom ≫ pullback.snd πX0 (s₄ ≫ t₁) =
      pullback.snd πX (s₄ ≫ φ₁inc) := by
    change eXspecHom ≫ pullback.snd πX0 (s₄ ≫ t₁) =
      pullback.snd πX (s₄ ≫ φ₁inc)
    dsimp only [eXspecHom]
    rw [Stacks.CategoryTheory.Limits.pullback.map_snd]
    simp
  have heXcongr_snd : eXcongr.hom ≫ pullback.snd πX0 tBleft =
      pullback.snd πX0 (s₄ ≫ t₁) := Stacks.Chow.pullbackCongrHom_hom_snd hs4t1
  have heXB_snd : eXB.hom ≫ pullback.snd πX0 tBleft = πC₄ := by
    have had : eXB.hom = eX4a.hom ≫ eX4b.hom ≫ eX4c.hom ≫ eXspec.hom ≫ eXcongr.hom := by
      dsimp only [eXB]
      repeat rw [Iso.trans_hom]
    rw [had]
    simp only [Category.assoc]
    rw [heXcongr_snd, heXspec_snd, heX4c_snd, heX4b_snd, heX4a_snd]
  have heY4a_snd : eY4a.hom ≫ pullback.snd πY₂ (rel₄ ≫ rel₃) = πY₄ := by
    dsimp only [eY4a]
    exact pullbackLeftPullbackSndIso_hom_snd πY₂ rel₃ rel₄
  have heY4b_snd : eY4b.hom ≫ pullback.snd πY₁ s₄ =
      pullback.snd πY₂ (rel₄ ≫ rel₃) := by
    dsimp only [eY4b]
    exact pullbackLeftPullbackSndIso_hom_snd πY₁ rel₂ (rel₄ ≫ rel₃)
  have heY4c_snd : eY4c.hom ≫ pullback.snd πY0 (s₄ ≫ t₁) =
      pullback.snd πY₁ s₄ := by
    dsimp only [eY4c]
    exact pullbackLeftPullbackSndIso_hom_snd πY0 t₁ s₄
  have heYcongr_snd : eYcongr.hom ≫ pullback.snd πY0 tBleft =
      pullback.snd πY0 (s₄ ≫ t₁) := Stacks.Chow.pullbackCongrHom_hom_snd hs4t1
  have heYB_snd : eYB.hom ≫ pullback.snd πY0 tBleft = πY₄ := by
    have had : eYB.hom = eY4a.hom ≫ eY4b.hom ≫ eY4c.hom ≫ eYcongr.hom := by
      dsimp only [eYB]
      repeat rw [Iso.trans_hom]
    rw [had]
    simp only [Category.assoc]
    rw [heYcongr_snd, heY4c_snd, heY4b_snd, heY4a_snd]
  let rB' : pullback πX0 tBleft ⟶ pullback πY0 tBleft :=
    eXB.inv ≫ r₄ ≫ eYB.hom
  let rB : ξB.of.obj.curve.total ⟶ ζB.of.obj.curve.total := rB'
  have hξB_base : ξB.of.obj.curve.toBase = pullback.snd πX0 tBleft := rfl
  have hζB_base : ζB.of.obj.curve.toBase = pullback.snd πY0 tBleft := rfl
  have hbaseB : rB ≫ ζB.of.obj.curve.toBase = ξB.of.obj.curve.toBase := by
    rw [hξB_base, hζB_base]
    change rB' ≫ pullback.snd πY0 tBleft = pullback.snd πX0 tBleft
    change (eXB.inv ≫ r₄ ≫ eYB.hom) ≫ pullback.snd πY0 tBleft =
      pullback.snd πX0 tBleft
    calc (eXB.inv ≫ r₄ ≫ eYB.hom) ≫ pullback.snd πY0 tBleft
        = eXB.inv ≫ r₄ ≫ (eYB.hom ≫ pullback.snd πY0 tBleft) := by
            simp only [Category.assoc]
      _ = eXB.inv ≫ r₄ ≫ πY₄ := by rw [heYB_snd]
      _ = eXB.inv ≫ πC₄ := by rw [hr₄_snd]
      _ = pullback.snd πX0 tBleft := by
            rw [← heXB_snd]
            calc eXB.inv ≫ (eXB.hom ≫ pullback.snd πX0 tBleft)
                = (eXB.inv ≫ eXB.hom) ≫ pullback.snd πX0 tBleft :=
                    (Category.assoc _ _ _).symm
              _ = 𝟙 _ ≫ pullback.snd πX0 tBleft := by rw [eXB.inv_hom_id]
              _ = pullback.snd πX0 tBleft := Category.id_comp _
  have heX4a_fst : eX4a.hom ≫ pullback.fst πC₂ (rel₄ ≫ rel₃) =
      pullback.fst πC₃ rel₄ ≫ pullback.fst πC₂ rel₃ := by
    dsimp only [eX4a]
    exact pullbackLeftPullbackSndIso_hom_fst πC₂ rel₃ rel₄
  have heX4b_fst : eX4b.hom ≫ pullback.fst πC₁ s₄ =
      pullback.fst πC₂ (rel₄ ≫ rel₃) ≫ pullback.fst πC₁ rel₂ := by
    dsimp only [eX4b]
    exact pullbackLeftPullbackSndIso_hom_fst πC₁ rel₂ (rel₄ ≫ rel₃)
  have heX4c_fst : eX4c.hom ≫ pullback.fst πX (s₄ ≫ φ₁inc) =
      pullback.fst πC₁ s₄ ≫ pullback.fst πX φ₁inc := by
    dsimp only [eX4c]
    exact pullbackLeftPullbackSndIso_hom_fst πX φ₁inc s₄
  have heXspec_fst : eXspec.hom ≫ pullback.fst πX0 (s₄ ≫ t₁) =
      pullback.fst πX (s₄ ≫ φ₁inc) := by
    change eXspecHom ≫ pullback.fst πX0 (s₄ ≫ t₁) =
      pullback.fst πX (s₄ ≫ φ₁inc)
    dsimp only [eXspecHom]
    rw [Stacks.CategoryTheory.Limits.pullback.map_fst, Category.comp_id]
  have heXcongr_fst : eXcongr.hom ≫ pullback.fst πX0 tBleft =
      pullback.fst πX0 (s₄ ≫ t₁) := Stacks.Chow.pullbackCongrHom_hom_fst hs4t1
  have heXB_fst : eXB.hom ≫ pullback.fst πX0 tBleft =
      pullback.fst πC₃ rel₄ ≫ pullback.fst πC₂ rel₃ ≫
        pullback.fst πC₁ rel₂ ≫ pullback.fst πX φ₁inc := by
    have had : eXB.hom = eX4a.hom ≫ eX4b.hom ≫ eX4c.hom ≫ eXspec.hom ≫ eXcongr.hom := by
      dsimp only [eXB]
      repeat rw [Iso.trans_hom]
    rw [had]
    simp only [Category.assoc]
    rw [heXcongr_fst, heXspec_fst, heX4c_fst]
    have h4b : eX4b.hom ≫ (pullback.fst πC₁ s₄ ≫ pullback.fst πX φ₁inc) =
        pullback.fst πC₂ (rel₄ ≫ rel₃) ≫ pullback.fst πC₁ rel₂ ≫
          pullback.fst πX φ₁inc := by
      rw [← Category.assoc, heX4b_fst]
      simp only [Category.assoc]
    rw [h4b]
    have h4a : eX4a.hom ≫ (pullback.fst πC₂ (rel₄ ≫ rel₃) ≫
        pullback.fst πC₁ rel₂ ≫ pullback.fst πX φ₁inc) =
        pullback.fst πC₃ rel₄ ≫ pullback.fst πC₂ rel₃ ≫
          pullback.fst πC₁ rel₂ ≫ pullback.fst πX φ₁inc := by
      rw [← Category.assoc, heX4a_fst]
      simp only [Category.assoc]
    rw [h4a]
  have heY4a_fst : eY4a.hom ≫ pullback.fst πY₂ (rel₄ ≫ rel₃) =
      pullback.fst πY₃ rel₄ ≫ pullback.fst πY₂ rel₃ := by
    dsimp only [eY4a]
    exact pullbackLeftPullbackSndIso_hom_fst πY₂ rel₃ rel₄
  have heY4b_fst : eY4b.hom ≫ pullback.fst πY₁ s₄ =
      pullback.fst πY₂ (rel₄ ≫ rel₃) ≫ pullback.fst πY₁ rel₂ := by
    dsimp only [eY4b]
    exact pullbackLeftPullbackSndIso_hom_fst πY₁ rel₂ (rel₄ ≫ rel₃)
  have heY4c_fst : eY4c.hom ≫ pullback.fst πY0 (s₄ ≫ t₁) =
      pullback.fst πY₁ s₄ ≫ pullback.fst πY0 t₁ := by
    dsimp only [eY4c]
    exact pullbackLeftPullbackSndIso_hom_fst πY0 t₁ s₄
  have heYcongr_fst : eYcongr.hom ≫ pullback.fst πY0 tBleft =
      pullback.fst πY0 (s₄ ≫ t₁) := Stacks.Chow.pullbackCongrHom_hom_fst hs4t1
  have heYB_fst : eYB.hom ≫ pullback.fst πY0 tBleft =
      pullback.fst πY₃ rel₄ ≫ pullback.fst πY₂ rel₃ ≫
        pullback.fst πY₁ rel₂ ≫ pullback.fst πY0 t₁ := by
    have had : eYB.hom = eY4a.hom ≫ eY4b.hom ≫ eY4c.hom ≫ eYcongr.hom := by
      dsimp only [eYB]
      repeat rw [Iso.trans_hom]
    rw [had]
    simp only [Category.assoc]
    rw [heYcongr_fst, heY4c_fst]
    have h4b : eY4b.hom ≫ (pullback.fst πY₁ s₄ ≫ pullback.fst πY0 t₁) =
        pullback.fst πY₂ (rel₄ ≫ rel₃) ≫ pullback.fst πY₁ rel₂ ≫
          pullback.fst πY0 t₁ := by
      rw [← Category.assoc, heY4b_fst]
      simp only [Category.assoc]
    rw [h4b]
    have h4a : eY4a.hom ≫ (pullback.fst πY₂ (rel₄ ≫ rel₃) ≫
        pullback.fst πY₁ rel₂ ≫ pullback.fst πY0 t₁) =
        pullback.fst πY₃ rel₄ ≫ pullback.fst πY₂ rel₃ ≫
          pullback.fst πY₁ rel₂ ≫ pullback.fst πY0 t₁ := by
      rw [← Category.assoc, heY4a_fst]
      simp only [Category.assoc]
    rw [h4a]
  let mξ0 : X0 ⟶ V.scheme :=
    ξ0.of.obj.map ≫ pullback.fst V.structureMap TB0.hom
  let mζ0 : Y0 ⟶ V.scheme :=
    ζ0.of.obj.map ≫ pullback.fst V.structureMap TB0.hom
  have mapProj : ∀ {m : ℕ} {B T : Over (Spec (.of ℂ))} (a : B ⟶ T)
      (η : Stack.MarkedMapObject V.structureMap T.hom m),
      ((Stack.markedMapPull V.structureMap m a).obj η).of.obj.map ≫
          pullback.fst V.structureMap B.hom =
        pullback.fst η.of.obj.curve.toBase a.left ≫ η.of.obj.map ≫
          pullback.fst V.structureMap T.hom := by
    intro m B T a η
    change ((η.of.obj.pullback a.left).map ≫
      pullback.map (pullback.snd V.structureMap T.hom) a.left V.structureMap B.hom
        (pullback.fst V.structureMap T.hom) (𝟙 _) T.hom
        (by simp [pullback.condition]) (by simp)) ≫ _ = _
    simp only [Category.assoc, pullback.map, pullback.lift_fst,
      PrestableMap.pullback_map_fst_assoc]
    exact Category.assoc _ _ _
  have hξB_map : ξB.of.obj.map ≫ pullback.fst V.structureMap TB.hom =
      pullback.fst πX0 tBleft ≫ mξ0 := by
    have h := mapProj (m := n) (B := TB) (T := TB0) tB ξ0
    change ((Stack.markedMapPull V.structureMap n tB).obj ξ0).of.obj.map ≫
      pullback.fst V.structureMap TB.hom =
      pullback.fst πX0 tBleft ≫ mξ0
    rw [h]
    rfl
  have hζB_map : ζB.of.obj.map ≫ pullback.fst V.structureMap TB.hom =
      pullback.fst πY0 tBleft ≫ mζ0 := by
    have h := mapProj (m := n') (B := TB) (T := TB0) tB ζ0
    change ((Stack.markedMapPull V.structureMap n' tB).obj ζ0).of.obj.map ≫
      pullback.fst V.structureMap TB.hom =
      pullback.fst πY0 tBleft ≫ mζ0
    rw [h]
    rfl
  have hr₁_fst' : r₁ ≫ pullback.fst πY0 t₁ = f₁ := by
    simpa only [πY0, t₁] using hr₁_fst
  have hr₂_fst' : r₂ ≫ pullback.fst πY₁ rel₂ =
      pullback.fst πC₁ rel₂ ≫ r₁ := by
    simpa only [πY₁, πC₁, chπC1] using hr₂_fst
  have hr₃_fst' : r₃ ≫ pullback.fst πY₂ rel₃ =
      pullback.fst πC₂ rel₃ ≫ r₂ := by
    simpa only [πY₂, πC₂, chπC2, chπC1] using hr₃_fst
  let c43 : C₄ ⟶ C₃ := pullback.fst πC₃ rel₄
  let c32 : C₃ ⟶ C₂ := pullback.fst πC₂ rel₃
  let c21 : C₂ ⟶ C₁ := pullback.fst πC₁ rel₂
  let d43 : Y₄ ⟶ Y₃ := pullback.fst πY₃ rel₄
  let d32 : Y₃ ⟶ Y₂ := pullback.fst πY₂ rel₃
  let d21 : Y₂ ⟶ Y₁ := pullback.fst πY₁ rel₂
  let d10 : Y₁ ⟶ Y0 := pullback.fst πY0 t₁
  have hr₄_fst' : r₄ ≫ d43 = c43 ≫ r₃ := hr₄_fst
  have hchainY : r₄ ≫ eYB.hom ≫ pullback.fst πY0 tBleft =
      c43 ≫ c32 ≫ c21 ≫ f₁ := by
    calc r₄ ≫ eYB.hom ≫ pullback.fst πY0 tBleft
        = r₄ ≫ (d43 ≫ d32 ≫ d21 ≫ d10) := by rw [heYB_fst]
      _ = (r₄ ≫ d43) ≫ d32 ≫ d21 ≫ d10 := by simp only [Category.assoc]
      _ = (c43 ≫ r₃) ≫ d32 ≫ d21 ≫ d10 := by rw [hr₄_fst']
      _ = c43 ≫ (r₃ ≫ d32) ≫ d21 ≫ d10 := by simp only [Category.assoc]
      _ = c43 ≫ (c32 ≫ r₂) ≫ d21 ≫ d10 := by rw [hr₃_fst']
      _ = c43 ≫ c32 ≫ (r₂ ≫ d21) ≫ d10 := by simp only [Category.assoc]
      _ = c43 ≫ c32 ≫ (c21 ≫ r₁) ≫ d10 := by rw [hr₂_fst']
      _ = c43 ≫ c32 ≫ c21 ≫ (r₁ ≫ d10) := by simp only [Category.assoc]
      _ = c43 ≫ c32 ≫ c21 ≫ f₁ := by rw [hr₁_fst']
  have hmapC2' : c21 ≫ f₁ ≫ mζ0 =
      c21 ≫ pullback.fst πX φ₁inc ≫ mξ0 := by
    simpa only [c21, πC₁, chπC1, HMapC2Prop, mξ0, mζ0] using hmapC2
  have hrB_fstY : rB' ≫ pullback.fst πY0 tBleft =
      eXB.inv ≫ (c43 ≫ c32 ≫ c21 ≫ f₁) := by
    change (eXB.inv ≫ r₄ ≫ eYB.hom) ≫ pullback.fst πY0 tBleft = _
    calc (eXB.inv ≫ r₄ ≫ eYB.hom) ≫ pullback.fst πY0 tBleft
        = eXB.inv ≫ (r₄ ≫ eYB.hom ≫ pullback.fst πY0 tBleft) := by
            simp only [Category.assoc]
      _ = eXB.inv ≫ (c43 ≫ c32 ≫ c21 ≫ f₁) := by rw [hchainY]
  have hmapB : rB ≫ ζB.of.obj.map ≫ pullback.fst V.structureMap TB.hom =
      ξB.of.obj.map ≫ pullback.fst V.structureMap TB.hom := by
    rw [hζB_map, hξB_map]
    change rB' ≫ (pullback.fst πY0 tBleft ≫ mζ0) =
      pullback.fst πX0 tBleft ≫ mξ0
    calc rB' ≫ (pullback.fst πY0 tBleft ≫ mζ0)
        = (rB' ≫ pullback.fst πY0 tBleft) ≫ mζ0 :=
            (Category.assoc _ _ _).symm
      _ = (eXB.inv ≫ (c43 ≫ c32 ≫ c21 ≫ f₁)) ≫ mζ0 := by rw [hrB_fstY]
      _ = eXB.inv ≫ (c43 ≫ c32 ≫ c21 ≫ f₁ ≫ mζ0) := by
            simp only [Category.assoc]
      _ = eXB.inv ≫ (c43 ≫ c32 ≫ c21 ≫ pullback.fst πX φ₁inc ≫ mξ0) := by
            simp only [Category.assoc]
            rw [hmapC2']
      _ = eXB.inv ≫ ((c43 ≫ c32 ≫ c21 ≫ pullback.fst πX φ₁inc) ≫ mξ0) := by
            simp only [Category.assoc]
      _ = eXB.inv ≫ ((eXB.hom ≫ pullback.fst πX0 tBleft) ≫ mξ0) := by
            have heXB_fst_m : (eXB.hom ≫ pullback.fst πX0 tBleft) ≫ mξ0 =
                (c43 ≫ c32 ≫ c21 ≫ pullback.fst πX φ₁inc) ≫ mξ0 := by
              rw [heXB_fst]
            rw [← heXB_fst_m]
      _ = (eXB.inv ≫ eXB.hom) ≫ (pullback.fst πX0 tBleft ≫ mξ0) := by
            simp only [Category.assoc]
      _ = pullback.fst πX0 tBleft ≫ mξ0 := by
            rw [eXB.inv_hom_id, Category.id_comp]
  let pB' : Spec (.of A₄) ⟶ pullback πY0 tBleft := p₄ ≫ eYB.hom
  let pB : TB.left ⟶ ζB.of.obj.curve.total := pB'
  have hpB : pB ≫ ζB.of.obj.curve.toBase = 𝟙 TB.left := by
    rw [hζB_base]
    change pB' ≫ pullback.snd πY0 tBleft = 𝟙 TB.left
    change (p₄ ≫ eYB.hom) ≫ pullback.snd πY0 tBleft = 𝟙 TB.left
    rw [Category.assoc, heYB_snd, hp₄]
    rfl
  let U_B : ζB.of.obj.curve.total.Opens := eYB.inv ⁻¹ᵁ U₄
  have hBinv_hom : ∀ z : Y₄, eYB.inv (eYB.hom z) = z := by
    intro z
    have h : (eYB.hom ≫ eYB.inv) z = (𝟙 Y₄) z := by rw [eYB.hom_inv_id]
    simpa [Scheme.Hom.comp_apply] using h
  have hBhom_inv : ∀ z : ↥(pullback πY0 tBleft), eYB.hom (eYB.inv z) = z := by
    intro z
    have h : (eYB.inv ≫ eYB.hom) z = (𝟙 (pullback πY0 tBleft)) z := by
      rw [eYB.inv_hom_id]
    simpa [Scheme.Hom.comp_apply] using h
  have hU_B : (U_B : Set ζB.of.obj.curve.total) = (Set.range pB)ᶜ := by
    change (eYB.inv ⁻¹' (U₄ : Set Y₄)) =
      (Set.range (p₄ ≫ eYB.hom))ᶜ
    rw [hU₄]
    ext y
    change eYB.inv y ∉ Set.range p₄ ↔ y ∉ Set.range (p₄ ≫ eYB.hom)
    constructor
    · intro h hy
      rcases hy with ⟨x, hx⟩
      apply h
      refine ⟨x, ?_⟩
      have hx' : eYB.hom (p₄ x) = y := hx
      rw [← hx']
      exact (hBinv_hom (p₄ x)).symm
    · intro h hy
      rcases hy with ⟨x, hx⟩
      apply h
      refine ⟨x, ?_⟩
      have hx' : p₄ x = eYB.inv y := hx
      change eYB.hom (p₄ x) = y
      rw [hx']
      exact hBhom_inv y
  let eU : U_B.toScheme ≅ U₄.toScheme := eYB.inv.preimageIso U₄
  have heU_ι : U_B.ι ≫ eYB.inv = eU.hom ≫ U₄.ι := by
    exact (Scheme.Hom.preimageIso_hom_ι eYB.inv U₄).symm
  have hrB_iso : rB ≫ eYB.inv = eXB.inv ≫ r₄ := by
    change (eXB.inv ≫ r₄ ≫ eYB.hom) ≫ eYB.inv = eXB.inv ≫ r₄
    simp only [Category.assoc]
    rw [eYB.hom_inv_id, Category.comp_id]
  have hIsoB : IsIso (pullback.snd rB U_B.ι) :=
    (isIso_pullback_snd_of_isos rB r₄ U_B.ι U₄.ι eXB.symm eYB.symm eU
      hrB_iso heU_ι).mpr hIso₄
  refine ⟨B, hB, ?_⟩
  dsimp only
  refine ⟨ξB, ζB, ⟨eξB⟩, ⟨eζB⟩, ?_⟩
  exact ⟨rB, hbaseB, hmapB, pB, hpB, U_B, hU_B, hIsoB⟩

/-- Part B of the contraction-model descent, assuming the finite-type base model over a finitely
generated `ℂ`-subalgebra `B0` has already been produced. -/
theorem contraction_model_after_base
    (V : AlgebraicGeometry.SmoothProjectiveComplexVariety) (n n' : ℕ)
    (K : Type) [Field K] [Algebra ℂ K]
    (ξK : (Stack.markedMapSlicePseudofunctor V.structureMap n).obj
      (LocallyDiscrete.mk (op (baseFieldOver K))))
    (ζK : (Stack.markedMapSlicePseudofunctor V.structureMap n').obj
      (LocallyDiscrete.mk (op (baseFieldOver K))))
    (rK : ξK.of.obj.curve.total ⟶ ζK.of.obj.curve.total)
    (hbaseK : rK ≫ ζK.of.obj.curve.toBase = ξK.of.obj.curve.toBase)
    (hmapK : rK ≫ ζK.of.obj.map ≫ pullback.fst V.structureMap (baseFieldOver K).hom =
      ξK.of.obj.map ≫ pullback.fst V.structureMap (baseFieldOver K).hom)
    (pK : Spec (.of K) ⟶ ζK.of.obj.curve.total)
    (hpK : pK ≫ ζK.of.obj.curve.toBase = 𝟙 (Spec (.of K)))
    (U_K : ζK.of.obj.curve.total.Opens)
    (hUK : (U_K : Set ζK.of.obj.curve.total) = (Set.range pK)ᶜ)
    (hIsoK : IsIso (pullback.snd rK U_K.ι))
    (B0 : Subalgebra ℂ K) (hB0 : B0.FG)
    (ξ0 : (Stack.markedMapSlicePseudofunctor V.structureMap n).obj
      (LocallyDiscrete.mk (op (subalgebraOver K B0))))
    (ζ0 : (Stack.markedMapSlicePseudofunctor V.structureMap n').obj
      (LocallyDiscrete.mk (op (subalgebraOver K B0))))
    (eξ0 : ((Stack.markedMapSlicePseudofunctor V.structureMap n).map
        ((fieldToSubalgebraOver K B0).op.toLoc)).toFunctor.obj ξ0 ≅ ξK)
    (eζ0 : ((Stack.markedMapSlicePseudofunctor V.structureMap n').map
        ((fieldToSubalgebraOver K B0).op.toLoc)).toFunctor.obj ζ0 ≅ ζK) :
    ∃ (B : Subalgebra ℂ K) (_ : B.FG),
      let TB : Over (Spec (.of ℂ)) :=
        Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ B)))
      let ι : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ K))) ⟶ TB :=
        Over.homMk (Spec.map (CommRingCat.ofHom B.val.toRingHom))
          (by
            show Spec.map (CommRingCat.ofHom B.val.toRingHom) ≫
                Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) =
              Spec.map (CommRingCat.ofHom (algebraMap ℂ K))
            rw [← Spec.map_comp]
            congr 2)
      ∃ (ξB : (Stack.markedMapSlicePseudofunctor V.structureMap n).obj
            (LocallyDiscrete.mk (op TB)))
        (ζB : (Stack.markedMapSlicePseudofunctor V.structureMap n').obj
            (LocallyDiscrete.mk (op TB))),
        Nonempty (((Stack.markedMapSlicePseudofunctor V.structureMap n).map
            ι.op.toLoc).toFunctor.obj ξB ≅ ξK) ∧
        Nonempty (((Stack.markedMapSlicePseudofunctor V.structureMap n').map
            ι.op.toLoc).toFunctor.obj ζB ≅ ζK) ∧
        ∃ (rB : ξB.of.obj.curve.total ⟶ ζB.of.obj.curve.total)
          (hbaseB : rB ≫ ζB.of.obj.curve.toBase = ξB.of.obj.curve.toBase)
          (_hmapB : rB ≫ ζB.of.obj.map ≫ pullback.fst V.structureMap TB.hom =
            ξB.of.obj.map ≫ pullback.fst V.structureMap TB.hom)
          (pB : TB.left ⟶ ζB.of.obj.curve.total)
          (hpB : pB ≫ ζB.of.obj.curve.toBase = 𝟙 TB.left),
          ∃ U_B : ζB.of.obj.curve.total.Opens,
            (U_B : Set ζB.of.obj.curve.total) = (Set.range pB)ᶜ ∧
            IsIso (pullback.snd rB U_B.ι) := by
  classical
  haveI : IsIntegral V.scheme := V.isIntegral
  haveI : ConnectedSpace V.scheme := inferInstance
  haveI : Smooth V.structureMap := V.smooth
  haveI : IsGrothendieckProjective V.structureMap :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective V
  let SK : Over (Spec (.of ℂ)) := baseFieldOver K
  let Fξ := Stack.markedMapSlicePseudofunctor V.structureMap n
  let Fζ := Stack.markedMapSlicePseudofunctor V.structureMap n'
  let TB0 : Over (Spec (.of ℂ)) := subalgebraOver K B0
  let ιB0 : SK ⟶ TB0 := fieldToSubalgebraOver K B0
  -- Part B, step B2: descend the contraction morphism to a finite-type stage.
  let b0 : Subalgebra B0 K := ⊥
  let eB : B0 ≃+* b0 :=
    RingEquiv.ofBijective (algebraMap B0 b0) (by
      constructor
      · intro x y h
        apply Subtype.ext
        have hv := congrArg Subtype.val h
        simpa [Subalgebra.algebraMap_apply] using hv
      · intro y
        have hy : (y : K) ∈ (⊥ : Subalgebra B0 K) := y.2
        rw [Algebra.mem_bot] at hy
        obtain ⟨x, hx⟩ := hy
        refine ⟨x, Subtype.ext ?_⟩
        simpa using hx)
  have heB_toRingHom : (eB : B0 →+* b0) = algebraMap B0 b0 := by
    ext x
    simpa using congrArg Subtype.val
      (RingEquiv.ofBijective_apply (algebraMap B0 b0) _ x)
  let isoSpec : Spec (.of b0) ≅ Spec (.of B0) :=
    Stacks.AlgebraicGeometry.SegreProdIso.specIsoOfRingEquiv eB
  have hspecHom : isoSpec.hom = Spec.map (CommRingCat.ofHom (algebraMap B0 b0)) := by
    dsimp [isoSpec]
    congr 1
  let X0 : Scheme := ξ0.of.obj.curve.total
  let Y0 : Scheme := ζ0.of.obj.curve.total
  let πX0 : X0 ⟶ Spec (.of B0) := ξ0.of.obj.curve.toBase
  let πY0 : Y0 ⟶ Spec (.of B0) := ζ0.of.obj.curve.toBase
  let πX : X0 ⟶ Spec (.of b0) := πX0 ≫ isoSpec.inv
  let πY : Y0 ⟶ Spec (.of b0) := πY0 ≫ isoSpec.inv
  have hπYcomp : πY ≫ Spec.map (CommRingCat.ofHom (algebraMap B0 b0)) = πY0 := by
    calc πY ≫ Spec.map (CommRingCat.ofHom (algebraMap B0 b0))
        = (πY0 ≫ isoSpec.inv) ≫ Spec.map (CommRingCat.ofHom (algebraMap B0 b0)) := rfl
      _ = πY0 ≫ (isoSpec.inv ≫ isoSpec.hom) := by
            rw [Category.assoc, ← hspecHom]
      _ = πY0 ≫ 𝟙 (Spec (.of B0)) := by rw [isoSpec.inv_hom_id]
      _ = πY0 := Category.comp_id _
  have hπY_lfp : LocallyOfFinitePresentation
      (πY ≫ Spec.map (CommRingCat.ofHom (algebraMap B0 b0))) := by
    rw [hπYcomp]
    infer_instance
  let φA : Spec (.of K) ⟶ Spec (.of b0) :=
    Spec.map (CommRingCat.ofHom b0.val.toRingHom)
  have hφA_hom : φA ≫ isoSpec.hom =
      Spec.map (CommRingCat.ofHom (algebraMap B0 K)) := by
    dsimp [φA]
    rw [hspecHom, ← Spec.map_comp]
    congr 1
  let φ0K : Spec (.of K) ⟶ Spec (.of B0) := ιB0.left
  have hftB0 : Algebra.FiniteType ℂ B0 := (Subalgebra.fg_iff_finiteType B0).1 hB0
  haveI : IsNoetherianRing B0 := Algebra.FiniteType.isNoetherianRing ℂ B0
  haveI : AlgebraicGeometry.IsNoetherian TB0.left := by
    dsimp [TB0]
    infer_instance
  haveI : AlgebraicGeometry.IsNoetherian X0 := by
    change AlgebraicGeometry.IsNoetherian ξ0.of.obj.curve.total
    exact Stacks.Compactification.isNoetherian_of_isProper ξ0.of.obj.curve.toBase
  haveI : CompactSpace X0 := inferInstance
  haveI : QuasiSeparatedSpace X0 := inferInstance
  let XK0 : Scheme := pullback πX0 φ0K
  let πXK0 : XK0 ⟶ Spec (.of K) := pullback.snd πX0 φ0K
  let YK0 : Scheme := pullback πY0 φ0K
  let πYK0 : YK0 ⟶ Spec (.of K) := pullback.snd πY0 φ0K
  let eξ0pm := eξ0.hom.iso.hom.hom
  have hξ0pmIso : IsIso eξ0pm := by
    change IsIso ((ObjectProperty.ι _).mapIso eξ0.hom.iso).hom
    infer_instance
  have hξ0curveHomIso : IsIso eξ0pm.curve.hom :=
    (PrestableMap.isIso_iff_isIso_hom eξ0pm).mp hξ0pmIso
  let eξ0curveIso : XK0 ≅ ξK.of.obj.curve.total :=
    @asIso _ _ _ _ eξ0pm.curve.hom hξ0curveHomIso
  let eζ0pm := eζ0.hom.iso.hom.hom
  have hζ0pmIso : IsIso eζ0pm := by
    change IsIso ((ObjectProperty.ι _).mapIso eζ0.hom.iso).hom
    infer_instance
  have hζ0curveHomIso : IsIso eζ0pm.curve.hom :=
    (PrestableMap.isIso_iff_isIso_hom eζ0pm).mp hζ0pmIso
  let eζ0curveIso : YK0 ≅ ζK.of.obj.curve.total :=
    @asIso _ _ _ _ eζ0pm.curve.hom hζ0curveHomIso
  have heξ0base : eξ0curveIso.hom ≫ ξK.of.obj.curve.toBase =
      πXK0 := eξ0pm.curve.hom_comp_toBase
  have heζ0base : eζ0curveIso.hom ≫ ζK.of.obj.curve.toBase =
      πYK0 := eζ0pm.curve.hom_comp_toBase
  have heζ0base_inv : eζ0curveIso.inv ≫ πYK0 =
      ζK.of.obj.curve.toBase := by
    calc eζ0curveIso.inv ≫ πYK0
        = eζ0curveIso.inv ≫ (eζ0curveIso.hom ≫ ζK.of.obj.curve.toBase) := by
            rw [heζ0base]
      _ = (eζ0curveIso.inv ≫ eζ0curveIso.hom) ≫ ζK.of.obj.curve.toBase :=
            (Category.assoc _ _ _).symm
      _ = 𝟙 ζK.of.obj.curve.total ≫ ζK.of.obj.curve.toBase := by
            rw [eζ0curveIso.inv_hom_id]
      _ = ζK.of.obj.curve.toBase := Category.id_comp _
  let fstY : YK0 ⟶ Y0 := pullback.fst πY0 φ0K
  have hYbase : fstY ≫ πY0 = πYK0 ≫ φ0K := by
    change pullback.fst πY0 φ0K ≫ πY0 = pullback.snd πY0 φ0K ≫ φ0K
    exact pullback.condition
  have heζ0base_inv_pb : eζ0curveIso.inv ≫ pullback.snd πY0 φ0K =
      ζK.of.obj.curve.toBase := heζ0base_inv
  let P : Scheme := pullback πX φA
  have heqP1 : πX ≫ isoSpec.hom = 𝟙 X0 ≫ πX0 := by
    calc πX ≫ isoSpec.hom = (πX0 ≫ isoSpec.inv) ≫ isoSpec.hom := rfl
      _ = πX0 ≫ (isoSpec.inv ≫ isoSpec.hom) := Category.assoc _ _ _
      _ = πX0 ≫ 𝟙 (Spec (.of B0)) := by rw [isoSpec.inv_hom_id]
      _ = πX0 := Category.comp_id _
      _ = 𝟙 X0 ≫ πX0 := (Category.id_comp _).symm
  have heqP2 : φA ≫ isoSpec.hom = 𝟙 (Spec (.of K)) ≫ φ0K := by
    rw [Category.id_comp]
    exact hφA_hom
  have heqP1' : πX ≫ isoSpec.hom = πX0 := by
    simpa using heqP1
  have heqP2' : φA ≫ isoSpec.hom = φ0K := by
    simpa using heqP2
  let ePhom : P ⟶ XK0 :=
    pullback.map πX φA πX0 φ0K (𝟙 X0) (𝟙 (Spec (.of K))) isoSpec.hom heqP1 heqP2
  have hPiso : IsIso ePhom := by
    dsimp [ePhom]
    exact CategoryTheory.Limits.pullback.map_isIso πX φA πX0 φ0K
      (𝟙 X0) (𝟙 (Spec (.of K))) isoSpec.hom heqP1 heqP2
  let eP : P ≅ XK0 := @asIso _ _ _ _ ePhom hPiso
  have heP_snd : eP.hom ≫ πXK0 = pullback.snd πX φA := by
    change pullback.map πX φA πX0 φ0K (𝟙 X0) (𝟙 (Spec (.of K))) isoSpec.hom heqP1 heqP2 ≫
      pullback.snd πX0 φ0K = pullback.snd πX φA
    rw [Stacks.CategoryTheory.Limits.pullback.map_snd]
    simp
  let g : P ⟶ Y0 := eP.hom ≫ eξ0curveIso.hom ≫ rK ≫ eζ0curveIso.inv ≫ fstY
  have hg : g ≫ πY0 = pullback.snd πX φA ≫ φ0K := by
    calc g ≫ πY0
        = eP.hom ≫ eξ0curveIso.hom ≫ rK ≫ eζ0curveIso.inv ≫ fstY ≫ πY0 := by
            dsimp [g]
            simp only [Category.assoc]
      _ = eP.hom ≫ eξ0curveIso.hom ≫ rK ≫ eζ0curveIso.inv ≫ (πYK0 ≫ φ0K) := by
            rw [hYbase]
      _ = eP.hom ≫ eξ0curveIso.hom ≫ rK ≫
            (eζ0curveIso.inv ≫ πYK0) ≫ φ0K := by
            simp only [Category.assoc]
      _ = eP.hom ≫ eξ0curveIso.hom ≫ rK ≫ ζK.of.obj.curve.toBase ≫ φ0K := by
            rw [heζ0base_inv]
      _ = eP.hom ≫ eξ0curveIso.hom ≫ (rK ≫ ζK.of.obj.curve.toBase) ≫ φ0K := by
            simp only [Category.assoc]
      _ = eP.hom ≫ eξ0curveIso.hom ≫ ξK.of.obj.curve.toBase ≫ φ0K := by
            rw [hbaseK]
      _ = eP.hom ≫ (eξ0curveIso.hom ≫ ξK.of.obj.curve.toBase) ≫ φ0K := by
            simp only [Category.assoc]
      _ = eP.hom ≫ πXK0 ≫ φ0K := by
            rw [heξ0base]
      _ = pullback.snd πX φA ≫ φ0K := by
            rw [← Category.assoc, heP_snd]
  obtain ⟨A₁, hA₁, hbot, f₁, φ₁, hφ₁eq, hf₁base, l, hl_fst, hl_snd, hl_g⟩ :=
    Stack.exists_map_descends_fg_subalgebra B0 K b0 (Subalgebra.fg_bot)
      Y0 πY0 X0 πX φA rfl g hg
  -- Part B, step B3: sharpen the compatibility equation over a finite-type stage.
  let φ₁inc : Spec (.of A₁) ⟶ Spec (.of b0) :=
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hbot).toRingHom)
  let C₁ : Scheme := pullback πX φ₁inc
  let πC₁ : C₁ ⟶ Spec (.of A₁) := pullback.snd πX φ₁inc
  let t₁ : Spec (.of A₁) ⟶ Spec (.of B0) :=
    Spec.map (CommRingCat.ofHom (algebraMap B0 A₁))
  let Y₁ : Scheme := pullback πY0 t₁
  let πY₁ : Y₁ ⟶ Spec (.of A₁) := pullback.snd πY0 t₁
  have hf₁base' : f₁ ≫ πY0 = πC₁ ≫ t₁ := hf₁base
  let r₁ : C₁ ⟶ Y₁ := pullback.lift f₁ πC₁ hf₁base'
  have hr₁_snd : r₁ ≫ πY₁ = πC₁ := by
    dsimp [r₁, πY₁]
    exact pullback.lift_snd _ _ _
  have hr₁_fst : r₁ ≫ pullback.fst πY0 t₁ = f₁ := by
    dsimp [r₁]
    exact pullback.lift_fst _ _ _
  let TB₁ : Over (Spec (.of ℂ)) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ A₁)))
  let VB₁ : Scheme := pullback V.structureMap TB₁.hom
  let πT₁ : VB₁ ⟶ Spec (.of A₁) := pullback.snd V.structureMap TB₁.hom
  let mξ0 : X0 ⟶ V.scheme :=
    ξ0.of.obj.map ≫ pullback.fst V.structureMap TB0.hom
  let mζ0 : Y0 ⟶ V.scheme :=
    ζ0.of.obj.map ≫ pullback.fst V.structureMap TB0.hom
  have hmξ0 : mξ0 ≫ V.structureMap = πX0 ≫ TB0.hom := by
    calc mξ0 ≫ V.structureMap
        = ξ0.of.obj.map ≫ (pullback.fst V.structureMap TB0.hom ≫ V.structureMap) := by
            dsimp [mξ0]
            rw [Category.assoc]
      _ = ξ0.of.obj.map ≫ (pullback.snd V.structureMap TB0.hom ≫ TB0.hom) := by
            rw [pullback.condition]
      _ = (ξ0.of.obj.map ≫ pullback.snd V.structureMap TB0.hom) ≫ TB0.hom := by
            rw [Category.assoc]
      _ = πX0 ≫ TB0.hom := by
            rw [ξ0.of.obj.w]
  have hmζ0 : mζ0 ≫ V.structureMap = πY0 ≫ TB0.hom := by
    calc mζ0 ≫ V.structureMap
        = ζ0.of.obj.map ≫ (pullback.fst V.structureMap TB0.hom ≫ V.structureMap) := by
            dsimp [mζ0]
            rw [Category.assoc]
      _ = ζ0.of.obj.map ≫ (pullback.snd V.structureMap TB0.hom ≫ TB0.hom) := by
            rw [pullback.condition]
      _ = (ζ0.of.obj.map ≫ pullback.snd V.structureMap TB0.hom) ≫ TB0.hom := by
            rw [Category.assoc]
      _ = πY0 ≫ TB0.hom := by
            rw [ζ0.of.obj.w]
  have ht₁hom : t₁ ≫ TB0.hom = TB₁.hom := by
    dsimp [t₁, TB₁, TB0]
    rw [← Spec.map_comp]
    congr 1
  have hφ₁inc_t : φ₁inc ≫ isoSpec.hom = t₁ := by
    dsimp [φ₁inc, t₁]
    rw [hspecHom, ← Spec.map_comp]
    congr 1
  have heP_fst : eP.hom ≫ pullback.fst πX0 φ0K = pullback.fst πX φA := by
    change pullback.map πX φA πX0 φ0K (𝟙 X0) (𝟙 (Spec (.of K))) isoSpec.hom heqP1 heqP2 ≫
      pullback.fst πX0 φ0K = pullback.fst πX φA
    rw [Stacks.CategoryTheory.Limits.pullback.map_fst]
    simp
  have heqVξ1 : πX ≫ (isoSpec.hom ≫ TB0.hom) = mξ0 ≫ V.structureMap := by
    calc πX ≫ (isoSpec.hom ≫ TB0.hom)
        = (πX ≫ isoSpec.hom) ≫ TB0.hom := (Category.assoc _ _ _).symm
      _ = πX0 ≫ TB0.hom := by rw [heqP1']
      _ = mξ0 ≫ V.structureMap := hmξ0.symm
  have heqVξ2 : φ₁inc ≫ (isoSpec.hom ≫ TB0.hom) =
      𝟙 (Spec (.of A₁)) ≫ TB₁.hom := by
    rw [Category.id_comp]
    calc φ₁inc ≫ (isoSpec.hom ≫ TB0.hom)
        = (φ₁inc ≫ isoSpec.hom) ≫ TB0.hom := (Category.assoc _ _ _).symm
      _ = t₁ ≫ TB0.hom := by rw [hφ₁inc_t]
      _ = TB₁.hom := ht₁hom
  let vξ₁ : C₁ ⟶ VB₁ :=
    pullback.map πX φ₁inc V.structureMap TB₁.hom mξ0
      (𝟙 (Spec (.of A₁))) (isoSpec.hom ≫ TB0.hom) heqVξ1 heqVξ2
  have hvξ₁_over : vξ₁ ≫ πT₁ = πC₁ := by
    change pullback.map πX φ₁inc V.structureMap TB₁.hom mξ0
      (𝟙 (Spec (.of A₁))) (isoSpec.hom ≫ TB0.hom) heqVξ1 heqVξ2 ≫
      pullback.snd V.structureMap TB₁.hom = pullback.snd πX φ₁inc
    rw [Stacks.CategoryTheory.Limits.pullback.map_snd]
    simp
  have heqVζ1 : πY0 ≫ TB0.hom = mζ0 ≫ V.structureMap := hmζ0.symm
  have heqVζ2 : t₁ ≫ TB0.hom = 𝟙 (Spec (.of A₁)) ≫ TB₁.hom := by
    rw [Category.id_comp]
    exact ht₁hom
  let vζ₁ : Y₁ ⟶ VB₁ :=
    pullback.map πY0 t₁ V.structureMap TB₁.hom mζ0
      (𝟙 (Spec (.of A₁))) TB0.hom heqVζ1 heqVζ2
  have hvζ₁_over : vζ₁ ≫ πT₁ = πY₁ := by
    change pullback.map πY0 t₁ V.structureMap TB₁.hom mζ0
      (𝟙 (Spec (.of A₁))) TB0.hom heqVζ1 heqVζ2 ≫
      pullback.snd V.structureMap TB₁.hom = pullback.snd πY0 t₁
    rw [Stacks.CategoryTheory.Limits.pullback.map_snd]
    simp
  let u₁ : C₁ ⟶ VB₁ := r₁ ≫ vζ₁
  have hu₁_over : u₁ ≫ πT₁ = πC₁ := by
    dsimp [u₁]
    rw [Category.assoc, hvζ₁_over, hr₁_snd]
  have mapProj : ∀ {m : ℕ} {B T : Over (Spec (.of ℂ))} (a : B ⟶ T)
      (η : Stack.MarkedMapObject V.structureMap T.hom m),
      ((Stack.markedMapPull V.structureMap m a).obj η).of.obj.map ≫
          pullback.fst V.structureMap B.hom =
        pullback.fst η.of.obj.curve.toBase a.left ≫ η.of.obj.map ≫
          pullback.fst V.structureMap T.hom := by
    intro m B T a η
    change ((η.of.obj.pullback a.left).map ≫
      pullback.map (pullback.snd V.structureMap T.hom) a.left V.structureMap B.hom
        (pullback.fst V.structureMap T.hom) (𝟙 _) T.hom
        (by simp [pullback.condition]) (by simp)) ≫ _ = _
    simp only [Category.assoc, pullback.map, pullback.lift_fst,
      PrestableMap.pullback_map_fst_assoc]
    exact Category.assoc _ _ _
  have hξ0pulled_map :
      ((Fξ.map ιB0.op.toLoc).toFunctor.obj ξ0).of.obj.map ≫
          pullback.fst V.structureMap SK.hom =
        pullback.fst πX0 ιB0.left ≫ mξ0 := by
    change ((Stack.markedMapPull V.structureMap n ιB0).obj ξ0).of.obj.map ≫
          pullback.fst V.structureMap SK.hom =
        pullback.fst ξ0.of.obj.curve.toBase ιB0.left ≫
          ξ0.of.obj.map ≫ pullback.fst V.structureMap TB0.hom
    exact mapProj (m := n) ιB0 ξ0
  have hζ0pulled_map :
      ((Fζ.map ιB0.op.toLoc).toFunctor.obj ζ0).of.obj.map ≫
          pullback.fst V.structureMap SK.hom =
        pullback.fst πY0 ιB0.left ≫ mζ0 := by
    change ((Stack.markedMapPull V.structureMap n' ιB0).obj ζ0).of.obj.map ≫
          pullback.fst V.structureMap SK.hom =
        pullback.fst ζ0.of.obj.curve.toBase ιB0.left ≫
          ζ0.of.obj.map ≫ pullback.fst V.structureMap TB0.hom
    exact mapProj (m := n') ιB0 ζ0
  have heξ0map : eξ0curveIso.hom ≫ ξK.of.obj.map =
      ((Fξ.map ιB0.op.toLoc).toFunctor.obj ξ0).of.obj.map := eξ0pm.hom_comp_map
  have heζ0map : eζ0curveIso.hom ≫ ζK.of.obj.map =
      ((Fζ.map ιB0.op.toLoc).toFunctor.obj ζ0).of.obj.map := eζ0pm.hom_comp_map
  have hφ0_eq : φ0K = ιB0.left := rfl
  have hg_map : g ≫ mζ0 = pullback.fst πX φA ≫ mξ0 := by
    have hfstY : fstY ≫ mζ0 =
        eζ0curveIso.hom ≫ ζK.of.obj.map ≫ pullback.fst V.structureMap SK.hom := by
      refine (hζ0pulled_map.symm).trans ?_
      rw [← heζ0map]
      exact Category.assoc _ _ _
    calc g ≫ mζ0
        = eP.hom ≫ eξ0curveIso.hom ≫ rK ≫ eζ0curveIso.inv ≫ fstY ≫ mζ0 := by
            dsimp [g]
            simp only [Category.assoc]
      _ = eP.hom ≫ eξ0curveIso.hom ≫ rK ≫ eζ0curveIso.inv ≫
            (eζ0curveIso.hom ≫ ζK.of.obj.map ≫ pullback.fst V.structureMap SK.hom) := by
            rw [hfstY]
      _ = eP.hom ≫ eξ0curveIso.hom ≫ rK ≫ ζK.of.obj.map ≫
            pullback.fst V.structureMap SK.hom := by
            have hcancel : eζ0curveIso.inv ≫ (eζ0curveIso.hom ≫
                (ζK.of.obj.map ≫ pullback.fst V.structureMap SK.hom)) =
                ζK.of.obj.map ≫ pullback.fst V.structureMap SK.hom := by
              rw [← Category.assoc, ← Category.assoc, eζ0curveIso.inv_hom_id, Category.id_comp]
            rw [hcancel]
      _ = eP.hom ≫ eξ0curveIso.hom ≫ (rK ≫ ζK.of.obj.map) ≫
            pullback.fst V.structureMap SK.hom := by
            simp only [Category.assoc]
      _ = eP.hom ≫ eξ0curveIso.hom ≫ (ξK.of.obj.map ≫
            pullback.fst V.structureMap SK.hom) := by
            simp only [Category.assoc]
            rw [hmapK]
      _ = (eP.hom ≫ (eξ0curveIso.hom ≫ ξK.of.obj.map)) ≫
            pullback.fst V.structureMap SK.hom := by
            simp only [Category.assoc]
      _ = (eP.hom ≫ ((Fξ.map ιB0.op.toLoc).toFunctor.obj ξ0).of.obj.map) ≫
            pullback.fst V.structureMap SK.hom := by
            rw [heξ0map]
      _ = eP.hom ≫ (((Fξ.map ιB0.op.toLoc).toFunctor.obj ξ0).of.obj.map ≫
            pullback.fst V.structureMap SK.hom) := Category.assoc _ _ _
      _ = eP.hom ≫ (pullback.fst πX0 ιB0.left ≫ mξ0) := by
            exact congrArg (fun k => eP.hom ≫ k) hξ0pulled_map
      _ = (eP.hom ≫ pullback.fst πX0 ιB0.left) ≫ mξ0 :=
            (Category.assoc _ _ _).symm
      _ = pullback.fst πX φA ≫ mξ0 := by
            rw [heP_fst]
  have hprojV : (pullback.fst πC₁ φ₁ ≫ u₁) ≫ pullback.fst V.structureMap TB₁.hom =
      (pullback.fst πC₁ φ₁ ≫ vξ₁) ≫ pullback.fst V.structureMap TB₁.hom := by
    have hfstvξ : vξ₁ ≫ pullback.fst V.structureMap TB₁.hom =
        pullback.fst πX φ₁inc ≫ mξ0 := by
      change pullback.map πX φ₁inc V.structureMap TB₁.hom mξ0
        (𝟙 (Spec (.of A₁))) (isoSpec.hom ≫ TB0.hom) heqVξ1 heqVξ2 ≫
        pullback.fst V.structureMap TB₁.hom = pullback.fst πX φ₁inc ≫ mξ0
      rw [Stacks.CategoryTheory.Limits.pullback.map_fst]
    have hfstvζ : vζ₁ ≫ pullback.fst V.structureMap TB₁.hom =
        pullback.fst πY0 t₁ ≫ mζ0 := by
      change pullback.map πY0 t₁ V.structureMap TB₁.hom mζ0
        (𝟙 (Spec (.of A₁))) TB0.hom heqVζ1 heqVζ2 ≫
        pullback.fst V.structureMap TB₁.hom = pullback.fst πY0 t₁ ≫ mζ0
      rw [Stacks.CategoryTheory.Limits.pullback.map_fst]
    calc (pullback.fst πC₁ φ₁ ≫ u₁) ≫ pullback.fst V.structureMap TB₁.hom
        = (pullback.fst πC₁ φ₁ ≫ (r₁ ≫ vζ₁)) ≫
            pullback.fst V.structureMap TB₁.hom := rfl
      _ = pullback.fst πC₁ φ₁ ≫ r₁ ≫ (vζ₁ ≫
            pullback.fst V.structureMap TB₁.hom) := by
            simp only [Category.assoc]
      _ = pullback.fst πC₁ φ₁ ≫ r₁ ≫ (pullback.fst πY0 t₁ ≫ mζ0) := by
            rw [hfstvζ]
      _ = pullback.fst πC₁ φ₁ ≫ (r₁ ≫ pullback.fst πY0 t₁) ≫ mζ0 := by
            simp only [Category.assoc]
      _ = pullback.fst πC₁ φ₁ ≫ f₁ ≫ mζ0 := by rw [hr₁_fst]
      _ = (pullback.fst πC₁ φ₁ ≫ f₁) ≫ mζ0 := (Category.assoc _ _ _).symm
      _ = (l ≫ g) ≫ mζ0 := by rw [hl_g]
      _ = l ≫ (g ≫ mζ0) := Category.assoc _ _ _
      _ = l ≫ (pullback.fst πX φA ≫ mξ0) := by rw [hg_map]
      _ = (l ≫ pullback.fst πX φA) ≫ mξ0 := (Category.assoc _ _ _).symm
      _ = (pullback.fst πC₁ φ₁ ≫ pullback.fst πX φ₁inc) ≫ mξ0 := by rw [hl_fst]
      _ = pullback.fst πC₁ φ₁ ≫ (pullback.fst πX φ₁inc ≫ mξ0) :=
            Category.assoc _ _ _
      _ = pullback.fst πC₁ φ₁ ≫ (vξ₁ ≫
            pullback.fst V.structureMap TB₁.hom) := by rw [hfstvξ]
      _ = (pullback.fst πC₁ φ₁ ≫ vξ₁) ≫ pullback.fst V.structureMap TB₁.hom :=
            (Category.assoc _ _ _).symm
  have huv : (Over.pullback (Spec.map (CommRingCat.ofHom A₁.val.toRingHom))).map
        (Over.homMk u₁ hu₁_over : Over.mk πC₁ ⟶ Over.mk πT₁) =
      (Over.pullback (Spec.map (CommRingCat.ofHom A₁.val.toRingHom))).map
        (Over.homMk vξ₁ hvξ₁_over : Over.mk πC₁ ⟶ Over.mk πT₁) := by
    rw [← hφ₁eq]
    rw [CategoryTheory.Over.pullback_map_eq_map_iff]
    change (pullback.fst πC₁ φ₁ ≫ u₁ = pullback.fst πC₁ φ₁ ≫ vξ₁)
    apply pullback.hom_ext (f := V.structureMap) (g := TB₁.hom)
    · -- projection to V
      exact hprojV
    · -- projection to Spec A₁
      calc (pullback.fst πC₁ φ₁ ≫ u₁) ≫
              pullback.snd V.structureMap TB₁.hom
          = pullback.fst πC₁ φ₁ ≫
              (u₁ ≫ pullback.snd V.structureMap TB₁.hom) := by
              simp only [Category.assoc]
        _ = pullback.fst πC₁ φ₁ ≫ πC₁ := by
              rw [hu₁_over]
        _ = pullback.fst πC₁ φ₁ ≫
              (vξ₁ ≫ pullback.snd V.structureMap TB₁.hom) := by
              rw [hvξ₁_over]
        _ = (pullback.fst πC₁ φ₁ ≫ vξ₁) ≫
              pullback.snd V.structureMap TB₁.hom := by
              simp only [Category.assoc]
  obtain ⟨A₂, hA₂, hle12, hmapEq⟩ :=
    descendMapEq B0 K A₁ hA₁ C₁ VB₁ πC₁ πT₁
      u₁ vξ₁ hu₁_over hvξ₁_over huv
  -- Part B, step B4: descend the section to a finite-type stage.
  let rel₂ : Spec (.of A₂) ⟶ Spec (.of A₁) :=
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle12).toRingHom)
  let φ₂ : Spec (.of K) ⟶ Spec (.of A₂) :=
    Spec.map (CommRingCat.ofHom A₂.val.toRingHom)
  have hφ₂rel₂ : φ₂ ≫ rel₂ =
      Spec.map (CommRingCat.ofHom A₁.val.toRingHom) := by
    dsimp [φ₂, rel₂]
    rw [← Spec.map_comp]
    congr 1
  have hφ₂_eq : φ₂ ≫ rel₂ = φ₁ := by
    rw [hφ₂rel₂, hφ₁eq]
  have hφ₁t₁_spec : φ₁ ≫ t₁ =
      Spec.map (CommRingCat.ofHom (algebraMap B0 K)) := by
    rw [hφ₁eq]
    dsimp [t₁]
    rw [← Spec.map_comp]
    congr 1
  have hφ₁t₁ : φ₁ ≫ t₁ = φ0K := by
    rw [hφ₁t₁_spec]
    rfl
  let C₂ : Scheme := pullback πC₁ rel₂
  let πC₂ : C₂ ⟶ Spec (.of A₂) := pullback.snd πC₁ rel₂
  let Y₂ : Scheme := pullback πY₁ rel₂
  let πY₂ : Y₂ ⟶ Spec (.of A₂) := pullback.snd πY₁ rel₂
  have heq_r2_1 : πC₁ ≫ 𝟙 (Spec (.of A₁)) = r₁ ≫ πY₁ := by
    rw [Category.comp_id, hr₁_snd]
  have heq_r2_2 : rel₂ ≫ 𝟙 (Spec (.of A₁)) =
      𝟙 (Spec (.of A₂)) ≫ rel₂ := by
    simp
  let r₂ : C₂ ⟶ Y₂ :=
    pullback.map πC₁ rel₂ πY₁ rel₂ r₁ (𝟙 (Spec (.of A₂))) (𝟙 (Spec (.of A₁)))
      heq_r2_1 heq_r2_2
  have hr₂_snd : r₂ ≫ πY₂ = πC₂ := by
    change pullback.map πC₁ rel₂ πY₁ rel₂ r₁ (𝟙 (Spec (.of A₂)))
      (𝟙 (Spec (.of A₁))) heq_r2_1 heq_r2_2 ≫
      pullback.snd πY₁ rel₂ = pullback.snd πC₁ rel₂
    rw [Stacks.CategoryTheory.Limits.pullback.map_snd]
    simp
  let pYK0 : Spec (.of K) ⟶ YK0 := pK ≫ eζ0curveIso.inv
  have hpYK0 : pYK0 ≫ πYK0 = 𝟙 (Spec (.of K)) := by
    calc pYK0 ≫ πYK0
        = pK ≫ (eζ0curveIso.inv ≫ πYK0) := by
            dsimp [pYK0]
            rw [Category.assoc]
      _ = pK ≫ ζK.of.obj.curve.toBase := by rw [heζ0base_inv]
      _ = 𝟙 (Spec (.of K)) := hpK
  let pY0K : Spec (.of K) ⟶ Y0 := pYK0 ≫ fstY
  have hpY0K : pY0K ≫ πY0 = φ0K := by
    calc pY0K ≫ πY0
        = pYK0 ≫ (fstY ≫ πY0) := by
            dsimp [pY0K]
            rw [Category.assoc]
      _ = pYK0 ≫ (πYK0 ≫ φ0K) := by rw [hYbase]
      _ = (pYK0 ≫ πYK0) ≫ φ0K := (Category.assoc _ _ _).symm
      _ = 𝟙 (Spec (.of K)) ≫ φ0K := by rw [hpYK0]
      _ = φ0K := Category.id_comp _
  let q₁ : Spec (.of K) ⟶ Y₁ :=
    pullback.lift pY0K φ₁ (by
      calc pY0K ≫ πY0 = φ0K := hpY0K
        _ = φ₁ ≫ t₁ := hφ₁t₁.symm)
  have hq₁_snd : q₁ ≫ πY₁ = φ₁ := by
    dsimp [q₁]
    exact pullback.lift_snd _ _ _
  let q₂ : Spec (.of K) ⟶ Y₂ :=
    pullback.lift q₁ φ₂ (by
      calc q₁ ≫ πY₁ = φ₁ := hq₁_snd
        _ = φ₂ ≫ rel₂ := hφ₂_eq.symm)
  have hq₂_snd : q₂ ≫ πY₂ = φ₂ := by
    dsimp [q₂]
    exact pullback.lift_snd _ _ _
  have hftA₂ : Algebra.FiniteType B0 A₂ := (Subalgebra.fg_iff_finiteType A₂).1 hA₂
  have hftA₂C : Algebra.FiniteType ℂ A₂ := Algebra.FiniteType.trans hftB0 hftA₂
  haveI : IsNoetherianRing A₂ := Algebra.FiniteType.isNoetherianRing ℂ A₂
  haveI : AlgebraicGeometry.IsNoetherian (Spec (.of A₂)) := inferInstance
  haveI hNoethY₂ : AlgebraicGeometry.IsNoetherian Y₂ :=
    Stacks.Compactification.isNoetherian_of_isProper πY₂
  haveI hLocNoethY₂ : AlgebraicGeometry.IsLocallyNoetherian Y₂ :=
    hNoethY₂.toIsLocallyNoetherian
  haveI : CompactSpace ↥Y₂ := hNoethY₂.toCompactSpace
  haveI : QuasiSeparatedSpace ↥Y₂ :=
    AlgebraicGeometry.IsLocallyNoetherian.quasiSeparatedSpace
  haveI : LocallyOfFinitePresentation πY₂ := by
    change LocallyOfFinitePresentation (pullback.snd πY₁ rel₂)
    infer_instance
  obtain ⟨A₃, hA₃, hle23, section₃, hsec₃_snd, hsec₃_fst⟩ :=
    descendSection B0 K A₂ hA₂ Y₂ πY₂ q₂ (by simpa [φ₂] using hq₂_snd)
  let rel₃ : Spec (.of A₃) ⟶ Spec (.of A₂) :=
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle23).toRingHom)
  let φ₃ : Spec (.of K) ⟶ Spec (.of A₃) :=
    Spec.map (CommRingCat.ofHom A₃.val.toRingHom)
  let Y₃ : Scheme := pullback πY₂ rel₃
  let πY₃ : Y₃ ⟶ Spec (.of A₃) := pullback.snd πY₂ rel₃
  let p₃ : Spec (.of A₃) ⟶ Y₃ := section₃
  have hp₃ : p₃ ≫ πY₃ = 𝟙 (Spec (.of A₃)) := hsec₃_snd
  let C₃ : Scheme := pullback πC₂ rel₃
  let πC₃ : C₃ ⟶ Spec (.of A₃) := pullback.snd πC₂ rel₃
  have heq_r3_1 : πC₂ ≫ 𝟙 (Spec (.of A₂)) = r₂ ≫ πY₂ := by
    rw [Category.comp_id, hr₂_snd]
  have heq_r3_2 : rel₃ ≫ 𝟙 (Spec (.of A₂)) =
      𝟙 (Spec (.of A₃)) ≫ rel₃ := by
    simp
  let r₃ : C₃ ⟶ Y₃ :=
    pullback.map πC₂ rel₃ πY₂ rel₃ r₂ (𝟙 (Spec (.of A₃))) (𝟙 (Spec (.of A₂)))
      heq_r3_1 heq_r3_2
  have hr₃_snd : r₃ ≫ πY₃ = πC₃ := by
    change pullback.map πC₂ rel₃ πY₂ rel₃ r₂ (𝟙 (Spec (.of A₃)))
      (𝟙 (Spec (.of A₂))) heq_r3_1 heq_r3_2 ≫
      pullback.snd πY₂ rel₃ = pullback.snd πC₂ rel₃
    rw [Stacks.CategoryTheory.Limits.pullback.map_snd]
    simp
  have hφ₁φ₁inc : φ₁ ≫ φ₁inc = φA := by
    rw [hφ₁eq]
    dsimp [φ₁inc, φA]
    rw [← Spec.map_comp]
    congr 1
  have hφ₃rel₃ : φ₃ ≫ rel₃ = φ₂ := by
    dsimp [φ₃, rel₃, φ₂]
    rw [← Spec.map_comp]
    congr 1
  let eD : pullback πC₁ φ₁ ≅ P :=
    (pullbackLeftPullbackSndIso πX φ₁inc φ₁).trans
      (pullback.congrHom (rfl : πX = πX) hφ₁φ₁inc)
  have heD_fst : eD.hom ≫ pullback.fst πX φA =
      pullback.fst πC₁ φ₁ ≫ pullback.fst πX φ₁inc := by
    dsimp [eD]
    rw [Category.assoc, Stacks.Chow.pullbackCongrHom_hom_fst,
      pullbackLeftPullbackSndIso_hom_fst]
  have heD_snd : eD.hom ≫ pullback.snd πX φA = pullback.snd πC₁ φ₁ := by
    dsimp [eD]
    rw [Category.assoc, Stacks.Chow.pullbackCongrHom_hom_snd,
      pullbackLeftPullbackSndIso_hom_snd]
  have hl_eq : l = eD.hom := by
    apply pullback.hom_ext (f := πX) (g := φA)
    · rw [hl_fst, heD_fst]
    · rw [hl_snd, heD_snd]
  let eY1raw : pullback πY₁ φ₁ ≅ YK0 :=
    (pullbackLeftPullbackSndIso πY0 t₁ φ₁).trans
      (pullback.congrHom (rfl : πY0 = πY0) hφ₁t₁)
  have heY1raw_fst : eY1raw.hom ≫ pullback.fst πY0 φ0K =
      pullback.fst πY₁ φ₁ ≫ pullback.fst πY0 t₁ := by
    dsimp only [eY1raw]
    rw [Iso.trans_hom, Category.assoc, Stacks.Chow.pullbackCongrHom_hom_fst,
      pullbackLeftPullbackSndIso_hom_fst]
  have heY1raw_snd : eY1raw.hom ≫ pullback.snd πY0 φ0K =
      pullback.snd πY₁ φ₁ := by
    dsimp only [eY1raw]
    rw [Iso.trans_hom, Category.assoc, Stacks.Chow.pullbackCongrHom_hom_snd,
      pullbackLeftPullbackSndIso_hom_snd]
  let r₁K : pullback πC₁ φ₁ ⟶ pullback πY₁ φ₁ :=
    pullback.map πC₁ φ₁ πY₁ φ₁ r₁ (𝟙 (Spec (.of K))) (𝟙 (Spec (.of A₁)))
      (by rw [Category.comp_id, hr₁_snd]) (by simp)
  have hr₁K_fst : r₁K ≫ pullback.fst πY₁ φ₁ =
      pullback.fst πC₁ φ₁ ≫ r₁ := by
    change pullback.map πC₁ φ₁ πY₁ φ₁ r₁ (𝟙 (Spec (.of K))) (𝟙 (Spec (.of A₁)))
      (by rw [Category.comp_id, hr₁_snd]) (by simp) ≫
      pullback.fst πY₁ φ₁ = pullback.fst πC₁ φ₁ ≫ r₁
    rw [Stacks.CategoryTheory.Limits.pullback.map_fst]
  have hr₁K_snd : r₁K ≫ pullback.snd πY₁ φ₁ = pullback.snd πC₁ φ₁ := by
    change pullback.map πC₁ φ₁ πY₁ φ₁ r₁ (𝟙 (Spec (.of K))) (𝟙 (Spec (.of A₁)))
      (by rw [Category.comp_id, hr₁_snd]) (by simp) ≫
      pullback.snd πY₁ φ₁ = pullback.snd πC₁ φ₁
    rw [Stacks.CategoryTheory.Limits.pullback.map_snd]
    simp
  let rPK : P ⟶ YK0 := eP.hom ≫ eξ0curveIso.hom ≫ rK ≫ eζ0curveIso.inv
  have hrPK_snd : rPK ≫ pullback.snd πY0 φ0K = pullback.snd πX φA := by
    change (eP.hom ≫ eξ0curveIso.hom ≫ rK ≫ eζ0curveIso.inv) ≫
        pullback.snd πY0 φ0K = pullback.snd πX φA
    calc (eP.hom ≫ eξ0curveIso.hom ≫ rK ≫ eζ0curveIso.inv) ≫
          pullback.snd πY0 φ0K
        = eP.hom ≫ eξ0curveIso.hom ≫ rK ≫
            (eζ0curveIso.inv ≫ pullback.snd πY0 φ0K) := by
            simp only [Category.assoc]
      _ = eP.hom ≫ eξ0curveIso.hom ≫ rK ≫ ζK.of.obj.curve.toBase := by
            rw [heζ0base_inv_pb]
      _ = eP.hom ≫ eξ0curveIso.hom ≫ (rK ≫ ζK.of.obj.curve.toBase) := by
            simp only [Category.assoc]
      _ = eP.hom ≫ eξ0curveIso.hom ≫ ξK.of.obj.curve.toBase := by rw [hbaseK]
      _ = eP.hom ≫ πXK0 := by rw [heξ0base]
      _ = pullback.snd πX φA := heP_snd
  have hrPK_fst : rPK ≫ pullback.fst πY0 φ0K = g := by
    change (eP.hom ≫ eξ0curveIso.hom ≫ rK ≫ eζ0curveIso.inv) ≫
        pullback.fst πY0 φ0K =
      eP.hom ≫ eξ0curveIso.hom ≫ rK ≫ eζ0curveIso.inv ≫
        pullback.fst πY0 φ0K
    simp only [Category.assoc]
  have hcompat₁raw : r₁K ≫ eY1raw.hom = l ≫ rPK := by
    apply pullback.hom_ext (f := πY0) (g := φ0K)
    · calc (r₁K ≫ eY1raw.hom) ≫ pullback.fst πY0 φ0K
          = r₁K ≫ (eY1raw.hom ≫ pullback.fst πY0 φ0K) := by rw [Category.assoc]
        _ = r₁K ≫ (pullback.fst πY₁ φ₁ ≫ pullback.fst πY0 t₁) := by
              rw [heY1raw_fst]
        _ = (r₁K ≫ pullback.fst πY₁ φ₁) ≫ pullback.fst πY0 t₁ :=
              (Category.assoc _ _ _).symm
        _ = (pullback.fst πC₁ φ₁ ≫ r₁) ≫ pullback.fst πY0 t₁ := by rw [hr₁K_fst]
        _ = pullback.fst πC₁ φ₁ ≫ (r₁ ≫ pullback.fst πY0 t₁) := Category.assoc _ _ _
        _ = pullback.fst πC₁ φ₁ ≫ f₁ := by rw [hr₁_fst]
        _ = l ≫ g := hl_g.symm
        _ = l ≫ (rPK ≫ pullback.fst πY0 φ0K) := by rw [hrPK_fst]
        _ = (l ≫ rPK) ≫ pullback.fst πY0 φ0K := (Category.assoc _ _ _).symm
    · calc (r₁K ≫ eY1raw.hom) ≫ pullback.snd πY0 φ0K
          = r₁K ≫ (eY1raw.hom ≫ pullback.snd πY0 φ0K) := by rw [Category.assoc]
        _ = r₁K ≫ pullback.snd πY₁ φ₁ := by rw [heY1raw_snd]
        _ = pullback.snd πC₁ φ₁ := hr₁K_snd
        _ = l ≫ pullback.snd πX φA := hl_snd.symm
        _ = l ≫ (rPK ≫ pullback.snd πY0 φ0K) := by rw [hrPK_snd]
        _ = (l ≫ rPK) ≫ pullback.snd πY0 φ0K := (Category.assoc _ _ _).symm
  let eY1K : pullback πY₁ φ₁ ≅ ζK.of.obj.curve.total :=
    eY1raw.trans eζ0curveIso
  let eC1K : pullback πC₁ φ₁ ≅ ξK.of.obj.curve.total :=
    eD.trans (eP.trans eξ0curveIso)
  have hcompat₁ : r₁K ≫ eY1K.hom = eC1K.hom ≫ rK := by
    calc r₁K ≫ eY1K.hom
        = (r₁K ≫ eY1raw.hom) ≫ eζ0curveIso.hom := by
            dsimp only [eY1K]
            rw [Iso.trans_hom, Category.assoc]
      _ = (l ≫ rPK) ≫ eζ0curveIso.hom := by rw [hcompat₁raw]
      _ = l ≫ (eP.hom ≫ eξ0curveIso.hom ≫ rK) := by
            dsimp only [rPK]
            simp only [Category.assoc]
            rw [eζ0curveIso.inv_hom_id, Category.comp_id]
      _ = eD.hom ≫ eP.hom ≫ eξ0curveIso.hom ≫ rK := by
            rw [hl_eq]
      _ = eC1K.hom ≫ rK := by
            simp only [eC1K, Iso.trans_hom, Category.assoc]
  have hr₂_fst : r₂ ≫ pullback.fst πY₁ rel₂ = pullback.fst πC₁ rel₂ ≫ r₁ := by
    change pullback.map πC₁ rel₂ πY₁ rel₂ r₁ (𝟙 (Spec (.of A₂)))
      (𝟙 (Spec (.of A₁))) heq_r2_1 heq_r2_2 ≫
      pullback.fst πY₁ rel₂ = pullback.fst πC₁ rel₂ ≫ r₁
    rw [Stacks.CategoryTheory.Limits.pullback.map_fst]
  let eY2pre : pullback πY₂ φ₂ ≅ pullback πY₁ φ₁ :=
    (pullbackLeftPullbackSndIso πY₁ rel₂ φ₂).trans
      (pullback.congrHom (rfl : πY₁ = πY₁) hφ₂_eq)
  have heY2pre_fst : eY2pre.hom ≫ pullback.fst πY₁ φ₁ =
      pullback.fst πY₂ φ₂ ≫ pullback.fst πY₁ rel₂ := by
    dsimp [eY2pre]
    rw [Category.assoc, Stacks.Chow.pullbackCongrHom_hom_fst,
      pullbackLeftPullbackSndIso_hom_fst]
  have heY2pre_snd : eY2pre.hom ≫ pullback.snd πY₁ φ₁ =
      pullback.snd πY₂ φ₂ := by
    dsimp [eY2pre]
    rw [Category.assoc, Stacks.Chow.pullbackCongrHom_hom_snd,
      pullbackLeftPullbackSndIso_hom_snd]
  let eC2pre : pullback πC₂ φ₂ ≅ pullback πC₁ φ₁ :=
    (pullbackLeftPullbackSndIso πC₁ rel₂ φ₂).trans
      (pullback.congrHom (rfl : πC₁ = πC₁) hφ₂_eq)
  have heC2pre_fst : eC2pre.hom ≫ pullback.fst πC₁ φ₁ =
      pullback.fst πC₂ φ₂ ≫ pullback.fst πC₁ rel₂ := by
    dsimp [eC2pre]
    rw [Category.assoc, Stacks.Chow.pullbackCongrHom_hom_fst,
      pullbackLeftPullbackSndIso_hom_fst]
  have heC2pre_snd : eC2pre.hom ≫ pullback.snd πC₁ φ₁ =
      pullback.snd πC₂ φ₂ := by
    dsimp [eC2pre]
    rw [Category.assoc, Stacks.Chow.pullbackCongrHom_hom_snd,
      pullbackLeftPullbackSndIso_hom_snd]
  let r₂K : pullback πC₂ φ₂ ⟶ pullback πY₂ φ₂ :=
    pullback.map πC₂ φ₂ πY₂ φ₂ r₂ (𝟙 (Spec (.of K))) (𝟙 (Spec (.of A₂)))
      (by rw [Category.comp_id, hr₂_snd]) (by simp)
  have hr₂K_fst : r₂K ≫ pullback.fst πY₂ φ₂ =
      pullback.fst πC₂ φ₂ ≫ r₂ := by
    change pullback.map πC₂ φ₂ πY₂ φ₂ r₂ (𝟙 (Spec (.of K))) (𝟙 (Spec (.of A₂)))
      (by rw [Category.comp_id, hr₂_snd]) (by simp) ≫
      pullback.fst πY₂ φ₂ = pullback.fst πC₂ φ₂ ≫ r₂
    rw [Stacks.CategoryTheory.Limits.pullback.map_fst]
  have hr₂K_snd : r₂K ≫ pullback.snd πY₂ φ₂ = pullback.snd πC₂ φ₂ := by
    change pullback.map πC₂ φ₂ πY₂ φ₂ r₂ (𝟙 (Spec (.of K))) (𝟙 (Spec (.of A₂)))
      (by rw [Category.comp_id, hr₂_snd]) (by simp) ≫
      pullback.snd πY₂ φ₂ = pullback.snd πC₂ φ₂
    rw [Stacks.CategoryTheory.Limits.pullback.map_snd]
    simp
  have hstep₂ : eC2pre.hom ≫ r₁K = r₂K ≫ eY2pre.hom := by
    apply pullback.hom_ext (f := πY₁) (g := φ₁)
    · calc (eC2pre.hom ≫ r₁K) ≫ pullback.fst πY₁ φ₁
          = eC2pre.hom ≫ (r₁K ≫ pullback.fst πY₁ φ₁) := by rw [Category.assoc]
        _ = eC2pre.hom ≫ (pullback.fst πC₁ φ₁ ≫ r₁) := by rw [hr₁K_fst]
        _ = (eC2pre.hom ≫ pullback.fst πC₁ φ₁) ≫ r₁ := (Category.assoc _ _ _).symm
        _ = (pullback.fst πC₂ φ₂ ≫ pullback.fst πC₁ rel₂) ≫ r₁ := by
              rw [heC2pre_fst]
        _ = pullback.fst πC₂ φ₂ ≫ (pullback.fst πC₁ rel₂ ≫ r₁) :=
              Category.assoc _ _ _
        _ = pullback.fst πC₂ φ₂ ≫ (r₂ ≫ pullback.fst πY₁ rel₂) := by
              rw [hr₂_fst]
        _ = (pullback.fst πC₂ φ₂ ≫ r₂) ≫ pullback.fst πY₁ rel₂ :=
              (Category.assoc _ _ _).symm
        _ = (r₂K ≫ pullback.fst πY₂ φ₂) ≫ pullback.fst πY₁ rel₂ := by
              rw [hr₂K_fst]
        _ = r₂K ≫ (pullback.fst πY₂ φ₂ ≫ pullback.fst πY₁ rel₂) :=
              Category.assoc _ _ _
        _ = r₂K ≫ (eY2pre.hom ≫ pullback.fst πY₁ φ₁) := by
              rw [heY2pre_fst]
        _ = (r₂K ≫ eY2pre.hom) ≫ pullback.fst πY₁ φ₁ :=
              (Category.assoc _ _ _).symm
    · calc (eC2pre.hom ≫ r₁K) ≫ pullback.snd πY₁ φ₁
          = eC2pre.hom ≫ (r₁K ≫ pullback.snd πY₁ φ₁) := by rw [Category.assoc]
        _ = eC2pre.hom ≫ pullback.snd πC₁ φ₁ := by rw [hr₁K_snd]
        _ = pullback.snd πC₂ φ₂ := heC2pre_snd
        _ = r₂K ≫ pullback.snd πY₂ φ₂ := hr₂K_snd.symm
        _ = r₂K ≫ (eY2pre.hom ≫ pullback.snd πY₁ φ₁) := by rw [heY2pre_snd]
        _ = (r₂K ≫ eY2pre.hom) ≫ pullback.snd πY₁ φ₁ :=
              (Category.assoc _ _ _).symm
  let eY2to0 : pullback πY₂ φ₂ ≅ YK0 := eY2pre.trans eY1raw
  let eY2K : pullback πY₂ φ₂ ≅ ζK.of.obj.curve.total := eY2to0.trans eζ0curveIso
  let eC2 : pullback πC₂ φ₂ ≅ ξK.of.obj.curve.total := eC2pre.trans eC1K
  have hcompat₂ : r₂K ≫ eY2K.hom = eC2.hom ≫ rK := by
    calc r₂K ≫ eY2K.hom
        = (r₂K ≫ eY2pre.hom) ≫ eY1K.hom := by
            dsimp [eY2K, eY2to0, eY1K]
            simp only [Iso.trans_hom, Category.assoc]
      _ = (eC2pre.hom ≫ r₁K) ≫ eY1K.hom := by rw [← hstep₂]
      _ = eC2pre.hom ≫ (r₁K ≫ eY1K.hom) := Category.assoc _ _ _
      _ = eC2pre.hom ≫ (eC1K.hom ≫ rK) := by rw [hcompat₁]
      _ = (eC2pre.hom ≫ eC1K.hom) ≫ rK := (Category.assoc _ _ _).symm
      _ = eC2.hom ≫ rK := by
            simp only [eC2, Iso.trans_hom]
  have hr₃_fst : r₃ ≫ pullback.fst πY₂ rel₃ = pullback.fst πC₂ rel₃ ≫ r₂ := by
    change pullback.map πC₂ rel₃ πY₂ rel₃ r₂ (𝟙 (Spec (.of A₃)))
      (𝟙 (Spec (.of A₂))) heq_r3_1 heq_r3_2 ≫
      pullback.fst πY₂ rel₃ = pullback.fst πC₂ rel₃ ≫ r₂
    rw [Stacks.CategoryTheory.Limits.pullback.map_fst]
  let eY3pre : pullback πY₃ φ₃ ≅ pullback πY₂ φ₂ :=
    (pullbackLeftPullbackSndIso πY₂ rel₃ φ₃).trans
      (pullback.congrHom (rfl : πY₂ = πY₂) hφ₃rel₃)
  have heY3pre_fst : eY3pre.hom ≫ pullback.fst πY₂ φ₂ =
      pullback.fst πY₃ φ₃ ≫ pullback.fst πY₂ rel₃ := by
    dsimp [eY3pre]
    rw [Category.assoc, Stacks.Chow.pullbackCongrHom_hom_fst,
      pullbackLeftPullbackSndIso_hom_fst]
  have heY3pre_snd : eY3pre.hom ≫ pullback.snd πY₂ φ₂ =
      pullback.snd πY₃ φ₃ := by
    dsimp [eY3pre]
    rw [Category.assoc, Stacks.Chow.pullbackCongrHom_hom_snd,
      pullbackLeftPullbackSndIso_hom_snd]
  let eC3pre : pullback πC₃ φ₃ ≅ pullback πC₂ φ₂ :=
    (pullbackLeftPullbackSndIso πC₂ rel₃ φ₃).trans
      (pullback.congrHom (rfl : πC₂ = πC₂) hφ₃rel₃)
  have heC3pre_fst : eC3pre.hom ≫ pullback.fst πC₂ φ₂ =
      pullback.fst πC₃ φ₃ ≫ pullback.fst πC₂ rel₃ := by
    dsimp [eC3pre]
    rw [Category.assoc, Stacks.Chow.pullbackCongrHom_hom_fst,
      pullbackLeftPullbackSndIso_hom_fst]
  have heC3pre_snd : eC3pre.hom ≫ pullback.snd πC₂ φ₂ =
      pullback.snd πC₃ φ₃ := by
    dsimp [eC3pre]
    rw [Category.assoc, Stacks.Chow.pullbackCongrHom_hom_snd,
      pullbackLeftPullbackSndIso_hom_snd]
  let r₃K : pullback πC₃ φ₃ ⟶ pullback πY₃ φ₃ :=
    pullback.map πC₃ φ₃ πY₃ φ₃ r₃ (𝟙 (Spec (.of K))) (𝟙 (Spec (.of A₃)))
      (by rw [Category.comp_id, hr₃_snd]) (by simp)
  have hr₃K_fst : r₃K ≫ pullback.fst πY₃ φ₃ =
      pullback.fst πC₃ φ₃ ≫ r₃ := by
    change pullback.map πC₃ φ₃ πY₃ φ₃ r₃ (𝟙 (Spec (.of K))) (𝟙 (Spec (.of A₃)))
      (by rw [Category.comp_id, hr₃_snd]) (by simp) ≫
      pullback.fst πY₃ φ₃ = pullback.fst πC₃ φ₃ ≫ r₃
    rw [Stacks.CategoryTheory.Limits.pullback.map_fst]
  have hr₃K_snd : r₃K ≫ pullback.snd πY₃ φ₃ = pullback.snd πC₃ φ₃ := by
    change pullback.map πC₃ φ₃ πY₃ φ₃ r₃ (𝟙 (Spec (.of K))) (𝟙 (Spec (.of A₃)))
      (by rw [Category.comp_id, hr₃_snd]) (by simp) ≫
      pullback.snd πY₃ φ₃ = pullback.snd πC₃ φ₃
    rw [Stacks.CategoryTheory.Limits.pullback.map_snd]
    simp
  have hstep₃ : eC3pre.hom ≫ r₂K = r₃K ≫ eY3pre.hom := by
    apply pullback.hom_ext (f := πY₂) (g := φ₂)
    · calc (eC3pre.hom ≫ r₂K) ≫ pullback.fst πY₂ φ₂
          = eC3pre.hom ≫ (r₂K ≫ pullback.fst πY₂ φ₂) := by rw [Category.assoc]
        _ = eC3pre.hom ≫ (pullback.fst πC₂ φ₂ ≫ r₂) := by rw [hr₂K_fst]
        _ = (eC3pre.hom ≫ pullback.fst πC₂ φ₂) ≫ r₂ := (Category.assoc _ _ _).symm
        _ = (pullback.fst πC₃ φ₃ ≫ pullback.fst πC₂ rel₃) ≫ r₂ := by
              rw [heC3pre_fst]
        _ = pullback.fst πC₃ φ₃ ≫ (pullback.fst πC₂ rel₃ ≫ r₂) :=
              Category.assoc _ _ _
        _ = pullback.fst πC₃ φ₃ ≫ (r₃ ≫ pullback.fst πY₂ rel₃) := by
              rw [hr₃_fst]
        _ = (pullback.fst πC₃ φ₃ ≫ r₃) ≫ pullback.fst πY₂ rel₃ :=
              (Category.assoc _ _ _).symm
        _ = (r₃K ≫ pullback.fst πY₃ φ₃) ≫ pullback.fst πY₂ rel₃ := by
              rw [hr₃K_fst]
        _ = r₃K ≫ (pullback.fst πY₃ φ₃ ≫ pullback.fst πY₂ rel₃) :=
              Category.assoc _ _ _
        _ = r₃K ≫ (eY3pre.hom ≫ pullback.fst πY₂ φ₂) := by
              rw [heY3pre_fst]
        _ = (r₃K ≫ eY3pre.hom) ≫ pullback.fst πY₂ φ₂ :=
              (Category.assoc _ _ _).symm
    · calc (eC3pre.hom ≫ r₂K) ≫ pullback.snd πY₂ φ₂
          = eC3pre.hom ≫ (r₂K ≫ pullback.snd πY₂ φ₂) := by rw [Category.assoc]
        _ = eC3pre.hom ≫ pullback.snd πC₂ φ₂ := by rw [hr₂K_snd]
        _ = pullback.snd πC₃ φ₃ := heC3pre_snd
        _ = r₃K ≫ pullback.snd πY₃ φ₃ := hr₃K_snd.symm
        _ = r₃K ≫ (eY3pre.hom ≫ pullback.snd πY₂ φ₂) := by rw [heY3pre_snd]
        _ = (r₃K ≫ eY3pre.hom) ≫ pullback.snd πY₂ φ₂ :=
              (Category.assoc _ _ _).symm
  let eY3to0 : pullback πY₃ φ₃ ≅ YK0 := eY3pre.trans eY2to0
  let eY3K : pullback πY₃ φ₃ ≅ ζK.of.obj.curve.total := eY3to0.trans eζ0curveIso
  let eC3 : pullback πC₃ φ₃ ≅ ξK.of.obj.curve.total := eC3pre.trans eC2
  have hcompat₃ : r₃K ≫ eY3K.hom = eC3.hom ≫ rK := by
    calc r₃K ≫ eY3K.hom
        = (r₃K ≫ eY3pre.hom) ≫ eY2K.hom := by
            dsimp [eY3K, eY3to0, eY2to0, eY2K]
            simp only [Iso.trans_hom, Category.assoc]
      _ = (eC3pre.hom ≫ r₂K) ≫ eY2K.hom := by rw [← hstep₃]
      _ = eC3pre.hom ≫ (r₂K ≫ eY2K.hom) := Category.assoc _ _ _
      _ = eC3pre.hom ≫ (eC2.hom ≫ rK) := by rw [hcompat₂]
      _ = (eC3pre.hom ≫ eC2.hom) ≫ rK := (Category.assoc _ _ _).symm
      _ = eC3.hom ≫ rK := by
            simp only [eC3, Iso.trans_hom]
  let p₃K : Spec (.of K) ⟶ pullback πY₃ φ₃ :=
    pullback.lift (φ₃ ≫ p₃) (𝟙 (Spec (.of K))) (by simp [hp₃])
  have hp₃K_snd : p₃K ≫ pullback.snd πY₃ φ₃ = 𝟙 (Spec (.of K)) :=
    pullback.lift_snd _ _ _
  have hp₃K_fst : p₃K ≫ pullback.fst πY₃ φ₃ = φ₃ ≫ p₃ :=
    pullback.lift_fst _ _ _
  let q₂K : Spec (.of K) ⟶ pullback πY₂ φ₂ :=
    pullback.lift q₂ (𝟙 (Spec (.of K))) (by rw [hq₂_snd]; simp)
  have hq₂K_snd : q₂K ≫ pullback.snd πY₂ φ₂ = 𝟙 (Spec (.of K)) :=
    pullback.lift_snd _ _ _
  have hq₂K_fst : q₂K ≫ pullback.fst πY₂ φ₂ = q₂ :=
    pullback.lift_fst _ _ _
  let q₁K : Spec (.of K) ⟶ pullback πY₁ φ₁ :=
    pullback.lift q₁ (𝟙 (Spec (.of K))) (by rw [hq₁_snd]; simp)
  have hq₁K_snd : q₁K ≫ pullback.snd πY₁ φ₁ = 𝟙 (Spec (.of K)) :=
    pullback.lift_snd _ _ _
  have hq₁K_fst : q₁K ≫ pullback.fst πY₁ φ₁ = q₁ :=
    pullback.lift_fst _ _ _
  have hp₃pre : p₃K ≫ eY3pre.hom = q₂K := by
    apply pullback.hom_ext (f := πY₂) (g := φ₂)
    · calc (p₃K ≫ eY3pre.hom) ≫ pullback.fst πY₂ φ₂
          = p₃K ≫ (eY3pre.hom ≫ pullback.fst πY₂ φ₂) := by rw [Category.assoc]
        _ = p₃K ≫ (pullback.fst πY₃ φ₃ ≫ pullback.fst πY₂ rel₃) := by
              rw [heY3pre_fst]
        _ = (p₃K ≫ pullback.fst πY₃ φ₃) ≫ pullback.fst πY₂ rel₃ :=
              (Category.assoc _ _ _).symm
        _ = (φ₃ ≫ p₃) ≫ pullback.fst πY₂ rel₃ := by rw [hp₃K_fst]
        _ = φ₃ ≫ (p₃ ≫ pullback.fst πY₂ rel₃) := Category.assoc _ _ _
        _ = q₂ := hsec₃_fst
        _ = q₂K ≫ pullback.fst πY₂ φ₂ := hq₂K_fst.symm
    · calc (p₃K ≫ eY3pre.hom) ≫ pullback.snd πY₂ φ₂
          = p₃K ≫ (eY3pre.hom ≫ pullback.snd πY₂ φ₂) := by rw [Category.assoc]
        _ = p₃K ≫ pullback.snd πY₃ φ₃ := by rw [heY3pre_snd]
        _ = 𝟙 (Spec (.of K)) := hp₃K_snd
        _ = q₂K ≫ pullback.snd πY₂ φ₂ := hq₂K_snd.symm
  have hq₂pre : q₂K ≫ eY2pre.hom = q₁K := by
    apply pullback.hom_ext (f := πY₁) (g := φ₁)
    · calc (q₂K ≫ eY2pre.hom) ≫ pullback.fst πY₁ φ₁
          = q₂K ≫ (eY2pre.hom ≫ pullback.fst πY₁ φ₁) := by rw [Category.assoc]
        _ = q₂K ≫ (pullback.fst πY₂ φ₂ ≫ pullback.fst πY₁ rel₂) := by
              rw [heY2pre_fst]
        _ = (q₂K ≫ pullback.fst πY₂ φ₂) ≫ pullback.fst πY₁ rel₂ :=
              (Category.assoc _ _ _).symm
        _ = q₂ ≫ pullback.fst πY₁ rel₂ := by rw [hq₂K_fst]
        _ = q₁ := by dsimp [q₂]; rw [pullback.lift_fst]
        _ = q₁K ≫ pullback.fst πY₁ φ₁ := hq₁K_fst.symm
    · calc (q₂K ≫ eY2pre.hom) ≫ pullback.snd πY₁ φ₁
          = q₂K ≫ (eY2pre.hom ≫ pullback.snd πY₁ φ₁) := by rw [Category.assoc]
        _ = q₂K ≫ pullback.snd πY₂ φ₂ := by rw [heY2pre_snd]
        _ = 𝟙 (Spec (.of K)) := hq₂K_snd
        _ = q₁K ≫ pullback.snd πY₁ φ₁ := hq₁K_snd.symm
  have hq₁pre : q₁K ≫ eY1raw.hom = pYK0 := by
    apply pullback.hom_ext (f := πY0) (g := φ0K)
    · calc (q₁K ≫ eY1raw.hom) ≫ pullback.fst πY0 φ0K
          = q₁K ≫ (eY1raw.hom ≫ pullback.fst πY0 φ0K) := by rw [Category.assoc]
        _ = q₁K ≫ (pullback.fst πY₁ φ₁ ≫ pullback.fst πY0 t₁) := by
              rw [heY1raw_fst]
        _ = (q₁K ≫ pullback.fst πY₁ φ₁) ≫ pullback.fst πY0 t₁ :=
              (Category.assoc _ _ _).symm
        _ = q₁ ≫ pullback.fst πY0 t₁ := by rw [hq₁K_fst]
        _ = pY0K := by dsimp [q₁]; rw [pullback.lift_fst]
        _ = pYK0 ≫ pullback.fst πY0 φ0K := by
              change pYK0 ≫ pullback.fst πY0 φ0K =
                pYK0 ≫ pullback.fst πY0 φ0K
              rfl
    · calc (q₁K ≫ eY1raw.hom) ≫ pullback.snd πY0 φ0K
          = q₁K ≫ (eY1raw.hom ≫ pullback.snd πY0 φ0K) := by rw [Category.assoc]
        _ = q₁K ≫ pullback.snd πY₁ φ₁ := by rw [heY1raw_snd]
        _ = 𝟙 (Spec (.of K)) := hq₁K_snd
        _ = pYK0 ≫ pullback.snd πY0 φ0K := hpYK0.symm
  have hp₃Kmap : p₃K ≫ eY3to0.hom = pYK0 := by
    calc p₃K ≫ eY3to0.hom
        = (p₃K ≫ eY3pre.hom) ≫ eY2to0.hom := by
            simp only [eY3to0, Iso.trans_hom, Category.assoc]
      _ = (q₂K ≫ eY2pre.hom) ≫ eY1raw.hom := by
            rw [hp₃pre]
            simp only [eY2to0, Iso.trans_hom, Category.assoc]
      _ = q₁K ≫ eY1raw.hom := by rw [hq₂pre]
      _ = pYK0 := hq₁pre
  have hp₃Kmapζ : p₃K ≫ eY3K.hom = pK := by
    calc p₃K ≫ eY3K.hom
        = (p₃K ≫ eY3to0.hom) ≫ eζ0curveIso.hom := by
            simp only [eY3K, Iso.trans_hom, Category.assoc]
      _ = pYK0 ≫ eζ0curveIso.hom := by rw [hp₃Kmap]
      _ = pK := by
            change (pK ≫ eζ0curveIso.inv) ≫ eζ0curveIso.hom = pK
            rw [Category.assoc, eζ0curveIso.inv_hom_id, Category.comp_id]
  haveI : IsSeparated πY₃ := inferInstance
  have hp₃CI : IsClosedImmersion p₃ :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id p₃ hp₃
  have hrange_closed : IsClosed (Set.range p₃) :=
    (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding p₃).isClosed_range
  let U₃ : Y₃.Opens := ⟨(Set.range p₃)ᶜ, hrange_closed.isOpen_compl⟩
  have hU₃ : (U₃ : Set Y₃) = (Set.range p₃)ᶜ := rfl
  have hU₃K : (↑((pullback.fst πY₃ φ₃) ⁻¹ᵁ U₃) :
      Set ↥(pullback πY₃ φ₃)) = (Set.range p₃K)ᶜ := by
    let sq : IsPullback (pullback.fst πY₃ φ₃) (pullback.snd πY₃ φ₃)
        πY₃ φ₃ := IsPullback.of_hasPullback πY₃ φ₃
    have hsq : IsPullback p₃K φ₃ (pullback.fst πY₃ φ₃) p₃ :=
      Stacks.Chow.isPullback_section (f := πY₃) (g := φ₃)
        (a := pullback.fst πY₃ φ₃) (p := pullback.snd πY₃ φ₃) sq
        hp₃ hp₃K_snd hp₃K_fst
    have hrange : Set.range (p₃K : Spec (.of K) → ↥(pullback πY₃ φ₃)) =
        (pullback.fst πY₃ φ₃ : ↥(pullback πY₃ φ₃) → ↥Y₃) ⁻¹'
          Set.range (p₃ : Spec (.of A₃) → ↥Y₃) :=
      Stacks.Cohomology.ClosedImmersionBaseChange.range_eq_preimage_range_of_isPullback hsq
    calc (↑((pullback.fst πY₃ φ₃) ⁻¹ᵁ U₃) : Set ↥(pullback πY₃ φ₃))
        = (pullback.fst πY₃ φ₃).base ⁻¹' (U₃ : Set Y₃) := rfl
      _ = (pullback.fst πY₃ φ₃).base ⁻¹'
            (Set.range (p₃ : Spec (.of A₃) → ↥Y₃))ᶜ := by rw [hU₃]
      _ = ((pullback.fst πY₃ φ₃).base ⁻¹'
            Set.range (p₃ : Spec (.of A₃) → ↥Y₃))ᶜ := Set.preimage_compl
      _ = (Set.range (p₃K : Spec (.of K) → ↥(pullback πY₃ φ₃)))ᶜ := by rw [hrange]
  have hinv_hom : ∀ x : ↥(pullback πY₃ φ₃), eY3K.inv (eY3K.hom x) = x := by
    intro x
    have h : (eY3K.hom ≫ eY3K.inv) x = (𝟙 (pullback πY₃ φ₃)) x := by
      rw [eY3K.hom_inv_id]
    simpa [Scheme.Hom.comp_apply] using h
  have heY3K_inj : Function.Injective
      (eY3K.hom : ↥(pullback πY₃ φ₃) → ↥ζK.of.obj.curve.total) := by
    intro x y h
    have h' := congrArg eY3K.inv h
    simpa [hinv_hom] using h'
  have hpreUK_set : (eY3K.hom ⁻¹' (U_K : Set ↥ζK.of.obj.curve.total)) =
      (↑(pullback.fst πY₃ φ₃ ⁻¹ᵁ U₃) : Set ↥(pullback πY₃ φ₃)) := by
    have hrange' : Set.range p₃K = eY3K.hom ⁻¹' Set.range pK := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨t, (congrArg (fun f => f t) hp₃Kmapζ).symm⟩
      · rintro ⟨t, ht⟩
        have hx : eY3K.hom (p₃K t) = eY3K.hom x := by
          rw [← ht]
          exact congrArg (fun f => f t) hp₃Kmapζ
        have := congrArg eY3K.inv hx
        exact ⟨t, by simpa [hinv_hom] using this⟩
    calc (eY3K.hom ⁻¹' (U_K : Set ↥ζK.of.obj.curve.total))
        = (eY3K.hom ⁻¹' (Set.range pK)ᶜ) := by rw [hUK]
      _ = (eY3K.hom ⁻¹' Set.range pK)ᶜ := Set.preimage_compl
      _ = (Set.range p₃K)ᶜ := by rw [hrange']
      _ = (↑(pullback.fst πY₃ φ₃ ⁻¹ᵁ U₃) : Set ↥(pullback πY₃ φ₃)) := by
            rw [hU₃K]
  have hUeq_open : (pullback.fst πY₃ φ₃) ⁻¹ᵁ U₃ =
      eY3K.hom ⁻¹ᵁ U_K := by
    apply TopologicalSpace.Opens.ext
    exact hpreUK_set.symm
  haveI : LocallyOfFinitePresentation πC₃ := by
    change LocallyOfFinitePresentation (pullback.snd πC₂ rel₃)
    infer_instance
  obtain ⟨A₄, hA₄, hle34, hIso₄⟩ :=
    descend_stage4 B0 hB0 A₃ hA₃ C₃ Y₃ πC₃ πY₃ r₃ hr₃_snd U₃
      (ξK.of.obj.curve.total) (ζK.of.obj.curve.total) rK U_K hIsoK
      eC3 eY3K r₃K rfl hcompat₃ hUeq_open
  have hr₃_fst : r₃ ≫ pullback.fst πY₂ rel₃ =
      pullback.fst πC₂ rel₃ ≫ r₂ := by
    change pullback.map πC₂ rel₃ πY₂ rel₃ r₂ (𝟙 (Spec (.of A₃))) (𝟙 (Spec (.of A₂)))
      _ _ ≫ pullback.fst πY₂ rel₃ = pullback.fst πC₂ rel₃ ≫ r₂
    rw [Stacks.CategoryTheory.Limits.pullback.map_fst]
  have hmapC2 : HMapC2Prop πX φ₁inc (specIncl hle12) f₁ mξ0 mζ0 := by
    have hfstvξ : vξ₁ ≫ pullback.fst V.structureMap TB₁.hom =
        pullback.fst πX φ₁inc ≫ mξ0 := by
      change pullback.map πX φ₁inc V.structureMap TB₁.hom mξ0
        (𝟙 (Spec (.of A₁))) (isoSpec.hom ≫ TB0.hom) heqVξ1 heqVξ2 ≫
        pullback.fst V.structureMap TB₁.hom = pullback.fst πX φ₁inc ≫ mξ0
      rw [Stacks.CategoryTheory.Limits.pullback.map_fst]
    have hfstvζ : vζ₁ ≫ pullback.fst V.structureMap TB₁.hom =
        pullback.fst πY0 t₁ ≫ mζ0 := by
      change pullback.map πY0 t₁ V.structureMap TB₁.hom mζ0
        (𝟙 (Spec (.of A₁))) TB0.hom heqVζ1 heqVζ2 ≫
        pullback.fst V.structureMap TB₁.hom = pullback.fst πY0 t₁ ≫ mζ0
      rw [Stacks.CategoryTheory.Limits.pullback.map_fst]
    have h := (CategoryTheory.Over.pullback_map_eq_map_iff rel₂
      (u := (Over.homMk u₁ hu₁_over : Over.mk πC₁ ⟶ Over.mk πT₁))
      (v := (Over.homMk vξ₁ hvξ₁_over : Over.mk πC₁ ⟶ Over.mk πT₁))).mp hmapEq
    have h2 := congrArg (fun k => k ≫ pullback.fst V.structureMap TB₁.hom) h
    have h_l : (pullback.fst πC₁ rel₂ ≫ u₁) ≫ pullback.fst V.structureMap TB₁.hom =
        pullback.fst πC₁ rel₂ ≫ f₁ ≫ mζ0 := by
      dsimp [u₁]
      calc (pullback.fst πC₁ rel₂ ≫ (r₁ ≫ vζ₁)) ≫ pullback.fst V.structureMap TB₁.hom
          = pullback.fst πC₁ rel₂ ≫ r₁ ≫
              (vζ₁ ≫ pullback.fst V.structureMap TB₁.hom) := by
              simp only [Category.assoc]
        _ = pullback.fst πC₁ rel₂ ≫ r₁ ≫
              (pullback.fst πY0 t₁ ≫ mζ0) := by rw [hfstvζ]
        _ = pullback.fst πC₁ rel₂ ≫
              (r₁ ≫ pullback.fst πY0 t₁) ≫ mζ0 := by simp only [Category.assoc]
        _ = pullback.fst πC₁ rel₂ ≫ f₁ ≫ mζ0 := by rw [hr₁_fst]
    have h_r : (pullback.fst πC₁ rel₂ ≫ vξ₁) ≫ pullback.fst V.structureMap TB₁.hom =
        pullback.fst πC₁ rel₂ ≫ pullback.fst πX φ₁inc ≫ mξ0 := by
      calc (pullback.fst πC₁ rel₂ ≫ vξ₁) ≫ pullback.fst V.structureMap TB₁.hom
          = pullback.fst πC₁ rel₂ ≫
              (vξ₁ ≫ pullback.fst V.structureMap TB₁.hom) := Category.assoc _ _ _
        _ = pullback.fst πC₁ rel₂ ≫
              (pullback.fst πX φ₁inc ≫ mξ0) := by rw [hfstvξ]
        _ = pullback.fst πC₁ rel₂ ≫ pullback.fst πX φ₁inc ≫ mξ0 :=
              (Category.assoc _ _ _).symm
    change pullback.fst πC₁ rel₂ ≫ f₁ ≫ mζ0 =
      pullback.fst πC₁ rel₂ ≫ pullback.fst πX φ₁inc ≫ mξ0
    rw [← h_l, ← h_r]
    exact h2
  exact finish_stage4 V n n' K ξK ζK B0 hB0 ξ0 ζ0 eξ0 eζ0
    isoSpec πX heqP1' A₁ φ₁inc hφ₁inc_t f₁ hf₁base A₂ hle12 hmapC2
    A₃ hA₃ hle23 r₁ hr₁_fst r₂ hr₂_fst r₃ hr₃_snd hr₃_fst p₃ hp₃ U₃ hU₃
    A₄ hA₄ hle34 hIso₄


/-- The contraction data over an algebraically closed extension field descends to a finite-type
model over `ℂ`: two marked maps over a finitely generated `ℂ`-subalgebra of the field, a
curve morphism between them over the base, a section, and the isomorphism over the complement
of the section. -/
theorem exists_finite_type_contraction_model
    (V : AlgebraicGeometry.SmoothProjectiveComplexVariety) (n n' : ℕ)
    (K : Type) [Field K] [Algebra ℂ K]
    (ξK : (Stack.markedMapSlicePseudofunctor V.structureMap n).obj
      (LocallyDiscrete.mk (op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ K)))))))
    (ζK : (Stack.markedMapSlicePseudofunctor V.structureMap n').obj
      (LocallyDiscrete.mk (op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ K)))))))
    (rK : ξK.of.obj.curve.total ⟶ ζK.of.obj.curve.total)
    (hbaseK : rK ≫ ζK.of.obj.curve.toBase = ξK.of.obj.curve.toBase)
    (hmapK : rK ≫ ζK.of.obj.map ≫
        pullback.fst V.structureMap
          (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ K)))).hom =
      ξK.of.obj.map ≫ pullback.fst V.structureMap
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ K)))).hom)
    (pK : Spec (.of K) ⟶ ζK.of.obj.curve.total)
    (hpK : pK ≫ ζK.of.obj.curve.toBase = 𝟙 (Spec (.of K)))
    (U_K : ζK.of.obj.curve.total.Opens)
    (hUK : (U_K : Set ζK.of.obj.curve.total) = (Set.range pK)ᶜ)
    (hIsoK : IsIso (pullback.snd rK U_K.ι)) :
    ∃ (B : Subalgebra ℂ K) (_ : B.FG),
      let TB : Over (Spec (.of ℂ)) :=
        Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ B)))
      let ι : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ K))) ⟶ TB :=
        Over.homMk (Spec.map (CommRingCat.ofHom B.val.toRingHom))
          (by
            show Spec.map (CommRingCat.ofHom B.val.toRingHom) ≫
                Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) =
              Spec.map (CommRingCat.ofHom (algebraMap ℂ K))
            rw [← Spec.map_comp]
            congr 2)
      ∃ (ξB : (Stack.markedMapSlicePseudofunctor V.structureMap n).obj
            (LocallyDiscrete.mk (op TB)))
        (ζB : (Stack.markedMapSlicePseudofunctor V.structureMap n').obj
            (LocallyDiscrete.mk (op TB))),
        Nonempty (((Stack.markedMapSlicePseudofunctor V.structureMap n).map
            ι.op.toLoc).toFunctor.obj ξB ≅ ξK) ∧
        Nonempty (((Stack.markedMapSlicePseudofunctor V.structureMap n').map
            ι.op.toLoc).toFunctor.obj ζB ≅ ζK) ∧
        ∃ (rB : ξB.of.obj.curve.total ⟶ ζB.of.obj.curve.total)
          (hbaseB : rB ≫ ζB.of.obj.curve.toBase = ξB.of.obj.curve.toBase)
          (_hmapB : rB ≫ ζB.of.obj.map ≫ pullback.fst V.structureMap TB.hom =
            ξB.of.obj.map ≫ pullback.fst V.structureMap TB.hom)
          (pB : TB.left ⟶ ζB.of.obj.curve.total)
          (hpB : pB ≫ ζB.of.obj.curve.toBase = 𝟙 TB.left),
          ∃ U_B : ζB.of.obj.curve.total.Opens,
            (U_B : Set ζB.of.obj.curve.total) = (Set.range pB)ᶜ ∧
            IsIso (pullback.snd rB U_B.ι) := by
  classical
  haveI : IsIntegral V.scheme := V.isIntegral
  haveI : ConnectedSpace V.scheme := inferInstance
  haveI : Smooth V.structureMap := V.smooth
  haveI : IsGrothendieckProjective V.structureMap :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective V
  let SK : Over (Spec (.of ℂ)) := baseFieldOver K
  let Fξ := Stack.markedMapSlicePseudofunctor V.structureMap n
  let Fζ := Stack.markedMapSlicePseudofunctor V.structureMap n'
  obtain ⟨mξ⟩ := Stack.exists_finite_type_model ℂ V.scheme V.structureMap n K ξK
  obtain ⟨mζ⟩ := Stack.exists_finite_type_model ℂ V.scheme V.structureMap n' K ζK
  obtain ⟨Bξ, hBξ, gξ, hgξ⟩ :=
    Stack.spec_map_factors_fg_subalgebra ℂ K mξ.T mξ.finiteType.1 mξ.phi
  obtain ⟨Bζ, hBζ, gζ, hgζ⟩ :=
    Stack.spec_map_factors_fg_subalgebra ℂ K mζ.T mζ.finiteType.1 mζ.phi
  let B0 : Subalgebra ℂ K := Bξ ⊔ Bζ
  have hB0 : B0.FG := Subalgebra.FG.sup hBξ hBζ
  let TBξ : Over (Spec (.of ℂ)) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ Bξ)))
  let TBζ : Over (Spec (.of ℂ)) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ Bζ)))
  let TB0 : Over (Spec (.of ℂ)) := subalgebraOver K B0
  let jξ : TB0 ⟶ TBξ :=
    Over.homMk (Spec.map (CommRingCat.ofHom
        (Subalgebra.inclusion (le_sup_left : Bξ ≤ B0)).toRingHom))
      (by
        show Spec.map (CommRingCat.ofHom
              (Subalgebra.inclusion (le_sup_left : Bξ ≤ B0)).toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ Bξ)) =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ B0))
        rw [← Spec.map_comp]
        congr 2)
  let jζ : TB0 ⟶ TBζ :=
    Over.homMk (Spec.map (CommRingCat.ofHom
        (Subalgebra.inclusion (le_sup_right : Bζ ≤ B0)).toRingHom))
      (by
        show Spec.map (CommRingCat.ofHom
              (Subalgebra.inclusion (le_sup_right : Bζ ≤ B0)).toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ Bζ)) =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ B0))
        rw [← Spec.map_comp]
        congr 2)
  let ιB0 : SK ⟶ TB0 := fieldToSubalgebraOver K B0
  let aξ0 : TB0 ⟶ mξ.T := jξ ≫ gξ
  let aζ0 : TB0 ⟶ mζ.T := jζ ≫ gζ
  have hfacξ : ιB0 ≫ aξ0 = mξ.phi := by
    have h1 : ιB0 ≫ jξ = Over.homMk (Spec.map (CommRingCat.ofHom Bξ.val.toRingHom))
        (by
        show Spec.map (CommRingCat.ofHom Bξ.val.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ Bξ)) =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ K))
        rw [← Spec.map_comp]
        congr 2) := by
      apply Over.OverMorphism.ext
      change Spec.map (CommRingCat.ofHom B0.val.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_left : Bξ ≤ B0)).toRingHom) =
        Spec.map (CommRingCat.ofHom Bξ.val.toRingHom)
      rw [← Spec.map_comp]
      rfl
    calc ιB0 ≫ aξ0 = ιB0 ≫ (jξ ≫ gξ) := rfl
      _ = (ιB0 ≫ jξ) ≫ gξ := (Category.assoc _ _ _).symm
      _ = Over.homMk (Spec.map (CommRingCat.ofHom Bξ.val.toRingHom))
            (by
        show Spec.map (CommRingCat.ofHom Bξ.val.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ Bξ)) =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ K))
        rw [← Spec.map_comp]
        congr 2) ≫ gξ := by rw [h1]
      _ = mξ.phi := hgξ
  have hfacζ : ιB0 ≫ aζ0 = mζ.phi := by
    have h1 : ιB0 ≫ jζ = Over.homMk (Spec.map (CommRingCat.ofHom Bζ.val.toRingHom))
        (by
        show Spec.map (CommRingCat.ofHom Bζ.val.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ Bζ)) =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ K))
        rw [← Spec.map_comp]
        congr 2) := by
      apply Over.OverMorphism.ext
      change Spec.map (CommRingCat.ofHom B0.val.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_sup_right : Bζ ≤ B0)).toRingHom) =
        Spec.map (CommRingCat.ofHom Bζ.val.toRingHom)
      rw [← Spec.map_comp]
      rfl
    calc ιB0 ≫ aζ0 = ιB0 ≫ (jζ ≫ gζ) := rfl
      _ = (ιB0 ≫ jζ) ≫ gζ := (Category.assoc _ _ _).symm
      _ = Over.homMk (Spec.map (CommRingCat.ofHom Bζ.val.toRingHom))
            (by
        show Spec.map (CommRingCat.ofHom Bζ.val.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ Bζ)) =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ K))
        rw [← Spec.map_comp]
        congr 2) ≫ gζ := by rw [h1]
      _ = mζ.phi := hgζ
  let ξ0 : Fξ.obj (LocallyDiscrete.mk (op TB0)) :=
    (Fξ.map aξ0.op.toLoc).toFunctor.obj mξ.eta
  let ζ0 : Fζ.obj (LocallyDiscrete.mk (op TB0)) :=
    (Fζ.map aζ0.op.toLoc).toFunctor.obj mζ.eta
  let eξ0 : (Fξ.map ιB0.op.toLoc).toFunctor.obj ξ0 ≅ ξK :=
    asIso (((Fξ.mapComp aξ0.op.toLoc ιB0.op.toLoc).symm.hom.toNatTrans.app mξ.eta)) ≪≫
      eqToIso (congrArg (fun q : SK ⟶ mξ.T =>
        (Fξ.map q.op.toLoc).toFunctor.obj mξ.eta) hfacξ) ≪≫ mξ.theta
  let eζ0 : (Fζ.map ιB0.op.toLoc).toFunctor.obj ζ0 ≅ ζK :=
    asIso (((Fζ.mapComp aζ0.op.toLoc ιB0.op.toLoc).symm.hom.toNatTrans.app mζ.eta)) ≪≫
      eqToIso (congrArg (fun q : SK ⟶ mζ.T =>
        (Fζ.map q.op.toLoc).toFunctor.obj mζ.eta) hfacζ) ≪≫ mζ.theta

  exact contraction_model_after_base V n n' K ξK ζK rK hbaseK hmapK pK hpK U_K hUK hIsoK B0 hB0 ξ0 ζ0 eξ0 eζ0

end HodgeAtoms

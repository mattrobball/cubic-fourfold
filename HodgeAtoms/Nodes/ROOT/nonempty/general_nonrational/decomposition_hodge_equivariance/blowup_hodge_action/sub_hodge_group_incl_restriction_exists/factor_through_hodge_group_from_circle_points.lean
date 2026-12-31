module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.actual_circle_point_lift
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public section
noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace HodgeAtoms

/-- A homomorphism that sends the source Hodge-circle lifts into the target Hodge group factors
through the target Hodge group by the minimality of the source Hodge group. -/
@[blueprint "factor_through_hodge_group_from_circle_points"]
theorem factorThroughHodgeGroupFromCirclePoints :
    ∀ (H1 H2 : Type) [AddCommGroup H1] [AddCommGroup H2] [Module ℚ H1] [Module ℚ H2]
        [FiniteDimensional ℚ H1] [FiniteDimensional ℚ H2]
        (D1 : RationalHodgeStructure H1) (D2 : RationalHodgeStructure H2),
        let G2 := Subobject.underlying.obj (Offline.hodgeGroup H2 D2).1
        let G1 := Subobject.underlying.obj (Offline.hodgeGroup H1 D1).1
        let GL1 := TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ H1)
        ∀ (ψ : G2 ⟶ GL1),
          (∀ z : Circle,
            let p2 := (Offline.hodgeGroupCirclePointLift H2 D2 z).1
            let p1 := (Offline.hodgeGroupCirclePointLift H1 D1 z).1
            p1 ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                (Subobject.arrow (Offline.hodgeGroup H1 D1).1) =
              p2 ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map ψ) →
          ∃ φ : G2 ⟶ G1,
            φ ≫ (Subobject.arrow (Offline.hodgeGroup H1 D1).1) = ψ := by
  intro H1 H2 instAdd1 instAdd2 instMod1 instMod2 instFin1 instFin2 D1 D2 G2 G1 GL1 ψ hCircle
  dsimp at *
  let S := Spec (CommRingCat.of ℚ)
  let U : Grp (Over S) ⥤ Over S := Grp.forget (Over S)
  let F : Grp (Over S) ⥤ Scheme := U ⋙ Over.forget S
  let GL2 := TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ H2)
  let i1 : G1 ⟶ GL1 := Subobject.arrow (Offline.hodgeGroup H1 D1).1
  let i2 : Subobject.underlying.obj (Offline.hodgeGroup H2 D2).1 ⟶ GL2 :=
    Subobject.arrow (Offline.hodgeGroup H2 D2).1
  let P := pullback i1 ψ
  let u : P ⟶ GL2 := pullback.snd i1 ψ ≫ i2
  have hsq : IsPullback (F.map (pullback.fst i1 ψ)) (F.map (pullback.snd i1 ψ))
      (F.map i1) (F.map ψ) :=
    (IsPullback.of_hasPullback i1 ψ).map F
  have hI1 : IsClosedImmersion i1.hom.hom.left := by
    dsimp [i1]
    infer_instance
  have hproj : IsClosedImmersion (pullback.snd i1 ψ).hom.hom.left := by
    change IsClosedImmersion (F.map (pullback.snd i1 ψ))
    exact MorphismProperty.of_isPullback hsq (by
      change IsClosedImmersion (F.map i1)
      exact hI1)
  letI : IsClosedImmersion (pullback.snd i1 ψ).hom.hom.left := hproj
  have hI2 : IsClosedImmersion i2.hom.hom.left := by
    dsimp [i2]
    infer_instance
  letI : IsClosedImmersion i2.hom.hom.left := hI2
  letI : IsClosedImmersion u.hom.hom.left := by
    dsimp [u]
    change IsClosedImmersion ((pullback.snd i1 ψ).hom.hom.left ≫ i2.hom.hom.left)
    infer_instance
  let Q : TauCeti.ClosedSubgroupScheme GL2 := TauCeti.ClosedSubgroupScheme.mk u
  let V : Grp (Over S) ⥤ Over S := Grp.forget (Over S)
  have hsqOver : IsPullback (V.map (pullback.fst i1 ψ)) (V.map (pullback.snd i1 ψ))
      (V.map i1) (V.map ψ) :=
    (IsPullback.of_hasPullback i1 ψ).map V
  have hQ : Offline.circleImageContained H2 (Module.finrank ℚ H2)
      (Module.finBasis ℚ H2) D2 Q := by
    intro c hc
    obtain ⟨z, rfl⟩ := hc
    let p1 := Offline.hodgeGroupCirclePointLift H1 D1 z
    let p2 := Offline.hodgeGroupCirclePointLift H2 D2 z
    have hz : p1.1 ≫ V.map i1 = p2.1 ≫ V.map ψ := by
      simpa [p1, p2, i1, V] using hCircle z
    let v := hsqOver.lift p1.1 p2.1 hz
    have hv : v ≫ V.map (pullback.snd i1 ψ) = p2.1 :=
      hsqOver.lift_snd p1.1 p2.1 hz
    let q := v ≫ V.map (TauCeti.ClosedSubgroupScheme.mkIso u).inv
    refine ⟨q, ?_⟩
    have hq1 : q ≫ V.map Q.1.arrow = v ≫ V.map u := by
      dsimp [q, Q]
      simp only [Category.assoc]
      rw [← Functor.map_comp, TauCeti.ClosedSubgroupScheme.mkIso_inv_comp_arrow]
    have hq2 : v ≫ V.map u = p2.1 ≫ V.map i2 := by
      dsimp [u]
      rw [Functor.map_comp, ← Category.assoc, hv]
    exact hq1.trans (hq2.trans p2.2)
  have hMin : (Offline.hodgeGroup H2 D2).1 ≤ Q.1 :=
    (Classical.choose_spec
      (HodgeAtoms.exists_unique_smallest_rational_subgroup H2 D2)).1.2 Q hQ
  let f := Subobject.ofLE (Offline.hodgeGroup H2 D2).1 Q.1 hMin
  have hf : f ≫ Q.1.arrow = i2 := by
    dsimp [f, i2]
    rw [Subobject.ofLE_arrow]
  have hQval : Q.1 = Subobject.mk u := TauCeti.ClosedSubgroupScheme.coe_mk u
  let isoQ : (Q.1 : Grp (Over S)) ≅ P := by
    simpa only [Q, TauCeti.ClosedSubgroupScheme.coe_mk] using
      TauCeti.ClosedSubgroupScheme.mkIso u
  have hIso : isoQ.inv ≫ Q.1.arrow = u := by
    simpa [isoQ, Q] using TauCeti.ClosedSubgroupScheme.mkIso_inv_comp_arrow u
  let φ := f ≫ isoQ.hom ≫ pullback.fst i1 ψ
  have hmk : isoQ.hom ≫ pullback.snd i1 ψ ≫ i2 = Q.1.arrow := by
    calc
      isoQ.hom ≫ pullback.snd i1 ψ ≫ i2 = isoQ.hom ≫ u := by
        simp [u]
      _ = isoQ.hom ≫ (isoQ.inv ≫ Q.1.arrow) := by rw [hIso]
      _ = Q.1.arrow := by simp
  have hfid : f ≫ isoQ.hom ≫ pullback.snd i1 ψ = 𝟙 _ := by
    apply (cancel_mono i2).1
    calc
      f ≫ isoQ.hom ≫ pullback.snd i1 ψ ≫ i2 = f ≫ Q.1.arrow := by
        simp only [hmk]
      _ = Subobject.arrow (Offline.hodgeGroup H2 D2).1 := hf
      _ = 𝟙 _ ≫ i2 := by simp [i2]
  refine ⟨φ, ?_⟩
  dsimp [φ]
  calc
    f ≫ isoQ.hom ≫ pullback.fst i1 ψ ≫ i1 =
        f ≫ isoQ.hom ≫ (pullback.fst i1 ψ ≫ i1) := by simp
    _ = f ≫ isoQ.hom ≫ (pullback.snd i1 ψ ≫ ψ) := by
      rw [pullback.condition]
    _ = (f ≫ isoQ.hom ≫ pullback.snd i1 ψ) ≫ ψ := by simp
    _ = ψ := by rw [hfid]; simp

end HodgeAtoms
end

module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import HodgeAtoms.Nodes.def.stack_layer.marked_map_groupoids

public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Stack

universe u

/-- A genus-zero base change of a prestable map determines the corresponding marked-map object
and its comparison with the original family. -/
@[blueprint "genus_zero_curve_object_refinement"]
theorem genus_zero_curve_object_refinement
    (R : Type u) [CommRing R]
    (Y : Scheme.{u}) (sY : Y ⟶ Spec (.of R))
    [IsIntegral Y] [ConnectedSpace Y] [Smooth sY] [IsGrothendieckProjective sY]
    (n : ℕ) (A : Type u) [CommRing A] [Algebra R A]
    (B : Subalgebra R A) (hB : B.FG)
    (F : TauCeti.AlgebraicGeometry.PrestableMap
      (pullback.snd sY (Spec.map (CommRingCat.ofHom (algebraMap R B)))) n)
    (hflatF : Flat F.curve.toBase)
    (hlfpF : LocallyOfFinitePresentation F.curve.toBase)
    (φB : Spec (.of A) ⟶ Spec (.of B))
    (hφB : φB = Spec.map (CommRingCat.ofHom B.val.toRingHom))
    (B' : Subalgebra R A) (hB' : B'.FG) (hBB' : B ≤ B')
    (ν : Spec (.of B') ⟶ Spec (.of B))
    (hν : ν = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hBB')))
    (hgenus : GenusZero (pullback.snd F.curve.toBase ν)) :
    ∃ φ' : Spec (.of A) ⟶ Spec (.of B'),
      φ' = Spec.map (CommRingCat.ofHom B'.val.toRingHom) ∧
      φ' ≫ ν = φB ∧
      ∃ ηB : MarkedMapObject sY (Spec.map (CommRingCat.ofHom (algebraMap R B'))) n,
        ∃ iB : pullback F.curve.toBase ν ≅ ηB.of.obj.curve.total,
          iB.hom ≫ ηB.of.obj.curve.toBase =
              pullback.snd F.curve.toBase ν ∧
            (∀ i, ∃ x : Spec (.of B') ⟶ pullback F.curve.toBase ν,
              x ≫ pullback.fst F.curve.toBase ν = ν ≫ F.curve.marking i ∧
              x ≫ pullback.snd F.curve.toBase ν = 𝟙 _ ∧
              x ≫ iB.hom = ηB.of.obj.curve.marking i) ∧
            iB.hom ≫ (ηB.of.obj.map ≫ pullback.fst sY
                (Spec.map (CommRingCat.ofHom (algebraMap R B')))) =
              (pullback.fst F.curve.toBase ν ≫ F.map) ≫
                pullback.fst sY (Spec.map (CommRingCat.ofHom (algebraMap R B))) := by
  have hνq : ν ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) =
      Spec.map (CommRingCat.ofHom (algebraMap R B')) := by
    rw [hν, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  have hφν : Spec.map (CommRingCat.ofHom B'.val.toRingHom) ≫ ν = φB := by
    rw [hφB, hν, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  have hcompat :
      ((pullback.fst F.curve.toBase ν ≫ F.map) ≫
          pullback.fst sY (Spec.map (CommRingCat.ofHom (algebraMap R B)))) ≫ sY =
        pullback.snd F.curve.toBase ν ≫
          Spec.map (CommRingCat.ofHom (algebraMap R B')) := by
    simp only [Category.assoc, pullback.condition]
    rw [← Category.assoc F.map
          (pullback.snd sY (Spec.map (CommRingCat.ofHom (algebraMap R B))))
          (Spec.map (CommRingCat.ofHom (algebraMap R B))), F.w,
      ← Category.assoc (pullback.fst F.curve.toBase ν) F.curve.toBase
          (Spec.map (CommRingCat.ofHom (algebraMap R B))),
      pullback.condition (f := F.curve.toBase) (g := ν),
      Category.assoc (pullback.snd F.curve.toBase ν) ν
        (Spec.map (CommRingCat.ofHom (algebraMap R B))), hνq]
  let F' : TauCeti.AlgebraicGeometry.PrestableMap
      (pullback.snd sY (Spec.map (CommRingCat.ofHom (algebraMap R B')))) n :=
    { curve := F.curve.pullback ν
      map := pullback.lift
        ((pullback.fst F.curve.toBase ν ≫ F.map) ≫
          pullback.fst sY (Spec.map (CommRingCat.ofHom (algebraMap R B))))
        (pullback.snd F.curve.toBase ν) hcompat
      w := (pullback.lift_snd _ _ _).trans (F.curve.pullback_toBase ν).symm }
  have hgenus' : GenusZero F'.curve.toBase := by
    rw [show F'.curve.toBase = pullback.snd F.curve.toBase ν from
      F.curve.pullback_toBase ν]
    exact hgenus
  refine ⟨Spec.map (CommRingCat.ofHom B'.val.toRingHom), rfl, hφν,
    ⟨⟨F', hgenus'⟩⟩, Iso.refl _, ?_, ?_, ?_⟩
  · show (𝟙 _) ≫ (F.curve.pullback ν).toBase = pullback.snd F.curve.toBase ν
    rw [Category.id_comp]
    exact F.curve.pullback_toBase ν
  · intro i
    refine ⟨(F.curve.pullback ν).marking i, ?_, ?_, ?_⟩
    · exact F.curve.pullback_marking_fst ν i
    · exact F.curve.pullback_marking_snd ν i
    · show (F.curve.pullback ν).marking i ≫ (𝟙 _) =
        (F.curve.pullback ν).marking i
      rw [Category.comp_id]
  · show (𝟙 _) ≫ (F'.map ≫ pullback.fst sY
        (Spec.map (CommRingCat.ofHom (algebraMap R B')))) =
      (pullback.fst F.curve.toBase ν ≫ F.map) ≫
        pullback.fst sY (Spec.map (CommRingCat.ofHom (algebraMap R B)))
    rw [Category.id_comp]
    exact pullback.lift_fst _ _ _

end HodgeAtoms.Stack

module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Mathlib.Basic.Complex.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

/-- Restricting the ideal of the intersection of a closed subscheme with the zero
section to the subscheme product yields the ideal of its zero section. -/
@[blueprint "def.iritani_z_times_p1_strict_transform_closed_immersion.center_cartier.restriction_ideal"]
theorem HodgeAtoms.p1_center_restriction_ideal
    {X : Scheme.{0}} (fX : X ⟶ Spec (.of ℂ))
    (I : X.IdealSheafData) (fZ : I.subscheme ⟶ Spec (.of ℂ))
    (hcompat : I.subschemeι ≫ fX = fZ)
    (zero : Spec (.of ℂ) ⟶ ProjectiveSpace (Fin 2) (Spec (.of ℂ)))
    (hzero : zero ≫ ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)) = 𝟙 _) :
    let p := ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))
    let sliceX : X ⟶ pullback fX p := pullback.lift (𝟙 X) (fX ≫ zero) (by
      rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
    let sliceZ : I.subscheme ⟶ pullback fZ p := pullback.lift (𝟙 _) (fZ ≫ zero) (by
      rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
    let j : pullback fZ p ⟶ pullback fX p := pullback.map fZ p fX p I.subschemeι (𝟙 _) (𝟙 _)
      (by simpa only [Category.comp_id] using hcompat.symm) (by simp)
    ((I.comap (pullback.fst fX p) ⊔ sliceX.ker).comap j) = sliceZ.ker := by
  intro p sliceX sliceZ j
  -- The zero section is a closed immersion: it is a section of the proper (hence separated)
  -- structure morphism of `ℙ¹`.
  have hzero_cl : IsClosedImmersion zero := by
    have : IsSeparated p := inferInstance
    have hzp : zero ≫ p = 𝟙 _ := hzero
    have : IsClosedImmersion (zero ≫ p) := by rw [hzp]; infer_instance
    exact IsClosedImmersion.of_comp zero p
  -- The zero slices are closed immersions: sections of the separated projections.
  have hsliceX_cl : IsClosedImmersion sliceX := by
    have hf : sliceX ≫ pullback.fst fX p = 𝟙 X := pullback.lift_fst _ _ _
    have : IsSeparated (pullback.fst fX p) := inferInstance
    have : IsClosedImmersion (sliceX ≫ pullback.fst fX p) := by rw [hf]; infer_instance
    exact IsClosedImmersion.of_comp sliceX (pullback.fst fX p)
  have hsliceZ_cl : IsClosedImmersion sliceZ := by
    have hf : sliceZ ≫ pullback.fst fZ p = 𝟙 I.subscheme := pullback.lift_fst _ _ _
    have : IsSeparated (pullback.fst fZ p) := inferInstance
    have : IsClosedImmersion (sliceZ ≫ pullback.fst fZ p) := by rw [hf]; infer_instance
    exact IsClosedImmersion.of_comp sliceZ (pullback.fst fZ p)
  -- The projections of `j` and the commutation with the zero slices.
  have hj_fst : j ≫ pullback.fst fX p = pullback.fst fZ p ≫ I.subschemeι :=
    pullback.lift_fst _ _ _
  have hj_snd : j ≫ pullback.snd fX p = pullback.snd fZ p :=
    pullback.lift_snd _ _ _
  have hj_sliceX : sliceZ ≫ j = I.subschemeι ≫ sliceX := by
    apply pullback.hom_ext
    · calc (sliceZ ≫ j) ≫ pullback.fst fX p
          = sliceZ ≫ (j ≫ pullback.fst fX p) := by rw [Category.assoc]
        _ = sliceZ ≫ (pullback.fst fZ p ≫ I.subschemeι) := by rw [hj_fst]
        _ = (sliceZ ≫ pullback.fst fZ p) ≫ I.subschemeι := by rw [Category.assoc]
        _ = 𝟙 I.subscheme ≫ I.subschemeι := by rw [pullback.lift_fst]
        _ = I.subschemeι := by rw [Category.id_comp]
        _ = (I.subschemeι ≫ sliceX) ≫ pullback.fst fX p := by
              rw [Category.assoc, pullback.lift_fst, Category.comp_id]
    · calc (sliceZ ≫ j) ≫ pullback.snd fX p
          = sliceZ ≫ (j ≫ pullback.snd fX p) := by rw [Category.assoc]
        _ = sliceZ ≫ pullback.snd fZ p := by rw [hj_snd]
        _ = fZ ≫ zero := by rw [pullback.lift_snd]
        _ = (I.subschemeι ≫ fX) ≫ zero := by rw [hcompat]
        _ = I.subschemeι ≫ (fX ≫ zero) := by rw [Category.assoc]
        _ = I.subschemeι ≫ (sliceX ≫ pullback.snd fX p) := by rw [pullback.lift_snd]
        _ = (I.subschemeι ≫ sliceX) ≫ pullback.snd fX p := by rw [Category.assoc]
  -- `j` is the base change of `I.subschemeι` along `pullback.fst fX p`.
  have hsq : IsPullback j (pullback.fst fZ p) (pullback.fst fX p) I.subschemeι := by
    refine IsPullback.of_iso_pullback (f := pullback.fst fX p) (g := I.subschemeι) ⟨hj_fst⟩ ?_ ?_ ?_
    · let pf := pullback.fst (pullback.fst fX p) I.subschemeι
      let pg := pullback.snd (pullback.fst fX p) I.subschemeι
      have hcond : pf ≫ pullback.fst fX p = pg ≫ I.subschemeι := pullback.condition
      have hcond2 : pg ≫ fZ = (pf ≫ pullback.snd fX p) ≫ p := by
        rw [← hcompat, ← Category.assoc, ← hcond, Category.assoc, Category.assoc,
          ← pullback.condition]
      refine
        { hom := pullback.lift j (pullback.fst fZ p) hj_fst
          inv := pullback.lift pg (pf ≫ pullback.snd fX p) hcond2
          hom_inv_id := ?_
          inv_hom_id := ?_ }
      · apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_fst,
            hj_snd, Category.id_comp]
      · apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst]
          apply pullback.hom_ext
          · rw [Category.assoc, hj_fst, ← Category.assoc, pullback.lift_fst, ← hcond,
              Category.id_comp]
          · rw [Category.assoc, hj_snd, pullback.lift_snd, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.id_comp]
    · exact pullback.lift_fst _ _ _
    · exact pullback.lift_snd _ _ _
  -- The zero slice commutes with the base change.
  have hslice : sliceX.ker.comap j = sliceZ.ker := by
    have h := hsq.ker_eq_comap_of_comp_eq_id (x := sliceX) (hx := pullback.lift_fst _ _ _)
      (x' := sliceZ) (hx' := pullback.lift_fst _ _ _) (hcomm := hj_sliceX)
    exact h.symm
  -- The ideal `I` pulls back to zero on its own closed subscheme.
  have hbot : I.comap I.subschemeι = ⊥ := by
    have h := Scheme.Hom.comap_ker_self I.subschemeι
    rwa [Scheme.IdealSheafData.ker_subschemeι] at h
  have hcomap : (I.comap (pullback.fst fX p)).comap j = ⊥ := by
    rw [← Scheme.IdealSheafData.comap_comp, hj_fst, Scheme.IdealSheafData.comap_comp,
      hbot, Scheme.IdealSheafData.comap_bot]
  rw [Scheme.IdealSheafData.comap_sup, hcomap, bot_sup_eq, hslice]

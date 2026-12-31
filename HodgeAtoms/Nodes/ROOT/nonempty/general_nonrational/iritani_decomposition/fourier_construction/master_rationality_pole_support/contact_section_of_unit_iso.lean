module

public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.coord_b_section

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- An ordinary frame at a test scheme gives a section of the Cartesian
module if the two pullbacks of the frame coincide on every overlap. -/
theorem contact_section_of_unit_iso {Q : StackInGroupoids.{u}}
    (R : StackFiniteLocallyFreeModule Q) (y : Q.toSchPseudofunctor.CoGrothendieck)
    (e : 𝟙_ y.base.Modules ≅ (R.pullback y).obj)
    (h : ∀ (w : Q.toSchPseudofunctor.CoGrothendieck) (a b : w ⟶ y),
      (Scheme.Modules.pullbackObjUnitIso a.base).inv ≫
        (Scheme.Modules.pullback a.base).map e.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (R.pullback y)).symm ≫
        (stackFiniteLocallyFree_trans R a).hom.hom =
      (Scheme.Modules.pullbackObjUnitIso b.base).inv ≫
        (Scheme.Modules.pullback b.base).map e.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj b.base (R.pullback y)).symm ≫
        (stackFiniteLocallyFree_trans R b).hom.hom) :
    ∃ s : R.carrier.val.obj (op y),
      (∀ (w : Q.toSchPseudofunctor.CoGrothendieck) (a b : w ⟶ y),
        R.carrier.val.map a.op s = R.carrier.val.map b.op s) ∧
      ∀ (K : Type u) [Field K] (z : Q.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩)
        (a : (⟨Spec (CommRingCat.of K), z⟩ : Q.toSchPseudofunctor.CoGrothendieck) ⟶ y),
        R.carrier.val.map a.op s ≠ 0 := by
  refine ⟨(R.pullbackIso y).inv.app (op (Over.mk (𝟙 y)))
    (((Scheme.Modules.pullbackId y.base).inv.app (R.pullback y).obj).val.app (op ⊤)
      (Scheme.Modules.unitHomEquivTop _ e.hom)), ?_, ?_⟩
  · intro w a b
    rw [stackFiniteLocallyFree_carrier_map_unitHom, stackFiniteLocallyFree_carrier_map_unitHom]
    apply congrArg ((R.pullbackIso w).inv.app (op (Over.mk (𝟙 w))))
    apply congrArg (((Scheme.Modules.pullbackId w.base).inv.app (R.pullback w).obj).val.app (op ⊤))
    exact congrArg (Scheme.Modules.unitHomEquivTop (R.pullback w).obj) (h w a b)
  intro K _ z a
  let w : Q.toSchPseudofunctor.CoGrothendieck := ⟨Spec (CommRingCat.of K), z⟩
  let t := (Scheme.Modules.isFiniteLocallyFree w.base).ι.mapIso (stackFiniteLocallyFree_trans R a)
  let d : 𝟙_ w.base.Modules ≅ (R.pullback w).obj :=
    (Scheme.Modules.pullbackObjUnitIso a.base).symm ≪≫
      (Scheme.Modules.pullback a.base).mapIso e ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (R.pullback y)).symm ≪≫ t
  rw [stackFiniteLocallyFree_carrier_map_unitHom]
  let b := d ≪≫ (Scheme.Modules.pullbackId w.base).symm.app (R.pullback w).obj
  let one : w.base.ringCatSheaf.obj.obj (op ⊤) := 1
  rw [Scheme.Modules.unitHomEquivTop_apply]
  change (R.pullbackIso w).inv.app (op (Over.mk (𝟙 w))) (b.hom.val.app (op ⊤) one) ≠ 0
  intro hz
  have h₁ := congrArg ((R.pullbackIso w).hom.app (op (Over.mk (𝟙 w)))) hz
  have hid := congrArg (fun α => α.app (op (Over.mk (𝟙 w))) (b.hom.val.app (op ⊤) one))
    (R.pullbackIso w).inv_hom_id
  have h₂ : b.hom.val.app (op ⊤) one = 0 :=
    hid.symm.trans (h₁.trans (map_zero ((R.pullbackIso w).hom.app (op (Over.mk (𝟙 w)))).hom))
  have h₃ := congrArg (b.inv.val.app (op ⊤)) h₂
  have hid' := congrArg (fun α => α.val.app (op ⊤) one) b.hom_inv_id
  have h₄ : one = 0 := hid'.symm.trans (h₃.trans (map_zero (b.inv.val.app (op ⊤)).hom))
  have h₅ := congrArg (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom h₄
  exact one_ne_zero (by simpa only [one, map_one, map_zero] using h₅ : (1 : K) = 0)

end HodgeAtoms.Stack

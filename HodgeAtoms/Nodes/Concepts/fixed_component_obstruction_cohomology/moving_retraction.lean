module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.module_moving_subsheaf_exists_iso.api

public noncomputable section

open CategoryTheory Limits
open AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- A morphism identifying its domain with the moving subsheaf has a
retraction whose composite back into the ambient module is the moving
projector. The trivial-character projector annihilates this morphism. -/
theorem movingSubsheaf_retraction {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (H : DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (hH : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor))) H)
    (lin : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)
      H)
    {M : DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X}
    (d : M ⟶ H) (e : M ≅ moduleMovingSubsheaf r Y hY H hH lin)
    (he : e.hom ≫ moduleMovingSubsheafInclusion r Y hY H hH lin = d) :
    let p := moduleWeightProjector r Y hY H hH lin 1
    d ≫ p = 0 ∧ ∃ s : H ⟶ M, d ≫ s = 𝟙 M ∧ s ≫ d = 𝟙 H - p := by
  intro p
  have hp : p ≫ p = p := (splitTorus_moduleWeightProjectors r Y hY).1 H hH lin 1
  obtain ⟨v, hv⟩ := moduleMovingSubsheaf_exists_iso_image r Y hY H hH lin
  let w : M ≅ image (𝟙 H - p) := e ≪≫ v
  have hw : w.hom ≫ image.ι (𝟙 H - p) = d := by
    rw [show w = e ≪≫ v from rfl, Iso.trans_hom, Category.assoc, hv, he]
  have hz : image.ι (𝟙 H - p) ≫ p = 0 := by
    apply (cancel_epi (factorThruImage (𝟙 H - p))).mp
    rw [← Category.assoc, image.fac, Preadditive.sub_comp, Category.id_comp, hp, sub_self, comp_zero]
  have hd : d ≫ p = 0 := by rw [← hw, Category.assoc, hz, comp_zero]
  let s := factorThruImage (𝟙 H - p) ≫ w.inv
  have hs : s ≫ d = 𝟙 H - p := by
    dsimp only [s]
    rw [← hw, Category.assoc, Iso.inv_hom_id_assoc, image.fac]
  have : Mono d := hw ▸ (inferInstance : Mono (w.hom ≫ image.ι (𝟙 H - p)))
  refine ⟨hd, s, (cancel_mono d).mp ?_, hs⟩
  rw [Category.assoc, hs, Preadditive.comp_sub, Category.comp_id, hd, sub_zero, Category.id_comp]

end HodgeAtoms

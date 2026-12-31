module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.section_scalar
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.coord_b_section

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MonoidalCategory TensorProduct

set_option backward.isDefEq.respectTransparency false in
/-- Unit morphisms on the test scheme parametrize all sections on a stack object. -/
theorem sectionOfUnitHom'_bijective {Z : StackInGroupoids.{0}}
    (L : StackFiniteLocallyFreeModule Z) (y : Z.toSchPseudofunctor.CoGrothendieck) :
    Function.Bijective (sectionOfUnitHom' L y) := by
  have heq : sectionOfUnitHom' L y =
      (fun x => (L.pullbackIso y).inv.app (op (Over.mk (𝟙 y))) x) ∘
        (fun x => ((Scheme.Modules.pullbackId y.base).inv.app (L.pullback y).obj).val.app (op ⊤) x) ∘
        (Scheme.Modules.unitHomEquivTop (L.pullback y).obj) := by
    funext s
    exact sectionOfUnitHom'_def L y s
  rw [heq]
  refine Function.Bijective.comp ?_ (Function.Bijective.comp ?_ ?_)
  · exact Function.bijective_iff_has_inverse.mpr
      ⟨(L.pullbackIso y).hom.app (op (Over.mk (𝟙 y))),
        fun x => congrArg (fun α => α.app (op (Over.mk (𝟙 y))) x) (L.pullbackIso y).inv_hom_id,
        fun x => congrArg (fun α => α.app (op (Over.mk (𝟙 y))) x) (L.pullbackIso y).hom_inv_id⟩
  · exact Function.bijective_iff_has_inverse.mpr
      ⟨((Scheme.Modules.pullbackId y.base).hom.app (L.pullback y).obj).val.app (op ⊤),
        fun x => congrArg (fun α => α.val.app (op ⊤) x)
          ((Scheme.Modules.pullbackId y.base).inv_hom_id_app (L.pullback y).obj),
        fun x => congrArg (fun α => α.val.app (op ⊤) x)
          ((Scheme.Modules.pullbackId y.base).hom_inv_id_app (L.pullback y).obj)⟩
  · exact (Scheme.Modules.unitHomEquivTop (L.pullback y).obj).bijective

set_option backward.isDefEq.respectTransparency false in
/-- Vanishing of the restricted section implies vanishing of the pulled-back morphism. -/
theorem sectionOfUnitHom_pullback_eq_zero {Q : StackInGroupoids.{0}}
    (L : StackFiniteLocallyFreeModule Q) {w Z : Q.toSchPseudofunctor.CoGrothendieck}
    (a : Z ⟶ w) (m : 𝟙_ w.base.Modules ⟶ (L.pullback w).obj)
    (h0 : L.carrier.val.map a.op (sectionOfUnitHom' L w m) = 0) :
    (Scheme.Modules.pullback a.base).map m = 0 := by
    let T := eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (L.pullback w)).symm ≫
      (stackFiniteLocallyFree_trans L a).hom.hom
    have h1 : (Scheme.Modules.pullbackObjUnitIso a.base).inv ≫
        (Scheme.Modules.pullback a.base).map m ≫ T = 0 := by
      apply (sectionOfUnitHom'_bijective L Z).injective
      rw [sectionOfUnitHom'_def,sectionOfUnitHom'_def,Scheme.Modules.unitHomEquivTop_zero,
        map_zero,map_zero]
      rw [sectionOfUnitHom'_def,stackFiniteLocallyFree_carrier_map_unitHom] at h0
      exact h0
    have : IsIso T := by unfold T; infer_instance
    apply (cancel_mono T).mp
    apply (cancel_epi (Scheme.Modules.pullbackObjUnitIso a.base).inv).mp
    rw [Limits.zero_comp,Limits.comp_zero]
    exact h1

end HodgeAtoms.Stack

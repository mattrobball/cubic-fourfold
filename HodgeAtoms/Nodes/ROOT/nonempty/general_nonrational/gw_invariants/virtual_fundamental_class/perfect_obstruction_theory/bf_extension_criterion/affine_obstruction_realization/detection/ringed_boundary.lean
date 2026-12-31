module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.ringed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.compatible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.boundary_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}



/-- Evaluate a connecting map through a factorization of the unshifted map. -/
public theorem affineObstruction_ringed_boundary (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))] [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (G : (SheafOfModules.{w} (ringCatSheaf R)) ⥤ (SheafOfModules.{w} (ringCatSheaf S))) [G.PreservesZeroMorphisms] (v : modulePullback R S φ ⟶ G)
    {E : ShortComplex (SheafOfModules.{w} (ringCatSheaf R))} (hE : E.ShortExact) (hN : (E.map G).ShortExact)
    {L : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))} {K₁ K₂ : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))}
    (d : L ⟶ (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) 0).obj E.X₃) :
    let P := ringedToposTotalLeftPullback R S φ
    ∀ (z : P.obj L ⟶ K₁) (u : K₁ ⟶ K₂)
      (ω : K₂ ⟶ (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).obj (G.obj E.X₃)),
      P.map d ≫ ringedToposSinglePullbackComparison φ 0 E.X₃ ≫
        (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).map (v.app E.X₃) = (z ≫ u) ≫ ω →
      P.map ((d ≫ hE.singleδ) ≫ ((DerivedCategory.singleFunctors (SheafOfModules.{w} (ringCatSheaf R))).shiftIso 1 (-1) 0 (by decide)).hom.app E.X₁) ≫
        ringedToposSinglePullbackComparison φ (-1) E.X₁ ≫
        (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) (-1)).map (v.app E.X₁) =
        z ≫ (u ≫ ω ≫ hN.singleδ) ≫
          ((DerivedCategory.singleFunctors (SheafOfModules.{w} (ringCatSheaf S))).shiftIso 1 (-1) 0 (by decide)).hom.app (G.obj E.X₁) := by
  intro P z u ω hd
  let F := modulePullback R S φ
  let : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  let α := ringedToposPullbackCochainComparison R S φ
  obtain ⟨sh, htri, hc⟩ := ringedToposTotalLeftPullback_compatible R S φ
  have hP := (derivedPullbackTopHomology_isIso φ
    ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) 0).obj E.X₁) 0 (by infer_instance)).choose
  have hb := affineObstruction_boundary_evaluation F P α G v hE hN hP d (z ≫ u) ω hd
  rw [Category.assoc z, ← Category.assoc u (ω ≫ hN.singleδ)] at hb
  exact hb

end HodgeAtoms.Stack

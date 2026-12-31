module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.invertible
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Closed
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.dual_finite_locally_free.restriction_internal_hom_isomorphism
public import TauCeti.AlgebraicGeometry.Modules.Dual
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.DimensionFormula
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
public import Mathlib.CategoryTheory.Sites.LocalProperties
public import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.compatible_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.presheaf_determinant_pairing_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.determinant_dual_pairing_sheafification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.evaluation_pairing.presheaf_eval_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.dual_frame_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.evaluation_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.pairing_perfect

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace CategoryTheory.MonoidalCategory

namespace HodgeAtoms

set_option maxHeartbeats 800000 in
/-- The dual determinant map is induced by evaluation. On a cover with dual frames, the basis
sections pair by the Kronecker delta, and the induced local determinant frames pair to the unit
section. Thus the isomorphism is the one given by the determinant of evaluation, not an arbitrary
isomorphism between two invertible sheaves. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso"]
theorem determinant_dual_iso
    (S : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral S.left] [IsProjective S.hom]
    [SmoothOfRelativeDimension 2 S.hom]
    (r : ℕ) (F : S.left.Modules)
    (hF : ∃ (I : Type) (U : I → S.left.Opens),
      (Opens.grothendieckTopology S.left).CoversTop U ∧
      ∀ i, Nonempty
        (SheafOfModules.free (ULift (Fin r)) ≅
          F.over (U i))) :
    letI : MonoidalCategory (SheafOfModules S.left.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalCategory S.left.sheaf
    letI : MonoidalClosed (SheafOfModules S.left.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalClosed S.left.sheaf
    let Fdual : S.left.Modules := (ihom F).obj (SheafOfModules.unit S.left.ringCatSheaf)
    let D := ((SheafOfModules.exteriorPower S.left.sheaf r).obj F)
    let Ddual := ((SheafOfModules.exteriorPower S.left.sheaf r).obj Fdual)
    let cmpF := SheafOfModules.exteriorPowerIso (R := S.left.sheaf) r F
    let cmpFdual := SheafOfModules.exteriorPowerIso (R := S.left.sheaf) r Fdual
    TauCeti.SheafOfModules.IsInvertible (R := S.left.ringCatSheaf) Ddual ∧
    ∃ φ : Ddual ≅ (ihom D).obj (SheafOfModules.unit S.left.ringCatSheaf),
      ∃ (I : Type) (U : I → S.left.Opens),
        (Opens.grothendieckTopology S.left).CoversTop U ∧
        ∃ (e : ∀ i, SheafOfModules.free
              (R := S.left.ringCatSheaf.over (U i)) (ULift (Fin r)) ≅ F.over (U i))
          (eDual : ∀ i, SheafOfModules.free
              (R := S.left.ringCatSheaf.over (U i)) (ULift (Fin r)) ≅ Fdual.over (U i)),
          (∀ i (j k : Fin r),
            letI : MonoidalCategory
                (SheafOfModules (S.left.ringCatSheaf.over (U i))) :=
              TauCeti.SheafOfModules.monoidalCategory (S.left.sheaf.over (U i))
            ((SheafOfModules.ιFree (R := S.left.ringCatSheaf.over (U i)) (ULift.up j) ⊗ₘ
                SheafOfModules.ιFree (R := S.left.ringCatSheaf.over (U i)) (ULift.up k)) ≫
              ((eDual i).hom ⊗ₘ (e i).hom) ≫
              (Fdual.overTensorIso F (U i)).inv ≫
              (SheafOfModules.overFunctor S.left.ringCatSheaf (U i)).map
                ((β_ Fdual F).hom ≫
                  ((ihom.adjunction F).homEquiv Fdual
                    (SheafOfModules.unit S.left.ringCatSheaf)).symm (𝟙 Fdual)) ≫
              (SheafOfModules.overUnitIso (R := S.left.sheaf) (U i)).hom =
              if j = k then
                (ρ_ (SheafOfModules.unit (S.left.ringCatSheaf.over (U i)))).hom
              else 0)) ∧
          ∀ i,
            letI : MonoidalCategory (SheafOfModules S.left.ringCatSheaf) :=
              TauCeti.SheafOfModules.monoidalCategory S.left.sheaf
            letI : MonoidalCategory
                (SheafOfModules (S.left.ringCatSheaf.over (U i))) :=
              TauCeti.SheafOfModules.monoidalCategory (S.left.sheaf.over (U i))
            let hF := (HodgeAtoms.determinant_line_bundle_invertible S.left r F).1
              (U i) (e i)
            let hFdual := (HodgeAtoms.determinant_line_bundle_invertible S.left r Fdual).1
              (U i) (eDual i)
            let θF := Classical.choose hF
            let θFdual := Classical.choose hFdual
            let over := SheafOfModules.overFunctor S.left.ringCatSheaf (U i)
            let detFrame := θF ≪≫ over.mapIso cmpF.symm
            let detDualFrame := θFdual ≪≫ over.mapIso cmpFdual.symm
            let ηF := (PresheafOfModules.sheafificationAdjunction
              (R := S.left.ringCatSheaf) (𝟙 S.left.ringCatSheaf.obj)).unit.app
                ((Scheme.Modules.toPresheafOfModules S.left ⋙ PresheafOfModulesOfCommRing.exteriorPower (R := S.left.presheaf) r :
        S.left.Modules ⥤ S.left.PresheafOfModules).obj F)
            let ηFdual := (PresheafOfModules.sheafificationAdjunction
              (R := S.left.ringCatSheaf) (𝟙 S.left.ringCatSheaf.obj)).unit.app
                ((Scheme.Modules.toPresheafOfModules S.left ⋙ PresheafOfModulesOfCommRing.exteriorPower (R := S.left.presheaf) r :
        S.left.Modules ⥤ S.left.PresheafOfModules).obj Fdual)
            ((∀ W : Over (U i),
                θF.hom.val.app (.op W) (1 : S.left.ringCatSheaf.obj.obj (.op W.left)) =
                  ηF.app (.op W.left)
                    (exteriorPower.ιMulti (S.left.presheaf.obj (.op W.left)) r
                      (fun k => (e i).hom.val.app (.op W)
                        ((SheafOfModules.ιFree (R := S.left.ringCatSheaf.over (U i))
                          (ULift.up k)).val.app (.op W)
                          (1 : S.left.ringCatSheaf.obj.obj (.op W.left)))))) ∧
              (∀ W : Over (U i),
                θFdual.hom.val.app (.op W) (1 : S.left.ringCatSheaf.obj.obj (.op W.left)) =
                  ηFdual.app (.op W.left)
                    (exteriorPower.ιMulti (S.left.presheaf.obj (.op W.left)) r
                      (fun k => (eDual i).hom.val.app (.op W)
                        ((SheafOfModules.ιFree (R := S.left.ringCatSheaf.over (U i))
                          (ULift.up k)).val.app (.op W)
                          (1 : S.left.ringCatSheaf.obj.obj (.op W.left))))))) ∧
              (ρ_ (SheafOfModules.unit (S.left.ringCatSheaf.over (U i)))).inv ≫
                (detDualFrame.hom ⊗ₘ detFrame.hom) ≫
                (Ddual.overTensorIso D (U i)).inv ≫
                (SheafOfModules.overFunctor S.left.ringCatSheaf (U i)).map
                  ((β_ Ddual D).hom ≫
                    ((ihom.adjunction D).homEquiv Ddual
                      (SheafOfModules.unit S.left.ringCatSheaf)).symm φ.hom) ≫
                (SheafOfModules.overUnitIso (R := S.left.sheaf) (U i)).hom =
              𝟙 (SheafOfModules.unit (S.left.ringCatSheaf.over (U i))) := by
  classical
  let : MonoidalCategory (SheafOfModules S.left.ringCatSheaf) :=
    TauCeti.SheafOfModules.monoidalCategory S.left.sheaf
  let : MonoidalClosed (SheafOfModules S.left.ringCatSheaf) :=
    TauCeti.SheafOfModules.monoidalClosed S.left.sheaf
  intro Fdual D Ddual cmpF cmpFdual
  obtain ⟨I, U, hU, hFrames⟩ := hF
  let e : ∀ i, SheafOfModules.free
      (R := S.left.ringCatSheaf.over (U i)) (ULift (Fin r)) ≅ F.over (U i) :=
    fun i => (hFrames i).some
  let eDual : ∀ i, SheafOfModules.free
      (R := S.left.ringCatSheaf.over (U i)) (ULift (Fin r)) ≅ Fdual.over (U i) :=
    fun i => Classical.choose (determinant_dual_frame_evaluation S.left r F (U i) (e i))
  have hPairing := fun i =>
    Classical.choose_spec (determinant_dual_frame_evaluation S.left r F (U i) (e i))
  have := ((HodgeAtoms.determinant_line_bundle_invertible S.left r Fdual).2
    ⟨I, U, hU, fun i => ⟨eDual i⟩⟩).1
  have hPdual :=
    ((HodgeAtoms.determinant_line_bundle_invertible S.left r Fdual).2
      ⟨I, U, hU, fun i => ⟨eDual i⟩⟩).1
  have hInvertible : TauCeti.SheafOfModules.IsInvertible
      (R := S.left.ringCatSheaf) Ddual :=
    TauCeti.SheafOfModules.IsInvertible.of_iso
      (e := cmpFdual.symm) (h := hPdual)
  have hEv := determinant_dual_evaluation_pairing S.left r F
  let ev : D ⊗ Ddual ⟶ SheafOfModules.unit S.left.ringCatSheaf := Classical.choose hEv
  let evSheafified := (cmpF.inv ⊗ₘ cmpFdual.inv) ≫ ev
  let detFrame := fun i =>
    Classical.choose ((HodgeAtoms.determinant_line_bundle_invertible S.left r F).1 (U i) (e i)) ≪≫
      (SheafOfModules.overFunctor S.left.ringCatSheaf (U i)).mapIso cmpF.symm
  let detDualFrame := fun i =>
    Classical.choose
      ((HodgeAtoms.determinant_line_bundle_invertible S.left r Fdual).1 (U i) (eDual i)) ≪≫
      (SheafOfModules.overFunctor S.left.ringCatSheaf (U i)).mapIso cmpFdual.symm
  have hSwap :
      (cmpFdual.inv ⊗ₘ cmpF.inv) ≫ (β_ Ddual D).hom ≫ ev =
        (β_ _ _).hom ≫ evSheafified :=
    BraidedCategory.braiding_naturality_assoc cmpFdual.inv cmpF.inv ev
  have hLocal (i : I) :
      letI : MonoidalCategory (SheafOfModules (S.left.ringCatSheaf.over (U i))) :=
        TauCeti.SheafOfModules.monoidalCategory (S.left.sheaf.over (U i))
      (ρ_ (SheafOfModules.unit (S.left.ringCatSheaf.over (U i)))).inv ≫
        ((detDualFrame i).hom ⊗ₘ (detFrame i).hom) ≫
        (Ddual.overTensorIso D (U i)).inv ≫
        (SheafOfModules.overFunctor S.left.ringCatSheaf (U i)).map ((β_ Ddual D).hom ≫ ev) ≫
        (SheafOfModules.overUnitIso (R := S.left.sheaf) (U i)).hom =
      𝟙 (SheafOfModules.unit (S.left.ringCatSheaf.over (U i))) := by
    let : MonoidalCategory (SheafOfModules (S.left.ringCatSheaf.over (U i))) :=
      TauCeti.SheafOfModules.monoidalCategory (S.left.sheaf.over (U i))
    let over := SheafOfModules.overFunctor S.left.ringCatSheaf (U i)
    let : over.Monoidal := SheafOfModules.overFunctorMonoidal S.left.sheaf (U i)
    let θF := Classical.choose
      ((HodgeAtoms.determinant_line_bundle_invertible S.left r F).1 (U i) (e i))
    let θFdual := Classical.choose
      ((HodgeAtoms.determinant_line_bundle_invertible S.left r Fdual).1 (U i) (eDual i))
    let a := cmpFdual.inv
    let b := cmpF.inv
    let eval := (β_ Ddual D).hom ≫ ev
    let evalSheafified := (β_ _ _).hom ≫ evSheafified
    let unitIso := SheafOfModules.overUnitIso (R := S.left.sheaf) (U i)
    let tail := (Ddual.overTensorIso D (U i)).inv ≫ over.map eval ≫ unitIso.hom
    have hFrames :
        ((detDualFrame i).hom ⊗ₘ (detFrame i).hom) ≫ tail =
          (θFdual.hom ⊗ₘ θF.hom) ≫ (over.map a ⊗ₘ over.map b) ≫ tail :=
      (tensorHom_comp_tensorHom_assoc θFdual.hom θF.hom (over.map a) (over.map b) tail).symm
    have hTransport :
        (over.map a ⊗ₘ over.map b) ≫ tail =
          (SheafOfModules.overTensorIso _ _ (U i)).inv ≫
            over.map evalSheafified ≫ unitIso.hom := by
      calc
        _ = (over.map a ⊗ₘ over.map b) ≫ Functor.LaxMonoidal.μ over Ddual D ≫
            over.map eval ≫ unitIso.hom :=
          congrArg (fun m => (over.map a ⊗ₘ over.map b) ≫ m ≫ over.map eval ≫ unitIso.hom)
            (SheafOfModules.overTensorIso_inv (R := S.left.sheaf) (U i) Ddual D)
        _ = Functor.LaxMonoidal.μ over _ _ ≫ over.map (a ⊗ₘ b) ≫
            over.map eval ≫ unitIso.hom :=
          Functor.LaxMonoidal.μ_natural_assoc over a b _
        _ = Functor.LaxMonoidal.μ over _ _ ≫ over.map evalSheafified ≫ unitIso.hom :=
          congrArg (fun f => Functor.LaxMonoidal.μ over _ _ ≫ f)
            ((Functor.map_comp_assoc over (a ⊗ₘ b) eval unitIso.hom).symm.trans
              (congrArg (fun f => over.map f ≫ unitIso.hom) hSwap))
        _ = _ :=
          congrArg (fun m => m ≫ over.map evalSheafified ≫ unitIso.hom)
            (SheafOfModules.overTensorIso_inv (R := S.left.sheaf) (U i) _ _).symm
    refine (congrArg (fun f => (ρ_ _).inv ≫ f) hFrames).trans ?_
    refine (congrArg (fun f => (ρ_ _).inv ≫ (θFdual.hom ⊗ₘ θF.hom) ≫ f) hTransport).trans ?_
    exact Classical.choose_spec hEv (U i) (e i) (eDual i) (hPairing i)
  have hIso := determinant_dual_pairing_perfect S.left D Ddual ev I U hU
    detFrame detDualFrame hLocal
  let adj := (ihom.adjunction D).homEquiv Ddual (SheafOfModules.unit S.left.ringCatSheaf)
  let dualIso := @asIso _ _ _ _ (adj ev) hIso
  have hAdj : adj.symm dualIso.hom = ev := adj.symm_apply_apply ev
  refine ⟨hInvertible, dualIso, I, U, hU, e, eDual, hPairing, fun i => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact (Classical.choose_spec
      ((HodgeAtoms.determinant_line_bundle_invertible S.left r F).1 (U i) (e i))).1
  · exact (Classical.choose_spec
      ((HodgeAtoms.determinant_line_bundle_invertible S.left r Fdual).1 (U i) (eDual i))).1
  · let : MonoidalCategory (SheafOfModules (S.left.ringCatSheaf.over (U i))) :=
      TauCeti.SheafOfModules.monoidalCategory (S.left.sheaf.over (U i))
    change (ρ_ _).inv ≫ ((detDualFrame i).hom ⊗ₘ (detFrame i).hom) ≫
      (Ddual.overTensorIso D (U i)).inv ≫
        (SheafOfModules.overFunctor S.left.ringCatSheaf (U i)).map
          ((β_ Ddual D).hom ≫ adj.symm dualIso.hom) ≫
        (SheafOfModules.overUnitIso (U i)).hom = _
    rw [hAdj]
    exact hLocal i

end HodgeAtoms

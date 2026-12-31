module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild3
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.frame_gluing_with_finite_presentation.affine_local_qc_module_frames.constant_rank_frame_data
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Free

/-!
# The determinant of the tangent sheaf is the dual of the canonical sheaf
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory

namespace HodgeAtoms

/-- For a smooth connected projective complex variety `Y` of dimension `d`,
the determinant of the tangent sheaf is isomorphic to the dual of the canonical sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild4_det_tangent_iso"]
theorem det_tangent_iso_dual_canonical
    (Y : Over (Spec ↧ℂ)) (d : ℕ)
    [AlgebraicGeometry.IsIntegral Y.left] [IsProjective Y.hom] [SmoothOfRelativeDimension d Y.hom] :
    Nonempty (((SheafOfModules.exteriorPower Y.left.sheaf d).obj
      ((ihom (letI : (Y.left).Over (Spec (CommRingCat.of ℂ)) := ⟨Y.hom⟩;
        (Y.left).relativeDifferentials ℂ)).obj (SheafOfModules.unit Y.left.ringCatSheaf))) ≅
      (ihom (canonicalSheaf Y d)).obj (SheafOfModules.unit Y.left.ringCatSheaf)) := by
  classical
  have hOver : Y.left ↘ Spec (CommRingCat.of ℂ) = Y.hom := rfl
  haveI : SmoothOfRelativeDimension d (Y.left ↘ Spec (CommRingCat.of ℂ)) :=
    hOver ▸ inferInstanceAs (SmoothOfRelativeDimension d Y.hom)
  haveI : Smooth (Y.left ↘ Spec (CommRingCat.of ℂ)) :=
    SmoothOfRelativeDimension.smooth d (Y.left ↘ Spec (CommRingCat.of ℂ))
  letI : Y.left.Over (Spec (CommRingCat.of ℂ)) := ⟨Y.hom⟩
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Y.left :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials ℂ Y.left
  have hEobj : E.obj = Y.left.relativeDifferentials ℂ :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials_obj ℂ Y.left
  have hRankE : ∀ x : Y.left, E.rank x = d := by
    intro x
    have h2 : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials ℂ Y.left).rank x = d :=
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply ℂ d x
    change (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials ℂ Y.left).rank x = d at h2 ⊢
    exact h2
  obtain ⟨q, hq, hindex⟩ := constant_rank_frame_data Y.left E d hRankE
  haveI : ∀ i, IsIso (q.generators i).π := fun i => hq.isIso i
  let e0 : ∀ i, SheafOfModules.free
        (R := Y.left.ringCatSheaf.over (q.X i)) (ULift (Fin d)) ≅ E.obj.over (q.X i) :=
    fun i => SheafOfModules.freeCongr
        (Equiv.ulift.trans (Classical.choice (hindex i)).symm) ≪≫
      asIso (q.generators i).π
  have key : ∀ (S : Scheme) (I : Type) (U : I → S.Opens),
      (Opens.grothendieckTopology S).CoversTop U → ∀ (d : ℕ) (F : S.Modules),
      (∀ i, SheafOfModules.free
          (R := S.ringCatSheaf.over (U i)) (ULift (Fin d)) ≅ F.over (U i)) →
      Nonempty (((SheafOfModules.exteriorPower S.sheaf d).obj
          ((ihom F).obj (SheafOfModules.unit S.ringCatSheaf))) ≅
        (ihom ((SheafOfModules.exteriorPower S.sheaf d).obj F)).obj
          (SheafOfModules.unit S.ringCatSheaf)) := by
    intro S I U hU d F e
    letI : MonoidalCategory (SheafOfModules S.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalCategory S.sheaf
    letI : MonoidalClosed (SheafOfModules S.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalClosed S.sheaf
    let Fdual : S.Modules := (ihom F).obj (SheafOfModules.unit S.ringCatSheaf)
    let D : S.Modules := (SheafOfModules.exteriorPower S.sheaf d).obj F
    let Ddual : S.Modules := (SheafOfModules.exteriorPower S.sheaf d).obj Fdual
    let cmpF := SheafOfModules.exteriorPowerIso (R := S.sheaf) d F
    let cmpFdual := SheafOfModules.exteriorPowerIso (R := S.sheaf) d Fdual
    let eDual : ∀ i, SheafOfModules.free
          (R := S.ringCatSheaf.over (U i)) (ULift (Fin d)) ≅ Fdual.over (U i) :=
      fun i => Classical.choose (determinant_dual_frame_evaluation S d F (U i) (e i))
    have hPairing := fun i =>
      Classical.choose_spec (determinant_dual_frame_evaluation S d F (U i) (e i))
    have hEv := determinant_dual_evaluation_pairing S d F
    let ev : D ⊗ Ddual ⟶ SheafOfModules.unit S.ringCatSheaf := Classical.choose hEv
    let evSheafified := (cmpF.inv ⊗ₘ cmpFdual.inv) ≫ ev
    let detFrame := fun i =>
      Classical.choose ((HodgeAtoms.determinant_line_bundle_invertible S d F).1 (U i) (e i)) ≪≫
        (SheafOfModules.overFunctor S.ringCatSheaf (U i)).mapIso cmpF.symm
    let detDualFrame := fun i =>
      Classical.choose
        ((HodgeAtoms.determinant_line_bundle_invertible S d Fdual).1 (U i) (eDual i)) ≪≫
        (SheafOfModules.overFunctor S.ringCatSheaf (U i)).mapIso cmpFdual.symm
    have hSwap :
        (cmpFdual.inv ⊗ₘ cmpF.inv) ≫ (β_ Ddual D).hom ≫ ev =
          (β_ _ _).hom ≫ evSheafified :=
      BraidedCategory.braiding_naturality_assoc cmpFdual.inv cmpF.inv ev
    have hLocal (i : I) :
        letI : MonoidalCategory (SheafOfModules (S.ringCatSheaf.over (U i))) :=
          TauCeti.SheafOfModules.monoidalCategory (S.sheaf.over (U i))
        (ρ_ (SheafOfModules.unit (S.ringCatSheaf.over (U i)))).inv ≫
          ((detDualFrame i).hom ⊗ₘ (detFrame i).hom) ≫
          (Ddual.overTensorIso D (U i)).inv ≫
          (SheafOfModules.overFunctor S.ringCatSheaf (U i)).map ((β_ Ddual D).hom ≫ ev) ≫
          (SheafOfModules.overUnitIso (R := S.sheaf) (U i)).hom =
        𝟙 (SheafOfModules.unit (S.ringCatSheaf.over (U i))) := by
      let : MonoidalCategory (SheafOfModules (S.ringCatSheaf.over (U i))) :=
        TauCeti.SheafOfModules.monoidalCategory (S.sheaf.over (U i))
      let over := SheafOfModules.overFunctor S.ringCatSheaf (U i)
      let : over.Monoidal := SheafOfModules.overFunctorMonoidal S.sheaf (U i)
      let θF := Classical.choose
        ((HodgeAtoms.determinant_line_bundle_invertible S d F).1 (U i) (e i))
      let θFdual := Classical.choose
        ((HodgeAtoms.determinant_line_bundle_invertible S d Fdual).1 (U i) (eDual i))
      let a := cmpFdual.inv
      let b := cmpF.inv
      let eval := (β_ Ddual D).hom ≫ ev
      let evalSheafified := (β_ _ _).hom ≫ evSheafified
      let unitIso := SheafOfModules.overUnitIso (R := S.sheaf) (U i)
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
              (SheafOfModules.overTensorIso_inv (R := S.sheaf) (U i) Ddual D)
          _ = Functor.LaxMonoidal.μ over _ _ ≫ over.map (a ⊗ₘ b) ≫
              over.map eval ≫ unitIso.hom :=
            Functor.LaxMonoidal.μ_natural_assoc over a b _
          _ = Functor.LaxMonoidal.μ over _ _ ≫ over.map evalSheafified ≫ unitIso.hom :=
            congrArg (fun f => Functor.LaxMonoidal.μ over _ _ ≫ f)
              ((Functor.map_comp_assoc over (a ⊗ₘ b) eval unitIso.hom).symm.trans
                (congrArg (fun f => over.map f ≫ unitIso.hom) hSwap))
          _ = _ :=
            congrArg (fun m => m ≫ over.map evalSheafified ≫ unitIso.hom)
              (SheafOfModules.overTensorIso_inv (R := S.sheaf) (U i) _ _).symm
      refine (congrArg (fun f => (ρ_ _).inv ≫ f) hFrames).trans ?_
      refine (congrArg (fun f => (ρ_ _).inv ≫ (θFdual.hom ⊗ₘ θF.hom) ≫ f) hTransport).trans ?_
      exact Classical.choose_spec hEv (U i) (e i) (eDual i) (hPairing i)
    have hIso := determinant_dual_pairing_perfect S D Ddual ev I U hU
      detFrame detDualFrame hLocal
    let adj := (ihom.adjunction D).homEquiv Ddual (SheafOfModules.unit S.ringCatSheaf)
    let dualIso := @asIso _ _ _ _ (adj ev) hIso
    exact ⟨dualIso⟩
  obtain ⟨iso0⟩ := key Y.left q.I q.X q.coversTop d E.obj e0
  have hCan : canonicalSheaf Y d =
      (SheafOfModules.exteriorPower Y.left.sheaf d).obj E.obj :=
    congrArg (fun M : Y.left.Modules =>
      (SheafOfModules.exteriorPower Y.left.sheaf d).obj M) hEobj.symm
  have hL : ((SheafOfModules.exteriorPower Y.left.sheaf d).obj
        ((ihom (Y.left.relativeDifferentials ℂ)).obj
          (SheafOfModules.unit Y.left.ringCatSheaf))) =
      ((SheafOfModules.exteriorPower Y.left.sheaf d).obj
        ((ihom E.obj).obj (SheafOfModules.unit Y.left.ringCatSheaf))) :=
    congrArg (fun M : Y.left.Modules =>
      (SheafOfModules.exteriorPower Y.left.sheaf d).obj
        ((ihom M).obj (SheafOfModules.unit Y.left.ringCatSheaf))) hEobj.symm
  have hR : (ihom (canonicalSheaf Y d)).obj (SheafOfModules.unit Y.left.ringCatSheaf) =
      (ihom ((SheafOfModules.exteriorPower Y.left.sheaf d).obj E.obj)).obj
        (SheafOfModules.unit Y.left.ringCatSheaf) :=
    congrArg (fun M : Y.left.Modules =>
      (ihom M).obj (SheafOfModules.unit Y.left.ringCatSheaf)) hCan
  exact ⟨eqToIso hL ≪≫ iso0 ≪≫ (eqToIso hR).symm⟩

end HodgeAtoms

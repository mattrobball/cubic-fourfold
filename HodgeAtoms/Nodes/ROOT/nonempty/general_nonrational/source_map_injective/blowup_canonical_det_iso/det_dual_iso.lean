module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Closed
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.invertible
public import TauCeti.AlgebraicGeometry.Modules.Dual
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import Mathlib.CategoryTheory.Sites.LocalProperties
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.blowup_canonical_det_iso.frame_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.dual_frame_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.evaluation_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.pairing_perfect

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace CategoryTheory.MonoidalCategory

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

variable {X : Scheme.{u}}

/-- The determinant of the internal-Hom dual of a constant-rank finite locally free sheaf is
the dual of its determinant: `det (E∨) ≅ (det E)∨`. The isomorphism is induced by the
determinant evaluation pairing. -/
theorem determinant_dual_iso {d : ℕ} (F : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X d) :
    letI : MonoidalCategory (SheafOfModules X.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalCategory X.sheaf
    letI : MonoidalClosed (SheafOfModules X.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalClosed X.sheaf
    Nonempty ((TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
      ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant X d).obj F)) ≅
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant X d).obj
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.dual F)) := by
  classical
  letI : MonoidalCategory (SheafOfModules X.ringCatSheaf) :=
    TauCeti.SheafOfModules.monoidalCategory X.sheaf
  letI : MonoidalClosed (SheafOfModules X.ringCatSheaf) :=
    TauCeti.SheafOfModules.monoidalClosed X.sheaf
  let F' := F.obj
  let Fdual : X.Modules := (ihom F'.obj).obj (SheafOfModules.unit X.ringCatSheaf)
  let D := ((SheafOfModules.exteriorPower X.sheaf d).obj F'.obj)
  let Ddual := ((SheafOfModules.exteriorPower X.sheaf d).obj Fdual)
  let cmpF := SheafOfModules.exteriorPowerIso (R := X.sheaf) d F'.obj
  let cmpFdual := SheafOfModules.exteriorPowerIso (R := X.sheaf) d Fdual
  -- A cover trivializing `F'`.
  obtain ⟨I, U, hU, hFrames⟩ := exists_frame_cover F'
    ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff F.obj d).mp F.property)
  let e : ∀ i, SheafOfModules.free (R := X.ringCatSheaf.over (U i)) (ULift.{u} (Fin d)) ≅
      F'.obj.over (U i) := fun i ↦ (hFrames i).some
  let eDual : ∀ i, SheafOfModules.free (R := X.ringCatSheaf.over (U i)) (ULift.{u} (Fin d)) ≅
      Fdual.over (U i) :=
    fun i ↦ Classical.choose (determinant_dual_frame_evaluation X d F'.obj (U i) (e i))
  have hPairing := fun i ↦ Classical.choose_spec
    (determinant_dual_frame_evaluation X d F'.obj (U i) (e i))
  have hEv := determinant_dual_evaluation_pairing X d F'.obj
  let ev : D ⊗ Ddual ⟶ SheafOfModules.unit X.ringCatSheaf := Classical.choose hEv
  let evSheafified := (cmpF.inv ⊗ₘ cmpFdual.inv) ≫ ev
  let detFrame := fun i ↦
    Classical.choose ((HodgeAtoms.determinant_line_bundle_invertible X d F'.obj).1 (U i) (e i)) ≪≫
      (SheafOfModules.overFunctor X.ringCatSheaf (U i)).mapIso cmpF.symm
  let detDualFrame := fun i ↦
    Classical.choose
      ((HodgeAtoms.determinant_line_bundle_invertible X d Fdual).1 (U i) (eDual i)) ≪≫
      (SheafOfModules.overFunctor X.ringCatSheaf (U i)).mapIso cmpFdual.symm
  have hSwap :
      (cmpFdual.inv ⊗ₘ cmpF.inv) ≫ (β_ Ddual D).hom ≫ ev =
        (β_ _ _).hom ≫ evSheafified :=
    BraidedCategory.braiding_naturality_assoc cmpFdual.inv cmpF.inv ev
  have hLocal (i : I) :
      letI : MonoidalCategory (SheafOfModules (X.ringCatSheaf.over (U i))) :=
        TauCeti.SheafOfModules.monoidalCategory (X.sheaf.over (U i))
      (ρ_ (SheafOfModules.unit (X.ringCatSheaf.over (U i)))).inv ≫
        ((detDualFrame i).hom ⊗ₘ (detFrame i).hom) ≫
        (Ddual.overTensorIso D (U i)).inv ≫
        (SheafOfModules.overFunctor X.ringCatSheaf (U i)).map ((β_ Ddual D).hom ≫ ev) ≫
        (SheafOfModules.overUnitIso (R := X.sheaf) (U i)).hom =
      𝟙 (SheafOfModules.unit (X.ringCatSheaf.over (U i))) := by
    let : MonoidalCategory (SheafOfModules (X.ringCatSheaf.over (U i))) :=
      TauCeti.SheafOfModules.monoidalCategory (X.sheaf.over (U i))
    let over := SheafOfModules.overFunctor X.ringCatSheaf (U i)
    let : over.Monoidal := SheafOfModules.overFunctorMonoidal X.sheaf (U i)
    let θF := Classical.choose
      ((HodgeAtoms.determinant_line_bundle_invertible X d F'.obj).1 (U i) (e i))
    let θFdual := Classical.choose
      ((HodgeAtoms.determinant_line_bundle_invertible X d Fdual).1 (U i) (eDual i))
    let a := cmpFdual.inv
    let b := cmpF.inv
    let eval := (β_ Ddual D).hom ≫ ev
    let evalSheafified := (β_ _ _).hom ≫ evSheafified
    let unitIso := SheafOfModules.overUnitIso (R := X.sheaf) (U i)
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
            (SheafOfModules.overTensorIso_inv (R := X.sheaf) (U i) Ddual D)
        _ = Functor.LaxMonoidal.μ over _ _ ≫ over.map (a ⊗ₘ b) ≫
            over.map eval ≫ unitIso.hom :=
          Functor.LaxMonoidal.μ_natural_assoc over a b _
        _ = Functor.LaxMonoidal.μ over _ _ ≫ over.map evalSheafified ≫ unitIso.hom :=
          congrArg (fun f => Functor.LaxMonoidal.μ over _ _ ≫ f)
            ((Functor.map_comp_assoc over (a ⊗ₘ b) eval unitIso.hom).symm.trans
              (congrArg (fun f => over.map f ≫ unitIso.hom) hSwap))
        _ = _ :=
          congrArg (fun m => m ≫ over.map evalSheafified ≫ unitIso.hom)
            (SheafOfModules.overTensorIso_inv (R := X.sheaf) (U i) _ _).symm
    refine (congrArg (fun f => (ρ_ _).inv ≫ f) hFrames).trans ?_
    refine (congrArg (fun f => (ρ_ _).inv ≫ (θFdual.hom ⊗ₘ θF.hom) ≫ f) hTransport).trans ?_
    exact Classical.choose_spec hEv (U i) (e i) (eDual i) (hPairing i)
  have hIso := determinant_dual_pairing_perfect X D Ddual ev I U hU
    detFrame detDualFrame hLocal
  let adj := (ihom.adjunction D).homEquiv Ddual (SheafOfModules.unit X.ringCatSheaf)
  let dualIso := @asIso _ _ _ _ (adj ev) hIso
  -- Lift the module isomorphism `Ddual ≅ D.dual` to an isomorphism of invertible sheaves.
  let LHS := TauCeti.AlgebraicGeometry.InvertibleSheaf.dual
    ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant X d).obj F)
  let RHS := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant X d).obj
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.dual F)
  have eLHS : LHS.obj = D.dual := by
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant_obj_obj]
  have eRHS : RHS.obj = Ddual := by
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant_obj_obj,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.dual_obj,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual_obj]
    rfl
  have e : LHS.obj ≅ RHS.obj :=
    eLHS ▸ eRHS ▸ dualIso.symm
  exact ⟨ObjectProperty.isoMk _ e⟩

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

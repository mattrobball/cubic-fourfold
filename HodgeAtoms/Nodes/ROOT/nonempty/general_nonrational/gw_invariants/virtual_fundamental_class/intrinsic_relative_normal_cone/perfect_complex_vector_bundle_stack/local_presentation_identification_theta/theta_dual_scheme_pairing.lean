module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_dual_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_tensor_nat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_tensor_nat.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.pullback_wedge_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.sheaf_contraction_sections

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The pullback of the evaluation of a finite locally free sheaf against its dual, after the
tensor comparison of the pullback, is the evaluation of the pulled-back sheaf, with the pullback
of the dual identified with the dual of the pullback. -/
theorem pullback_evSym_eq_flfEval {X Y : Scheme.{0}} (f : X ⟶ Y)
    (M : FiniteLocallyFreeSheaf Y) :
    Functor.LaxMonoidal.μ (Scheme.Modules.pullback f)
        (FiniteLocallyFreeSheaf.dual M).obj M.obj ≫
      (Scheme.Modules.pullback f).map
        ((β_ ((ihom M.obj).obj (𝟙_ Y.Modules)) M.obj).hom ≫
          (ihom.ev M.obj).app (𝟙_ Y.Modules)) ≫
      (Scheme.Modules.pullbackObjUnitIso f).hom =
    (β_ ((Scheme.Modules.pullback f).obj (FiniteLocallyFreeSheaf.dual M).obj)
        ((Scheme.Modules.pullback f).obj M.obj)).hom ≫
      ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f M).symm) ⊗ₘ
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f M.dual).symm ≫
          (FiniteLocallyFreeSheaf.pullbackDualIso f M).hom.hom)) ≫
      flfEval ((FiniteLocallyFreeSheaf.pullback f).obj M) := by
  have hbraid : Functor.LaxMonoidal.μ (Scheme.Modules.pullback f)
        (FiniteLocallyFreeSheaf.dual M).obj M.obj ≫
      (Scheme.Modules.pullback f).map (β_ (FiniteLocallyFreeSheaf.dual M).obj M.obj).hom =
    (β_ ((Scheme.Modules.pullback f).obj (FiniteLocallyFreeSheaf.dual M).obj)
        ((Scheme.Modules.pullback f).obj M.obj)).hom ≫
      Functor.LaxMonoidal.μ (Scheme.Modules.pullback f) M.obj
        (FiniteLocallyFreeSheaf.dual M).obj :=
    Functor.Braided.braided (F := Scheme.Modules.pullback f)
      (FiniteLocallyFreeSheaf.dual M).obj M.obj
  have hev : (β_ ((ihom M.obj).obj (𝟙_ Y.Modules)) M.obj).hom ≫
        (ihom.ev M.obj).app (𝟙_ Y.Modules) =
      (β_ (FiniteLocallyFreeSheaf.dual M).obj M.obj).hom ≫ flfEval M := by
    rw [flfEval_eq M]
    simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [flfEval_pullbackDualIso f M, hev, (Scheme.Modules.pullback f).map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc, hbraid, Category.assoc]

/-- A trivialization of the pullback of a finite locally free sheaf and the dual trivialization
of the pullback of its dual give dual bases: the pulled-back evaluation pairs the `k`-th section
of the dual with the `l`-th section of the sheaf to `1` if `k = l` and to `0` otherwise. -/
theorem pullback_evSym_basis_delta {X Y : Scheme.{0}} (f : X ⟶ Y)
    (M : FiniteLocallyFreeSheaf Y) (n : ℕ)
    (e0 : (FiniteLocallyFreeSheaf.pullback f).obj M ≅ FiniteLocallyFreeSheaf.free X (Fin n))
    (k l : Fin n) :
    (Scheme.Modules.pullbackObjUnitIso f).hom.app ⊤
      (((Scheme.Modules.pullback f).map
        ((β_ ((ihom M.obj).obj (𝟙_ Y.Modules)) M.obj).hom ≫
          (ihom.ev M.obj).app (𝟙_ Y.Modules))).app ⊤
        (((Functor.LaxMonoidal.μ (Scheme.Modules.pullback f)
            (FiniteLocallyFreeSheaf.dual M).obj M.obj).app ⊤)
          ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : X.Opens)) _ _).hom
            ((show Γ((Scheme.Modules.pullback f).obj (FiniteLocallyFreeSheaf.dual M).obj, ⊤) from
              ((dualTrivOfIso f M n e0).inv.hom ≫
                eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f
                  (FiniteLocallyFreeSheaf.dual M))).val.app (op ⊤)
                ((SheafOfModules.freeSection (R := X.ringCatSheaf) k).eval (op ⊤))) ⊗ₜ
             (show Γ((Scheme.Modules.pullback f).obj M.obj, ⊤) from
              (e0.inv.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f M)).val.app (op ⊤)
                ((SheafOfModules.freeSection (R := X.ringCatSheaf) l).eval (op ⊤))))))) =
      if k = l then (1 : Γ(X, ⊤)) else 0 := by
  let E := (FiniteLocallyFreeSheaf.pullback f).obj M
  let Dp := (Scheme.Modules.pullback f).obj (FiniteLocallyFreeSheaf.dual M).obj
  let Mp := (Scheme.Modules.pullback f).obj M.obj
  let x : Γ(Dp, ⊤) := ((dualTrivOfIso f M n e0).inv.hom ≫
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f (FiniteLocallyFreeSheaf.dual M))).val.app
      (op ⊤) ((SheafOfModules.freeSection (R := X.ringCatSheaf) k).eval (op ⊤))
  let y : Γ(Mp, ⊤) := (e0.inv.hom ≫
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f M)).val.app (op ⊤)
      ((SheafOfModules.freeSection (R := X.ringCatSheaf) l).eval (op ⊤))
  let j : Mp ⟶ E.obj := eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f M).symm
  let d : Dp ⟶ (FiniteLocallyFreeSheaf.dual E).obj :=
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f M.dual).symm ≫
      (FiniteLocallyFreeSheaf.pullbackDualIso f M).hom.hom
  let z : Γ(Dp ⊗ Mp, ⊤) :=
    (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (⊤ : X.Opens)) Dp Mp).hom (x ⊗ₜ y)
  have hz : z = Scheme.Modules.tmulRight Dp y x := (Scheme.Modules.tmulRight_apply Dp y x).symm
  have hmor := congrArg (fun ψ : Dp ⊗ Mp ⟶ 𝟙_ X.Modules =>
    ψ.app ⊤ z) (pullback_evSym_eq_flfEval f M)
  have h1 : (flfEval E).app ⊤ (((j ⊗ₘ d).app ⊤) ((β_ Dp Mp).hom.app ⊤
      z)) = if k = l then (1 : Γ(X, ⊤)) else 0 := by
    rw [hz, scheme_braiding_tmulRight, sheafTensorHom_app_tmulRight]
    have hy : j.app ⊤ y = (flfToFreeModIso e0).inv.val.app (op ⊤)
        ((SheafOfModules.freeSection (R := X.ringCatSheaf) l).eval (op ⊤)) := by
      have hm : (e0.inv.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f M)) ≫ j =
          (flfToFreeModIso e0).inv := by
        dsimp only [j]
        rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        exact (flfToFreeModIso_inv e0).symm
      exact congrArg (fun ψ : SheafOfModules.free (R := X.ringCatSheaf) (Fin n) ⟶ E.obj =>
        ψ.val.app (op ⊤)
          ((SheafOfModules.freeSection (R := X.ringCatSheaf) l).eval (op ⊤))) hm
    have hx : d.app ⊤ x = (flfToFreeModIso (dualFreeIsoOfIso E n e0)).inv.val.app (op ⊤)
        ((SheafOfModules.freeSection (R := X.ringCatSheaf) k).eval (op ⊤)) := by
      have hm : ((dualTrivOfIso f M n e0).inv.hom ≫ eqToHom
          (FiniteLocallyFreeSheaf.pullback_obj_obj f (FiniteLocallyFreeSheaf.dual M))) ≫ d =
          (flfToFreeModIso (dualFreeIsoOfIso E n e0)).inv := by
        dsimp only [d]
        rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        exact (congrArg (fun ψ => ψ.hom) (dualTrivOfIso_inv_comp f M n e0)).trans
          (flfToFreeModIso_inv (dualFreeIsoOfIso E n e0)).symm
      exact congrArg (fun ψ : SheafOfModules.free (R := X.ringCatSheaf) (Fin n) ⟶
        (FiniteLocallyFreeSheaf.dual E).obj => ψ.val.app (op ⊤)
          ((SheafOfModules.freeSection (R := X.ringCatSheaf) k).eval (op ⊤))) hm
    rw [hx, hy]
    exact flfEval_free_basis_delta E n e0 k l
  exact hmor.trans h1

end HodgeAtoms.Stack

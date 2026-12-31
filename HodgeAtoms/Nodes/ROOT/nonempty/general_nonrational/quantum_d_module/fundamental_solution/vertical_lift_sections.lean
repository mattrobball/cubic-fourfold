module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.opens_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.module_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.sheafification_counit_unit_apply

public section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.SheafOfModules
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

/-- A family of étale modules whose sections over the opens of the scheme are, naturally, the
sections of a family of modules on the scheme: the lift of the modules to the Zariski site is the
direct image of the étale modules. -/
theorem nativeZariskiLift_iso_directImage_sections {W : Scheme.{u}} {D : Type*} [Category D]
    (m : D ⥤ W.Modules)
    (E : D ⥤ SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)))
    (k : ∀ (M : D) (U : W.Opens),
      Γ(m.obj M, U) ≃+ (E.obj M).val.obj (op ((opensEtaleObjects W).obj U)))
    (hk_nat : ∀ {M N : D} (φ : M ⟶ N) (U : W.Opens) (s : Γ(m.obj M, U)),
      (E.map φ).val.app (op ((opensEtaleObjects W).obj U)) (k M U s) = k N U ((m.map φ).app U s))
    (hk_res : ∀ (M : D) {U V : W.Opens} (i : U ⟶ V) (s : Γ(m.obj M, V)),
      (E.obj M).val.map ((opensEtaleObjects W).map i).op (k M V s) =
        k M U ((m.obj M).presheaf.map i.op s))
    (hk_smul : ∀ (M : D) (U : W.Opens) (r : Γ(W, U)) (s : Γ(m.obj M, U)),
      k M U (r • s) =
        (show (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)).obj.obj
            (op ((opensEtaleObjects W).obj U)) from
          (toSheafify (etaleTopology (schemeStack W).toSchPseudofunctor)
            (structurePresheaf (schemeStack W).toSchPseudofunctor)).app
              (op ((opensEtaleObjects W).obj U))
            ((representedGlobalSectionsEvaluation U.toScheme).symm
              (W.restrictFunctorΓ.inv.app (op U) r))) • k M U s) :
    ∃ e : m ⋙ nativeZariskiModuleLift W ≅ E ⋙ Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism W),
      ∀ (M : D) (U : W.Opens) (s : Γ(m.obj M, U)),
        let eqv : W.Opens ≌ AsSmall.{u + 1} W.Opens := AsSmall.equiv
        let V := eqv.functor.obj U
        let A := ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} W).1
        let P := (nativeZariskiPresheafLift W).obj (m.obj M)
        let x : P.obj (op V) := ULift.up s
        let y := ((PresheafOfModules.sheafificationAdjunction (𝟙 A.obj)).unit.app P).app (op V) x
        (e.hom.app M).val.app (op V) y = k M U s := by
  let dir := Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism W)
  let A := ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} W).1
  let op' (U : (AsSmall.{u + 1} W.Opens)ᵒᵖ) : W.Opens := AsSmall.equiv.inverse.obj U.unop
  let L (M : D) (U : (AsSmall.{u + 1} W.Opens)ᵒᵖ) :
      ((nativeZariskiPresheafLift W).obj (m.obj M)).obj U ≃ₗ[A.obj.obj U]
        ((PresheafOfModules.restrictScalars (𝟙 A.obj)).obj (dir.obj (E.obj M)).val).obj U :=
    { toFun := fun x => k M (op' U) (show ULift.{u + 1} Γ(m.obj M, op' U) from x).down
      invFun := fun y => ULift.up ((k M (op' U)).symm y)
      left_inv := fun x => ULift.ext ((k M (op' U)).symm_apply_apply _)
      right_inv := fun y => (k M (op' U)).apply_symm_apply y
      map_add' := fun x y => by
        refine ((k M (op' U)).map_add _ _).trans ?_
        exact (etaleZariskiDirectImage_add W (E.obj M) U _ _).symm
      map_smul' := fun r x => by
        refine (hk_smul M (op' U) r.down _).trans ?_
        exact (etaleZariskiDirectImage_smul W (E.obj M) U r _).symm }
  have hL (M : D) (U : (AsSmall.{u + 1} W.Opens)ᵒᵖ)
      (x : ((nativeZariskiPresheafLift W).obj (m.obj M)).obj U) :
      (L M U).toModuleIso.hom x =
        k M (op' U) (show ULift.{u + 1} Γ(m.obj M, op' U) from x).down := rfl
  let α : m ⋙ nativeZariskiPresheafLift W ≅
      (E ⋙ dir) ⋙ SheafOfModules.forget A ⋙ PresheafOfModules.restrictScalars (𝟙 A.obj) :=
    NatIso.ofComponents (fun M => PresheafOfModules.isoMk (fun U => (L M U).toModuleIso) (by
      intro U V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      refine Eq.trans ?_ (etaleZariskiDirectImage_map W (E.obj M) i _).symm
      exact (hk_res M (AsSmall.equiv.inverse.map i.unop) _).symm)) (by
      intro M N φ
      apply PresheafOfModules.hom_ext
      intro U
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (hk_nat φ (op' U) _).symm)
  have hα (M : D) (U : (AsSmall.{u + 1} W.Opens)ᵒᵖ)
      (x : ((nativeZariskiPresheafLift W).obj (m.obj M)).obj U) :
      (α.hom.app M).app U x =
        k M (op' U) (show ULift.{u + 1} Γ(m.obj M, op' U) from x).down :=
    hL M U x
  clear_value α
  clear hL L
  let β := Functor.isoWhiskerLeft (E ⋙ dir)
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 A.obj)).counit)
  let e := Functor.isoWhiskerRight α (PresheafOfModules.sheafification (𝟙 A.obj)) ≪≫ β
  refine ⟨e, ?_⟩
  intro M U s eqv V A' P x y
  dsimp only [eqv, V, A', P, x, y]
  let V₀ : AsSmall.{u+1} W.Opens := AsSmall.equiv.functor.obj U
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 A.obj)
  let Ysh := dir.obj (E.obj M)
  have he : e.hom.app M =
      (PresheafOfModules.sheafification (𝟙 A.obj)).map (α.hom.app M) ≫ adj.counit.app Ysh := by
    dsimp only [e, β, adj, Ysh]
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
      asIso_hom, Functor.comp_obj]
  rw [he]
  exact (sheafification_counit_unit_apply (α := 𝟙 A.obj) (f := α.hom.app M)
    (X := op V₀) (x := ULift.up s)).trans (hα M (op V₀) (ULift.up s))

end HodgeAtoms.Stack

module

public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.lift_representative
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.outer_cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.module_sections

public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Realize the étale conormal model on the top open as cotangent classes.
The comparison takes the specified equation sections to their residues. -/
theorem coneSpecialization_outerSections {U P : Scheme.{0}} [IsAffine P]
    (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i]
    (M : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor)))
    (model : uliftModulePresheaf.{1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf U M) :
    let I := RingHom.ker i.appTop.hom
    let Y := (schemeStack U).toSchPseudofunctor
    let chart := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let T := (zariskiRestrictionSiteFunctor Y U chart.v chart.isEtale).obj ⊤
    let Z := (AsSmall.equiv : U.Opens ≌ AsSmall.{1} U.Opens).functor.obj (⊤ : U.Opens)
    let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism U
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
    let ρ := RingHom.quotientKerEquivOfSurjective
      (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine i).2
    let τ : (Γ(P, ⊤) ⧸ I) →+* (ringCatSheaf (structureSheafCommRing Y)).obj.obj (op T) :=
      ((toSheafify (etaleTopology Y) (structurePresheaf Y)).app (op T)).hom.comp
        ((representedGlobalSectionsEvaluation (⊤ : U.Opens).toScheme).symm.toRingHom.comp
          ((⊤ : U.Opens).ι.appTop.hom.comp ρ.toRingHom))
    let L := M.val.obj (op T)
    letI : Module (Γ(P, ⊤) ⧸ I) L := Module.compHom L τ
    ∃ e : L →ₗ[Γ(P, ⊤) ⧸ I] I.Cotangent,
      ∀ d : Γ(i.ker.sheaf, ⊤), I.cotangentToQuotientSquare
        (e ((uD.hom.app M).hom.app (op Z) (model.hom.app (op ⊤)
          (ULift.up (i.pullbackSections i.ker.sheaf ⊤ d))))) =
        Ideal.Quotient.mk (I ^ 2) (show Γ(P, ⊤) from i.ker.sheafι.app ⊤ d) := by
  intro I Y chart T Z eps uD ρ τ L
  let : Module (Γ(P, ⊤) ⧸ I) L := Module.compHom L τ
  obtain ⟨e, he, hd⟩ := coneSpecialization_outerCotangent i
  let V := schemeEtaleZariskiModulePresheaf U M
  let a : L → V.obj (op ⊤) := fun x => x
  let b : V.obj (op ⊤) → Γ(((Scheme.Modules.pullback i).obj i.ker.sheaf), ⊤) :=
    fun x => (model.inv.app (op ⊤) x).down
  refine ⟨{ toFun := fun x => e (b (a x))
            map_add' := ?_
            map_smul' := ?_ }, ?_⟩
  · intro x y
    have h : a (x + y) = a x + a y :=
      (SchemeEtaleZariski.etaleZariskiDirectImage_add U M (op Z) x y).symm
    rw [h, show b (a x + a y) = b (a x) + b (a y) by unfold b; rw [map_add]; rfl, map_add]
  · intro r x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
    have h : a (Ideal.Quotient.mk I s • x) =
        (show U.ringCatSheaf.obj.obj (op ⊤) from i.appTop s) • a x := by
      exact (SchemeEtaleZariski.etaleZariskiDirectImage_smul U M (op Z)
        (ULift.up (i.appTop s)) x).symm
    rw [h]
    have hb : b ((show U.ringCatSheaf.obj.obj (op ⊤) from i.appTop s) • a x) =
        (show Γ(U, ⊤) from i.appTop s) • b (a x) := by unfold b; rw [map_smul]; rfl
    rw [hb, he]
    rfl
  · intro d
    have h (x : V.obj (op ⊤)) : a ((uD.hom.app M).hom.app (op Z) x) = x :=
      by rfl
    change I.cotangentToQuotientSquare (e (b (a _))) = _
    rw [h]
    have ht (x) : b (model.hom.app (op ⊤) (ULift.up x)) = x := by
      change ((model.hom ≫ model.inv).app (op ⊤) (ULift.up x)).down = x
      rw [model.hom_inv_id]
      rfl
    rw [ht]
    exact hd d

end HodgeAtoms.Stack

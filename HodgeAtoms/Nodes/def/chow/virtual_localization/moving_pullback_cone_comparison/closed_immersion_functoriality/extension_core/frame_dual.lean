module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.vertical_conormal
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.affine_hom
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.etale_dual.carrier_pairing
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped MonoidalCategory Classical
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
/-- On an affine test, the coordinate functionals of a basis are
represented by dual sections for vertical evaluation. -/
theorem coneSpecialization_frameDual {X : StackInGroupoids.{0}}
    (Q : StackFiniteLocallyFreeModule X) (y : X.toSchPseudofunctor.CoGrothendieck)
    [IsAffine y.base] {ι : Type} [DecidableEq ι]
    (b : Module.Basis ι Γ(y.base, ⊤) (Q.carrier.val.obj (op y))) (i : ι) :
    ∃ θ : Γ((Q.pullback y).dual.obj, ⊤), ∀ l,
      let s := ((Scheme.Modules.pullbackId y.base).hom.app (Q.pullback y).obj).app ⊤
        ((Q.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) (b l))
      (verticalEvaluation (Q.pullback y) s).app ⊤ θ =
        if i = l then (1 : Γ(y.base, ⊤)) else 0 := by
  let V := Q.pullback y
  have : V.obj.IsLocallyFree := V.property.1
  obtain ⟨τ, ht, ha, hs, _⟩ := exists_carrier_section_hom_equiv_eval Q
  let e : ↥(Q.carrier.val.obj (op y)) ≃ₗ[Γ(y.base, ⊤)] Γ(V.obj, ⊤) :=
    { (τ y).trans V.obj.unitHomEquivTop with
      map_add' := ha y
      map_smul' := hs y }
  obtain ⟨u,hu⟩ := coneSpecialization_affineHom V.obj (𝟙_ y.base.Modules)
  let f := u.symm ((b.coord i).comp e.symm.toLinearMap)
  let g := MonoidalClosed.curry ((ρ_ V.obj).hom ≫ f) ≫ eqToHom (FiniteLocallyFreeSheaf.dual_obj V).symm
  refine ⟨V.dual.obj.unitHomEquivTop g,fun l => ?_⟩
  have he : e (b l) = ((Scheme.Modules.pullbackId y.base).hom.app V.obj).app ⊤
      ((Q.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) (b l)) := by
    change V.obj.unitHomEquivTop (τ y (b l)) = _
    rw [ht,Equiv.apply_symm_apply]
    rfl
  dsimp only
  rw [verticalEvaluation_apply,Equiv.symm_apply_apply]
  have h : (ρ_ V.obj).inv ≫ MonoidalClosed.uncurry
      (A := V.obj) (X := 𝟙_ y.base.Modules) (Y := 𝟙_ y.base.Modules) g = f := by
    change (ρ_ V.obj).inv ≫ MonoidalClosed.uncurry
      (A := V.obj) (X := 𝟙_ y.base.Modules) (Y := 𝟙_ y.base.Modules)
      (MonoidalClosed.curry ((ρ_ V.obj).hom ≫ f)) = _
    rw [MonoidalClosed.uncurry_curry,Iso.inv_hom_id_assoc]
  erw [h,← he,← hu]
  unfold f
  rw [Equiv.apply_symm_apply]
  change b.coord i (e.symm (e (b l))) = _
  rw [LinearEquiv.symm_apply_apply]
  simp [Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
end HodgeAtoms.Stack

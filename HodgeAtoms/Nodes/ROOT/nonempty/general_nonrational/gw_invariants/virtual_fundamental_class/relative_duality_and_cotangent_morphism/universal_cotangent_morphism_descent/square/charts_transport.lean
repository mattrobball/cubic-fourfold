module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.cartesian_comp_equiv

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

set_option linter.style.haveILetI false

/-- Affine nodal scheme charts transport along a fibrewise equivalence of the
source stack compatible with the morphisms: if `e : X₂ ⟶ X₁` is a fibrewise
equivalence with `e ≫ f₁ ≅ f₂`, then charts for `f₁` give charts for `f₂`. -/
theorem hasAffineNodalSchemeCharts_of_equiv {X₁ X₂ S : StackInGroupoids.{0}}
    {f₁ : StackInGroupoids.Hom X₁ S} {f₂ : StackInGroupoids.Hom X₂ S}
    (e : StackInGroupoids.Hom X₂ X₁) (he : e.IsFiberwiseEquiv)
    (α : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := X₂.toSchPseudofunctor) (G := S.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp e f₁) f₂)
    (hc : HodgeAtoms.hasAffineNodalSchemeCharts f₁) :
    HodgeAtoms.hasAffineNodalSchemeCharts f₂ := by
  classical
  have hf : ∀ a, (e.app a).toFunctor.IsEquivalence := by
    intro a
    exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).1 he a.as.unop
  let E := e.equivalenceOfIsEquivalence
  let ē : X₁.toSchPseudofunctor ⟶ X₂.toSchPseudofunctor := E.inv
  have hē : (show StackInGroupoids.Hom X₁ X₂ from ē).IsFiberwiseEquiv := by
    refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun T => ?_
    exact Bicategory.Equivalence.isEquivalence_inv_app E _
  rw [HodgeAtoms.hasAffineNodalSchemeCharts_iff] at hc ⊢
  intro T a x
  obtain ⟨U, r, haff, het, hxy, ⟨cell⟩⟩ := hc T a x
  have hUcart : IsTwoCartesian U.toCurve (schemeStackMap U.family) f₁ U.toBase :=
    ⟨U.cartesian.square, U.cartesian.apex_eq, U.cartesian.fst_heq, U.cartesian.snd_heq⟩
  have hUcart' := isTwoCartesian_swap hUcart
  let cL : (schemeStack U.curve).toSchPseudofunctor ⟶ X₁.toSchPseudofunctor := U.toCurve
  let cE : X₁.toSchPseudofunctor ⟶ X₂.toSchPseudofunctor := ē
  let eL : X₂.toSchPseudofunctor ⟶ X₁.toSchPseudofunctor := e
  let w : (𝟙 (schemeStack U.curve).toSchPseudofunctor ≫ cL) ≅ ((cL ≫ cE) ≫ eL) :=
    (Pseudofunctor.StrongTrans.leftUnitor cL) ≪≫
      (Pseudofunctor.StrongTrans.rightUnitor cL).symm ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) cL E.counit.symm) ≪≫
      (Pseudofunctor.StrongTrans.associator cL cE eL).symm
  have hapex : IsTwoCartesian (𝟙 (schemeStack U.curve).toSchPseudofunctor)
      (U.toCurve ≫ ē) U.toCurve e := by
    let sq : TwoCartesianSquare
        (U.toCurve : (schemeStack U.curve).toSchPseudofunctor ⟶ X₁.toSchPseudofunctor)
        (e : X₂.toSchPseudofunctor ⟶ X₁.toSchPseudofunctor) :=
      { isGroupoidValued_source := (schemeStack U.curve).isGroupoid
        isGroupoidValued_target := X₁.isGroupoid
        isGroupoidValued_base := X₂.isGroupoid
        apex := (schemeStack U.curve).toSchPseudofunctor
        fst := 𝟙 (schemeStack U.curve).toSchPseudofunctor
        snd := U.toCurve ≫ ē
        comm := w
        isEquivalence := fun b => by
          let Fb := ((U.toCurve : StackInGroupoids.Hom (schemeStack U.curve) X₁).app ⟨b⟩).toFunctor
          let Gb := (e.app ⟨b⟩).toFunctor
          let idU := ((𝟙 (schemeStack U.curve).toSchPseudofunctor :
              (schemeStack U.curve).toSchPseudofunctor ⟶ (schemeStack U.curve).toSchPseudofunctor).app ⟨b⟩).toFunctor
          have hU : idU = 𝟭 ↑((schemeStack U.curve).toSchPseudofunctor.obj ⟨b⟩) := by
            change ((Pseudofunctor.StrongTrans.id (schemeStack U.curve).toSchPseudofunctor).app ⟨b⟩).toFunctor = 𝟭 _
            exact Cat.Hom.id_toFunctor
          letI : Gb.IsEquivalence :=
            inferInstanceAs ((e.app ⟨b⟩).toFunctor.IsEquivalence)
          letI : (CategoricalPullback.π₁ Fb Gb).IsEquivalence :=
            CategoricalPullback.isEquivalence_π₁ Fb Gb
          have key : ∀ Ψ : ↑((schemeStack U.curve).toSchPseudofunctor.obj ⟨b⟩) ⥤
                CategoricalPullback Fb Gb,
              Ψ ⋙ CategoricalPullback.π₁ Fb Gb = idU → Ψ.IsEquivalence := by
            intro Ψ hΨ
            letI : (Ψ ⋙ CategoricalPullback.π₁ Fb Gb).IsEquivalence := by
              rw [hΨ, hU]
              infer_instance
            exact Functor.isEquivalence_of_comp_right Ψ (CategoricalPullback.π₁ Fb Gb)
          exact key _ rfl }
    exact ⟨sq, rfl, HEq.rfl, HEq.rfl⟩
  have hpaste : IsTwoCartesian
      (𝟙 (schemeStack U.curve).toSchPseudofunctor ≫ schemeStackMap U.family)
      (U.toCurve ≫ ē) U.toBase (Pseudofunctor.StrongTrans.vcomp e f₁) :=
    isTwoCartesian_paste_left
      (top' := 𝟙 (schemeStack U.curve).toSchPseudofunctor ≫ schemeStackMap U.family)
      (bottom' := Pseudofunctor.StrongTrans.vcomp e f₁) (hcart := hUcart') (hapex := hapex)
      (htop := by rfl) (hbot := by rfl)
  let eTop : (𝟙 (schemeStack U.curve).toSchPseudofunctor ≫ schemeStackMap U.family) ≅ schemeStackMap U.family :=
    Pseudofunctor.StrongTrans.leftUnitor (schemeStackMap U.family)
  have hpaste2 : IsTwoCartesian (schemeStackMap U.family) (U.toCurve ≫ ē) U.toBase f₂ :=
    isTwoCartesian_of_iso_top_bot (top := 𝟙 (schemeStack U.curve).toSchPseudofunctor ≫ schemeStackMap U.family)
      (top' := schemeStackMap U.family) (bot := Pseudofunctor.StrongTrans.vcomp e f₁) (bot' := f₂) eTop α hpaste
  obtain ⟨Q, ha, hf2, hs2⟩ := isTwoCartesian_swap hpaste2
  let U' : HodgeAtoms.NodalSchemeChart f₂ := {
    base := U.base
    baseCompact := U.baseCompact
    baseQuasiSeparated := U.baseQuasiSeparated
    curve := U.curve
    toBase := U.toBase
    toCurve := U.toCurve ≫ ē
    family := U.family
    prestable := U.prestable
    cartesian := TwoCartesianSquareAt.mk Q ha hf2 hs2 }
  exact ⟨U', r, haff, het, hxy, ⟨cell⟩⟩

end HodgeAtoms.Stack

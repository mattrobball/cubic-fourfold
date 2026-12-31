module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_open_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace Opposite
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- The section formula is pointwise bijective, hence gives an isomorphism. -/
@[blueprint "scheme_etale_zariski_beta_iso_hom_is_iso"]
theorem schemeEtaleZariskiBetaIsoHom_isIso {X S : Scheme.{u}} (f : X ⟶ S) :
    let hX : IsDeligneMumford (schemeStack X) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS : IsDeligneMumford (schemeStack S) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let fZ := zariskiLiftedRingedToposMorphism.{u,u + 1} f
    let fE := inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX
    let εX := etaleZariskiRingedToposMorphism X
    let εS := etaleZariskiRingedToposMorphism S
    let c := Classical.choose (schemeEtaleZariskiOpenPullback f)
    let e : S.Opens ≌ AsSmall.{u + 1} S.Opens := AsSmall.equiv
    let chartX := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
    let Gₓ := zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X
      chartX.v chartX.isEtale
    let O := Opens.map f.base ⋙ Gₓ
    let K := etaleTopology (schemeStack X).toSchPseudofunctor
    (b : (RingedToposMorphism.comp fZ εX).geometric.R ⟶
        (RingedToposMorphism.comp εS fE).geometric.R) →
      (∀ (F : Sheaf K (Type (u + 1))) (U : AsSmall.{u + 1} S.Opens)
        (x : F.obj.obj (op (O.obj (e.inverse.obj U)))),
        (b.app F).hom.app (op U) x =
          ObjectProperty.homMk ((c.hom.app (e.inverse.obj U)) ≫
            yonedaEquiv.symm x)) → IsIso b := by
  intro hX hS fZ fE epsX epsS c e chartX Gx O K b hb
  rw [NatTrans.isIso_iff_isIso_app]
  intro F
  rw [← ObjectProperty.isIso_hom_iff, NatTrans.isIso_iff_isIso_app]
  intro U
  rw [isIso_iff_bijective]
  have hbij : Function.Bijective (ConcreteCategory.hom ((b.app F).hom.app U)) := by
    constructor
    · intro x y hxy
      have hhomEq :
          ObjectProperty.homMk ((c.hom.app (e.inverse.obj U.unop)) ≫ yonedaEquiv.symm x) =
            ObjectProperty.homMk ((c.hom.app (e.inverse.obj U.unop)) ≫ yonedaEquiv.symm y) := by
        rw [← hb F U.unop x, ← hb F U.unop y]
        exact hxy
      let yEquiv := @CategoryTheory.yonedaEquiv
        (AlgebraicSpaceEtaleObject (schemeStack X).toSchPseudofunctor)
        (etaleSiteCategory (schemeStack X).toSchPseudofunctor)
        (O.obj (e.inverse.obj U.unop)) F.obj
      have hcancel : yEquiv.symm x = yEquiv.symm y :=
        (cancel_epi (c.hom.app (e.inverse.obj U.unop))).1
          (congrArg (fun g => g.hom) hhomEq)
      exact yEquiv.symm.injective hcancel
    · intro y
      let x := yonedaEquiv ((c.inv.app (e.inverse.obj U.unop)) ≫ y.hom)
      refine ⟨x, ?_⟩
      rw [hb F U.unop x]
      apply ObjectProperty.hom_ext
      simp [x]
  exact hbij

end HodgeAtoms.SchemeEtaleZariski

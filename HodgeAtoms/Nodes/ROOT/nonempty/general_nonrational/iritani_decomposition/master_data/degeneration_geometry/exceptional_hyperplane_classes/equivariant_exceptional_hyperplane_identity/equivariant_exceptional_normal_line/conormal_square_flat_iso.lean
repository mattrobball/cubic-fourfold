module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules
namespace HodgeAtoms
universe u

set_option backward.isDefEq.respectTransparency false in
/-- The square map on conormal sheaves is an isomorphism for flat base change. -/
@[blueprint "conormal_square_flat_iso"]
theorem conormalSquareFlatIso {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {q : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Flat q]
    (sq : IsPullback i' h q i) : IsIso (Stack.conormalSquareMap sq.w) := by
  obtain ⟨Φ, hΦ, hdef⟩ := Stack.conormalSquareMap_spec sq.w
  have hk := Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sq
  have hι : eqToHom (congrArg Scheme.IdealSheafData.sheaf hk.symm) ≫ i'.ker.sheafι =
      (i.ker.comap q).sheafι := by
    have transport : ∀ (A B : P'.IdealSheafData) (e : A = B),
        eqToHom (congrArg Scheme.IdealSheafData.sheaf e) ≫ B.sheafι = A.sheafι := by
      intro A B e
      subst B
      rw [eqToHom_refl]
      exact Category.id_comp _
    exact transport _ _ hk.symm
  have hΦeq : Φ = i.ker.pullbackSheafHom q ≫
      eqToHom (congrArg Scheme.IdealSheafData.sheaf hk.symm) := by
    apply (cancel_mono i'.ker.sheafι).mp
    calc Φ ≫ i'.ker.sheafι =
          (Scheme.Modules.pullback q).map i.ker.sheafι ≫ (pullbackObjUnitIso q).hom := hΦ
      _ = i.ker.pullbackSheafHom q ≫ (i.ker.comap q).sheafι :=
        (Scheme.IdealSheafData.pullbackSheafHom_sheafι _ _).symm
      _ = (i.ker.pullbackSheafHom q ≫
          eqToHom (congrArg Scheme.IdealSheafData.sheaf hk.symm)) ≫ i'.ker.sheafι := by
        exact (Category.assoc (i.ker.pullbackSheafHom q) _ _).trans
          (congrArg (fun k => i.ker.pullbackSheafHom q ≫ k) hι) |>.symm
  haveI : IsIso Φ := by
    rw [hΦeq]
    infer_instance
  haveI : IsIso ((Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.hom) :=
    ((Scheme.Modules.pullback h).mapIso i.conormalObjIsoPullbackKer).isIso_hom
  haveI : IsIso ((Scheme.Modules.pullback i').map Φ) :=
    ((Scheme.Modules.pullback i').mapIso (asIso Φ)).isIso_hom
  haveI : IsIso ((pullbackComp h i).hom.app i.ker.sheaf) := inferInstance
  haveI : IsIso ((pullbackCongr sq.w.symm).hom.app i.ker.sheaf) := inferInstance
  haveI : IsIso ((pullbackComp i' q).inv.app i.ker.sheaf) := inferInstance
  haveI : IsIso i'.conormalObjIsoPullbackKer.inv := i'.conormalObjIsoPullbackKer.isIso_inv
  rw [hdef]
  infer_instance

end HodgeAtoms

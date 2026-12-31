module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
public import StacksFrontier.AlgebraicGeometry.Chow.InfinityCentreBaseChange
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- The base change map on the ideal used to perturb lifts agrees with the
conormal square map under the kernel identification of the cartesian square. -/
theorem traceKernel_conormal_comparison
    {U P U' P' : Scheme.{u}} {i : U ⟶ P} {j : U' ⟶ P'} {h : U' ⟶ U}
    {r : P' ⟶ P} [IsClosedImmersion i] [IsClosedImmersion j] (sq : IsPullback j h r i) :
    let e := Stacks.Chow.ker_eq_comap_of_isPullback r sq
    let a := ((Scheme.Modules.pullbackComp h i).app i.ker.sheaf).hom ≫
      ((Scheme.Modules.pullbackCongr sq.w.symm).app i.ker.sheaf).hom ≫
      ((Scheme.Modules.pullbackComp j r).app i.ker.sheaf).inv ≫
      (Scheme.Modules.pullback j).map (i.ker.pullbackSheafHom r)
    a ≫ (Scheme.Modules.pullback j).map
        (eqToHom (congrArg Scheme.IdealSheafData.sheaf e.symm)) =
      (Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv ≫
        conormalSquareMap sq.w ≫ j.conormalObjIsoPullbackKer.hom := by
  intro e a
  obtain ⟨Φ, hΦ, hc⟩ := conormalSquareMap_spec sq.w
  have hi (I J : P'.IdealSheafData) (he : I = J) :
      eqToHom (congrArg Scheme.IdealSheafData.sheaf he) ≫ J.sheafι = I.sheafι := by
    subst J
    exact Category.id_comp _
  have hm : i.ker.pullbackSheafHom r ≫
      eqToHom (congrArg Scheme.IdealSheafData.sheaf e.symm) = Φ := by
    apply (cancel_mono j.ker.sheafι).mp
    erw [Category.assoc, hi _ _ e.symm, hΦ, Scheme.IdealSheafData.pullbackSheafHom_sheafι]
  rw [hc]
  simp only [a, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← Functor.map_comp_assoc, ← Functor.map_comp, hm,
    Iso.app_hom, Iso.app_inv]
  erw [(Scheme.Modules.pullback h).map_id, Category.id_comp]

end HodgeAtoms.Stack

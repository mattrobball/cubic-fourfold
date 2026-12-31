module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_axisConormal {U U' T T' : Scheme.{0}}
    {j : U ⟶ T} {j' : U' ⟶ T'} [AlgebraicGeometry.IsClosedImmersion j]
    [AlgebraicGeometry.IsClosedImmersion j'] {a : U' ⟶ U} {b : T' ⟶ T}
    (sq : j' ≫ b = a ≫ j) {M : U.Modules} {N : U'.Modules}
    (p : (Scheme.Modules.pullback a).obj M ⟶ N)
    (q : M ⟶ j.conormal.obj) (lam : N ⟶ j'.conormal.obj)
    (hp : p ≫ lam = (Scheme.Modules.pullback a).map q ≫ conormalSquareMap sq)
    (θ : Γ(M, ⊤)) (s : Γ(j.ker.sheaf, ⊤)) (s' : Γ(j'.ker.sheaf, ⊤))
    (hs : j'.ker.sheafι.app ⊤ s' = b.appTop (j.ker.sheafι.app ⊤ s))
    (hq : q.app ⊤ θ = -(Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
      (j.pullbackSections j.ker.sheaf ⊤ s))) :
    lam.app ⊤ (p.app ⊤ (a.pullbackSections M ⊤ θ)) =
      -(Scheme.Modules.Hom.app j'.conormalObjIsoPullbackKer.inv ⊤
        (j'.pullbackSections j'.ker.sheaf ⊤ s')) := by
  have eq := conormalSquareMap_app_class sq ⊤ ⊤ le_top s s' (by
    rw [show b.appLE ⊤ ⊤ le_top = b.app ⊤ from Scheme.Hom.appLE_eq_app b (U := ⊤)]
    exact hs) le_top
  refine (congrArg (fun g => Scheme.Modules.Hom.app g ⊤ (a.pullbackSections M ⊤ θ)) hp).trans ?_
  refine (congrArg (fun z => (conormalSquareMap sq).app ⊤ z)
    (Scheme.Hom.pullbackSections_naturality a _ ⊤ q θ)).trans ?_
  rw [hq, map_neg, map_neg]
  erw [eq, Scheme.Hom.pullbackSectionsLE_top]
  rfl
end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

set_option quotPrecheck false
local notation "pback" => Scheme.Modules.pullback

set_option backward.isDefEq.respectTransparency false in
theorem exceptionalCenter_reesQuot_proj_zero
    {Z U D X Y W : Scheme.{0}} {i : Z ⟶ X} {k : U ⟶ Y} {j : D ⟶ W}
    [IsClosedImmersion i] [IsClosedImmersion k] [IsClosedImmersion j]
    {a : Y ⟶ X} {e : U ⟶ Z} {p : D ⟶ U} {f : W ⟶ Y}
    (hx : k ≫ a = e ≫ i) (sq : IsPullback j p f k)
    (ho : j ≫ (f ≫ a) = (p ≫ e) ≫ i)
    {G : Z.Modules} {M : D.Modules} (q : i.conormal.obj ⟶ G)
    (σ : (pback e).obj G ⟶ k.conormal.obj)
    (hσ : (pback e).map q ≫ σ = Stack.conormalSquareMap hx)
    (τ : j.conormal.obj ⟶ M) (s : Z ⟶ D)
    (hs : (pback s).map (Stack.conormalSquareMap ho) = 0) :
    (pback s).map ((pback (p ≫ e)).map q ≫
      (Scheme.Modules.pullbackComp p e).inv.app G ≫
      (pback p).map σ ≫ Stack.conormalCartesianMap sq ≫ τ) = 0 := by
  have hn := (Scheme.Modules.pullbackComp p e).inv.naturality q
  dsimp only [Functor.comp_map] at hn
  rw [Stack.conormalCartesianMap_eq_conormalSquareMap sq,
    reassoc_of% hn, ← Functor.map_comp_assoc, hσ,
    reassoc_of% conormalSquareMap_pasting hx sq.w ho, Iso.inv_hom_id_app_assoc,
    Functor.map_comp, hs, zero_comp]

end HodgeAtoms

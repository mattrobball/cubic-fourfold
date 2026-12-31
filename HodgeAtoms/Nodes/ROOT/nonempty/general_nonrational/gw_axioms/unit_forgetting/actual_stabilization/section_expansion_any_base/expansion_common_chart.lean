module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf_pullback

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Flat chart comparison for pullbacks of the expansion sheaf to a
common test scheme. The test scheme itself need not be flat. -/
noncomputable def expansionSheaf_commonChart_pullbackIso {C D U Z : Scheme.{u}}
    (t : U ⟶ C) (g : U ⟶ D) [Flat t] [Flat g] (w : Z ⟶ U)
    (x : Z ⟶ C) (y : Z ⟶ D) (hx : w ≫ t = x) (hy : w ≫ g = y)
    (I J : C.IdealSheafData) (K L : D.IdealSheafData)
    [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    [K.sheaf.IsFinitePresentation] [L.sheaf.IsFinitePresentation]
    (hi : I.comap t = K.comap g) (hj : J.comap t = L.comap g) :
    (Scheme.Modules.pullback x).obj (expansionSheaf C I J) ≅
      (Scheme.Modules.pullback y).obj (expansionSheaf D K L) := by
  let M := expansionSheaf C I J
  let N := expansionSheaf D K L
  let e : (Scheme.Modules.pullback t).obj M ≅ (Scheme.Modules.pullback g).obj N :=
    expansionSheafPullbackIso t I J ≪≫ eqToIso (congrArg₂ (expansionSheaf U) hi hj) ≪≫
      (expansionSheafPullbackIso g K L).symm
  exact (Scheme.Modules.pullbackCongr hx).symm.app M ≪≫
    (Scheme.Modules.pullbackComp w t).symm.app M ≪≫
    (Scheme.Modules.pullback w).mapIso e ≪≫
    (Scheme.Modules.pullbackComp w g).app N ≪≫
    (Scheme.Modules.pullbackCongr hy).app N

end HodgeAtoms.Stack

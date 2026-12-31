module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_pullback_second
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.bundle_pullback_vanishing

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

/-- The base change of the expansion to a flat chart respects the vanishing of the tautological
quotient on the second summand. -/
theorem expansionSheaf_projectiveBundle_vanishing {X Y : Scheme.{u}} (f : Y ⟶ X) [Flat f]
    (I J : X.IdealSheafData) [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    (K L : Y.IdealSheafData) [K.sheaf.IsFinitePresentation] [L.sheaf.IsFinitePresentation]
    (hK : I.comap f = K) (hL : J.comap f = L) :
    ∃ q : projectiveBundle Y (expansionSheaf Y K L) ⟶ projectiveBundle X (expansionSheaf X I J),
      IsPullback q (projectiveBundle.projection Y (expansionSheaf Y K L))
        (projectiveBundle.projection X (expansionSheaf X I J)) f ∧
      ∀ {T : Scheme.{u}} (z : T ⟶ projectiveBundle Y (expansionSheaf Y K L)),
        (Scheme.Modules.pullback (z)).map ((Scheme.Modules.pullback
          (projectiveBundle.projection Y (expansionSheaf Y K L))).map
        (biprod.inr ≫ cokernel.π (expansionSheafMap Y K L) ≫
          eqToHom (expansionSheaf_def Y K L).symm) ≫
        projectiveBundle.universalQuotient Y (expansionSheaf Y K L)) = 0 ↔
        (Scheme.Modules.pullback (z ≫ q)).map ((Scheme.Modules.pullback
          (projectiveBundle.projection X (expansionSheaf X I J))).map
        (biprod.inr ≫ cokernel.π (expansionSheafMap X I J) ≫
          eqToHom (expansionSheaf_def X I J).symm) ≫
        projectiveBundle.universalQuotient X (expansionSheaf X I J)) = 0 := by
  subst hK hL
  obtain ⟨q, hq, h⟩ := projectiveBundle_pullback_vanishing f (expansionSheaf X I J)
    (expansionSheaf Y (I.comap f) (J.comap f)) (expansionSheafPullbackIso f I J)
  exact ⟨q, hq, fun z => h _ _ (idealDualPullbackIso f J)
    (expansionSheafPullbackIso_second f I J) z⟩

end HodgeAtoms.Stack

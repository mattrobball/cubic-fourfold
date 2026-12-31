module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf_pullback
import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

/-- The expansion on a flat chart is the base change of the original expansion. -/
theorem expansionSheaf_projectiveBundle_isPullback {X Y : Scheme.{u}} (f : Y ⟶ X) [Flat f]
    (I J : X.IdealSheafData) [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    (K L : Y.IdealSheafData) [K.sheaf.IsFinitePresentation] [L.sheaf.IsFinitePresentation]
    (hK : I.comap f = K) (hL : J.comap f = L) :
    ∃ q : projectiveBundle Y (expansionSheaf Y K L) ⟶ projectiveBundle X (expansionSheaf X I J),
      IsPullback q (projectiveBundle.projection Y (expansionSheaf Y K L))
        (projectiveBundle.projection X (expansionSheaf X I J)) f := by
  let F : QuasicoherentSheaf X := ⟨expansionSheaf X I J, inferInstance⟩
  let G : QuasicoherentSheaf Y := ⟨expansionSheaf Y K L, inferInstance⟩
  let P := (QuasicoherentSheaf.pullback f).obj F
  let e : P.obj ≅ G.obj := by
    refine (eqToIso (QuasicoherentSheaf.pullback_obj_obj f F)) ≪≫
      expansionSheafPullbackIso f I J ≪≫ eqToIso ?_
    exact congrArg₂ (expansionSheaf Y) hK hL
  let m := projectiveBundle.mapOfEpi (F := P) (G := G) e.hom
  have h : IsPullback m (projectiveBundle.projection Y G.obj)
      (projectiveBundle.projection Y P.obj) (𝟙 Y) := by
    apply IsPullback.of_horiz_isIso
    constructor
    rw [Category.comp_id]
    exact projectiveBundle.mapOfEpi_projection (F := P) (G := G) e.hom
  have sq := h.paste_horiz (projectiveBundle.isPullback f F).flip
  rw [Category.id_comp] at sq
  exact ⟨_, sq⟩

end HodgeAtoms.Stack

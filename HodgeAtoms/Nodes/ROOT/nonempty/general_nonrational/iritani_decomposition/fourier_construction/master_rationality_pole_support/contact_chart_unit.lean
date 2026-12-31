module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_chart_id

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "pt" K:max => Spec (CommRingCat.of K)
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open MarkedCurveSections
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)

theorem contact_chart_unit {n : ℕ} {Q : StackInGroupoids.{0}}
    (b : Q.toSchPseudofunctor ⟶ markedCurveStack n)
    (y : Q.toSchPseudofunctor.CoGrothendieck)
    (P : PointedPrestableFamily y.base n)
    (e : (familyOf ((M b).obj y).fiber).space.left.obj ≅ yoneda.obj P.total) :
    e.hom ≫ yoneda.map (𝟙 P.total) =
      (familyHom ((M b).map (𝟙 y)).fiber).left.hom ≫
        Limits.pullback.fst (familyOf ((M b).obj y).fiber).space.hom.hom
          (AlgSpace.ofScheme.map ((M b).map (𝟙 y)).base).hom ≫ e.hom := by
  rw [yoneda.map_id, Category.comp_id, ← Category.assoc]
  let z := (M b).obj y
  let arrow (f : z ⟶ z) := (familyHom f.fiber).left.hom ≫
    Limits.pullback.fst (familyOf z.fiber).space.hom.hom (AlgSpace.ofScheme.map f.base).hom
  have h : arrow ((M b).map (𝟙 y)) = 𝟙 _ :=
    (congrArg arrow ((M b).map_id y)).trans (contact_chart_id z)
  exact (Category.id_comp e.hom).symm.trans (congrArg (· ≫ e.hom) h.symm)

end HodgeAtoms.Stack

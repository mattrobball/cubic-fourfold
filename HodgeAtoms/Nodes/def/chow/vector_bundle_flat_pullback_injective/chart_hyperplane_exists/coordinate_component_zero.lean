module

public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists.coordinate_component

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- On each test scheme, the Cartesian coordinate component is zero exactly when
the scheme coordinate is zero on global sections. -/
theorem projectiveCompletionCoordA_app_eq_zero_iff
    {S : Scheme.{u}} (X : StackOver S) (hX : IsDeligneMumford X.X)
    {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)
    (y : (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor.CoGrothendieck) :
    (projectiveCompletionCoordA X hX E hE).val.app (op y) = 0 ↔
      (projectiveCompletionCoordAAtPoint X hX E hE y).val.app (op ⊤) = 0 := by
  let F := projectiveCompletionBundle X E
  let F_et := stackFiniteLocallyFree_toEtale F
  let hF := stackFiniteLocallyFree_biprod_unit_rank E hE
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hX F (r + 1) hF
  let x := stackProjTestPoint X hX F_et hF_et y
  let O := stackFiniteLocallyFree_unit X.X
  let c := ((Scheme.Modules.pullbackId y.base).inv.app (O.pullback x).obj).val.app (op ⊤)
  let d := (O.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))
  haveI : IsIso c := by
    let e := (SheafOfModules.evaluation y.base.ringCatSheaf (op ⊤)).mapIso
      ((Scheme.Modules.pullbackId y.base).app (O.pullback x).obj)
    change IsIso e.inv
    infer_instance
  haveI : IsIso d := by
    let e := (PresheafOfModules.evaluation _ (op (Over.mk (𝟙 x)))).mapIso (O.pullbackIso x)
    change IsIso e.inv
    infer_instance
  rw [projectiveCompletionCoordA_app X hX E hE y]
  change _ ≫ c ≫ d = 0 ↔ _ = 0
  constructor
  · intro h
    have h' : (projectiveCompletionCoordAAtPoint X hX E hE y).val.app (op ⊤) ≫ c = 0 :=
      (cancel_mono d).1 (by simpa only [Category.assoc, zero_comp] using h)
    exact (cancel_mono c).1 (by simpa only [zero_comp] using h')
  · intro h
    rw [h]
    simp only [zero_comp]

end HodgeAtoms.Stack

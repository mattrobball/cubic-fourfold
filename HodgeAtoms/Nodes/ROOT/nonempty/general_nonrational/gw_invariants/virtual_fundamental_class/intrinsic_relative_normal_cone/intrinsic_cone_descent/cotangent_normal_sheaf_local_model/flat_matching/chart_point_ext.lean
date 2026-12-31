module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.double_zariski
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_point.api
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski MonoidalCategory

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at the chosen inverse-open point has a left inverse from
the direct-image isomorphism of the change-of-topology square. -/
theorem chartPullbackPoint_injective {U P : Scheme.{u}} (i : U ⟶ P) (W : P.Opens) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let f := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let J := etaleTopology (schemeStack U).toSchPseudofunctor
    ∀ (E : Sheaf J (Type (u+1))) {x y : (f.geometric.R.obj E).obj.obj (op (OpenAt P W))},
      evaluateDirectImageSection f.geometric (exists_chartPullbackPoint i W).choose x =
      evaluateDirectImageSection f.geometric (exists_chartPullbackPoint i W).choose y → x = y := by
  intro hP hU f J E x y h
  let sq := (schemeEtaleZariskiRingedSquare i).choose.toGeometricIso.beta
  let W' := op (AsSmall.equiv.functor.obj W)
  have hp := (exists_chartPullbackPoint i W).choose_spec E
  have hv := (hp x).trans (h.trans (hp y).symm)
  have hc (v : (f.geometric.R.obj E).obj.obj (op (OpenAt P W))) :
      (sq.hom.app E).hom.app W' ((sq.inv.app E).hom.app W' v) = v :=
    congrArg (fun k => k.hom.app W' v) (sq.app E).inv_hom_id
  exact (hc x).symm.trans ((congrArg (fun v => (sq.hom.app E).hom.app W' v) hv).trans (hc y))

section
variable {C D B : Type (u + 1)} [SmallCategory C] [SmallCategory D] [SmallCategory B]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [H.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify H AddCommGrpCat.{u + 1}] [H.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
  {T : Sheaf H CommRingCat.{u + 1}}
/-- When evaluation of direct images at a chosen family of points is
injective, the tested sections need only be pulled to those points. -/
theorem chartZariski_point_ext (f : RingedToposMorphism R S)
    (I : SheafOfModules.{u+1} (ringCatSheaf R)) (ι : Type*) (X : ι → Type*)
    (O : ι → C) (z : ∀ i, X i → I.val.obj (op (O i)))
    (ht : ∀ (E : SheafOfModules.{u+1} (ringCatSheaf R)) (a b : I ⟶ E),
      (∀ i x, (a.val.app (op (O i))).hom (z i x) = (b.val.app (op (O i))).hom (z i x)) → a = b)
    (Y : ι → D) (p : ∀ i, (f.geometric.L.obj
        ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj (O i)))).obj.obj (op (Y i)))
    (hp : ∀ i (E : Sheaf K (Type (u+1))) {x y : (f.geometric.R.obj E).obj.obj (op (O i))},
      evaluateDirectImageSection f.geometric (p i) x =
      evaluateDirectImageSection f.geometric (p i) y → x = y)
    (Q : SheafOfModules.{u+1} (ringCatSheaf S))
    (a b : (modulePullback R S f).obj I ⟶ Q)
    (h : ∀ i (x : X i),
      (a.val.app (op (Y i))).hom (modulePullbackPointValue f I (p i) (z i x)) =
        (b.val.app (op (Y i))).hom (modulePullbackPointValue f I (p i) (z i x))) : a = b := by
  let A := (modulePullbackDirectImageAdjunction R S f).homEquiv I Q
  let E := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{u+1})).obj Q
  refine A.injective (ht ((moduleDirectImage f).obj Q) (A a) (A b) ?_)
  intro i x
  exact hp i E (x := ((A a).val.app (op (O i))).hom (z i x))
    (y := ((A b).val.app (op (O i))).hom (z i x))
    ((evaluateDirectImageSection_homEquiv f I Q a (p i) (z i x)).trans
      ((h i x).trans (evaluateDirectImageSection_homEquiv f I Q b (p i) (z i x)).symm))

end
end HodgeAtoms.Stack

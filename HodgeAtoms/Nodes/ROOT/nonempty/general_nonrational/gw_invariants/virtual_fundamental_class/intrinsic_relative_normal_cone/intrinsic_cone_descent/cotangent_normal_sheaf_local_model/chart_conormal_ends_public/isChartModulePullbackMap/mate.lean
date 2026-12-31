module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartModulePullbackMap

public noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The mate followed by the three site comparisons is natural in the target module. -/
theorem chartPullbackMate_postcomp {U P : Scheme.{u}} (i : U ⟶ P)
    (A : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)))
    (B : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor))) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    ∀ (m : (Sheaf.modulePullback.{u + 1} _ _ g).obj A ⟶ B)
      (B' : SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor)))
      (b : B ⟶ B'),
    let εP := etaleZariskiRingedToposMorphism P
    let εU := etaleZariskiRingedToposMorphism U
    let rZ := zariskiLiftedRingedToposMorphism.{u, u + 1} i
    let adj := Sheaf.modulePullbackDirectImageAdjunction _ _ g
    let mate := adj.homEquiv A B m
    let mate' := adj.homEquiv A B' (m ≫ b)
    let D := eqToIso (Sheaf.moduleDirectImage_comp_underlying g)
    let DU := eqToIso (Sheaf.moduleDirectImage_comp_underlying εU)
    let J := etaleTopology (schemeStack U).toSchPseudofunctor
    let I := etaleTopology (schemeStack P).toSchPseudofunctor
    let flatP := SheafOfModules.toSheaf
        (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)) ⋙
      sheafCompose I (forget AddCommGrpCat.{u + 1})
    let flatU := SheafOfModules.toSheaf
        (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor)) ⋙
      sheafCompose J (forget AddCommGrpCat.{u + 1})
    let JU := (AsSmall.equiv : U.Opens ≌ AsSmall.{u + 1} U.Opens).inverse.inducedTopology
      (Opens.grothendieckTopology U)
    let flatZU := SheafOfModules.toSheaf
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} U).1) ⋙
      sheafCompose JU (forget AddCommGrpCat.{u + 1})
    let topologySquareComparison := (schemeEtaleZariskiRingedSquare i).choose.toGeometricIso.beta
    let chain (T : SheafOfModules.{u+1}
        (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor)))
        (q : A ⟶ (Sheaf.moduleDirectImage g).obj T) :=
      εP.geometric.R.map (flatP.map q) ≫ εP.geometric.R.map (D.hom.app T) ≫
        topologySquareComparison.inv.app (flatU.obj T) ≫ rZ.geometric.R.map (DU.inv.app T)
    let fb := rZ.geometric.R.map (flatZU.map ((Sheaf.moduleDirectImage εU).map b))
    chain B mate ≫ fb = chain B' mate' := by
  intro hP hU g m B' b εP εU rZ adj mate mate' D DU J I flatP flatU JU flatZU
    topologySquareComparison chain fb
  have hmate : mate' = mate ≫ (Sheaf.moduleDirectImage g).map b :=
    adj.homEquiv_naturality_right m b
  have hstep1 :
      εP.geometric.R.map (flatP.map mate) ≫
          εP.geometric.R.map (flatP.map ((Sheaf.moduleDirectImage g).map b)) =
        εP.geometric.R.map (flatP.map mate') := by
    rw [hmate, flatP.map_comp, εP.geometric.R.map_comp]
  have hstep2 :
      εP.geometric.R.map (D.hom.app B) ≫
          εP.geometric.R.map (g.geometric.R.map (flatU.map b)) =
        εP.geometric.R.map (flatP.map ((Sheaf.moduleDirectImage g).map b)) ≫
          εP.geometric.R.map (D.hom.app B') := by
    rw [← εP.geometric.R.map_comp, ← εP.geometric.R.map_comp]
    exact (congrArg εP.geometric.R.map (D.hom.naturality b)).symm
  have hstep3 :
      topologySquareComparison.inv.app (flatU.obj B) ≫
          rZ.geometric.R.map (εU.geometric.R.map (flatU.map b)) =
        εP.geometric.R.map (g.geometric.R.map (flatU.map b)) ≫
          topologySquareComparison.inv.app (flatU.obj B') :=
    (topologySquareComparison.inv.naturality (flatU.map b)).symm
  have hstep4 :
      rZ.geometric.R.map (DU.inv.app B) ≫
          rZ.geometric.R.map (flatZU.map ((Sheaf.moduleDirectImage εU).map b)) =
        rZ.geometric.R.map (εU.geometric.R.map (flatU.map b)) ≫
          rZ.geometric.R.map (DU.inv.app B') := by
    rw [← rZ.geometric.R.map_comp, ← rZ.geometric.R.map_comp]
    exact (congrArg rZ.geometric.R.map (DU.inv.naturality b)).symm
  dsimp only [chain, fb]
  rw [Category.assoc, Category.assoc, Category.assoc, hstep4,
    ← Category.assoc (topologySquareComparison.inv.app _), hstep3,
    Category.assoc, ← Category.assoc (εP.geometric.R.map (D.hom.app B)), hstep2,
    Category.assoc, ← Category.assoc, hstep1]


end HodgeAtoms.Stack

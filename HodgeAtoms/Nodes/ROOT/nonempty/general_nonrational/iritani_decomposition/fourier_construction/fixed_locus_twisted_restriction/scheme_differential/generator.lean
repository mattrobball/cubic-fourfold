module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_differential.derivative.api
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "ε" => etaleZariskiRingedToposMorphism
local notation "S" => Spec (CommRingCat.of ℂ)
open CategoryTheory.Sheaf TopologicalSpace
local notation "ηg" g:arg => inducedEtaleRingedToposMorphism (schemeStackMap g)
  (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj _)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj _))
local notation "Zg" g:arg => zariskiLiftedRingedToposMorphism.{0,1} g
local notation "under" R:arg => (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose _ (forget AddCommGrpCat.{1}))

local notation "ringOf" g:arg => (RingedToposMorphism.ringedInverseDirectAdjunction
  (g).geometric).homEquiv _ _ (g).structureMap
/-- The direct image square sends the differential of a function to the
differential of its pullback on the inverse-image open. -/
theorem bigJFixed_d_section {X : Scheme.{0}} (g : X ⟶ X)
    (N : SheafOfModules.{1} (ringCatSheaf (SmallRing X)))
    (m : N ⟶ (moduleDirectImage (ηg g)).obj N)
    (d : (sheafCompose _ (forget CommRingCat.{1})).obj (SmallRing X) ⟶ (under (SmallRing X)).obj N)
    (hd : d ≫ (under (SmallRing X)).map m ≫
        (eqToIso (moduleDirectImage_comp_underlying (ηg g))).hom.app N =
      (sheafCompose _ (forget CommRingCat.{1})).map (ringOf (ηg g)) ≫ (ηg g).geometric.R.map d)
    (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)) :
    let W := under (SmallRing X)
    let V := op (AsSmall.equiv.functor.obj U)
    let V' := op (AsSmall.equiv.functor.obj ((Opens.map g.base).obj U))
    let β := (schemeEtaleZariskiRingedSquare g).choose.toGeometricIso.beta
    let z := (ringOf (ε X)).hom.app V (ULift.up x)
    ∀ w : ((moduleDirectImage (ε X)).obj N).val.obj V,
      w = ((ε X).geometric.R.map d).hom.app V z →
      HEq ((β.inv.app (W.obj N)).hom.app V
        (((ε X).geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying (ηg g))).hom.app N)).hom.app V
          (((ε X).geometric.R.map (W.map m)).hom.app V w)))
        (((ε X).geometric.R.map d).hom.app V' ((ringOf (ε X)).hom.app V' (ULift.up (g.app U x)))) := by
  intro W V V' β z w hw
  have h := ordinaryBaseChange_differential_section (ε X) (ηg g) m d d hd V w z hw
  have hβ := congrArg (fun f => f.hom.app V
      (((ε X).geometric.R.map ((sheafCompose _ (forget CommRingCat.{1})).map
        (ringOf (ηg g)))).hom.app V z)) (β.inv.naturality d)
  have hr := schemeEtaleZariski_ringMap_commute g U x
  dsimp only at hr
  have ht := congrArg ((((Zg g).comp (ε X)).geometric.R.map d).hom.app V) hr
  have hv := (congrArg ((β.inv.app (W.obj N)).hom.app V) h).trans (hβ.trans ht)
  refine HEq.trans ?_ ((heq_of_eq hv).trans ?_)
  · rfl
  · rfl

end HodgeAtoms

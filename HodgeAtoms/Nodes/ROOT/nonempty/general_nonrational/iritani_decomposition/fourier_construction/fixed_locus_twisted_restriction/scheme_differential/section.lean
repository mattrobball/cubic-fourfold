module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_differential.eval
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

/-- Compare evaluation in the two presentations of the direct image around
the Zariski and etale square. -/
theorem bigJFixed_section_change {X : Scheme.{0}} (g : X ⟶ X)
    (N : SheafOfModules.{1} (ringCatSheaf (SmallRing X)))
    (A : Sheaf ((AsSmall.equiv : X.Opens ≌ AsSmall.{1} X.Opens).inverse.inducedTopology (Opens.grothendieckTopology X)) (Type 1))
    (f : A ⟶ (Zg g).geometric.R.obj (((under (SmallRing X)) ⋙ (ε X).geometric.R).obj N))
    (f' : A ⟶ ((Zg g).comp (ε X)).geometric.R.obj ((under (SmallRing X)).obj N))
    (h : f = f') (U : X.Opens) (w : A.obj.obj (op (AsSmall.equiv.functor.obj U))) :
    let R := ringCatSheaf (zariskiLiftedCommRingSheaf.{0,1} X).1
    let V := op (AsSmall.equiv.functor.obj U)
    let V' := op (AsSmall.equiv.functor.obj ((Opens.map g.base).obj U))
    @HEq (↑(((SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).obj
      ((moduleDirectImage (ε X)).obj N)).obj V')) (f.hom.app V w) _ (f'.hom.app V w) := by
  subst f
  rfl

/-- On unit sections the square acts by the direct-image comparison. -/
theorem bigJFixed_square_section {X : Scheme.{0}} (g : X ⟶ X) (M : X.Modules)
    (N : SheafOfModules.{1} (ringCatSheaf (SmallRing X)))
    (t : (nativeZariskiModuleLift X).obj M ⟶ (moduleDirectImage (ε X)).obj N)
    (c : M ⟶ (Scheme.Modules.pushforward g).obj M)
    (m : N ⟶ (moduleDirectImage (ηg g)).obj N)
    (q :
    (under (zariskiLiftedCommRingSheaf.{0,1} X).1).map (((nativeZariskiModuleLift X).map c ≫ (nativeZariskiModuleLift_pushforward g).choose.hom.app M) ≫
      (moduleDirectImage (Zg g)).map t) ≫
        (eqToIso (moduleDirectImage_comp_underlying (Zg g))).hom.app ((moduleDirectImage (ε X)).obj N) ≫
        (Zg g).geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying (ε X))).hom.app N) =
      (under (zariskiLiftedCommRingSheaf.{0,1} X).1).map (t ≫ (moduleDirectImage (ε X)).map m) ≫
        (eqToIso (moduleDirectImage_comp_underlying (ε X))).hom.app ((moduleDirectImage (ηg g)).obj N) ≫
        (ε X).geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying (ηg g))).hom.app N) ≫
        (schemeEtaleZariskiRingedSquare g).choose.toGeometricIso.beta.inv.app ((under (SmallRing X)).obj N))
    (U : X.Opens) (s : M.val.obj (op U)) :
    let W := under (SmallRing X)
    let R := ringCatSheaf (zariskiLiftedCommRingSheaf.{0,1} X).1
    let J := PresheafOfModules.sheafificationAdjunction.{1} (𝟙 R.obj)
    let b := J.homEquiv ((nativeZariskiPresheafLift X).obj M) ((moduleDirectImage (ε X)).obj N) t
    let V := op (AsSmall.equiv.functor.obj U)
    let V' := op (AsSmall.equiv.functor.obj ((Opens.map g.base).obj U))
    HEq (b.app V' (ULift.up (c.app U s))) (
      ((schemeEtaleZariskiRingedSquare g).choose.toGeometricIso.beta.inv.app (W.obj N)).hom.app V
        (((ε X).geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying (ηg g))).hom.app N)).hom.app V
          (((ε X).geometric.R.map (W.map m)).hom.app V (b.app V (ULift.up s))))) := by
  have hl := bigJFixed_section_left g M N t c U s
  have hr := bigJFixed_section_right g M N t m U s
  dsimp only at hl hr ⊢
  let V := op (AsSmall.equiv.functor.obj U)
  let w := ((PresheafOfModules.sheafificationAdjunction
      (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{0,1} X).1).obj)).unit.app
        ((nativeZariskiPresheafLift X).obj M)).app V (ULift.up s)
  have hm := bigJFixed_section_change g N _ _ _ q U w
  dsimp only at hm
  with_reducible exact (heq_of_eq hl).trans (hm.trans (heq_of_eq hr))

end HodgeAtoms

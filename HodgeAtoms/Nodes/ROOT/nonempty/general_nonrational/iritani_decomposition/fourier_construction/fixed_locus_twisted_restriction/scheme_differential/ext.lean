module
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_differential.generator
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

/-- A map whose transpose transports derivatives in the square is the
cotangent map. -/
theorem bigJFixed_derivative_ext {X : Scheme.{0}} [X.Over S] (g : X ⟶ X) [g.IsOver S]
    (N : SheafOfModules.{1} (ringCatSheaf (SmallRing X)))
    (b : uliftModulePresheaf.{1} X.ringCatSheaf.obj (X.relativeDifferentials ℂ).val ≅ schemeEtaleZariskiModulePresheaf X N)
    (t : (nativeZariskiModuleLift X).obj (X.relativeDifferentials ℂ) ⟶ (moduleDirectImage (ε X)).obj N)
    (ht : ∀ (U : X.Opens) (s : (X.relativeDifferentials ℂ).val.obj (op U)),
        let R := ringCatSheaf (zariskiLiftedCommRingSheaf.{0,1} X).1
        let J := PresheafOfModules.sheafificationAdjunction.{1} (𝟙 R.obj)
        let V := op (AsSmall.equiv.functor.obj U)
        (J.homEquiv ((nativeZariskiPresheafLift X).obj (X.relativeDifferentials ℂ)) ((moduleDirectImage (ε X)).obj N) t).app V
          (ULift.up s) = b.hom.app (op U) (ULift.up s))
    (m : N ⟶ (moduleDirectImage (ηg g)).obj N)
    (d : (sheafCompose _ (forget CommRingCat.{1})).obj (SmallRing X) ⟶ (under (SmallRing X)).obj N)
    (hd : d ≫ (under (SmallRing X)).map m ≫
        (eqToIso (moduleDirectImage_comp_underlying (ηg g))).hom.app N =
      (sheafCompose _ (forget CommRingCat.{1})).map (ringOf (ηg g)) ≫ (ηg g).geometric.R.map d)
    (hb : ∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
      let V := op (AsSmall.equiv.functor.obj U)
      b.hom.app (op U) (ULift.up ((X.universalDerivation ℂ).d x)) =
        ((ε X).geometric.R.map d).hom.app V ((ringOf (ε X)).hom.app V (ULift.up x)))
    (e : (Scheme.Modules.pullback g).obj (X.relativeDifferentials ℂ) ⟶ X.relativeDifferentials ℂ) :
    let M := X.relativeDifferentials ℂ
    let c := (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ e
    
    (under (zariskiLiftedCommRingSheaf.{0,1} X).1).map (((nativeZariskiModuleLift X).map c ≫ (nativeZariskiModuleLift_pushforward g).choose.hom.app M) ≫
      (moduleDirectImage (Zg g)).map t) ≫
        (eqToIso (moduleDirectImage_comp_underlying (Zg g))).hom.app ((moduleDirectImage (ε X)).obj N) ≫
        (Zg g).geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying (ε X))).hom.app N) =
      (under (zariskiLiftedCommRingSheaf.{0,1} X).1).map (t ≫ (moduleDirectImage (ε X)).map m) ≫
        (eqToIso (moduleDirectImage_comp_underlying (ε X))).hom.app ((moduleDirectImage (ηg g)).obj N) ≫
        (ε X).geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying (ηg g))).hom.app N) ≫
        (schemeEtaleZariskiRingedSquare g).choose.toGeometricIso.beta.inv.app ((under (SmallRing X)).obj N) → e = cotangentMap ℂ g := by
  intro M c q
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).injective
  apply Scheme.relativeDifferentials_hom_ext
  intro U₀ x
  let U := U₀.unop
  let V := g ⁻¹ᵁ U
  let s := (X.universalDerivation ℂ).d (X := op U) x
  let y := (X.universalDerivation ℂ).d (X := op V) (g.app U x)
  refine Eq.trans ?_ (((Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply g
    (cotangentMap ℂ g) U s).trans (cotangentMap_app_pullbackSections_d ℂ g U x)).symm)
  have h := bigJFixed_square_section g M N t c m q U s
  dsimp only at h
  have hs := (ht U s).trans (hb U x)
  have h' := bigJFixed_d_section g N m d hd U x _ hs
  have hy := (ht V y).trans (hb V (g.app U x))
  have hd' := eq_of_heq ((h.trans h').trans (heq_of_eq hy.symm))
  have he := (ht V (c.app U s)).symm.trans (hd'.trans (ht V y))
  have hi (z : M.val.obj (op V)) :
      b.inv.app (op V) (b.hom.app (op V) (ULift.up z)) = ULift.up z :=
    congrArg (fun f => f.app (op V) (ULift.up z)) b.hom_inv_id
  exact congrArg ULift.down ((hi (c.app U s)).symm.trans
    ((congrArg (b.inv.app (op V)) he).trans (hi y)))

end HodgeAtoms

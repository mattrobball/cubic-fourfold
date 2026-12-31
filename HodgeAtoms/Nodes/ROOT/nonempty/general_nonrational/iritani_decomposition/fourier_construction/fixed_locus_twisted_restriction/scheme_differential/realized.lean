module
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_differential.ext
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.fully_faithful
import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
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

/-- Full faithfulness reduces compatibility to identifying the transported scheme map. -/
theorem bigJFixed_realized_lift {X : Scheme.{0}} (g : X ⟶ X)
    (M : X.Modules) (hM : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf M)
    (N : SheafOfModules.{1} (ringCatSheaf (SmallRing X)))
    (E : (normalChartEtaleModule X).obj M ≅ N)
    (D : (modulePullback _ _ (ηg g)).obj N ⟶ N)
    (c : (Scheme.Modules.pullback g).obj M ⟶ M)
    (hc : ∀ e : (Scheme.Modules.pullback g).obj M ⟶ M,
      (normalChartEtaleModulePullbackComparison g).hom.app M ≫
        (modulePullback _ _ (ηg g)).map E.hom ≫ D =
          (normalChartEtaleModule X).map e ≫ E.hom → e = c) :
    D ≫ E.inv = (modulePullback _ _ (ηg g)).map E.inv ≫
      (normalChartEtaleModulePullbackComparison g).inv.app M ≫
      (normalChartEtaleModule X).map c := by
  let F := normalChartEtaleModule X
  let L := modulePullback.{1} _ _ (ηg g)
  let B := normalChartEtaleModulePullbackComparison g
  have : M.IsLocallyFree := hM.1
  have : SheafOfModules.isFinitePresentation X.ringCatSheaf M := hM.2
  have hP : SheafOfModules.isFiniteLocallyFree X.ringCatSheaf
      ((Scheme.Modules.pullback g).obj M) := ⟨inferInstance, inferInstance⟩
  obtain ⟨e, he⟩ := (normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree X hP hM).2
    (B.hom.app M ≫ L.map E.hom ≫ D ≫ E.inv)
  have he' : B.hom.app M ≫ L.map E.hom ≫ D = F.map e ≫ E.hom := by
    rw [show F.map e = _ from he]
    simp only [Category.assoc, E.inv_hom_id, Category.comp_id]
  change D ≫ E.inv = L.map E.inv ≫ B.inv.app M ≫ F.map c
  rw [← hc e he', show F.map e = _ from he, Iso.inv_hom_id_app_assoc,
    ← Category.assoc, ← Functor.map_comp, E.inv_hom_id, L.map_id, Category.id_comp]

/-- Express the transpose using a chosen isomorphic Zariski model. -/
theorem bigJFixed_square_iso {X : Scheme.{0}} (g : X ⟶ X) (M : X.Modules)
    (N : SheafOfModules.{1} (ringCatSheaf (SmallRing X)))
    (E : (modulePullback _ _ (ε X)).obj ((nativeZariskiModuleLift X).obj M) ≅ N)
    (t : (nativeZariskiModuleLift X).obj M ⟶ (moduleDirectImage (ε X)).obj N)
    (hE : (modulePullbackDirectImageAdjunction _ _ (ε X)).homEquiv _ _ E.hom = t)
    (D : (modulePullback _ _ (ηg g)).obj N ⟶ N)
    (e : (Scheme.Modules.pullback g).obj M ⟶ M)
    (he : (normalChartEtaleModulePullbackComparison g).hom.app M ≫
        (modulePullback _ _ (ηg g)).map E.hom ≫ D = (normalChartEtaleModule X).map e ≫ E.hom) :
    let A := nativeZariskiModuleLift X
    let U := under (zariskiLiftedCommRingSheaf.{0,1} X).1
    let W := under (SmallRing X)
    let c := (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ e
    let m := (modulePullbackDirectImageAdjunction _ _ (ηg g)).homEquiv _ _ D
    U.map ((A.map c ≫ (nativeZariskiModuleLift_pushforward g).choose.hom.app M) ≫
      (moduleDirectImage (Zg g)).map t) ≫
        (eqToIso (moduleDirectImage_comp_underlying (Zg g))).hom.app ((moduleDirectImage (ε X)).obj N) ≫
        (Zg g).geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying (ε X))).hom.app N) =
      U.map (t ≫ (moduleDirectImage (ε X)).map m) ≫
        (eqToIso (moduleDirectImage_comp_underlying (ε X))).hom.app ((moduleDirectImage (ηg g)).obj N) ≫
        (ε X).geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying (ηg g))).hom.app N) ≫
        (schemeEtaleZariskiRingedSquare g).choose.toGeometricIso.beta.inv.app (W.obj N) := by
  have q := bigJFixed_square_transpose g M N E.hom D e he
  dsimp only at q ⊢
  rw [← hE]
  with_reducible exact q

/-- Realization recovers the given etale map once the comparison on
derivative sections and the direct-image differential equation hold. -/
theorem bigJFixed_realized_map {X : Scheme.{0}} [X.Over S] (g : X ⟶ X) [g.IsOver S]
    [Smooth (X ↘ S)]
    (N : SheafOfModules.{1} (ringCatSheaf (SmallRing X)))
    (b : uliftModulePresheaf.{1} X.ringCatSheaf.obj (X.relativeDifferentials ℂ).val ≅ schemeEtaleZariskiModulePresheaf X N)
    (t : (nativeZariskiModuleLift X).obj (X.relativeDifferentials ℂ) ⟶ (moduleDirectImage (ε X)).obj N)
    (ht : ∀ (U : X.Opens) (s : (X.relativeDifferentials ℂ).val.obj (op U)),
        let R := ringCatSheaf (zariskiLiftedCommRingSheaf.{0,1} X).1
        let J := PresheafOfModules.sheafificationAdjunction.{1} (𝟙 R.obj)
        let V := op (AsSmall.equiv.functor.obj U)
        (J.homEquiv ((nativeZariskiPresheafLift X).obj (X.relativeDifferentials ℂ)) ((moduleDirectImage (ε X)).obj N) t).app V
          (ULift.up s) = b.hom.app (op U) (ULift.up s))
    (E : (modulePullback _ _ (ε X)).obj ((nativeZariskiModuleLift X).obj (X.relativeDifferentials ℂ)) ≅ N)
    (hE : (modulePullbackDirectImageAdjunction _ _ (ε X)).homEquiv _ _ E.hom = t)
    (D : (modulePullback _ _ (ηg g)).obj N ⟶ N)
    (d : (sheafCompose _ (forget CommRingCat.{1})).obj (SmallRing X) ⟶ (under (SmallRing X)).obj N)
    (hd : d ≫ (under (SmallRing X)).map ((modulePullbackDirectImageAdjunction _ _ (ηg g)).homEquiv _ _ D) ≫
        (eqToIso (moduleDirectImage_comp_underlying (ηg g))).hom.app N =
      (sheafCompose _ (forget CommRingCat.{1})).map (ringOf (ηg g)) ≫ (ηg g).geometric.R.map d)
    (hb : ∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
      let V := op (AsSmall.equiv.functor.obj U)
      b.hom.app (op U) (ULift.up ((X.universalDerivation ℂ).d x)) =
        ((ε X).geometric.R.map d).hom.app V ((ringOf (ε X)).hom.app V (ULift.up x)))
    :
    D ≫ E.inv = (modulePullback _ _ (ηg g)).map E.inv ≫
      (normalChartEtaleModulePullbackComparison g).inv.app (X.relativeDifferentials ℂ) ≫
      (normalChartEtaleModule X).map (cotangentMap ℂ g) := by
  refine bigJFixed_realized_lift g (X.relativeDifferentials ℂ)
    (isFiniteLocallyFree_relativeDifferentials ℂ X) N E D (cotangentMap ℂ g) ?_
  intro e he
  refine bigJFixed_derivative_ext g N b t ht
    ((modulePullbackDirectImageAdjunction _ _ (ηg g)).homEquiv _ _ D) d hd hb e ?_
  exact bigJFixed_square_iso g (X.relativeDifferentials ℂ) N E t hE D e he

end HodgeAtoms

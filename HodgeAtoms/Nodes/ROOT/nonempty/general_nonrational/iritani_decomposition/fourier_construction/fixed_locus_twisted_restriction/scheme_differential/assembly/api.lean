module
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_differential.realized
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

/-- Construct a realization isomorphism compatible with the differential
from the comparison presheaf isomorphism on Zariski opens. -/
theorem bigJFixed_scheme_realization {X : Scheme.{0}} [X.Over S] (g : X ⟶ X) [g.IsOver S]
    [Smooth (X ↘ S)]
    (N : SheafOfModules.{1} (ringCatSheaf (SmallRing X)))
    (b : uliftModulePresheaf.{1} X.ringCatSheaf.obj (X.relativeDifferentials ℂ).val ≅ schemeEtaleZariskiModulePresheaf X N)
    (hq : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X)) N)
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
    ∃ E : N ≅ (normalChartEtaleModule X).obj (X.relativeDifferentials ℂ),
      D ≫ E.hom = (modulePullback _ _ (ηg g)).map E.hom ≫
        (normalChartEtaleModulePullbackComparison g).inv.app (X.relativeDifferentials ℂ) ≫
        (normalChartEtaleModule X).map (cotangentMap ℂ g) := by
  have hz := bigJFixed_zariski_iso X (X.relativeDifferentials ℂ) N b
  dsimp only at hz
  obtain ⟨t, ht⟩ := hz
  have he := bigJFixed_etale_cotangent_iso X (X.relativeDifferentials ℂ) N hq t
  dsimp only [normalChartEtaleModule, CategoryTheory.Functor.comp_obj] at he
  obtain ⟨E, hE⟩ := he
  have h := bigJFixed_realized_map g N b t.hom
  have h1 := h ht
  have h2 := h1 E
  have h3 := h2 hE
  have h4 := h3 D d hd hb
  exact ⟨E.symm, h4⟩

end HodgeAtoms

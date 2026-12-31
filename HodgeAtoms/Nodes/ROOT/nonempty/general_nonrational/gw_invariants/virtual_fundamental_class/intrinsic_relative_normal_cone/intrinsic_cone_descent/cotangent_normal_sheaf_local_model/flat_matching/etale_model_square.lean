module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartEtaleModuleComparison.api
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski MonoidalCategory

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

/-- Transpose the vertical maps of a commutative square from lifted
scheme modules through the sheafification adjunction. -/
theorem nativeZariskiAdjoint_square (P : Scheme.{u}) {M N : P.Modules} (d : M ⟶ N)
    {A B : SheafOfModules.{u+1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).1)}
    (s : (nativeZariskiModuleLift P).obj M ⟶ A) (t : (nativeZariskiModuleLift P).obj N ⟶ B)
    (f : A ⟶ B) (h : s ≫ f = (nativeZariskiModuleLift P).map d ≫ t) :
    let H := PresheafOfModules.sheafificationAdjunction.{u+1}
      (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).1).obj)
    let L := nativeZariskiPresheafLift P
    H.homEquiv (L.obj M) A s ≫
      (SheafOfModules.forget (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).1) ⋙
        PresheafOfModules.restrictScalars (𝟙 _)).map f =
      L.map d ≫ H.homEquiv (L.obj N) B t := by
  intro H L
  exact (H.homEquiv_naturality_right (X := L.obj M) s f).symm.trans
    ((congrArg (H.homEquiv (L.obj M) B) h).trans
      (H.homEquiv_naturality_left (L.map d) t))

/-- The adjoints of an intertwined pair of étale realizations form a
commutative square of lifted presheaves. -/
theorem chartEtaleAdjointMap_square (P : Scheme.{u}) {M N : P.Modules} (d : M ⟶ N)
    {A B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P))}
    (s : (normalChartEtaleModule P).obj M ⟶ A) (t : (normalChartEtaleModule P).obj N ⟶ B)
    (f : A ⟶ B) (h : s ≫ f = (normalChartEtaleModule P).map d ≫ t) :
    chartEtaleAdjointMap P M A s ≫
      (SheafOfModules.forget (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).1) ⋙
        PresheafOfModules.restrictScalars (𝟙 _)).map
          ((moduleDirectImage (etaleZariskiRingedToposMorphism P)).map f) =
      (nativeZariskiPresheafLift P).map d ≫ chartEtaleAdjointMap P N B t := by
  let ε := etaleZariskiRingedToposMorphism P
  let J := modulePullbackDirectImageAdjunction _ _ ε
  let S := nativeZariskiModuleLift P
  let u := J.homEquiv (S.obj M) A s
  let v := J.homEquiv (S.obj N) B t
  have hu : u ≫ (moduleDirectImage ε).map f = S.map d ≫ v :=
    (J.homEquiv_naturality_right (X := S.obj M) s f).symm.trans
      ((congrArg (J.homEquiv (S.obj M) B) h).trans
        (J.homEquiv_naturality_left (S.map d) t))
  rw [chartEtaleAdjointMap_def, chartEtaleAdjointMap_def]
  with_reducible_and_instances exact nativeZariskiAdjoint_square P d u v ((moduleDirectImage ε).map f) hu

end HodgeAtoms.Stack

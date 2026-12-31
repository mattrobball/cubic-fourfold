module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.mate_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.comparison.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.composite_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.models_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.smoothChartPaste
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
public noncomputable section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "ER" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "η[" i "," X "," Y "]" => inducedEtaleRingedToposMorphism
  (schemeStackMap i) (SDM X) (SDM Y)
local notation "pb[" i "," X "," Y "]" => Sheaf.modulePullback _ _ η[i,X,Y]
attribute [local instance 1100] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

private theorem smoothChart_transport {A : Type*} {B : A → Type*} {C : A → Sort*}
    (F : ∀ x, B x → C x) {x y : A} (h : x = y) (l : B x) (t : B y)
    (hu : ∀ z : B x, l = z) : HEq (F x l) (F y t) := by
  subst y
  rw [hu t]

@[blueprint "HodgeAtoms.Stack.CotangentLocal.smoothChart_cellSquare"]
theorem smoothChart_cellSquare {P P' U U' : Scheme.{u}}
    (i : U ⟶ P) (i' : U' ⟶ P') (r : U' ⟶ U) (q : P' ⟶ P)
    (sq : i' ≫ q = r ≫ i)
    (e : (schemeStackMap r ≫ schemeStackMap i :
      (schemeStack U').toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor) ≅
      schemeStackMap i' ≫ schemeStackMap q)
    (M : SheafOfModules.{u+1} (ringCatSheaf (ER P))) (G' : SheafOfModules.{u+1} (ringCatSheaf (ER U')))
    (v : (pb[r,U,U']).obj ((pb[i,P,U]).obj M) ⟶ G')
    (w : (pb[i',P',U']).obj ((pb[q,P,P']).obj M) ⟶ G')
    (hw :
    let δ := (ringedToposIsoSymm (etaleRingedToposCompositionIso (schemeStackMap i)
      (schemeStackMap r) (SDM P) (SDM U) (SDM U'))).trans
      ((etaleRingedToposTwoCellIso (SDM P) (SDM U') e).trans
        (etaleRingedToposCompositionIso (schemeStackMap q) (schemeStackMap i')
          (SDM P) (SDM P') (SDM U')))
    (modulePullbackCompIso η[q,P,P'] η[i',P',U']).inv.app M ≫
      (modulePullbackTwoIso δ).inv.app M ≫
      (modulePullbackCompIso η[i,P,U] η[r,U,U']).hom.app M ≫
      v = w) :
    HEq
      ((etalePullbackCell (X := schemeStack P) (Y := schemeStack U) (Z := schemeStack U')
        (SDM P) (SDM U) (SDM U') (schemeStackMap i) (schemeStackMap r)
        (eqToIso (schemeStackMap_comp_eq r i))).hom.app M ≫ v)
      ((etalePullbackCell (X := schemeStack P) (Y := schemeStack P') (Z := schemeStack U')
        (SDM P) (SDM P') (SDM U') (schemeStackMap q) (schemeStackMap i')
        (eqToIso (schemeStackMap_comp_eq i' q))).hom.app M ≫ w) := by
  let l : @Iso ((schemeStack U').toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor) _
      (schemeStackMap (r ≫ i)) (schemeStackMap r ≫ schemeStackMap i) :=
    eqToIso (schemeStackMap_comp_eq r i)
  have h := smoothStack_pullbackCell_square (SDM P) (SDM U) (SDM P') (SDM U')
    (schemeStackMap i) (schemeStackMap i') (schemeStackMap r) (schemeStackMap q) e
    M G' v w hw (schemeStackMap (r ≫ i)) l
  refine HEq.trans (heq_of_eq h) ?_
  exact smoothChart_transport (A := U' ⟶ P)
    (B := fun u₀ => @Iso ((schemeStack U').toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor) _
      (schemeStackMap u₀) (schemeStackMap i' ≫ schemeStackMap q))
    (fun _ z => (etalePullbackCell (X := schemeStack P) (Y := schemeStack P') (Z := schemeStack U')
      (SDM P) (SDM P') (SDM U') (schemeStackMap q) (schemeStackMap i') z).hom.app M ≫ w)
    sq.symm (l ≪≫ e) (eqToIso (schemeStackMap_comp_eq i' q))
    (fun _ => Iso.ext ((subsingleton_strongTrans_hom_schemeStack _ _).elim _ _))

end HodgeAtoms.Stack.CotangentLocal

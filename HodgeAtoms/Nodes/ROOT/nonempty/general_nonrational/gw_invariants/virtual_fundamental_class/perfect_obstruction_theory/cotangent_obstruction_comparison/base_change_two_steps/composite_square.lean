module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.mate_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.mate_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.mate

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback
attribute [local instance 1100] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local irreducible] etaleZariskiRingedToposMorphism inducedEtaleRingedToposMorphism

local notation "φ[" f "," X "," Y "]" => inducedEtaleRingedToposMorphism
  (schemeStackMap f) (SDM X) (SDM Y)
local notation "pb[" f "," X "," Y "]" => Sheaf.modulePullback _ _ φ[f,X,Y]

/-- Equality of the two pullback maps on a scheme square implies agreement
of their direct-image mates, allowing noninvertible coefficients. -/
theorem chartMateComposite_square {X Y Z B : Scheme.{u}}
    (f : Y ⟶ X) (g : Z ⟶ Y) (b : B ⟶ X) (l : Z ⟶ B)
    (sq : g ≫ f = l ≫ b)
    (P : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))
    (Q : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Y)))
    (R : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Z)))
    (S : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing B)))
    (af : (pb[f,X,Y]).obj P ⟶ Q)
    (ag : (pb[g,Y,Z]).obj Q ⟶ R)
    (ab : (pb[b,X,B]).obj P ⟶ S)
    (al : (pb[l,B,Z]).obj S ⟶ R)
    (h : HEq
      ((etalePullbackCell (X := schemeStack X) (Y := schemeStack Y) (Z := schemeStack Z)
        (SDM X) (SDM Y) (SDM Z) (schemeStackMap f) (schemeStackMap g)
        (eqToIso (schemeStackMap_comp_eq g f))).hom.app P ≫ (pb[g,Y,Z]).map af ≫ ag)
      ((etalePullbackCell (X := schemeStack X) (Y := schemeStack B) (Z := schemeStack Z)
        (SDM X) (SDM B) (SDM Z) (schemeStackMap b) (schemeStackMap l)
        (eqToIso (schemeStackMap_comp_eq l b))).hom.app P ≫ (pb[l,B,Z]).map ab ≫ al)) :
    let mf := (Sheaf.modulePullbackDirectImageAdjunction _ _ φ[f,X,Y]).homEquiv P Q af
    let mg := (Sheaf.modulePullbackDirectImageAdjunction _ _ φ[g,Y,Z]).homEquiv Q R ag
    let mb := (Sheaf.modulePullbackDirectImageAdjunction _ _ φ[b,X,B]).homEquiv P S ab
    let ml := (Sheaf.modulePullbackDirectImageAdjunction _ _ φ[l,B,Z]).homEquiv S R al
    HEq
      (mateComposite (inducedEtaleRingedToposMorphism (schemeStackMap f) (SDM X) (SDM Y))
        (inducedEtaleRingedToposMorphism (schemeStackMap g) (SDM Y) (SDM Z))
        (inducedEtaleRingedToposMorphism (schemeStackMap (g ≫ f)) (SDM X) (SDM Z))
        ((etaleRingedToposTwoCellIso (SDM X) (SDM Z) (eqToIso (schemeStackMap_comp_eq g f))).trans
          (etaleRingedToposCompositionIso (schemeStackMap f) (schemeStackMap g)
            (SDM X) (SDM Y) (SDM Z))) mf mg)
      (mateComposite (inducedEtaleRingedToposMorphism (schemeStackMap b) (SDM X) (SDM B))
        (inducedEtaleRingedToposMorphism (schemeStackMap l) (SDM B) (SDM Z))
        (inducedEtaleRingedToposMorphism (schemeStackMap (l ≫ b)) (SDM X) (SDM Z))
        ((etaleRingedToposTwoCellIso (SDM X) (SDM Z) (eqToIso (schemeStackMap_comp_eq l b))).trans
          (etaleRingedToposCompositionIso (schemeStackMap b) (schemeStackMap l)
            (SDM X) (SDM B) (SDM Z))) mb ml) := by
  intro mf mg mb ml
  have hh : ∀ (i j : Z ⟶ X) (u : (pb[i,X,Z]).obj P ⟶ R) (v : (pb[j,X,Z]).obj P ⟶ R),
      i = j → HEq u v → HEq
        ((Sheaf.modulePullbackDirectImageAdjunction _ _ φ[i,X,Z]).homEquiv P R u)
        ((Sheaf.modulePullbackDirectImageAdjunction _ _ φ[j,X,Z]).homEquiv P R v) := by
    rintro i _ u v rfl hv
    cases eq_of_heq hv
    rfl
  have hm := hh _ _ _ _ sq h
  refine HEq.trans (heq_of_eq ?_) (hm.trans (heq_of_eq ?_))
  · symm
    rw [mateComposite_def]
    apply modulePullback_homEquiv_comp
    erw [etalePullbackCell_modulePullback, Category.assoc]
  · rw [mateComposite_def]
    apply modulePullback_homEquiv_comp
    erw [etalePullbackCell_modulePullback, Category.assoc]

end HodgeAtoms.Stack

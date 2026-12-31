module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.mate_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.mate_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.mate

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.composite_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.models_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.pullback.api
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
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

@[blueprint "HodgeAtoms.Stack.chartPullbackModels_of_cells_opens"]
theorem chartPullbackModels_of_cells_opens {X Y Z B : Scheme.{u}}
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
        (eqToIso (schemeStackMap_comp_eq l b))).hom.app P ≫ (pb[l,B,Z]).map ab ≫ al))
    (N : X.Modules) (D : B.Modules) (d : (Scheme.Modules.pullback b).obj N ⟶ D)
    (rX : uliftModulePresheaf.{u+1} X.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf X P)
    (rY : uliftModulePresheaf.{u+1} Y.ringCatSheaf.obj ((Scheme.Modules.pullback f).obj N).val ≅
      schemeEtaleZariskiModulePresheaf Y Q)
    (rB : uliftModulePresheaf.{u+1} B.ringCatSheaf.obj D.val ≅ schemeEtaleZariskiModulePresheaf B S)
    (rZ : uliftModulePresheaf.{u+1} Z.ringCatSheaf.obj ((Scheme.Modules.pullback l).obj D).val ≅
      schemeEtaleZariskiModulePresheaf Z R)
    (hf : isChartModulePullbackMap f N P Q rX rY af)
    (hl : isChartModulePullbackMap l D S R rB rZ al)
    (hb : ∀ (W : X.Opens) (x : Γ(N, W)),
      rB.hom.app (op (b ⁻¹ᵁ W)) (ULift.up (d.app _ (b.pullbackSections N W x))) =
        chartMateSection b ((Sheaf.modulePullbackDirectImageAdjunction _ _ φ[b,X,B]).homEquiv P S ab)
          W (rX.hom.app (op W) (ULift.up x))) :
    let k := (Scheme.Modules.pullbackComp g f).hom.app N ≫
      (Scheme.Modules.pullbackCongr sq).hom.app N ≫
      (Scheme.Modules.pullbackComp l b).inv.app N ≫ (Scheme.Modules.pullback l).map d
    ∀ (W : Y.Opens) (x : Γ((Scheme.Modules.pullback f).obj N, W)),
      rZ.hom.app (op (g ⁻¹ᵁ W)) (ULift.up (k.app _ (g.pullbackSections _ W x))) =
        chartMateSection g ((Sheaf.modulePullbackDirectImageAdjunction _ _ φ[g,Y,Z]).homEquiv Q R ag)
          W (rY.hom.app (op W) (ULift.up x)) := by
  intro k
  have hm := chartMateComposite_square f g b l sq P Q R S af ag ab al h
  dsimp only at hm
  have h₁ := chartPullback_mate_section f N P Q rX rY af hf
  have h₂ := chartPullback_mate_section l D S R rB rZ al hl
  have hx := chartPullbackModels_square f g b l sq P Q R S _ _ _ _ hm N D d rX rY rB rZ
    (fun W z => by rw [Scheme.Hom.pullbackSections_apply]; exact h₁ W z)
    hb (fun W z => by rw [Scheme.Hom.pullbackSections_apply]; exact h₂ W z)
  exact hx

end HodgeAtoms.Stack

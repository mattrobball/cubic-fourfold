module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction.api
import TauCeti.CategoryTheory.Sites.Continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.api
import StacksFrontier.CategoryTheory.Adjunction.Mates
import HodgeAtoms.Nodes.Concepts.ringed_lax_module_direct_image.mate_add_preserved

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open TauCeti.SheafOfModules (ringCatSheaf)

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

namespace HodgeAtoms.Stack

universe w

section Helpers

variable {C D C' D' : Type w}
    [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}


set_option linter.style.haveILetI false in
/-- The mate of `ν` between the two direct-image functors on sheaves of sets,
written once. -/
private def mateOf (f : RingedToposMorphism R S) (g : RingedToposMorphism R' S')
    (c : C' ⥤ C) (d : D' ⥤ D) [c.IsContinuous J' J] [d.IsContinuous K' K]
    (ν : c.sheafPushforwardContinuous (Type w) J' J ⋙ g.geometric.L ⟶
      f.geometric.L ⋙ d.sheafPushforwardContinuous (Type w) K' K) :
    f.geometric.R ⋙ c.sheafPushforwardContinuous (Type w) J' J ⟶
      d.sheafPushforwardContinuous (Type w) K' K ⋙ g.geometric.R :=
  CategoryTheory.mateEquiv f.geometric.adj g.geometric.adj ν

set_option linter.style.haveILetI false in
/-- The component of the mate is the transpose of `ν` followed by the counit. -/
private theorem mateOf_app (f : RingedToposMorphism R S) (g : RingedToposMorphism R' S')
    (c : C' ⥤ C) (d : D' ⥤ D) [c.IsContinuous J' J] [d.IsContinuous K' K]
    (ν : c.sheafPushforwardContinuous (Type w) J' J ⋙ g.geometric.L ⟶
      f.geometric.L ⋙ d.sheafPushforwardContinuous (Type w) K' K)
    (Z : Sheaf K (Type w)) :
    (mateOf f g c d ν).app Z =
      g.geometric.adj.homEquiv ((c.sheafPushforwardContinuous (Type w) J' J).obj (f.geometric.R.obj Z))
        ((d.sheafPushforwardContinuous (Type w) K' K).obj Z)
        (ν.app (f.geometric.R.obj Z) ≫
          (d.sheafPushforwardContinuous (Type w) K' K).map (f.geometric.adj.counit.app Z)) :=
  Stacks.CategoryTheory.mateEquiv_app_eq_homEquiv f.geometric.adj g.geometric.adj ν Z

set_option linter.style.haveILetI false in
/-- Naturality of the mate of `ν`. -/
private theorem mateNatU (f : RingedToposMorphism R S) (g : RingedToposMorphism R' S')
    (c : C' ⥤ C) (d : D' ⥤ D) [c.IsContinuous J' J] [d.IsContinuous K' K]
    (ν : c.sheafPushforwardContinuous (Type w) J' J ⋙ g.geometric.L ⟶
      f.geometric.L ⋙ d.sheafPushforwardContinuous (Type w) K' K)
    {Z Z' : Sheaf K (Type w)} (φ : Z ⟶ Z') :
    (c.sheafPushforwardContinuous (Type w) J' J).map (f.geometric.R.map φ) ≫
      (mateOf f g c d ν).app Z' =
    (mateOf f g c d ν).app Z ≫
      g.geometric.R.map ((d.sheafPushforwardContinuous (Type w) K' K).map φ) := by
  have h := (mateOf f g c d ν).naturality φ
  simpa using h

set_option linter.style.haveILetI false in
/-- The mate of `ν` is monoidal: this is `NatTrans.IsMonoidal.tensor` for the mate,\nwith the two composite comparisons expanded. -/
private theorem mateMuCompatU (f : RingedToposMorphism R S) (g : RingedToposMorphism R' S')
    (c : C' ⥤ C) (d : D' ⥤ D) [c.IsContinuous J' J] [d.IsContinuous K' K]
    (ν : c.sheafPushforwardContinuous (Type w) J' J ⋙ g.geometric.L ⟶
      f.geometric.L ⋙ d.sheafPushforwardContinuous (Type w) K' K) :
    letI : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf J' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
      f.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
      g.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts f.geometric.R := inferInstance
    letI : PreservesFiniteProducts g.geometric.R := inferInstance
    letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
    letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
    letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
    letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
    letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    ∀ {A B : Sheaf K (Type w)},
      μ (c.sheafPushforwardContinuous (Type w) J' J) (f.geometric.R.obj A) (f.geometric.R.obj B) ≫
        (c.sheafPushforwardContinuous (Type w) J' J).map (μ f.geometric.R A B) ≫
        (mateOf f g c d ν).app ((A ⊗ B)) =
      ((mateOf f g c d ν).app (A) ⊗ₘ
        (mateOf f g c d ν).app (B)) ≫
        μ (d.sheafPushforwardContinuous (Type w) K' K ⋙ g.geometric.R) A B  := by
  intros
  rename_i A B
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf J' (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K' (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
    f.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
    g.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.geometric.R := inferInstance
  letI : PreservesFiniteProducts g.geometric.R := inferInstance
  letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
  letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
  letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
  letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
  letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  haveI : (mateOf f g c d ν).IsMonoidal :=
    NatTrans.IsMonoidal.of_cartesianMonoidalCategory _ _ _
  have h := NatTrans.IsMonoidal.tensor (τ := mateOf f g c d ν) A B
  simp only [Functor.Monoidal.μ_comp] at h
  rw [Functor.Monoidal.μ_comp, ← Category.assoc]
  exact h

set_option linter.style.haveILetI false in
/-- The scalar action on a pushforward of modules along a continuous functor. -/
private theorem pushforwardAct {E E' : Type w} [SmallCategory E] [SmallCategory E']
    {L : GrothendieckTopology E} {L' : GrothendieckTopology E'}
    {A' : Sheaf L' CommRingCat.{w}} {A : Sheaf L CommRingCat.{w}}
    (c : E' ⥤ E) [c.IsContinuous L' L] (a : A' ⟶ (c.sheafPushforwardContinuous CommRingCat.{w} L' L).obj A)
    (N : SheafOfModules.{w} (ringCatSheaf A)) :
    letI : @BraidedCategory (Sheaf L' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf L (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) L' L) := inferInstance
    letI : (c.sheafPushforwardContinuous (Type w) L' L).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    moduleSheafScalarAction A'
        ((SheafOfModules.pushforward ⟨Functor.whiskerRight a.hom (forget₂ CommRingCat RingCat.{w})⟩).obj N) =
      (((sheafCompose L' (forget CommRingCat.{w})).map a :
        (sheafCompose L' (forget CommRingCat.{w})).obj A' ⟶
          (c.sheafPushforwardContinuous (Type w) L' L).obj
            ((sheafCompose L (forget CommRingCat.{w})).obj A)) ⊗ₘ 𝟙 _) ≫
        μ (c.sheafPushforwardContinuous (Type w) L' L)
          ((sheafCompose L (forget CommRingCat.{w})).obj A)
          ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙
            sheafCompose L (forget AddCommGrpCat.{w})).obj N) ≫
        (c.sheafPushforwardContinuous (Type w) L' L).map (moduleSheafScalarAction A N) := by
  intros
  letI : @BraidedCategory (Sheaf L' (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf L (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) L' L) := inferInstance
  letI : (c.sheafPushforwardContinuous (Type w) L' L).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  have happ : ∀ {E : Type w} [Category.{w} E] {L : GrothendieckTopology E}
      {B : Sheaf L CommRingCat.{w}} (n : SheafOfModules.{w} (ringCatSheaf B))
      (W : Eᵒᵖ) (s : (ringCatSheaf B).obj.obj W) (x : n.val.obj W),
      (moduleSheafScalarAction B n).hom.app W (s, x) = s • x := fun n W s x => rfl
  ext V x
  obtain ⟨r, y⟩ := x
  refine Eq.trans (happ _ V r y) ?_
  change _ = ((c.sheafPushforwardContinuous (Type w) L' L).map
      (moduleSheafScalarAction A N)).hom.app V
    ((μ (c.sheafPushforwardContinuous (Type w) L' L)
      ((sheafCompose L (forget CommRingCat.{w})).obj A)
      ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙
        sheafCompose L (forget AddCommGrpCat.{w})).obj N)).hom.app V
      (((sheafCompose L' (forget CommRingCat.{w})).map a).hom.app V r, y))
  have hpair := @Prod.ext _ _ ((μ (c.sheafPushforwardContinuous (Type w) L' L)
        ((sheafCompose L (forget CommRingCat.{w})).obj A)
        ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙
          sheafCompose L (forget AddCommGrpCat.{w})).obj N)).hom.app V
      (((sheafCompose L' (forget CommRingCat.{w})).map a).hom.app V r, y))
    (((sheafCompose L' (forget CommRingCat.{w})).map a).hom.app V r, y)
    (ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
        (Functor.Monoidal.μ_fst (c.sheafPushforwardContinuous (Type w) L' L)
          ((sheafCompose L (forget CommRingCat.{w})).obj A)
          ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙
            sheafCompose L (forget AddCommGrpCat.{w})).obj N))) V)
      (((sheafCompose L' (forget CommRingCat.{w})).map a).hom.app V r, y))
    (ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
        (Functor.Monoidal.μ_snd (c.sheafPushforwardContinuous (Type w) L' L)
          ((sheafCompose L (forget CommRingCat.{w})).obj A)
          ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙
            sheafCompose L (forget AddCommGrpCat.{w})).obj N))) V)
      (((sheafCompose L' (forget CommRingCat.{w})).map a).hom.app V r, y))
  rw [hpair]
  change _ = (moduleSheafScalarAction A N).hom.app (c.op.obj V)
    (((sheafCompose L' (forget CommRingCat.{w})).map a).hom.app V r, y)
  rw [happ N (c.op.obj V) (((sheafCompose L' (forget CommRingCat.{w})).map a).hom.app V r) y] <;> rfl

set_option linter.style.haveILetI false in
/-- The scalar action on a module direct image, through the adjoint ring map. -/
private theorem directImageAct (φ : RingedToposMorphism R S)
    (N : SheafOfModules.{w} (ringCatSheaf S)) :
    letI : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : PreservesLimitsOfSize.{0, 0} φ.geometric.R :=
      φ.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts φ.geometric.R := inferInstance
    letI : φ.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts φ.geometric.R
    moduleSheafScalarAction R ((moduleDirectImage φ).obj N) =
      ((φ.geometric.adj.homEquiv _ _
          ((RingedToposMorphism.underlyingInverseImageIdentification φ.geometric).hom.app R ≫
            (sheafCompose K (forget CommRingCat.{w})).map φ.structureMap)) ⊗ₘ 𝟙 _) ≫
        (μ φ.geometric.R _ _ ≫ φ.geometric.R.map (moduleSheafScalarAction S N)) := by
  intros
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} φ.geometric.R :=
    φ.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts φ.geometric.R := inferInstance
  letI : φ.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts φ.geometric.R
  have happ : ∀ {E : Type w} [Category.{w} E] {L : GrothendieckTopology E}
      {B : Sheaf L CommRingCat.{w}} (n : SheafOfModules.{w} (ringCatSheaf B))
      (W : Eᵒᵖ) (s : (ringCatSheaf B).obj.obj W) (x : n.val.obj W),
      (moduleSheafScalarAction B n).hom.app W (s, x) = s • x := fun n W s x => rfl
  have hρeq : φ.geometric.adj.homEquiv _ _
        ((RingedToposMorphism.underlyingInverseImageIdentification φ.geometric).hom.app R ≫
          (sheafCompose K (forget CommRingCat.{w})).map φ.structureMap) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv R S
          φ.structureMap) := by
    rw [RingedToposMorphism.ringedInverseDirectAdjunction_homEquiv_forget]
    exact congrArg _ (by
      show (RingedToposMorphism.underlyingInverseImageIdentification φ.geometric).hom.app R ≫
          (sheafCompose K (forget CommRingCat.{w})).map φ.structureMap =
        (sheafCompose K (forget CommRingCat.{w})).map φ.structureMap
      rw [show (RingedToposMorphism.underlyingInverseImageIdentification φ.geometric).hom.app R =
        𝟙 _ from rfl]
      exact Category.id_comp _)
  ext W x
  obtain ⟨r, y⟩ := x
  have hρsec : (φ.geometric.adj.homEquiv _ _
        ((RingedToposMorphism.underlyingInverseImageIdentification φ.geometric).hom.app R ≫
          (sheafCompose K (forget CommRingCat.{w})).map φ.structureMap)).hom.app W r =
      (moduleDirectImageRingMap φ).hom.app W r := by
    rw [hρeq, moduleDirectImageRingMap_def]
    rfl
  change (moduleSheafScalarAction R ((moduleDirectImage φ).obj N)).hom.app W (r, y) = _
  rw [happ ((moduleDirectImage φ).obj N) W r y]
  change _ = (μ φ.geometric.R _ _ ≫ φ.geometric.R.map (moduleSheafScalarAction S N)).hom.app W
    ((φ.geometric.adj.homEquiv _ _
        ((RingedToposMorphism.underlyingInverseImageIdentification φ.geometric).hom.app R ≫
          (sheafCompose K (forget CommRingCat.{w})).map φ.structureMap)).hom.app W r, y)
  rw [hρsec, ← moduleDirectImageOverDirectImageRing_smul_app φ N W
    ((moduleDirectImageRingMap φ).hom.app W r) y, moduleDirectImageRingMap_def]
  refine Eq.trans ?_ (ModuleCat.restrictScalars.smul_def
    (RingCat.Hom.hom (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
      ((RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv R S
        φ.structureMap)).hom.app W)) r y)
  · rfl

set_option linter.style.haveILetI false in
/-- The ring compatibility of `ν`, transported to the direct-image ring maps. -/
private theorem ringEquationU (f : RingedToposMorphism R S) (g : RingedToposMorphism R' S')
    (c : C' ⥤ C) (d : D' ⥤ D) [c.IsContinuous J' J] [d.IsContinuous K' K]
    (a : R' ⟶ (c.sheafPushforwardContinuous CommRingCat.{w} J' J).obj R)
    (b : S' ⟶ (d.sheafPushforwardContinuous CommRingCat.{w} K' K).obj S)
    (ν : c.sheafPushforwardContinuous (Type w) J' J ⋙ g.geometric.L ⟶
      f.geometric.L ⋙ d.sheafPushforwardContinuous (Type w) K' K)
    (hν : g.geometric.L.map ((sheafCompose J' (forget CommRingCat.{w})).map a) ≫
      ν.app ((sheafCompose J (forget CommRingCat.{w})).obj R) ≫
      (d.sheafPushforwardContinuous (Type w) K' K).map
        ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫
          (sheafCompose K (forget CommRingCat.{w})).map f.structureMap) =
    ((RingedToposMorphism.underlyingInverseImageIdentification g.geometric).hom.app R' ≫
      (sheafCompose K' (forget CommRingCat.{w})).map g.structureMap) ≫
      (sheafCompose K' (forget CommRingCat.{w})).map b) :
    (sheafCompose J' (forget CommRingCat.{w})).map a ≫
        (c.sheafPushforwardContinuous (Type w) J' J).map
          (f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S)
            ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫
              (sheafCompose K (forget CommRingCat.{w})).map f.structureMap)) ≫
        (mateOf f g c d ν).app (((sheafCompose K (forget CommRingCat.{w})).obj S)) =
      (g.geometric.adj.homEquiv ((sheafCompose J' (forget CommRingCat.{w})).obj R') ((sheafCompose K' (forget CommRingCat.{w})).obj S')
          ((RingedToposMorphism.underlyingInverseImageIdentification g.geometric).hom.app R' ≫
            (sheafCompose K' (forget CommRingCat.{w})).map g.structureMap)) ≫
        g.geometric.R.map ((sheafCompose K' (forget CommRingCat.{w})).map b)  := by
  have key : ∀ {X : Sheaf J' (Type w)} {Y : Sheaf K' (Type w)} (t : g.geometric.L.obj X ⟶ Y),
      g.geometric.L.map (g.geometric.adj.homEquiv X Y t) ≫ g.geometric.adj.counit.app Y = t := by
    intro X Y t
    have h := (g.geometric.adj.homEquiv X Y).symm_apply_apply t
    rw [Adjunction.homEquiv_counit g.geometric.adj X Y ((g.geometric.adj.homEquiv X Y) t)] at h
    exact h
  have keyf : f.geometric.L.map (f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S)
        ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫
          (sheafCompose K (forget CommRingCat.{w})).map f.structureMap)) ≫
      f.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫
        (sheafCompose K (forget CommRingCat.{w})).map f.structureMap := by
    have h := (f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R)
      ((sheafCompose K (forget CommRingCat.{w})).obj S)).symm_apply_apply
      ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫
        (sheafCompose K (forget CommRingCat.{w})).map f.structureMap)
    rw [Adjunction.homEquiv_counit] at h
    exact h
  have hνρ := ν.naturality (f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap))
  simp only [Functor.comp_map] at hνρ
  have hinner : g.geometric.L.map ((c.sheafPushforwardContinuous (Type w) J' J).map (f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap))) ≫
        (ν.app (f.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj S)) ≫
          (d.sheafPushforwardContinuous (Type w) K' K).map
            (f.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj S))) =
      ν.app ((sheafCompose J (forget CommRingCat.{w})).obj R) ≫
        (d.sheafPushforwardContinuous (Type w) K' K).map ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap) := by
    rw [← Category.assoc, hνρ, Category.assoc, ← Functor.map_comp, keyf] <;> rfl
  have hL : (g.geometric.adj.homEquiv _ _).symm
        (((sheafCompose J' (forget CommRingCat.{w})).map a) ≫
          (c.sheafPushforwardContinuous (Type w) J' J).map
            (f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap)) ≫
          (mateOf f g c d ν).app (((sheafCompose K (forget CommRingCat.{w})).obj S))) =
      ((RingedToposMorphism.underlyingInverseImageIdentification g.geometric).hom.app R' ≫ (sheafCompose K' (forget CommRingCat.{w})).map g.structureMap) ≫
        ((sheafCompose K' (forget CommRingCat.{w})).map b) := by
    erw [Adjunction.homEquiv_counit, mateOf_app, Functor.map_comp, Functor.map_comp]
    erw [Category.assoc]
    have hkey : (g.geometric.L.map (g.geometric.adj.homEquiv ((c.sheafPushforwardContinuous (Type w) J' J).obj (f.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj S))) ((d.sheafPushforwardContinuous (Type w) K' K).obj ((sheafCompose K (forget CommRingCat.{w})).obj S)) (ν.app (f.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj S)) ≫ (d.sheafPushforwardContinuous (Type w) K' K).map (f.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj S))))) ≫ (g.geometric.adj.counit.app ((d.sheafPushforwardContinuous (Type w) K' K).obj ((sheafCompose K (forget CommRingCat.{w})).obj S))) =
        (ν.app (f.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj S)) ≫ (d.sheafPushforwardContinuous (Type w) K' K).map (f.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj S))) :=
      key (ν.app (f.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj S)) ≫ (d.sheafPushforwardContinuous (Type w) K' K).map (f.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj S)))
    exact (congrArg (fun s => (g.geometric.L.map ((sheafCompose J' (forget CommRingCat.{w})).map a)) ≫ ((g.geometric.L.map ((c.sheafPushforwardContinuous (Type w) J' J).map (f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap)))) ≫ s)) hkey).trans (by erw [hinner, hν])
  have hR : (g.geometric.adj.homEquiv ((sheafCompose J' (forget CommRingCat.{w})).obj R')
        ((d.sheafPushforwardContinuous (Type w) K' K).obj ((sheafCompose K (forget CommRingCat.{w})).obj S))).symm
        ((g.geometric.adj.homEquiv ((sheafCompose J' (forget CommRingCat.{w})).obj R') ((sheafCompose K' (forget CommRingCat.{w})).obj S')
            ((RingedToposMorphism.underlyingInverseImageIdentification g.geometric).hom.app R' ≫ (sheafCompose K' (forget CommRingCat.{w})).map g.structureMap)) ≫
          g.geometric.R.map ((sheafCompose K' (forget CommRingCat.{w})).map b)) =
      ((RingedToposMorphism.underlyingInverseImageIdentification g.geometric).hom.app R' ≫ (sheafCompose K' (forget CommRingCat.{w})).map g.structureMap) ≫
        ((sheafCompose K' (forget CommRingCat.{w})).map b) := by
    erw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
      g.geometric.adj.counit_naturality, ← Category.assoc, key] <;> rfl
  apply (g.geometric.adj.homEquiv _ _).symm.injective
  erw [hL, hR]

set_option linter.style.haveILetI false in
/-- The transported addition on the direct image agrees with the module addition. -/
private theorem directImageAddAction (f : RingedToposMorphism R S) (g : RingedToposMorphism R' S')
    (c : C' ⥤ C) (d : D' ⥤ D) [c.IsContinuous J' J] [d.IsContinuous K' K]
    (a : R' ⟶ (c.sheafPushforwardContinuous CommRingCat.{w} J' J).obj R)
    (b : S' ⟶ (d.sheafPushforwardContinuous CommRingCat.{w} K' K).obj S)
    (ν : c.sheafPushforwardContinuous (Type w) J' J ⋙ g.geometric.L ⟶
      f.geometric.L ⋙ d.sheafPushforwardContinuous (Type w) K' K)
    (M : SheafOfModules.{w} (ringCatSheaf S)) :
  letI : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf J' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
      f.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
      g.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.geometric.R := inferInstance
  letI : PreservesFiniteProducts g.geometric.R := inferInstance
  letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
  letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
  letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
  letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
  letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
  letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
  letI : AddGrpObj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M) :=
      moduleSheafAdditiveObject S M
  letI : AddGrpObj ((f.geometric.R ⋙ c.sheafPushforwardContinuous (Type w) J' J).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) :=
      (f.geometric.R ⋙ c.sheafPushforwardContinuous (Type w) J' J).addGrpObjObj
  letI : AddGrpObj ((d.sheafPushforwardContinuous (Type w) K' K ⋙ g.geometric.R).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) :=
      (d.sheafPushforwardContinuous (Type w) K' K ⋙ g.geometric.R).addGrpObjObj
    ∀ (V : C'ᵒᵖ) (x y : ((SheafOfModules.pushforward (⟨Functor.whiskerRight a.hom (forget₂ CommRingCat RingCat.{w})⟩ : ringCatSheaf R' ⟶ (c.sheafPushforwardContinuous RingCat.{w} J' J).obj (ringCatSheaf R))).obj ((moduleDirectImage f).obj M)).val.obj V),
      (AddMonObj.add (X := (f.geometric.R ⋙ c.sheafPushforwardContinuous (Type w) J' J).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))).hom.app V (x, y) = x + y := by
  intros
  rename_i V x y
  letI : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf J' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
      f.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
      g.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.geometric.R := inferInstance
  letI : PreservesFiniteProducts g.geometric.R := inferInstance
  letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
  letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
  letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
  letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
  letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
  letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
  letI : AddGrpObj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M) := moduleSheafAdditiveObject S M

  change (μ (c.sheafPushforwardContinuous (Type w) J' J) (f.geometric.R.obj (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) (f.geometric.R.obj (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫
          (c.sheafPushforwardContinuous (Type w) J' J).map (μ f.geometric.R (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫
          (c.sheafPushforwardContinuous (Type w) J' J).map (f.geometric.R.map (AddMonObj.add (X := ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))))).hom.app V (x, y) = x + y
  change ((c.sheafPushforwardContinuous (Type w) J' J).map (f.geometric.R.map (AddMonObj.add (X := ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))))).hom.app V
        (((c.sheafPushforwardContinuous (Type w) J' J).map (μ f.geometric.R (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)))).hom.app V
          ((μ (c.sheafPushforwardContinuous (Type w) J' J) (f.geometric.R.obj (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) (f.geometric.R.obj (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)))).hom.app V (x, y))) = x + y
  have hpairC := @Prod.ext _ _ ((μ (c.sheafPushforwardContinuous (Type w) J' J)
            (f.geometric.R.obj (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) (f.geometric.R.obj (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)))).hom.app V (x, y)) (x, y)
        (ConcreteCategory.congr_hom (CC := fun X => X)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
            (Functor.Monoidal.μ_fst (c.sheafPushforwardContinuous (Type w) J' J) (f.geometric.R.obj (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) (f.geometric.R.obj (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))))) V) (x, y))
        (ConcreteCategory.congr_hom (CC := fun X => X)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
            (Functor.Monoidal.μ_snd (c.sheafPushforwardContinuous (Type w) J' J) (f.geometric.R.obj (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) (f.geometric.R.obj (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))))) V) (x, y))
  rw [hpairC]
  change (μ f.geometric.R (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ≫ f.geometric.R.map (AddMonObj.add (X := ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)))).hom.app (c.op.obj V) (x, y) = x + y
  rfl

set_option linter.style.haveILetI false in
/-- The transported addition on the second direct image agrees with the module addition. -/
private theorem directImageAddAction₂ (f : RingedToposMorphism R S) (g : RingedToposMorphism R' S')
    (c : C' ⥤ C) (d : D' ⥤ D) [c.IsContinuous J' J] [d.IsContinuous K' K]
    (a : R' ⟶ (c.sheafPushforwardContinuous CommRingCat.{w} J' J).obj R)
    (b : S' ⟶ (d.sheafPushforwardContinuous CommRingCat.{w} K' K).obj S)
    (ν : c.sheafPushforwardContinuous (Type w) J' J ⋙ g.geometric.L ⟶
      f.geometric.L ⋙ d.sheafPushforwardContinuous (Type w) K' K)
    (M : SheafOfModules.{w} (ringCatSheaf S)) :
    letI : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf J' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
      f.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
      g.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts f.geometric.R := inferInstance
    letI : PreservesFiniteProducts g.geometric.R := inferInstance
    letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
    letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
    letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
    letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
    letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    letI : AddGrpObj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M) := moduleSheafAdditiveObject S M
    letI : AddGrpObj ((f.geometric.R ⋙ c.sheafPushforwardContinuous (Type w) J' J).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) := (f.geometric.R ⋙ c.sheafPushforwardContinuous (Type w) J' J).addGrpObjObj
    letI : AddGrpObj ((d.sheafPushforwardContinuous (Type w) K' K ⋙ g.geometric.R).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) := (d.sheafPushforwardContinuous (Type w) K' K ⋙ g.geometric.R).addGrpObjObj
    ∀ (V : C'ᵒᵖ) (x y : ((moduleDirectImage g).obj ((SheafOfModules.pushforward (⟨Functor.whiskerRight b.hom (forget₂ CommRingCat RingCat.{w})⟩ : ringCatSheaf S' ⟶ (d.sheafPushforwardContinuous RingCat.{w} K' K).obj (ringCatSheaf S))).obj M)).val.obj V),
      (AddMonObj.add (X := (d.sheafPushforwardContinuous (Type w) K' K ⋙ g.geometric.R).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))).hom.app V (x, y) = x + y := by
  intros
  rename_i V x y
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf J' (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K' (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
    f.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
    g.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.geometric.R := inferInstance
  letI : PreservesFiniteProducts g.geometric.R := inferInstance
  letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
  letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
  letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
  letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
  letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : AddGrpObj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M) := moduleSheafAdditiveObject S M
  rw [moduleDirectImage_add_app g ((SheafOfModules.pushforward (⟨Functor.whiskerRight b.hom (forget₂ CommRingCat RingCat.{w})⟩ : ringCatSheaf S' ⟶ (d.sheafPushforwardContinuous RingCat.{w} K' K).obj (ringCatSheaf S))).obj M) V inferInstance]
  letI : ∀ W : D'ᵒᵖ, Add ((((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))).obj.obj W) := fun W => inferInstanceAs (Add ↑(((SheafOfModules.pushforward (⟨Functor.whiskerRight b.hom (forget₂ CommRingCat RingCat.{w})⟩ : ringCatSheaf S' ⟶ (d.sheafPushforwardContinuous RingCat.{w} K' K).obj (ringCatSheaf S))).obj M).val.obj W))
  have hadd : (moduleSheafAdditiveObject S' ((SheafOfModules.pushforward (⟨Functor.whiskerRight b.hom (forget₂ CommRingCat RingCat.{w})⟩ : ringCatSheaf S' ⟶ (d.sheafPushforwardContinuous RingCat.{w} K' K).obj (ringCatSheaf S))).obj M)).toAddMonObj.add =
      μ (d.sheafPushforwardContinuous (Type w) K' K) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M) ≫ (d.sheafPushforwardContinuous (Type w) K' K).map (AddMonObj.add (X := ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) := by
    ext W p
    exact (show ((moduleSheafAdditiveObject S' ((SheafOfModules.pushforward (⟨Functor.whiskerRight b.hom (forget₂ CommRingCat RingCat.{w})⟩ : ringCatSheaf S' ⟶ (d.sheafPushforwardContinuous RingCat.{w} K' K).obj (ringCatSheaf S))).obj M)).toAddMonObj.add).hom.app W p =
        @Add.add ((((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))).obj.obj W) (inferInstanceAs (Add ↑(((SheafOfModules.pushforward (⟨Functor.whiskerRight b.hom (forget₂ CommRingCat RingCat.{w})⟩ : ringCatSheaf S' ⟶ (d.sheafPushforwardContinuous RingCat.{w} K' K).obj (ringCatSheaf S))).obj M).val.obj W))) ((fst ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))).hom.app W ((μ (d.sheafPushforwardContinuous (Type w) K' K) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)).hom.app W p)) ((snd ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))).hom.app W ((μ (d.sheafPushforwardContinuous (Type w) K' K) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)).hom.app W p)) from by
          rw [show ((fst ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))).hom.app W) ((μ (d.sheafPushforwardContinuous (Type w) K' K) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)).hom.app W p) = ((fst ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))).hom.app W) p from
              ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_fst (d.sheafPushforwardContinuous (Type w) K' K) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) W) p,
            show ((snd ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))).hom.app W) ((μ (d.sheafPushforwardContinuous (Type w) K' K) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)).hom.app W p) = ((snd ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))).hom.app W) p from
              ConcreteCategory.congr_hom (CC := fun X => X) (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_snd (d.sheafPushforwardContinuous (Type w) K' K) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) W) p]; rfl).trans rfl
  letI : AddGrpObj (((d.sheafPushforwardContinuous (Type w) K' K) ⋙ g.geometric.R).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) := ((d.sheafPushforwardContinuous (Type w) K' K) ⋙ g.geometric.R).addGrpObjObj
  have hμcomp2 : μ ((d.sheafPushforwardContinuous (Type w) K' K) ⋙ g.geometric.R) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M) =
      μ g.geometric.R ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ≫ g.geometric.R.map (μ (d.sheafPushforwardContinuous (Type w) K' K) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) := by
    simp only [Functor.Monoidal.μ_comp]
  have hmor : (AddMonObj.add (X := ((d.sheafPushforwardContinuous (Type w) K' K) ⋙ g.geometric.R).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) =
      (μ g.geometric.R ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ≫ g.geometric.R.map ((moduleSheafAdditiveObject S' ((SheafOfModules.pushforward (⟨Functor.whiskerRight b.hom (forget₂ CommRingCat RingCat.{w})⟩ : ringCatSheaf S' ⟶ (d.sheafPushforwardContinuous RingCat.{w} K' K).obj (ringCatSheaf S))).obj M)).toAddMonObj.add)) := by
    change μ ((d.sheafPushforwardContinuous (Type w) K' K) ⋙ g.geometric.R) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M) ≫ ((d.sheafPushforwardContinuous (Type w) K' K) ⋙ g.geometric.R).map (AddMonObj.add (X := ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) =
      μ g.geometric.R ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ≫ g.geometric.R.map ((moduleSheafAdditiveObject S' ((SheafOfModules.pushforward (⟨Functor.whiskerRight b.hom (forget₂ CommRingCat RingCat.{w})⟩ : ringCatSheaf S' ⟶ (d.sheafPushforwardContinuous RingCat.{w} K' K).obj (ringCatSheaf S))).obj M)).toAddMonObj.add)
    rw [hμcomp2, Category.assoc,
      show ((d.sheafPushforwardContinuous (Type w) K' K) ⋙ g.geometric.R).map (AddMonObj.add (X := ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) = g.geometric.R.map ((d.sheafPushforwardContinuous (Type w) K' K).map (AddMonObj.add (X := ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)))) from rfl,
      ← Functor.map_comp, ← hadd] <;> congr 1 <;> rfl
  exact congrArg (fun s => s.hom.app V (x, y)) hmor

set_option linter.style.haveILetI false in
/-- The mate of `ν` preserves addition. -/
private theorem mateAddU (f : RingedToposMorphism R S) (g : RingedToposMorphism R' S')
    (c : C' ⥤ C) (d : D' ⥤ D) [c.IsContinuous J' J] [d.IsContinuous K' K]
    (a : R' ⟶ (c.sheafPushforwardContinuous CommRingCat.{w} J' J).obj R)
    (b : S' ⟶ (d.sheafPushforwardContinuous CommRingCat.{w} K' K).obj S)
    (ν : c.sheafPushforwardContinuous (Type w) J' J ⋙ g.geometric.L ⟶
      f.geometric.L ⋙ d.sheafPushforwardContinuous (Type w) K' K)
    (M : SheafOfModules.{w} (ringCatSheaf S)) :
    letI : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf J' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
      f.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
      g.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts f.geometric.R := inferInstance
    letI : PreservesFiniteProducts g.geometric.R := inferInstance
    letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
    letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
    letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
    letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
    letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    ∀ (V : C'ᵒᵖ) (x y : ((SheafOfModules.pushforward (⟨Functor.whiskerRight a.hom (forget₂ CommRingCat RingCat.{w})⟩ : ringCatSheaf R' ⟶ (c.sheafPushforwardContinuous RingCat.{w} J' J).obj (ringCatSheaf R))).obj ((moduleDirectImage f).obj M)).val.obj V),
      ((mateOf f g c d ν).app (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))).hom.app V (x + y) =
      (@AddMonObj.add _ _ _ _ (moduleSheafAdditiveObject R' ((moduleDirectImage g).obj ((SheafOfModules.pushforward (⟨Functor.whiskerRight b.hom (forget₂ CommRingCat RingCat.{w})⟩ : ringCatSheaf S' ⟶ (d.sheafPushforwardContinuous RingCat.{w} K' K).obj (ringCatSheaf S))).obj M))).toAddMonObj).hom.app V
        (((mateOf f g c d ν).app (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))).hom.app V x, ((mateOf f g c d ν).app (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))).hom.app V y)  := by
  intros
  rename_i V x y
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf J' (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K' (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
    f.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
    g.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.geometric.R := inferInstance
  letI : PreservesFiniteProducts g.geometric.R := inferInstance
  letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
  letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
  letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
  letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
  letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : AddGrpObj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M) := moduleSheafAdditiveObject S M
  haveI : (mateOf f g c d ν).IsMonoidal :=
    NatTrans.IsMonoidal.of_cartesianMonoidalCategory _ _ _
  have key := mateAddPreserved (mateOf f g c d ν) (X := ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))
  have keyV := ConcreteCategory.congr_hom (CC := fun X => X)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom key) V) (x, y)
  refine Eq.trans (congrArg (fun t => ((mateOf f g c d ν).app ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)).hom.app V t)
    (directImageAddAction f g c d a b ν M V x y).symm) ?_
  refine Eq.trans keyV ?_
  refine Eq.trans (directImageAddAction₂ f g c d a b ν M V _ _) ?_
  exact (moduleSheafAdditiveObject_add_hom_app_pair (A := R')
    (M := ((moduleDirectImage g).obj ((SheafOfModules.pushforward (⟨Functor.whiskerRight b.hom (forget₂ CommRingCat RingCat.{w})⟩ : ringCatSheaf S' ⟶ (d.sheafPushforwardContinuous RingCat.{w} K' K).obj (ringCatSheaf S))).obj M))) V _ _).symm

set_option linter.style.haveILetI false in
/-- First half of the scalar compatibility diagram. -/
private theorem mateStepOne (f : RingedToposMorphism R S) (g : RingedToposMorphism R' S')
    (c : C' ⥤ C) (d : D' ⥤ D) [c.IsContinuous J' J] [d.IsContinuous K' K]
    (a : R' ⟶ (c.sheafPushforwardContinuous CommRingCat.{w} J' J).obj R)
    (b : S' ⟶ (d.sheafPushforwardContinuous CommRingCat.{w} K' K).obj S)
    (ν : c.sheafPushforwardContinuous (Type w) J' J ⋙ g.geometric.L ⟶
      f.geometric.L ⋙ d.sheafPushforwardContinuous (Type w) K' K)
    (M : SheafOfModules.{w} (ringCatSheaf S)) :
    letI : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf J' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
      f.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
      g.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts f.geometric.R := inferInstance
    letI : PreservesFiniteProducts g.geometric.R := inferInstance
    letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
    letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
    letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
    letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
    letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    (𝟙 _ ⊗ₘ ((mateOf f g c d ν).app (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)))) ≫ moduleSheafScalarAction R' ((moduleDirectImage g).obj ((SheafOfModules.pushforward (⟨Functor.whiskerRight b.hom (forget₂ CommRingCat RingCat.{w})⟩ : ringCatSheaf S' ⟶ (d.sheafPushforwardContinuous RingCat.{w} K' K).obj (ringCatSheaf S))).obj M)) =
      (((g.geometric.adj.homEquiv ((sheafCompose J' (forget CommRingCat.{w})).obj R')
            ((sheafCompose K' (forget CommRingCat.{w})).obj S')
            ((RingedToposMorphism.underlyingInverseImageIdentification g.geometric).hom.app R' ≫
              (sheafCompose K' (forget CommRingCat.{w})).map g.structureMap)) ≫ g.geometric.R.map ((sheafCompose K' (forget CommRingCat.{w})).map b)) ⊗ₘ ((mateOf f g c d ν).app (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)))) ≫
          μ g.geometric.R ((d.sheafPushforwardContinuous (Type w) K' K).obj ((sheafCompose K (forget CommRingCat.{w})).obj S)) ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ≫
          g.geometric.R.map (μ (d.sheafPushforwardContinuous (Type w) K' K) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ≫
          g.geometric.R.map ((d.sheafPushforwardContinuous (Type w) K' K).map (moduleSheafScalarAction S M)) := by
  intros
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf J' (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K' (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
    f.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
    g.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.geometric.R := inferInstance
  letI : PreservesFiniteProducts g.geometric.R := inferInstance
  letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
  letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
  letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
  letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
  letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  have hactg : ∀ M : SheafOfModules.{w} (ringCatSheaf S),
      moduleSheafScalarAction R'
          ((moduleDirectImage g).obj ((SheafOfModules.pushforward (⟨Functor.whiskerRight b.hom (forget₂ CommRingCat RingCat.{w})⟩ : ringCatSheaf S' ⟶ (d.sheafPushforwardContinuous RingCat.{w} K' K).obj (ringCatSheaf S))).obj M)) =
        (((g.geometric.adj.homEquiv ((sheafCompose J' (forget CommRingCat.{w})).obj R')
            ((sheafCompose K' (forget CommRingCat.{w})).obj S')
            ((RingedToposMorphism.underlyingInverseImageIdentification g.geometric).hom.app R' ≫
              (sheafCompose K' (forget CommRingCat.{w})).map g.structureMap))) ⊗ₘ 𝟙 _) ≫
          (μ g.geometric.R _ _ ≫ g.geometric.R.map
            (moduleSheafScalarAction S' ((SheafOfModules.pushforward (⟨Functor.whiskerRight b.hom (forget₂ CommRingCat RingCat.{w})⟩ : ringCatSheaf S' ⟶ (d.sheafPushforwardContinuous RingCat.{w} K' K).obj (ringCatSheaf S))).obj M))) :=
    fun M => directImageAct g _
  have hactpush : ∀ M : SheafOfModules.{w} (ringCatSheaf S),
      moduleSheafScalarAction S' ((SheafOfModules.pushforward (⟨Functor.whiskerRight b.hom (forget₂ CommRingCat RingCat.{w})⟩ : ringCatSheaf S' ⟶ (d.sheafPushforwardContinuous RingCat.{w} K' K).obj (ringCatSheaf S))).obj M) =
        (((sheafCompose K' (forget CommRingCat.{w})).map b :
          (sheafCompose K' (forget CommRingCat.{w})).obj S' ⟶
            (d.sheafPushforwardContinuous (Type w) K' K).obj
              ((sheafCompose K (forget CommRingCat.{w})).obj S)) ⊗ₘ 𝟙 _) ≫
          μ (d.sheafPushforwardContinuous (Type w) K' K)
            ((sheafCompose K (forget CommRingCat.{w})).obj S)
            ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M) ≫
          (d.sheafPushforwardContinuous (Type w) K' K).map (moduleSheafScalarAction S M) :=
    fun M => pushforwardAct d b M
  rw [hactg M, hactpush M]
  erw [Functor.map_comp, Functor.map_comp]
  conv_lhs => arg 2; arg 2; rw [← Category.assoc]
  have hnat : μ g.geometric.R ((sheafCompose K' (forget CommRingCat.{w})).obj S') ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ≫
      g.geometric.R.map (((sheafCompose K' (forget CommRingCat.{w})).map b :
          (sheafCompose K' (forget CommRingCat.{w})).obj S' ⟶
            (d.sheafPushforwardContinuous (Type w) K' K).obj
              ((sheafCompose K (forget CommRingCat.{w})).obj S)) ⊗ₘ 𝟙 _) =
    (g.geometric.R.map ((sheafCompose K' (forget CommRingCat.{w})).map b :
          (sheafCompose K' (forget CommRingCat.{w})).obj S' ⟶
            (d.sheafPushforwardContinuous (Type w) K' K).obj
              ((sheafCompose K (forget CommRingCat.{w})).obj S)) ⊗ₘ
      g.geometric.R.map (𝟙 _)) ≫
      μ g.geometric.R ((d.sheafPushforwardContinuous (Type w) K' K).obj ((sheafCompose K (forget CommRingCat.{w})).obj S)) ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) :=
    (μ_natural (F := g.geometric.R) ((sheafCompose K' (forget CommRingCat.{w})).map b :
          (sheafCompose K' (forget CommRingCat.{w})).obj S' ⟶
            (d.sheafPushforwardContinuous (Type w) K' K).obj
              ((sheafCompose K (forget CommRingCat.{w})).obj S)) (𝟙 _)).symm
  have htens : (((𝟙 _ ⊗ₘ ((mateOf f g c d ν).app ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫
        ((g.geometric.adj.homEquiv ((sheafCompose J' (forget CommRingCat.{w})).obj R') ((sheafCompose K' (forget CommRingCat.{w})).obj S') ((RingedToposMorphism.underlyingInverseImageIdentification g.geometric).hom.app R' ≫ (sheafCompose K' (forget CommRingCat.{w})).map g.structureMap)) ⊗ₘ 𝟙 _)) ≫
      ((g.geometric.R.map ((sheafCompose K' (forget CommRingCat.{w})).map b : (sheafCompose K' (forget CommRingCat.{w})).obj S' ⟶ (d.sheafPushforwardContinuous (Type w) K' K).obj ((sheafCompose K (forget CommRingCat.{w})).obj S))) ⊗ₘ
        g.geometric.R.map (𝟙 _))) =
    (((g.geometric.adj.homEquiv ((sheafCompose J' (forget CommRingCat.{w})).obj R') ((sheafCompose K' (forget CommRingCat.{w})).obj S') ((RingedToposMorphism.underlyingInverseImageIdentification g.geometric).hom.app R' ≫ (sheafCompose K' (forget CommRingCat.{w})).map g.structureMap)) ≫ g.geometric.R.map ((sheafCompose K' (forget CommRingCat.{w})).map b)) ⊗ₘ
      ((mateOf f g c d ν).app ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) := by
    erw [tensorHom_comp_tensorHom]
    erw [tensorHom_comp_tensorHom]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, Category.comp_id] <;> rfl
  erw [hnat, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (μ g.geometric.R ((d.sheafPushforwardContinuous (Type w) K' K).obj ((sheafCompose K (forget CommRingCat.{w})).obj S)) ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ≫ g.geometric.R.map (μ (d.sheafPushforwardContinuous (Type w) K' K) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ≫ g.geometric.R.map ((d.sheafPushforwardContinuous (Type w) K' K).map (moduleSheafScalarAction S M)))) htens

set_option linter.style.haveILetI false in
/-- First half of the second scalar-compatibility diagram: the tensor factor and
the composite comparison. -/
private theorem mateStepThreeA (f : RingedToposMorphism R S) (g : RingedToposMorphism R' S')
    (c : C' ⥤ C) (d : D' ⥤ D) [c.IsContinuous J' J] [d.IsContinuous K' K]
    (a : R' ⟶ (c.sheafPushforwardContinuous CommRingCat.{w} J' J).obj R)
    (b : S' ⟶ (d.sheafPushforwardContinuous CommRingCat.{w} K' K).obj S)
    (ν : c.sheafPushforwardContinuous (Type w) J' J ⋙ g.geometric.L ⟶
      f.geometric.L ⋙ d.sheafPushforwardContinuous (Type w) K' K)
    (M : SheafOfModules.{w} (ringCatSheaf S)) :
    letI : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf J' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
      f.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
      g.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts f.geometric.R := inferInstance
    letI : PreservesFiniteProducts g.geometric.R := inferInstance
    letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
    letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
    letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
    letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
    letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    ((((sheafCompose J' (forget CommRingCat.{w})).map a) ≫ ((c.sheafPushforwardContinuous (Type w) J' J).map (f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap))) ≫ ((mateOf f g c d ν).app ((sheafCompose K (forget CommRingCat.{w})).obj S))) ⊗ₘ ((mateOf f g c d ν).app ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ (μ g.geometric.R ((d.sheafPushforwardContinuous (Type w) K' K).obj ((sheafCompose K (forget CommRingCat.{w})).obj S)) ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ g.geometric.R.map (μ (d.sheafPushforwardContinuous (Type w) K' K) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ≫ g.geometric.R.map ((d.sheafPushforwardContinuous (Type w) K' K).map (moduleSheafScalarAction S M)) =
      (((sheafCompose J' (forget CommRingCat.{w})).map a) ⊗ₘ 𝟙 _) ≫ ((((c.sheafPushforwardContinuous (Type w) J' J).map (f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap))) ⊗ₘ (c.sheafPushforwardContinuous (Type w) J' J).map (𝟙 (f.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)))) ≫ ((((mateOf f g c d ν).app ((sheafCompose K (forget CommRingCat.{w})).obj S)) ⊗ₘ ((mateOf f g c d ν).app ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ (μ ((d.sheafPushforwardContinuous (Type w) K' K) ⋙ g.geometric.R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ≫ (((d.sheafPushforwardContinuous (Type w) K' K) ⋙ g.geometric.R).map (moduleSheafScalarAction S M)))) := by
  intros
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf J' (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K' (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
    f.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
    g.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.geometric.R := inferInstance
  letI : PreservesFiniteProducts g.geometric.R := inferInstance
  letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
  letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
  letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
  letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
  letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  have hμcomp : μ ((d.sheafPushforwardContinuous (Type w) K' K) ⋙ g.geometric.R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M) =
      μ g.geometric.R ((d.sheafPushforwardContinuous (Type w) K' K).obj ((sheafCompose K (forget CommRingCat.{w})).obj S)) ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ≫ g.geometric.R.map (μ (d.sheafPushforwardContinuous (Type w) K' K) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) := by
    simp only [Functor.Monoidal.μ_comp]
  have htens3 : ((((sheafCompose J' (forget CommRingCat.{w})).map a) ⊗ₘ 𝟙 _) ≫ ((((c.sheafPushforwardContinuous (Type w) J' J).map (f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap))) ⊗ₘ (c.sheafPushforwardContinuous (Type w) J' J).map (𝟙 (f.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)))) ≫ (((mateOf f g c d ν).app ((sheafCompose K (forget CommRingCat.{w})).obj S)) ⊗ₘ ((mateOf f g c d ν).app ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))))) =
      ((((sheafCompose J' (forget CommRingCat.{w})).map a) ≫ ((c.sheafPushforwardContinuous (Type w) J' J).map (f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap))) ≫ ((mateOf f g c d ν).app ((sheafCompose K (forget CommRingCat.{w})).obj S))) ⊗ₘ ((mateOf f g c d ν).app ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) := by
    erw [tensorHom_comp_tensorHom]
    erw [tensorHom_comp_tensorHom]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp] <;> rfl
  erw [← htens3]
  conv_lhs => arg 2; rw [← Category.assoc]
  erw [← hμcomp] <;> rfl

set_option linter.style.haveILetI false in
set_option linter.style.haveILetI false in
set_option profiler true in
/-- Middle part of the scalar-compatibility diagram, first quarter: monoidality
of the mate at the tensor factor. -/
private theorem mateStepThreeB1a1 (f : RingedToposMorphism R S) (g : RingedToposMorphism R' S')
    (c : C' ⥤ C) (d : D' ⥤ D) [c.IsContinuous J' J] [d.IsContinuous K' K]
    (a : R' ⟶ (c.sheafPushforwardContinuous CommRingCat.{w} J' J).obj R)
    (b : S' ⟶ (d.sheafPushforwardContinuous CommRingCat.{w} K' K).obj S)
    (ν : c.sheafPushforwardContinuous (Type w) J' J ⋙ g.geometric.L ⟶
      f.geometric.L ⋙ d.sheafPushforwardContinuous (Type w) K' K)
    (M : SheafOfModules.{w} (ringCatSheaf S)) :
    letI : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf J' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
      f.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
      g.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts f.geometric.R := inferInstance
    letI : PreservesFiniteProducts g.geometric.R := inferInstance
    letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
    letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
    letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
    letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
    letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    (((sheafCompose J' (forget CommRingCat.{w})).map a) ⊗ₘ 𝟙 _) ≫ ((((c.sheafPushforwardContinuous (Type w) J' J).map (f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap))) ⊗ₘ (c.sheafPushforwardContinuous (Type w) J' J).map (𝟙 (f.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)))) ≫ ((((mateOf f g c d ν).app ((sheafCompose K (forget CommRingCat.{w})).obj S)) ⊗ₘ ((mateOf f g c d ν).app ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ (μ ((d.sheafPushforwardContinuous (Type w) K' K) ⋙ g.geometric.R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ≫ (((d.sheafPushforwardContinuous (Type w) K' K) ⋙ g.geometric.R).map (moduleSheafScalarAction S M)))) =
      (((sheafCompose J' (forget CommRingCat.{w})).map a) ⊗ₘ 𝟙 _) ≫ ((((c.sheafPushforwardContinuous (Type w) J' J).map (f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap))) ⊗ₘ (c.sheafPushforwardContinuous (Type w) J' J).map (𝟙 (f.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)))) ≫ (((μ (c.sheafPushforwardContinuous (Type w) J' J) (f.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj S)) (f.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ ((c.sheafPushforwardContinuous (Type w) J' J).map (μ f.geometric.R ((sheafCompose K (forget CommRingCat.{w})).obj S) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ ((mateOf f g c d ν).app (((sheafCompose K (forget CommRingCat.{w})).obj S) ⊗ ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)))) ≫ (((d.sheafPushforwardContinuous (Type w) K' K) ⋙ g.geometric.R).map (moduleSheafScalarAction S M)))) := by
  intros
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf J' (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K' (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
    f.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
    g.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.geometric.R := inferInstance
  letI : PreservesFiniteProducts g.geometric.R := inferInstance
  letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
  letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
  letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
  letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
  letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  have hμcompat : ∀ {A B : Sheaf K (Type w)},
      μ (c.sheafPushforwardContinuous (Type w) J' J) (f.geometric.R.obj A) (f.geometric.R.obj B) ≫
        (c.sheafPushforwardContinuous (Type w) J' J).map (μ f.geometric.R A B) ≫
        (mateOf f g c d ν).app ((A ⊗ B)) =
      ((mateOf f g c d ν).app (A) ⊗ₘ
        (mateOf f g c d ν).app (B)) ≫
        μ ((d.sheafPushforwardContinuous (Type w) K' K) ⋙ g.geometric.R) A B :=
    mateMuCompatU f g c d ν
  conv_lhs => arg 2; arg 2; rw [← Category.assoc, ← hμcompat]

set_option linter.style.haveILetI false in
/-- Middle part of the scalar-compatibility diagram, second quarter:
associativity at the tensor factor. -/
private theorem mateStepThreeB1a2 (f : RingedToposMorphism R S) (g : RingedToposMorphism R' S')
    (c : C' ⥤ C) (d : D' ⥤ D) [c.IsContinuous J' J] [d.IsContinuous K' K]
    (a : R' ⟶ (c.sheafPushforwardContinuous CommRingCat.{w} J' J).obj R)
    (b : S' ⟶ (d.sheafPushforwardContinuous CommRingCat.{w} K' K).obj S)
    (ν : c.sheafPushforwardContinuous (Type w) J' J ⋙ g.geometric.L ⟶
      f.geometric.L ⋙ d.sheafPushforwardContinuous (Type w) K' K)
    (M : SheafOfModules.{w} (ringCatSheaf S)) :
    letI : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf J' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
      f.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
      g.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts f.geometric.R := inferInstance
    letI : PreservesFiniteProducts g.geometric.R := inferInstance
    letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
    letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
    letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
    letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
    letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    (((sheafCompose J' (forget CommRingCat.{w})).map a) ⊗ₘ 𝟙 _) ≫ ((((c.sheafPushforwardContinuous (Type w) J' J).map (f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap))) ⊗ₘ (c.sheafPushforwardContinuous (Type w) J' J).map (𝟙 (f.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)))) ≫ (((μ (c.sheafPushforwardContinuous (Type w) J' J) (f.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj S)) (f.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ ((c.sheafPushforwardContinuous (Type w) J' J).map (μ f.geometric.R ((sheafCompose K (forget CommRingCat.{w})).obj S) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ ((mateOf f g c d ν).app (((sheafCompose K (forget CommRingCat.{w})).obj S) ⊗ ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)))) ≫ (((d.sheafPushforwardContinuous (Type w) K' K) ⋙ g.geometric.R).map (moduleSheafScalarAction S M)))) =
      (((sheafCompose J' (forget CommRingCat.{w})).map a) ⊗ₘ 𝟙 _) ≫ (((((c.sheafPushforwardContinuous (Type w) J' J).map (f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap))) ⊗ₘ (c.sheafPushforwardContinuous (Type w) J' J).map (𝟙 (f.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)))) ≫ (μ (c.sheafPushforwardContinuous (Type w) J' J) (f.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj S)) (f.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)))) ≫ (((c.sheafPushforwardContinuous (Type w) J' J).map (μ f.geometric.R ((sheafCompose K (forget CommRingCat.{w})).obj S) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ (((mateOf f g c d ν).app (((sheafCompose K (forget CommRingCat.{w})).obj S) ⊗ ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ (((d.sheafPushforwardContinuous (Type w) K' K) ⋙ g.geometric.R).map (moduleSheafScalarAction S M))))) := by
  intros
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf J' (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K' (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
    f.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
    g.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.geometric.R := inferInstance
  letI : PreservesFiniteProducts g.geometric.R := inferInstance
  letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
  letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
  letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
  letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
  letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  exact congrArg (fun s => (((sheafCompose J' (forget CommRingCat.{w})).map a) ⊗ₘ 𝟙 _) ≫ s) (Category.assoc (((c.sheafPushforwardContinuous (Type w) J' J).map (f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap))) ⊗ₘ (c.sheafPushforwardContinuous (Type w) J' J).map (𝟙 (f.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)))) (μ (c.sheafPushforwardContinuous (Type w) J' J) (f.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj S)) (f.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) (((c.sheafPushforwardContinuous (Type w) J' J).map (μ f.geometric.R ((sheafCompose K (forget CommRingCat.{w})).obj S) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ (((mateOf f g c d ν).app (((sheafCompose K (forget CommRingCat.{w})).obj S) ⊗ ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ (((d.sheafPushforwardContinuous (Type w) K' K) ⋙ g.geometric.R).map (moduleSheafScalarAction S M))))).symm

/-- Middle part of the scalar-compatibility diagram, second half: naturality at
the tensor factor. -/
private theorem mateStepThreeB1b (f : RingedToposMorphism R S) (g : RingedToposMorphism R' S')
    (c : C' ⥤ C) (d : D' ⥤ D) [c.IsContinuous J' J] [d.IsContinuous K' K]
    (a : R' ⟶ (c.sheafPushforwardContinuous CommRingCat.{w} J' J).obj R)
    (b : S' ⟶ (d.sheafPushforwardContinuous CommRingCat.{w} K' K).obj S)
    (ν : c.sheafPushforwardContinuous (Type w) J' J ⋙ g.geometric.L ⟶
      f.geometric.L ⋙ d.sheafPushforwardContinuous (Type w) K' K)
    (M : SheafOfModules.{w} (ringCatSheaf S)) :
    letI : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf J' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
      f.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
      g.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts f.geometric.R := inferInstance
    letI : PreservesFiniteProducts g.geometric.R := inferInstance
    letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
    letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
    letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
    letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
    letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    (((sheafCompose J' (forget CommRingCat.{w})).map a) ⊗ₘ 𝟙 _) ≫ (((((c.sheafPushforwardContinuous (Type w) J' J).map (f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap))) ⊗ₘ (c.sheafPushforwardContinuous (Type w) J' J).map (𝟙 (f.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)))) ≫ (μ (c.sheafPushforwardContinuous (Type w) J' J) (f.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj S)) (f.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)))) ≫ (((c.sheafPushforwardContinuous (Type w) J' J).map (μ f.geometric.R ((sheafCompose K (forget CommRingCat.{w})).obj S) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ (((mateOf f g c d ν).app (((sheafCompose K (forget CommRingCat.{w})).obj S) ⊗ ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ (((d.sheafPushforwardContinuous (Type w) K' K) ⋙ g.geometric.R).map (moduleSheafScalarAction S M))))) =
      (((sheafCompose J' (forget CommRingCat.{w})).map a) ⊗ₘ 𝟙 _) ≫ (((μ (c.sheafPushforwardContinuous (Type w) J' J) ((sheafCompose J (forget CommRingCat.{w})).obj R) (f.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ (c.sheafPushforwardContinuous (Type w) J' J).map ((f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap)) ⊗ₘ 𝟙 _)) ≫ (((c.sheafPushforwardContinuous (Type w) J' J).map (μ f.geometric.R ((sheafCompose K (forget CommRingCat.{w})).obj S) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ (((mateOf f g c d ν).app (((sheafCompose K (forget CommRingCat.{w})).obj S) ⊗ ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ (((d.sheafPushforwardContinuous (Type w) K' K) ⋙ g.geometric.R).map (moduleSheafScalarAction S M))))) := by
  intros
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf J' (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K' (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
    f.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
    g.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.geometric.R := inferInstance
  letI : PreservesFiniteProducts g.geometric.R := inferInstance
  letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
  letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
  letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
  letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
  letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  have hnatC : μ (c.sheafPushforwardContinuous (Type w) J' J)
        ((sheafCompose J (forget CommRingCat.{w})).obj R)
        (f.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ≫
      (c.sheafPushforwardContinuous (Type w) J' J).map ((f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap)) ⊗ₘ 𝟙 _) =
    (((c.sheafPushforwardContinuous (Type w) J' J).map (f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap))) ⊗ₘ
      (c.sheafPushforwardContinuous (Type w) J' J).map (𝟙 _)) ≫
      μ (c.sheafPushforwardContinuous (Type w) J' J)
        (f.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj S))
        (f.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) :=
    (μ_natural (F := (c.sheafPushforwardContinuous (Type w) J' J)) (f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap)) (𝟙 (f.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)))).symm
  exact @congrArg _ _ _ _ (fun s => (((sheafCompose J' (forget CommRingCat.{w})).map a) ⊗ₘ 𝟙 _) ≫ (s ≫ (((c.sheafPushforwardContinuous (Type w) J' J).map (μ f.geometric.R ((sheafCompose K (forget CommRingCat.{w})).obj S) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ (((mateOf f g c d ν).app (((sheafCompose K (forget CommRingCat.{w})).obj S) ⊗ ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ (((d.sheafPushforwardContinuous (Type w) K' K) ⋙ g.geometric.R).map (moduleSheafScalarAction S M)))))) hnatC.symm

set_option linter.style.haveILetI false in
/-- Last part of the scalar-compatibility diagram: the direct-image action. -/
private theorem mateStepThreeB2 (f : RingedToposMorphism R S) (g : RingedToposMorphism R' S')
    (c : C' ⥤ C) (d : D' ⥤ D) [c.IsContinuous J' J] [d.IsContinuous K' K]
    (a : R' ⟶ (c.sheafPushforwardContinuous CommRingCat.{w} J' J).obj R)
    (b : S' ⟶ (d.sheafPushforwardContinuous CommRingCat.{w} K' K).obj S)
    (ν : c.sheafPushforwardContinuous (Type w) J' J ⋙ g.geometric.L ⟶
      f.geometric.L ⋙ d.sheafPushforwardContinuous (Type w) K' K)
    (M : SheafOfModules.{w} (ringCatSheaf S)) :
    letI : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf J' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
      f.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
      g.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts f.geometric.R := inferInstance
    letI : PreservesFiniteProducts g.geometric.R := inferInstance
    letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
    letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
    letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
    letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
    letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    (((sheafCompose J' (forget CommRingCat.{w})).map a) ⊗ₘ 𝟙 _) ≫ (((μ (c.sheafPushforwardContinuous (Type w) J' J) ((sheafCompose J (forget CommRingCat.{w})).obj R) (f.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ (c.sheafPushforwardContinuous (Type w) J' J).map ((f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap)) ⊗ₘ 𝟙 _)) ≫ (((c.sheafPushforwardContinuous (Type w) J' J).map (μ f.geometric.R ((sheafCompose K (forget CommRingCat.{w})).obj S) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ (((mateOf f g c d ν).app (((sheafCompose K (forget CommRingCat.{w})).obj S) ⊗ ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ (((d.sheafPushforwardContinuous (Type w) K' K) ⋙ g.geometric.R).map (moduleSheafScalarAction S M))))) =
      (moduleSheafScalarAction R' ((SheafOfModules.pushforward (⟨Functor.whiskerRight a.hom (forget₂ CommRingCat RingCat.{w})⟩ : ringCatSheaf R' ⟶ (c.sheafPushforwardContinuous RingCat.{w} J' J).obj (ringCatSheaf R))).obj ((moduleDirectImage f).obj M))) ≫ ((mateOf f g c d ν).app ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) := by
  intros
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf J' (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K' (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
    f.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
    g.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.geometric.R := inferInstance
  letI : PreservesFiniteProducts g.geometric.R := inferInstance
  letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
  letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
  letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
  letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
  letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  have hactf : ∀ M : SheafOfModules.{w} (ringCatSheaf S),
      moduleSheafScalarAction R ((moduleDirectImage f).obj M) =
        (((f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S)
            ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫
              (sheafCompose K (forget CommRingCat.{w})).map f.structureMap))) ⊗ₘ 𝟙 _) ≫
          (μ f.geometric.R _ _ ≫ f.geometric.R.map (moduleSheafScalarAction S M)) :=
    fun M => directImageAct f M
  have hactL : ∀ M : SheafOfModules.{w} (ringCatSheaf S),
      moduleSheafScalarAction R'
          ((SheafOfModules.pushforward (⟨Functor.whiskerRight a.hom (forget₂ CommRingCat RingCat.{w})⟩ : ringCatSheaf R' ⟶ (c.sheafPushforwardContinuous RingCat.{w} J' J).obj (ringCatSheaf R))).obj ((moduleDirectImage f).obj M)) =
        (((sheafCompose J' (forget CommRingCat.{w})).map a :
          (sheafCompose J' (forget CommRingCat.{w})).obj R' ⟶
            (c.sheafPushforwardContinuous (Type w) J' J).obj
              ((sheafCompose J (forget CommRingCat.{w})).obj R)) ⊗ₘ 𝟙 _) ≫
          μ (c.sheafPushforwardContinuous (Type w) J' J)
            ((sheafCompose J (forget CommRingCat.{w})).obj R)
            (f.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ≫
          (c.sheafPushforwardContinuous (Type w) J' J).map
            (moduleSheafScalarAction R ((moduleDirectImage f).obj M)) :=
    fun M => pushforwardAct c a _
  have hu_nat : ∀ {Z Z' : Sheaf K (Type w)} (φ : Z ⟶ Z'),
      (c.sheafPushforwardContinuous (Type w) J' J).map (f.geometric.R.map φ) ≫
        (mateOf f g c d ν).app (Z') =
      (mateOf f g c d ν).app (Z) ≫
        g.geometric.R.map ((d.sheafPushforwardContinuous (Type w) K' K).map φ) :=
    fun φ => mateNatU f g c d ν φ
  have hsplit : (c.sheafPushforwardContinuous (Type w) J' J).map
        (((f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap)) ⊗ₘ 𝟙 _) ≫
          ((μ f.geometric.R ((sheafCompose K (forget CommRingCat.{w})).obj S) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ≫
            f.geometric.R.map (moduleSheafScalarAction S M))) =
      (c.sheafPushforwardContinuous (Type w) J' J).map
        ((f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap)) ⊗ₘ 𝟙 _) ≫
        (c.sheafPushforwardContinuous (Type w) J' J).map (μ f.geometric.R ((sheafCompose K (forget CommRingCat.{w})).obj S) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ≫
        (c.sheafPushforwardContinuous (Type w) J' J).map (f.geometric.R.map (moduleSheafScalarAction S M)) := by
    rw [Functor.map_comp, Functor.map_comp]
  have hstep : ((c.sheafPushforwardContinuous (Type w) J' J).map ((f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap)) ⊗ₘ 𝟙 _) ≫ (((c.sheafPushforwardContinuous (Type w) J' J).map (μ f.geometric.R ((sheafCompose K (forget CommRingCat.{w})).obj S) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ (((mateOf f g c d ν).app (((sheafCompose K (forget CommRingCat.{w})).obj S) ⊗ ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ (((d.sheafPushforwardContinuous (Type w) K' K) ⋙ g.geometric.R).map (moduleSheafScalarAction S M))))) = (((c.sheafPushforwardContinuous (Type w) J' J).map (((f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap)) ⊗ₘ 𝟙 _) ≫ ((μ f.geometric.R ((sheafCompose K (forget CommRingCat.{w})).obj S) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ≫ f.geometric.R.map (moduleSheafScalarAction S M)))) ≫ ((mateOf f g c d ν).app ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) :=
    (congrArg (fun s => (c.sheafPushforwardContinuous (Type w) J' J).map ((f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫ (sheafCompose K (forget CommRingCat.{w})).map f.structureMap)) ⊗ₘ 𝟙 _) ≫ (((c.sheafPushforwardContinuous (Type w) J' J).map (μ f.geometric.R ((sheafCompose K (forget CommRingCat.{w})).obj S) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ≫ s)) (hu_nat (moduleSheafScalarAction S M)).symm).trans (congrArg (· ≫ ((mateOf f g c d ν).app ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) hsplit.symm)
  erw [Category.assoc]
  erw [hstep, ← hactf]
  exact (congrArg (· ≫ ((mateOf f g c d ν).app ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) ((hactL M))).symm

set_option linter.style.haveILetI false in
/-- Second half of the scalar compatibility diagram. -/
private theorem mateStepThree (f : RingedToposMorphism R S) (g : RingedToposMorphism R' S')
    (c : C' ⥤ C) (d : D' ⥤ D) [c.IsContinuous J' J] [d.IsContinuous K' K]
    (a : R' ⟶ (c.sheafPushforwardContinuous CommRingCat.{w} J' J).obj R)
    (b : S' ⟶ (d.sheafPushforwardContinuous CommRingCat.{w} K' K).obj S)
    (ν : c.sheafPushforwardContinuous (Type w) J' J ⋙ g.geometric.L ⟶
      f.geometric.L ⋙ d.sheafPushforwardContinuous (Type w) K' K)
    (M : SheafOfModules.{w} (ringCatSheaf S)) :
    letI : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf J' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
      f.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
      g.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts f.geometric.R := inferInstance
    letI : PreservesFiniteProducts g.geometric.R := inferInstance
    letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
    letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
    letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
    letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
    letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    ((((sheafCompose J' (forget CommRingCat.{w})).map a :
          (sheafCompose J' (forget CommRingCat.{w})).obj R' ⟶
            (c.sheafPushforwardContinuous (Type w) J' J).obj
              ((sheafCompose J (forget CommRingCat.{w})).obj R)) ≫ (c.sheafPushforwardContinuous (Type w) J' J).map (f.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R) ((sheafCompose K (forget CommRingCat.{w})).obj S)
            ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫
              (sheafCompose K (forget CommRingCat.{w})).map f.structureMap)) ≫ ((mateOf f g c d ν).app (((sheafCompose K (forget CommRingCat.{w})).obj S)))) ⊗ₘ ((mateOf f g c d ν).app (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)))) ≫
          μ g.geometric.R ((d.sheafPushforwardContinuous (Type w) K' K).obj ((sheafCompose K (forget CommRingCat.{w})).obj S)) ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ≫
          g.geometric.R.map (μ (d.sheafPushforwardContinuous (Type w) K' K) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ≫
          g.geometric.R.map ((d.sheafPushforwardContinuous (Type w) K' K).map (moduleSheafScalarAction S M)) =
        moduleSheafScalarAction R' ((SheafOfModules.pushforward (⟨Functor.whiskerRight a.hom (forget₂ CommRingCat RingCat.{w})⟩ : ringCatSheaf R' ⟶ (c.sheafPushforwardContinuous RingCat.{w} J' J).obj (ringCatSheaf R))).obj ((moduleDirectImage f).obj M)) ≫ ((mateOf f g c d ν).app (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) := by
  exact ((((mateStepThreeA f g c d a b ν M).trans (mateStepThreeB1a1 f g c d a b ν M)).trans (mateStepThreeB1a2 f g c d a b ν M)).trans ((mateStepThreeB1b f g c d a b ν M).trans (mateStepThreeB2 f g c d a b ν M)))

set_option linter.style.haveILetI false in
/-- The mate of `ν` is compatible with the scalar actions. -/
private theorem mateSmulDiagramU (f : RingedToposMorphism R S) (g : RingedToposMorphism R' S')
    (c : C' ⥤ C) (d : D' ⥤ D) [c.IsContinuous J' J] [d.IsContinuous K' K]
    (a : R' ⟶ (c.sheafPushforwardContinuous CommRingCat.{w} J' J).obj R)
    (b : S' ⟶ (d.sheafPushforwardContinuous CommRingCat.{w} K' K).obj S)
    (ν : c.sheafPushforwardContinuous (Type w) J' J ⋙ g.geometric.L ⟶
      f.geometric.L ⋙ d.sheafPushforwardContinuous (Type w) K' K)
    (M : SheafOfModules.{w} (ringCatSheaf S))
    (hν : g.geometric.L.map ((sheafCompose J' (forget CommRingCat.{w})).map a) ≫
      ν.app ((sheafCompose J (forget CommRingCat.{w})).obj R) ≫
      (d.sheafPushforwardContinuous (Type w) K' K).map
        ((RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫
          (sheafCompose K (forget CommRingCat.{w})).map f.structureMap) =
    ((RingedToposMorphism.underlyingInverseImageIdentification g.geometric).hom.app R' ≫
      (sheafCompose K' (forget CommRingCat.{w})).map g.structureMap) ≫
      (sheafCompose K' (forget CommRingCat.{w})).map b) :
    letI : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf J' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K' (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
      f.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
      g.geometric.adj.rightAdjoint_preservesLimits
    letI : PreservesFiniteProducts f.geometric.R := inferInstance
    letI : PreservesFiniteProducts g.geometric.R := inferInstance
    letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
    letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
    letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
    letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
    letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
      Functor.Braided.ofChosenFiniteProducts _
    (𝟙 _ ⊗ₘ ((mateOf f g c d ν).app (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)))) ≫ moduleSheafScalarAction R' ((moduleDirectImage g).obj ((SheafOfModules.pushforward (⟨Functor.whiskerRight b.hom (forget₂ CommRingCat RingCat.{w})⟩ : ringCatSheaf S' ⟶ (d.sheafPushforwardContinuous RingCat.{w} K' K).obj (ringCatSheaf S))).obj M)) =
      moduleSheafScalarAction R' ((SheafOfModules.pushforward (⟨Functor.whiskerRight a.hom (forget₂ CommRingCat RingCat.{w})⟩ : ringCatSheaf R' ⟶ (c.sheafPushforwardContinuous RingCat.{w} J' J).obj (ringCatSheaf R))).obj ((moduleDirectImage f).obj M)) ≫ ((mateOf f g c d ν).app (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M))) := by
  intros
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf J' (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K' (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} f.geometric.R :=
    f.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
    g.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.geometric.R := inferInstance
  letI : PreservesFiniteProducts g.geometric.R := inferInstance
  letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
  letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
  letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
  letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
  letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  exact Eq.trans (mateStepOne f g c d a b ν M)
    (Eq.trans (congrArg (fun t => (t ⊗ₘ (mateOf f g c d ν).app ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ≫
      μ g.geometric.R ((d.sheafPushforwardContinuous (Type w) K' K).obj ((sheafCompose K (forget CommRingCat.{w})).obj S)) ((d.sheafPushforwardContinuous (Type w) K' K).obj ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ≫
      g.geometric.R.map (μ (d.sheafPushforwardContinuous (Type w) K' K) ((sheafCompose K (forget CommRingCat.{w})).obj S) ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj M)) ≫
      g.geometric.R.map ((d.sheafPushforwardContinuous (Type w) K' K).map (moduleSheafScalarAction S M)))
      (ringEquationU f g c d a b ν hν).symm)
    (mateStepThree f g c d a b ν M))


end Helpers


/-- Compare direct image before and after restriction of ringed charts.
The map on modules is determined by the adjoint of the inverse-image
comparison followed by the counit on sets. -/
@[blueprint "ringed_lax_module_direct_image"]
theorem ringedLaxModuleDirectImage {C D C' D' : Type w}
    [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism R' S')
    (c : C' ⥤ C) (d : D' ⥤ D) [c.IsContinuous J' J] [d.IsContinuous K' K]
    (a : R' ⟶ (c.sheafPushforwardContinuous CommRingCat.{w} J' J).obj R)
    (b : S' ⟶ (d.sheafPushforwardContinuous CommRingCat.{w} K' K).obj S) :
    let C₀ := c.sheafPushforwardContinuous (Type w) J' J
    let D₀ := d.sheafPushforwardContinuous (Type w) K' K
    let U := sheafCompose J (forget CommRingCat.{w})
    let V := sheafCompose K (forget CommRingCat.{w})
    let U' := sheafCompose J' (forget CommRingCat.{w})
    let V' := sheafCompose K' (forget CommRingCat.{w})
    let ff := (RingedToposMorphism.underlyingInverseImageIdentification f.geometric).hom.app R ≫
      V.map f.structureMap
    let gg := (RingedToposMorphism.underlyingInverseImageIdentification g.geometric).hom.app R' ≫
      V'.map g.structureMap
    ∀ ν : C₀ ⋙ g.geometric.L ⟶ f.geometric.L ⋙ D₀,
      g.geometric.L.map (U'.map a) ≫ ν.app (U.obj R) ≫ D₀.map ff = gg ≫ V'.map b →
      let a₀ : ringCatSheaf R' ⟶ (c.sheafPushforwardContinuous RingCat.{w} J' J).obj
          (ringCatSheaf R) := ⟨Functor.whiskerRight a.hom (forget₂ CommRingCat RingCat)⟩
      let b₀ : ringCatSheaf S' ⟶ (d.sheafPushforwardContinuous RingCat.{w} K' K).obj
          (ringCatSheaf S) := ⟨Functor.whiskerRight b.hom (forget₂ CommRingCat RingCat)⟩
      let X := SheafOfModules.toSheaf (ringCatSheaf R') ⋙ sheafCompose J' (forget AddCommGrpCat.{w})
      let Y := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
      ∃! μ : moduleDirectImage f ⋙ SheafOfModules.pushforward.{w} a₀ ⟶
          SheafOfModules.pushforward.{w} b₀ ⋙ moduleDirectImage g, ∀ M,
        X.map (μ.app M) = g.geometric.adj.homEquiv _ _
          (ν.app (f.geometric.R.obj (Y.obj M)) ≫ D₀.map (f.geometric.adj.counit.app (Y.obj M)))  := by
  intro C₀ D₀ U V U' V' ff gg ν hν a₀ b₀ X Y
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf J' (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K' (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} f.geometric.R := f.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesLimitsOfSize.{0, 0} g.geometric.R := g.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.geometric.R := inferInstance
  letI : PreservesFiniteProducts g.geometric.R := inferInstance
  letI : PreservesFiniteProducts (c.sheafPushforwardContinuous (Type w) J' J) := inferInstance
  letI : PreservesFiniteProducts (d.sheafPushforwardContinuous (Type w) K' K) := inferInstance
  letI : f.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.R
  letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
  letI : (c.sheafPushforwardContinuous (Type w) J' J).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  letI : (d.sheafPushforwardContinuous (Type w) K' K).Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  have hu_nat : ∀ {Z Z' : Sheaf K (Type w)} (φ : Z ⟶ Z'),
      (c.sheafPushforwardContinuous (Type w) J' J).map (f.geometric.R.map φ) ≫
        (mateOf f g c d ν).app Z' =
      (mateOf f g c d ν).app Z ≫
        g.geometric.R.map ((d.sheafPushforwardContinuous (Type w) K' K).map φ) :=
    fun φ => mateNatU f g c d ν φ
  have hsmul_sec : ∀ (M : SheafOfModules.{w} (ringCatSheaf S)) (V : C'ᵒᵖ)
      (r : (ringCatSheaf R').obj.obj V)
      (x : ((SheafOfModules.pushforward a₀).obj ((moduleDirectImage f).obj M)).val.obj V),
      ((mateOf f g c d ν).app (Y.obj M)).hom.app V (r • x) =
      (moduleSheafScalarAction R' ((moduleDirectImage g).obj ((SheafOfModules.pushforward b₀).obj M))).hom.app V
        (r, ((mateOf f g c d ν).app (Y.obj M)).hom.app V x) := by
    intro M V r x
    exact (ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (mateSmulDiagramU f g c d a b ν M hν)) V) (r, x)).symm
  let μ0 : moduleDirectImage f ⋙ SheafOfModules.pushforward.{w} a₀ ⟶
      SheafOfModules.pushforward.{w} b₀ ⋙ moduleDirectImage g :=
    { app := fun M => { val :=
        { app V := ModuleCat.ofHom
            (X := ((SheafOfModules.pushforward a₀).obj ((moduleDirectImage f).obj M)).val.obj V)
            (Y := ((moduleDirectImage g).obj ((SheafOfModules.pushforward b₀).obj M)).val.obj V)
            { toFun := ((mateOf f g c d ν).app (Y.obj M)).hom.app V
              map_add' := mateAddU f g c d a b ν M V
              map_smul' := hsmul_sec M V }
          naturality := fun {V W} φ => by
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro x
            exact ConcreteCategory.congr_hom (CC := fun X => X)
              (((mateOf f g c d ν).app (Y.obj M)).hom.naturality φ) x } }
      naturality := by
        intro M N h
        ext V x
        exact ConcreteCategory.congr_hom (CC := fun X => X)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (hu_nat (Y.map h))) V) x }
  have hspec : ∀ M, X.map (μ0.app M) = g.geometric.adj.homEquiv _ _
      (ν.app (f.geometric.R.obj (Y.obj M)) ≫ D₀.map (f.geometric.adj.counit.app (Y.obj M))) := by
    intro M
    ext V x
    exact ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (mateOf_app f g c d ν (Y.obj M))) V) x
  refine ⟨μ0, hspec, ?_⟩
  intro μ' hμ'
  ext M
  rename_i V x
  have h1 : X.map (μ'.app M) = X.map (μ0.app M) := by
    rw [hμ' M, hspec M]
  exact ConcreteCategory.congr_hom (CC := fun X => X)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h1) V) x

end HodgeAtoms.Stack

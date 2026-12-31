module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data



public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans



open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image


set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
set_option backward.isDefEq.respectTransparency true

attribute [local instance] HasDerivedCategory.standard _root_.Child1

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


universe u

set_option backward.isDefEq.respectTransparency false

/-- A map between modules represented on derived pullbacks by a morphism d
is represented on the chart by the pullback of d with the chart comparisons. -/
theorem traceKernel_iterated_transfer
    {P X U : StackInGroupoids.{u}}
    (hP : IsDeligneMumford P) (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (r : StackInGroupoids.Hom X P) (v : StackInGroupoids.Hom U X)
    {A B : Modules P} {Z W : DerivedCategory (Modules P)}
    (a : Z ⟶ (DerivedCategory.singleFunctor (Modules P) 0).obj A)
    (b : W ⟶ (DerivedCategory.singleFunctor (Modules P) 0).obj B)
    (φ : A ⟶ B) (d : Z ⟶ W)
    (hd : a ≫ (DerivedCategory.singleFunctor (Modules P) 0).map φ = d ≫ b) :
    let F := inducedEtaleRingedToposMorphism r hP hX
    let G := inducedEtaleRingedToposMorphism v hX hU
    let R := ringedToposTotalLeftPullback.{u+1} _ _ F
    let L := ringedToposTotalLeftPullback.{u+1} _ _ G
    let H := modulePullback.{u+1} _ _ F
    let J := modulePullback.{u+1} _ _ G
    let V := dmStackDerivedPullback (v.vcomp r) hP hU
    let e := dmDerivedPullbackCompIso r v hP hX hU
    let S := DerivedCategory.singleFunctor (Modules U) 0
    ∀ {A' B' : Modules U} {Z' W' : DerivedCategory (Modules U)}
      (a' : Z' ⟶ S.obj A') (b' : W' ⟶ S.obj B')
      (i : Z' ≅ V.obj Z) (j : W' ≅ V.obj W)
      (m : A' ⟶ J.obj (H.obj A)) (n : B' ⟶ J.obj (H.obj B)) [IsIso n],
      a' ≫ S.map m = i.hom ≫ e.hom.app Z ≫
        L.map (R.map a ≫ ringedToposSinglePullbackComparison F 0 A) ≫
          ringedToposSinglePullbackComparison G 0 (H.obj A) →
      b' ≫ S.map n = j.hom ≫ e.hom.app W ≫
        L.map (R.map b ≫ ringedToposSinglePullbackComparison F 0 B) ≫
          ringedToposSinglePullbackComparison G 0 (H.obj B) →
      a' ≫ S.map (m ≫ J.map (H.map φ) ≫ inv n) =
        i.hom ≫ V.map d ≫ j.inv ≫ b' := by
  intro F G R L H J V e S A' B' Z' W' a' b' i j m n hn ha hb
  have h₁ := ringedToposSinglePullbackComparison_naturality F 0 φ
  have h₂ := ringedToposSinglePullbackComparison_naturality G 0 (H.map φ)
  have he : V.map d ≫ e.hom.app W = e.hom.app Z ≫ L.map (R.map d) := e.hom.naturality d
  have h₃ : (R.map a ≫ ringedToposSinglePullbackComparison F 0 A) ≫
      (DerivedCategory.singleFunctor (Modules X) 0).map (H.map φ) =
      R.map d ≫ R.map b ≫ ringedToposSinglePullbackComparison F 0 B := by
    erw [Category.assoc, ← h₁, ← Category.assoc, ← R.map_comp, hd, R.map_comp, Category.assoc]
  apply (cancel_mono (S.map n)).mp
  rw [Category.assoc, ← S.map_comp, Category.assoc, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id, S.map_comp, ← Category.assoc, ha]
  simp only [Category.assoc]
  rw [hb, Iso.inv_hom_id_assoc, reassoc_of% he]
  erw [← h₂, ← Category.assoc (L.map _), ← L.map_comp, h₃, L.map_comp, Category.assoc (L.map (R.map d))]

end HodgeAtoms.Stack

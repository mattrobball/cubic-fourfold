module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_public.hasStableMapForgettingGeometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_public.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.forgetting_full_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.forgetting_new_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.forgetting_selected_finish
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.forgettingCone_insert
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.etale_smooth_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_atlas.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_coherent_insertion

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack


open Bicategory
attribute [local irreducible] sliceExtensionTotalComparison sliceExtension actualStabilizationStableRange
set_option backward.isDefEq.respectTransparency false in
private theorem forgettingSlice_witness {S : Scheme.{0}} {n : ℕ} :
    let F := (universalPrestableCurve.{0} n).over S
    let H := prestableCurveStack (n+1) S
    ∀ (_hFG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
      (_hHG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨T⟩))
      (_hFS : F.IsStack (Scheme.fppfTopology.over S))
      (_hHS : H.IsStack (Scheme.fppfTopology.over S))
      (a : F ⟶ H) (P : sliceExtension F ⟶ sliceExtension H),
      IsPrestableExtraMarkMorphism a → P = sliceExtensionMap a →
      ∃ (b : F ⟶ H) (z : Pseudofunctor.CoGrothendieck.map
        (eqToHom (Eq.refl (sliceExtension F)).symm ≫ P ≫ eqToHom (Eq.refl (sliceExtension H))) ⋙ sliceExtensionTotalComparison H ≅
          sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map b),
        (∀ x, (Pseudofunctor.CoGrothendieck.forget H).IsHomLift
          (𝟙 ((sliceExtensionTotalComparison F).obj x).base) (z.hom.app x)) ∧
        IsPrestableExtraMarkMorphism b := by
  refine fun hFG hHG hFS hHS a P ha hP => ?_
  subst P
  exact (forgettingSlice_padded hFG hHG hFS hHS a).elim fun z hz => ⟨a, z, hz, ha⟩

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness"]
theorem stableMapForgettingGeometry
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    hasStableMapForgettingGeometry Y n β hStable := by
  refine Eq.mpr (hasStableMapForgettingGeometry_eq Y n β hStable) ?_
  refine forgetting_full_square Y n β ?_
  refine fun hBG hBS hCG hCS p q iM iB iC p₀ mp ip iq hiB hiM hiC old hb hh
    iU E eπ ep hiU hE hn hnp hon => ?_
  refine forgetting_new_square Y (n+1) β ?_
  refine fun hBG' hBS' hCG' hCS' p' q' iM' iB' p₀' hiM' hiB' mp' ip' new hb' => ?_
  let S := Spec (.of ℂ)
  let B := StackOver.ofSlice (prestableCurveStack n S) hBG hBS
  let C := StackOver.ofSlice ((universalPrestableCurve.{0} n).over S) hCG hCS
  let B' := StackOver.ofSlice (prestableCurveStack (n+1) S) hBG' hBS'
  let pM : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B.X := p
  let qC : StackInGroupoids.Hom C.X B.X := q
  let r := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1}
    (degreeForgetfulMorphism Y n β)
    (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S) ≫
      markedCurveStackLiftToFamilies n S)
  have sel := forgetting_selected_finish Y n β hStable
    (B := ⟨B.X, old.b⟩) hCG hCS old.h pM qC old.valid.2.2.1 old.valid.2.1
    iM' iM iU E eπ hiM' hiM hiU hE hn iC r ep hiC hnp
  refine sel.elim fun d hd => hd.elim fun e hd => hd.elim fun square hd => ?_
  refine (existsPrestableInsertion S n hBG').elim fun a hmark => ?_
  have het := prestableInsertion_etale n hCG hBG' hCS hBS' old.hC new.hB a hmark
  refine (forgettingSlice_over hCG hBG' hCS hBS' a old.h new.b hh hb').elim fun i hi₀ => ?_
  have hil := hi₀.1
  have hi : IsRepresentableWith (HoldsViaSome @Etale) i.left := by rw [hil]; exact het
  have hc := smoothAlgebraicStackOfDimension_of_representableEtale
    (Y := ⟨C.X, old.h⟩) (Z := ⟨B'.X, new.b⟩) i.left hi₀.2 hi old.hC new.hB_dim
  rw [Nat.cast_add, Nat.cast_one] at hc
  let j := unliftStrongTrans.{1} ((actualStabilizationStableRange Y n β hStable).2.val.2.2.1 ≫ r)
  have hcomp := forgettingCoherentInsertion Y n β hStable a hmark p₀' mp' hBG'
  refine hcomp.elim fun θ => ?_
  have hins := forgettingCone_insert j a p₀' p' iM' iC iB' hiM' hiC hiB' ip' θ
  refine hd.2.1.elim fun res => hins.elim fun ins => ?_
  let e' := (λ_ p') ≪≫ ins.symm ≪≫ whiskerRightIso res (sliceExtensionMap a) ≪≫
    whiskerLeftIso (show (stableMapDMRealization Y (n+1) β).X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor from d.left) (eqToIso hil.symm)
  have hw := forgettingSlice_witness (S := S) (n := n) hCG hBG' hCS hBS' a i.left hmark hil
  exact ⟨old, new, hc, d, i, e, e', square, rfl, rfl,
    hd.1, hw, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2, hi⟩


end HodgeAtoms.Stack

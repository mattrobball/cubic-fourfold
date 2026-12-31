module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_torsor_line

public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_scheme_eval


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_total_descent

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Stack

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

theorem contact_quotient_divisor (X : Over S) [act : ModObj (T).X X]
    [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (L : InvertibleSheaf X.left)
    (lin : @CoherentLinearizationGeneral S (T).X inferInstance X.left X.hom act L.obj) :
    letI : ModObj (T).X (Over.mk X.hom) := act
    let Z := schemeActionEquivariantChowStack T X (𝟙 T)
    let Q := stackActionQuotient T Z.stack Z.action
    let P := stackActionQuotientSlicePresentation T Z.stack Z.action
    let W := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let χ := (actionQuotientUnderlyingTestMarking T Z.stack Z.action).val
    let rep := schemeActionEquivariantChowStack_stack_val T X (𝟙 T)
    let Sec := fun x : Q.X.toSchPseudofunctor.CoGrothendieck =>
      {s : (R.obj x).base ⟶ ((torsorTotalSpace T).obj (R.obj x)).X // s ≫ (torsorTotalProjection T).app (R.obj x) = 𝟙 _}
    let ev := fun x (s : Sec x) =>
      let U := (R.obj x).base
      let y := coherentEquivariantMap_at T Z.action ((torsorTotalSpace T).obj (R.obj x))
        U s.val (W.obj x).fiber
      let h := congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}) => K.obj ⟨op U⟩) rep
      (show U ⟶ X from ((eqToHom h).toFunctor.obj y).down.as)
    ∃ B : StackFiniteLocallyFreeModule Q.X, (∀ x t, (B.pullback x).rank t = 1) ∧
      ContactTorsorLine (Q := Q.X) T X L lin R χ ev B := by
  intro Z Q P W R χ
  exact contact_total_descent (Q := Q.X) T X L lin Z.action
    (schemeActionEquivariantChowStack_stack_val T X (𝟙 T))
    (schemeActionEquivariantChowStack_id_action_action X) W χ

end HodgeAtoms

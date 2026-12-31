module

import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.separated_finite_type_of_space_quotient
import all HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.separated_finite_type_of_space_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public section

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- The atlas map `P → [P/G]` and the representations of its fibre products, including the
self-overlap by `G ×_S P`. -/
theorem quotientPointRep {S : Scheme.{u}}
    (G P : Over S) [GrpObj G] [ModObj G P] [IsAffineHom G.hom]
    [Flat G.hom] [LocallyOfFinitePresentation G.hom] :
    ∃ πP : (schemeStack P.left).toSchPseudofunctor.StrongTrans
        (quotientStackOver G P).X.toSchPseudofunctor,
      (∀ (W : Scheme.{u}) (p : W ⟶ P.left),
        (quotientStackOver G P).str
          ((πP.app ⟨op W⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W ⟶ P.left)) from ⟨⟨p⟩⟩)) = p ≫ P.hom) ∧
      (∀ (T : Scheme.{u})
        (t : (schemeStack T).toSchPseudofunctor.StrongTrans
          (quotientStackOver G P).X.toSchPseudofunctor),
        let a_T := (t.app ⟨op T⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
        let g_T := SliceExtension.g a_T
        let Q_T : QuotientStackObj G P (Over.mk g_T) :=
          (SliceExtension.base_eq a_T).symm ▸ a_T.1.fiber
        ∃ R : SpaceRep πP t,
          ∃ e : R.space ≅ yoneda.obj Q_T.E.left,
            e.inv ≫ R.toSource = yoneda.map Q_T.eps.left ∧
            e.inv ≫ R.toBase = yoneda.map Q_T.π.left) ∧
      (∃ R₀ : SpaceRep πP πP,
        ∃ e₀ : R₀.space ≅ yoneda.obj (G ⊗ P).left,
          e₀.inv ≫ R₀.toSource = yoneda.map (γ[G, P]).left ∧
          e₀.inv ≫ R₀.toBase = yoneda.map (snd G P).left) :=
  quotient_point_rep G P

/-- The orbit relation `(g, p) ↦ (p, g • p)` of the action of `G` on `P` is proper when the
quotient stack `[P/G]` is separated over `S`. -/
theorem quotientActProper {S : Scheme.{u}}
    (G P : Over S) [GrpObj G] [Smooth G.hom] [LocallyOfFiniteType G.hom]
    [QuasiCompact G.hom] [IsFinite G.hom] [ModObj G P]
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (quotientStackOver G P)) :
    IsProper ((fppfTorsorMap (G := G) (toUnit P)
      (by simp only [comp_toUnit, selfLeftAction_actionObj])) ≫
      (CategoryTheory.Limits.pullbackSymmetry P.hom P.hom).hom) := by
  obtain ⟨hDirect, -⟩ := quotient_act_isProper G P hSep
  have hSymm : IsProper (CategoryTheory.Limits.pullbackSymmetry P.hom P.hom).hom := inferInstance
  exact MorphismProperty.comp_mem @IsProper _ _ hDirect hSymm

end HodgeAtoms.Stack

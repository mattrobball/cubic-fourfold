module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_test_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.fppf_cover_of_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chart_reduced_presentation
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chart_cover_of_span
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces

/-- Every object in the saturated open is covered by a pullback of the chart. -/
theorem chart_frame_cover
    (Y Q : StackOver (Spec (CommRingCat.of ℂ))) (k : StackInGroupoids.Hom Y.X Q.X)
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) k)
    (V : IntegralClosedSubstack Y)
    (C : Set (dmFiniteTypeProperStacks.points Q.X))
    (hV : ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
      V.W.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ stackPointsMap k ⁻¹' C)
    (U : Scheme.{0}) [IsIntegral U] (u : StackInGroupoids.Hom (schemeStack U) V.W.toStack)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u)
    (T_Z : ClosedSubstack V.W.toStack)
    (hT : ∀ z : StackFieldPoint V.W.toStack.toSchPseudofunctor,
      T_Z.objects.prop ⟨op z.S⟩ z.x ↔
        (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨z.S, z.isSpecOfField, z.x⟩) ∉
          V.W.pointsMap ⁻¹' (stackPointsMap k ⁻¹'
            (stackPointsMap k '' (V.W.pointsMap '' Set.range (StackPoints.ofScheme u))))) :
    let j := (u.vcomp (V.W.inclusionOver Y).left).vcomp k
    let y := (Pseudofunctor.CoGrothendieck.map j).obj ⟨U, ULift.up (Discrete.mk (𝟙 U))⟩
      let U_V := T_Z.openComplement (V.W.toStackOver Y)
      let jQ : StackInGroupoids.Hom U_V.1.X Q.X :=
        (U_V.2.left.vcomp (V.W.inclusionOver Y).left).vcomp k
    ∀ x : U_V.1.X.toSchPseudofunctor.CoGrothendieck,
      ∃ (w : Q.X.toSchPseudofunctor.CoGrothendieck)
        (p : w ⟶ (Pseudofunctor.CoGrothendieck.map jQ).obj x) (_ : w ⟶ y),
        Flat p.base ∧ LocallyOfFinitePresentation p.base ∧ Surjective p.base := by
  intro j y U_V jQ x
  let i := (V.W.inclusionOver Y).left
  obtain ⟨B, b, hb, hbs⟩ := V.etaleAtlas_exists
  have : IsReduced B := V.etaleAtlases_reduced B b hb hbs
  have hsm : IsRepresentableWith (HoldsViaSome @Smooth) b :=
    ⟨hb.1, hb.2.1, fun T a => by
      obtain ⟨R, π, h⟩ := hb.2.2 T a
      exact ⟨R, π, inferInstance⟩⟩
  let x' := (Pseudofunctor.CoGrothendieck.map U_V.2.left).obj x
  obtain ⟨z, p, a, hp, hl, hsur⟩ :=
    fppf_cover_of_representable_smooth_surjective (Z := V.W.toStack) b hsm hbs x'
  obtain ⟨R, π, hπ⟩ := chart_reduced_presentation Y Q k hs V C hV U u hu B b
  let F := Pseudofunctor.CoGrothendieck.map (i.vcomp k)
  let t := (b.vcomp i).vcomp k
  have him : ∀ s : z.base, StackPoints.ofScheme t (a.base s) ∈
      Set.range (StackPoints.ofScheme j) := by
    intro s
    have := V.W.toStack.isGroupoid z.base
    have eq : StackPoints.ofScheme b (a.base s) =
        StackPoints.ofObj (X := V.W.toStack) x'.fiber (p.base s) := by
      erw [StackPoints.ofScheme_eq_ofObj (X := V.W.toStack) b (a.base s)]
      exact ((ofObj_eq_of_iso (X := V.W.toStack) (asIso a.fiber) s).trans
        (ofObj_map (X := V.W.toStack) a.base _ s)).symm.trans
        ((ofObj_eq_of_iso (X := V.W.toStack) (asIso p.fiber) s).trans
          (ofObj_map (X := V.W.toStack) p.base _ s))
    let r : x.base := p.base s
    have hx : StackPoints.ofObj (X := V.W.toStack) x'.fiber r ∈
        V.W.pointsMap ⁻¹' (stackPointsMap k ⁻¹'
          (stackPointsMap k '' (V.W.pointsMap '' Set.range (StackPoints.ofScheme u)))) := by
      erw [StackPoints.ofObj_eq_quot_mk (X := V.W.toStack) (T := x.base) x'.fiber r]
      by_contra hn
      have hfield (A : Scheme.{0}) (v : A) : IsSpecOfField (Spec (A.residueField v)) :=
        ⟨A.residueField v, Field.toIsField _, ⟨Iso.refl _⟩⟩
      exact x.fiber.property _ (x.base.fromSpecResidueField r)
        ((hT ⟨_, hfield x.base r, _⟩).mpr hn)
    rw [← eq] at hx
    obtain ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, hv⟩ := hx
    refine ⟨v, ?_⟩
    have ec : ∀ {T : Scheme.{0}} (c : StackInGroupoids.Hom (schemeStack T) V.W.toStack)
        (v : T), StackPoints.ofScheme ((c.vcomp i).vcomp k) v =
        stackPointsMap k (V.W.pointsMap (StackPoints.ofScheme c v)) := by
      intro T c v
      refine (stackPointsMap_ofScheme_comp (Y := Y.X) (Z := Q.X) (c.vcomp i) k v).symm.trans ?_
      apply congrArg (stackPointsMap k)
      exact (stackPointsMap_ofScheme_comp (Y := V.W.toStack) (Z := Y.X) c i v).symm.trans
        (congrFun (ClosedSubstack.stackPointsMap_inclusionOver Y V.W) _)
    exact (ec u v).trans (hv.trans (ec b (a.base s)).symm)
  obtain ⟨w, m, n, hm, hn⟩ := chart_cover_of_span (Q := Q.X) j t R π hπ (F.obj z) (F.map a) him
  refine ⟨w, m ≫ F.map p, n, ?_, ?_, ?_⟩
  · exact MorphismProperty.comp_mem (@Flat.{0}) m.base p.base inferInstance hp
  · exact MorphismProperty.comp_mem (@LocallyOfFinitePresentation.{0}) m.base p.base inferInstance hl
  · exact ⟨hsur.1.comp hn.1⟩

end HodgeAtoms.Stack

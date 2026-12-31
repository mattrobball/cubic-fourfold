module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value.flat_square

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

variable {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}

/-- The map of the points of the charts of a chart square. -/
def RelativeChartSquare.pointMap {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    {ambient : (W'.P ⟶ W.P) → Prop}
    (sq : RelativeChartSquare (g := g) (i := i) e W W' ambient) :
    (Pseudofunctor.CoGrothendieck.map g).obj W'.point ⟶ W.point :=
  ⟨sq.h, (sq.c₁.hom.as.app ⟨op W'.U⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 W'.U))) ≫
    (W.toSource.app ⟨op W'.U⟩).toFunctor.map (eqToHom (congrArg (fun q => ULift.up (Discrete.mk q))
      ((Category.id_comp sq.h).trans (Category.comp_id sq.h).symm))) ≫
      (W.toSource.naturality sq.h.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 W.U)))⟩

/-- The sections of the conormal module of the upper chart given by sections of that of the lower chart. -/
noncomputable def RelativeChartSquare.conormalSection {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    {ambient : (W'.P ⟶ W.P) → Prop}
    (sq : RelativeChartSquare (g := g) (i := i) e W W' ambient) :
    letI := W.isClosedImmersion
    letI := W'.isClosedImmersion
    Γ(W.i.conormal.obj, ⊤) → Γ(W'.i.conormal.obj, ⊤) :=
  letI := W.isClosedImmersion
  letI := W'.isClosedImmersion
  fun w => Scheme.Modules.Hom.app (conormalCartesianMap sq.isPullback) ⊤ (sq.h.pullbackSections W.i.conormal.obj ⊤ w)

/-- The equation of a point of the cone does not change along a chart square. -/
theorem conePointEquationAt_square {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    (sq : RelativeChartSquare (g := g) (i := i) e W W') {n : ℕ}
    (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
    {N₀ N : StackFiniteLocallyFreeModule X} (δ : N₀.carrier ⟶ N.carrier) (s : Fin n → N.carrier.val.obj (op W.point))
    {x : X'.toSchPseudofunctor.CoGrothendieck} (φ : x ⟶ W'.point)
    (m : N.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj x))) :
    ConePointEquationAt W' (fun k => sq.conormalSection (w k)) (stackFiniteLocallyFree_pullbackMap g δ)
      (N := stackFiniteLocallyFree_pullback g N) (fun k => N.carrier.val.map sq.pointMap.op (s k)) φ m ↔
    ConePointEquationAt W w δ s ((Pseudofunctor.CoGrothendieck.map g).map φ ≫ sq.pointMap) m := by
  letI := W.isClosedImmersion
  letI := W'.isClosedImmersion
  obtain ⟨q, hq, hval⟩ := exists_normalConeSectionValue_square sq.flat sq.isPullback
  have hδ : ∀ a : N₀.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj x)),
      ((stackFiniteLocallyFree_pullbackMap g δ).val.app (op x) a :
        N.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj x))) = δ.val.app
          (op ((Pseudofunctor.CoGrothendieck.map g).obj x)) a := by
    intro a
    exact congrArg (fun f : (stackFiniteLocallyFree_pullback g N₀).carrier.val ⟶
      (stackFiniteLocallyFree_pullback g N).carrier.val => f.app (op x) a) (stackFiniteLocallyFree_pullbackMap_val g δ)
  have hsum : ∀ (ν : Over.mk (W'.pointBase φ) ⟶ Over.mk W'.i.normalConeToBase) (k : Fin n),
      (show (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj
          (op ((Pseudofunctor.CoGrothendieck.map g).obj x)) from
        normalConeSectionValue W'.i (Over.mk (W'.pointBase φ)) ν (sq.conormalSection (w k))) •
          (show N.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj x)) from
            N.carrier.val.map ((Pseudofunctor.CoGrothendieck.map g).map φ).op (N.carrier.val.map sq.pointMap.op (s k))) =
      (show (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj
          (op ((Pseudofunctor.CoGrothendieck.map g).obj x)) from
        normalConeSectionValue W.i ((Over.map sq.h).obj (Over.mk (W'.pointBase φ))) ((Over.map sq.h).map ν ≫ q) (w k)) •
          (show N.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj x)) from
            N.carrier.val.map ((Pseudofunctor.CoGrothendieck.map g).map φ ≫ sq.pointMap).op (s k)) := by
    intro ν k
    refine congrArg₂ (fun (r : (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
      X.isGroupoid)).obj.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj x)))
      (t : N.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj x))) => r • t)
      (hval (Over.mk (W'.pointBase φ)) ν (w k)).symm ?_
    exact (PresheafOfModules.map_comp_apply N.carrier.val sq.pointMap.op
      ((Pseudofunctor.CoGrothendieck.map g).map φ).op (s k)).symm
  refine (conePointEquationAt_iff W' _ (N := stackFiniteLocallyFree_pullback g N) _ _ φ m).trans
    (Iff.trans ?_ (conePointEquationAt_iff W w δ s _ m).symm)
  constructor
  · rintro ⟨ν, a, ha⟩
    refine ⟨(Over.map sq.h).map ν ≫ q, a, ?_⟩
    refine (hδ a).symm.trans (Eq.trans ha ?_)
    exact congrArg (fun t : N.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj x)) => -t - m)
      (Finset.sum_congr rfl fun k _ => hsum ν k)
  · rintro ⟨ν, a, ha⟩
    obtain ⟨c, hc₁, hc₂⟩ : ∃ c : x.base ⟶ W'.i.normalCone, c ≫ q.left = ν.left ∧
        c ≫ W'.i.normalConeToBase = W'.pointBase φ :=
      ⟨hq.lift ν.left (W'.pointBase φ) (Over.w ν), hq.lift_fst _ _ _, hq.lift_snd _ _ _⟩
    let ν' : Over.mk (W'.pointBase φ) ⟶ Over.mk W'.i.normalConeToBase := Over.homMk c hc₂
    have hν : (Over.map sq.h).map ν' ≫ q = ν := Over.OverMorphism.ext hc₁
    refine ⟨ν', a, ?_⟩
    refine (hδ a).trans (Eq.trans ha ?_)
    refine congrArg (fun t : N.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj x)) => -t - m)
      (Finset.sum_congr rfl fun k _ => ?_)
    refine Eq.trans ?_ (hsum ν' k).symm
    rw [hν]
    rfl

end HodgeAtoms.Stack

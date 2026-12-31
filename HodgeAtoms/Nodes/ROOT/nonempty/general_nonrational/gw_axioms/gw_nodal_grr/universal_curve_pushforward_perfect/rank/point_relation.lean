module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_iso_of_point_relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank.from_fibre.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank.ordinary_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank.yoneda_fibre

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Compute the index rank from a natural identification of the points on one
geometric fibre with the curve of a marked map, preserving evaluation. -/
theorem universalCurvePushforwardRank_of_pointRelation
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : StableMapUniversalCurve Y n β)
    (K : Type) [Field K] [IsAlgClosed K]
    (g : Spec (.of K) ⟶ Spec (.of ℂ))
    (ξ : (markedMapSlicePseudofunctor Y.structureMap n).obj ⟨op (Over.mk g)⟩)
    (hdeg : homologicalDegreeSubstackCondition Y.scheme Y.structureMap n (Over.mk g) ξ β)
    (x : StackInGroupoids.Hom (schemeStack (Spec (.of K))) (stableMapDMRealization Y n β).X)
    (Rel : ∀ W : Scheme.{0},
      CategoricalPullback (U.proj.app ⟨op W⟩).toFunctor (x.app ⟨op W⟩).toFunctor →
        (W ⟶ ξ.of.obj.curve.total) → Prop)
    (ex : ∀ W z, ∃ l, Rel W z l)
    (uniq : ∀ W z l l', Rel W z l → Rel W z l' → l = l')
    (congr : ∀ W z z' l, (z ⟶ z') → Rel W z l → Rel W z' l)
    (inj : ∀ W z z' l, Rel W z l → Rel W z' l → Nonempty (z ≅ z'))
    (res : ∀ (W V : Scheme.{0}) (v : V ⟶ W) z l, Rel W z l →
      Rel V ((TauCeti.Stack.twoFiberProduct.map.{1, 0} U.proj x v.op).obj z) (v ≫ l))
    (surj : ∀ W l, ∃ z, Rel W z l)
    (hov : ∀ W z l, Rel W z l → l ≫ ξ.of.obj.curve.toBase = z.snd.down.as)
    (eval : ∀ W z l, Rel W z l →
      l ≫ ξ.of.obj.map ≫ pullback.fst Y.structureMap (Over.mk g).hom =
        ((U.f.app ⟨op W⟩).toFunctor.obj z.fst).down.as)
    (r : ℕ) (V : FiniteLocallyFreeSheaf.FixedRank Y.scheme r) :
    UniversalCurvePushforwardRank Y n β U r V := by
  obtain ⟨R, _⟩ := U.geometricFibre K x
  let d := ξ.of.obj.curve.toBase
  let f := ξ.of.obj.map ≫ pullback.fst Y.structureMap (Over.mk g).hom
  obtain ⟨i, _, hi⟩ := R.exists_iso_yoneda_of_pointRelation d Rel ex uniq congr inj res surj hov
  obtain ⟨e, ⟨hd⟩, ⟨hf⟩⟩ := SpaceRep.exists_equivalent_fibre_of_yoneda
    (U := U.curve) (M := (stableMapDMRealization Y n β).X) R U.f d f i
    (fun W t => hov W _ _ (hi W t)) (fun W t => eval W _ _ (hi W t))
  exact universalCurvePushforwardRank_of_fibre Y n β U K g ξ hdeg x
    (universalCurvePushPull_of_equivalent_fibre U x d f e hd hf) r V

end HodgeAtoms.Stack

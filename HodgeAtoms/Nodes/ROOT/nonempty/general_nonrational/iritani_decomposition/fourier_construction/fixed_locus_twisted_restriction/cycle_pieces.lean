module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tuple_partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.piece_support

public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open TauCeti.AlgebraicGeometry
open scoped Classical
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Split any tower cycle by the glued class and component. The component
test is the whole test on the pushforward of the open restriction, before
any comparison with a virtual class on the ordering cover. -/
theorem bigJFixed_cycle_pieces (Y : SmoothProjectiveComplexVariety)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    {T : Type*} [Fintype T] {M : Type*} [AddCommMonoid M]
    (glue : T → IntegralSingularHomology 2 (ComplexPoint Y.over))
    (Q : T → StackOver S) (hQ : ∀ t, IsSeparatedDMFiniteType (Q t))
    (k : T → ℤ) (x : ∀ t, rationalChowGroup (Q t).X (k t))
    (v : ∀ t, rationalChowGroup (Q t).X (k t) →+ M)
    (hs : ∀ t, x t ≠ 0 → glue t ∈ representedStableMapHomologyClasses Y.over d) :
    let A := ↥(representedStableMapNumericalFiber Y d)
    ∀ (R : A → StackInGroupoids.{0}) [∀ i, Fintype (ConnectedComponents (StackPoints (R i)))]
      (π : ∀ (i : A) t, glue t = i.val.2 → StackInGroupoids.Hom (Q t).X (R i))
      (C : A → Type) [∀ i, Fintype (C i)]
      (num : ∀ i, C i ≃ ConnectedComponents (StackPoints (R i))) (geom : ∀ i, C i → Prop),
    (∀ i t h c (z : (Q t).X.toSchPseudofunctor.obj ⟨op S⟩), (Q t).str z = 𝟙 S →
      (∀ u : S, ConnectedComponents.mk (show StackPoints (R i) from
        stackPointsMap (π i t h) (StackPoints.ofObj z u)) = num i c) → geom i c) →
    ∃ piece : ∀ i, C i → T → M,
      (∑ i, ∑ c, ∑ t, piece i c t) = ∑ t, v t (x t) ∧
      (∀ i c t, piece i c t ≠ 0 → geom i c ∧ glue t = i.val.2) ∧
      ∀ i t (h : glue t = i.val.2) c, ∃ D : ClosedSubstack (Q t).X,
        (∀ (U : Scheme.{0}) (z : (Q t).X.toSchPseudofunctor.obj ⟨op U⟩),
          D.objects.prop ⟨op U⟩ z ↔ ∀ u : U,
            ConnectedComponents.mk (show StackPoints (R i) from
              stackPointsMap (π i t h) (StackPoints.ofObj z u)) = num i c) ∧
        let B := D.toStackOver (Q t)
        let j := D.inclusionOver (Q t)
        ∃ (hB : IsSeparatedDMFiniteType B)
          (ho : representableOpenImmersion (Q t).X.toSchPseudofunctor B.X.toSchPseudofunctor j.left)
          (hp : IsProperMorphismDMStacks hB (hQ t) j),
          piece i c t = v t (chowProperPushforward ℂ (k t) hB (hQ t) j hp
            (openChowRestriction hB (hQ t) j ho (k t) (x t))) := by
  intro A R fin π C ft num geom sel
  have aux (i : A) (t : T) (h : glue t = i.val.2) :=
    bigJFixed_component_split (hQ t) (π i t h)
  choose D hD ho hp hm split using aux
  let part := fun (i : A) (c : C i) (t : T) (h : glue t = i.val.2) =>
    let a := num i c
    let j := (D i t h a).inclusionOver (Q t)
    v t (chowProperPushforward ℂ (k t) (hD i t h a) (hQ t) j (hp i t h a)
      (openChowRestriction (hD i t h a) (hQ t) j (ho i t h a) (k t) (x t)))
  refine ⟨fun i c t => if h : glue t = i.val.2 then part i c t h else 0,
    bigJFixed_tuple_partition Y d glue C (fun t => v t (x t)) part ?_ ?_, ?_, ?_⟩
  · exact fun t hn => hs t fun e => hn ((congrArg (v t) e).trans (map_zero _))
  · intro i t h
    have eq := congrArg (v t) (split i t h (k t) (x t))
    rw [map_sum] at eq
    exact Eq.trans (Fintype.sum_equiv (num i) _ _ fun _ => rfl) eq
  · intro i c t hn
    obtain ⟨h,z,hz,hc⟩ := bigJFixed_piece_support (Q := Q t) (π i t) (num i c) (part i c t)
      (fun h => by
        let a := num i c
        let j := (D i t h a).inclusionOver (Q t)
        let f := chowProperPushforward ℂ (k t) (hD i t h a) (hQ t) j (hp i t h a)
        exact ⟨D i t h a, hm i t h a, hD i t h a, k t,
          openChowRestriction (hD i t h a) (hQ t) j (ho i t h a) (k t) (x t),
          (v t).comp f.toAddMonoidHom, rfl⟩) hn
    exact ⟨sel i t h c z hz hc,h⟩
  · intro i t h c
    let a := num i c
    exact ⟨D i t h a,hm i t h a,hD i t h a,ho i t h a,hp i t h a,dite_eq_left h⟩

end HodgeAtoms

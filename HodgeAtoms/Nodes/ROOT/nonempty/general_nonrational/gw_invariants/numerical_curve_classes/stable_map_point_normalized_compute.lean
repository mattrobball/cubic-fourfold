module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_factorization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_compute.residue_bijection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_compute.fibre_degree
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.genus_zero_stable_map
public import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.RingTheory.Nagata

@[expose] public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

/-- If `F` is a genus-zero stable map of homological degree `β`, then for any family of maps
from the projective line to the target satisfying the factorization condition for `F`, the sum
of their image one-cycles is the image cycle of `F`, and the sum of the pushforwards of the
integral fundamental classes of the lines is `β`. This is the residue-degree cycle formula on
the normalization together with the degree-locus description of the class and the invariance
of the integral fundamental class under the component isomorphisms. -/
@[blueprint "gw_stable_map_point_normalized_compute"]
theorem stableMapPoint_normalizedCompute
    (Y : Over (Spec (.of ℂ))) {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y)} :
    let S := Spec (.of ℂ)
    letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 S))
    let p := ProjectiveSpace.toBase (Fin 2) S
    letI : IsLocallyNoetherian S := inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
    letI : CompactSpace S := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
    letI : IsNoetherian (Over.mk p).left :=
      { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian p
        toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p }
    ∀ (F : Stack.GenusZeroStableMap Y n β (Over.mk (𝟙 S))),
      ∀ (V : Type) (hV : Fintype V) (g : V → (Over.mk p ⟶ Y)),
        stableMapPointNormalizedFactorization ℂ Y n F.toStableMap.obj V g →
        letI := hV
        markedMapPointImageCycle Y.hom F.toStableMap.obj = (∑ v : V, imageCycle (g v).left) ∧
          stableMapHomologyClass Y V (fun v => Point.continuousMap (g v)) = β := by
  classical
  intro S p F V hV g hfac
  let : Fintype V := hV
  let : LocallyOfFiniteType (Over.mk (𝟙 S)).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  let : IsLocallyNoetherian S := inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
  let : CompactSpace S := inferInstanceAs (CompactSpace (PrimeSpectrum ℂ))
  let : IsNoetherian (Over.mk p).left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian p
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p }
  let ξ := F.toStableMap.obj
  have hcycle : markedMapPointImageCycle Y.hom F.toStableMap.obj =
      ∑ v : V, imageCycle (g v).left := by
    apply Subtype.ext
    ext y
    let f := ξ.of.obj.map ≫ Limits.pullback.fst Y.hom (𝟙 S)
    let I {X : Scheme.{0}} (m : X ⟶ Y.left) : Set X :=
      {x | m x = y ∧ closure {x} ∈ irreducibleComponents X ∧
        Order.height x = 1 ∧ Order.height (m x) = 1}
    have hfinite (v : V) : (I (g v).left).Finite := by
      have hc : {x : (Over.mk p).left | closure {x} ∈ irreducibleComponents (Over.mk p).left}.Finite :=
        Set.Finite.preimage (fun x _ z _ h => (inseparable_iff_closure_eq.mpr h).eq)
          TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
      exact hc.subset (fun x hx => hx.2.1)
    let (v : V) : Fintype (I (g v).left) := (hfinite v).fintype
    let ev : oneCycleGroup Y.left →+ ℤ :=
      { toFun := fun z => z.1 y
        map_zero' := by simp
        map_add' := by intro z w; simp }
    change ev (markedMapPointImageCycle Y.hom ξ) = ev (∑ v : V, imageCycle (g v).left)
    rw [map_sum]
    change (markedMapPointImageCycle Y.hom ξ).1 y = ∑ v : V, (imageCycle (g v).left).1 y
    calc
      _ = ∑ᶠ x : I f, (f.residueDegree x : ℤ) :=
        (markedMapPointImageCycle_apply Y.hom ξ y).trans
          (finsum_set_coe_eq_finsum_mem (f := fun x => (f.residueDegree x : ℤ)) (I f)).symm
      _ =
          ∑ᶠ q : Σ v, I (g v).left, ((g q.1).left.residueDegree q.2 : ℤ) := by
        -- Only the cycle coefficient imposes a height condition on the target.
        by_cases hy : Order.height y = 1
        · let J {X : Scheme.{0}} (m : X ⟶ Y.left) : Set X :=
            {x | m x = y ∧ closure {x} ∈ irreducibleComponents X ∧ Order.height x = 1}
          have hI : @I = @J := by
            funext X m
            ext x
            exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩,
              fun h => ⟨h.1, h.2.1, h.2.2, h.1.symm ▸ hy⟩⟩
          rw [hI]
          obtain ⟨e, he⟩ := normalizedComponent_residueBijection ℂ Y ξ g hfac y
          exact finsum_eq_of_bijective e e.bijective (fun x => congrArg NatCast.natCast (he x))
        · have empty {X : Scheme.{0}} (m : X ⟶ Y.left) : IsEmpty (I m) :=
            ⟨fun x => hy (x.property.1 ▸ x.property.2.2.2)⟩
          let := empty f
          let (v : V) := empty (g v).left
          rw [finsum_of_isEmpty, finsum_of_isEmpty]
      _ = ∑ v : V, ∑ x : I (g v).left, ((g v).left.residueDegree x : ℤ) := by
        rw [finsum_eq_sum_of_fintype, Fintype.sum_sigma]
      _ = _ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        calc
          _ = ∑ᶠ x : I (g v).left, ((g v).left.residueDegree x : ℤ) :=
            (finsum_eq_sum_of_fintype _).symm
          _ = _ :=
            (finsum_set_coe_eq_finsum_mem
              (f := fun x => ((g v).left.residueDegree x : ℤ)) (I (g v).left)).trans
                (imageCycle_apply (g v).left y).symm
  have hdegree : markedMapFibreDegree Y.left Y.hom n ξ = β := by
    let s : ComplexPoint (Over.mk (𝟙 S)) := 𝟙 _
    have hmem : s.underlying ∈ Stack.markedMapDegreeLocus Y.left Y.hom n
        (Over.mk (𝟙 S)) inferInstance ξ β := by
      rw [F.fiber_class]
      exact Set.mem_univ _
    obtain ⟨Z, _, hs, hZ⟩ :=
      (Stack.mem_markedMapDegreeLocus_iff Y.left Y.hom n _ _ ξ β _).mp hmem
    have hid := (Cat.Hom.toNatIso ((Stack.markedMapSlicePseudofunctor Y.hom n).mapId
      (.mk (Opposite.op (Over.mk (𝟙 S)))))).app ξ
    exact (markedMapFibreDegree_eq_of_iso Y.left Y.hom n hid).symm.trans (hZ s hs)
  exact ⟨hcycle, (normalizedComponents_fibreDegree Y ξ g hfac).trans hdegree⟩

end HodgeAtoms

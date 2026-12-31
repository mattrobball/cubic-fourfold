module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
public import Mathlib.RingTheory.AdicCompletion.Algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child4

/-!
Families of nodal curves are Tau Ceti's prestable families
(`TauCeti.AlgebraicGeometry.PrestableFamily`: proper, geometrically connected, syntomic of
relative dimension one with unramified singular locus, Stacks 0C58). This node records the
geometric-fibre description that the stable-map nodes use: every geometric fibre is reduced, of
pure dimension one, and its complete local ring at each closed point is `K[[t]]` or
`K[[x, y]]/(xy)`.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid

noncomputable section

/-- For a prestable family `π : X ⟶ S` and a geometric point `s : Spec K ⟶ S` (`K`
algebraically closed), the fibre `X ×_S Spec K` is reduced, every irreducible component has
dimension one, and at every closed point the completion of the local ring (as a `K`-algebra
through the fibre's structure map) is `K`-isomorphic to `K[[t]]` or to `K[[x, y]]/(xy)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families"]
theorem prestableFamily_geometricFiber_nodal {X S : Scheme.{0}} (π : X ⟶ S)
    [TauCeti.AlgebraicGeometry.PrestableFamily π]
    (K : Type 0) [Field K] [IsAlgClosed K]
    (s : Scheme.Spec.obj (op (CommRingCat.of K)) ⟶ S) :
    let fiber := pullback π s
    AlgebraicGeometry.IsReduced fiber ∧
    (∀ Z ∈ irreducibleComponents fiber,
      topologicalKrullDim {x : fiber // x ∈ Z} = 1) ∧
    ∀ q : fiber, IsClosed ({q} : Set fiber) →
      let ρ := pullback.snd π s
      let R := fiber.presheaf.stalk q
      letI : (ρ q).asIdeal.IsPrime := (ρ q).isPrime
      letI : Algebra K R :=
        RingHom.toAlgebra ((ρ.stalkMap q).hom.comp
          ((Spec.stalkIso (CommRingCat.of K) (ρ q)).inv.hom.comp
            (algebraMap K (Localization.AtPrime (ρ q).asIdeal))))
      let C := AdicCompletion (IsLocalRing.maximalIdeal R) R
      (Nonempty (AlgEquiv K C (PowerSeries K)) ∨
        Nonempty
          (AlgEquiv K C
            (MvPowerSeries (Fin 2) K ⧸
              Ideal.span
                ({MvPowerSeries.X (σ := Fin 2) (R := K) 0 *
                  MvPowerSeries.X (σ := Fin 2) (R := K) 1} :
                Set (MvPowerSeries (Fin 2) K))))) := by
  -- Reduced and pure-dimension-one factors are the child lemmas.
  have hred : AlgebraicGeometry.IsReduced (pullback π s) :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.prestableFamily_geometricFiber_isReduced π K s
  have hpureD : TauCeti.IsPureDimensional 1 (pullback π s : Scheme.{0}) :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.prestableFamily_geometricFiber_pureDimension π K s
  refine ⟨hred, TauCeti.isPureDimensional_iff.mp hpureD, ?_⟩
  intro q hq
  by_cases hsm : q ∈ (pullback.snd π s).smoothLocus
  · exact Or.inl
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.prestableFamily_geometricFiber_smoothCompletion π K s q hq hsm)
  · exact Or.inr
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.prestableFamily_geometricFiber_nodalCompletion π K s q hq hsm)

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid

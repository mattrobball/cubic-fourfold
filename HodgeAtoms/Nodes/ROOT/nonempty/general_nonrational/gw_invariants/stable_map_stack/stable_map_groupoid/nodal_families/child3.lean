module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_locus_identity_chart
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Mathlib.RingTheory.AdicCompletion.Algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.smoothPointCompletion
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families

noncomputable section

/-- At a smooth closed point of a geometric fibre of a TauCeti prestable family
(TauCeti.AlgebraicGeometry.PrestableFamily) over an algebraically closed field, the
maximal-ideal completion of the local ring is a power series ring. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child3"]
theorem prestableFamily_geometricFiber_smoothCompletion {X S : Scheme.{0}} (π : X ⟶ S)
    [TauCeti.AlgebraicGeometry.PrestableFamily π]
    (K : Type 0) [Field K] [IsAlgClosed K]
    (s : Scheme.Spec.obj (op (CommRingCat.of K)) ⟶ S)
    (q : ↥(pullback π s : Scheme.{0})) (hq : IsClosed ({q} : Set ↥(pullback π s : Scheme.{0})))
    (hqsm : q ∈ (pullback.snd π s).smoothLocus) :
    let ρ := pullback.snd π s
    let R := (pullback π s).presheaf.stalk q
    letI : (ρ q).asIdeal.IsPrime := (ρ q).isPrime
    letI : Algebra K R :=
      RingHom.toAlgebra ((ρ.stalkMap q).hom.comp
        ((Spec.stalkIso (CommRingCat.of K) (ρ q)).inv.hom.comp
          (algebraMap K (Localization.AtPrime (ρ q).asIdeal))))
    let C := AdicCompletion (IsLocalRing.maximalIdeal R) R
    Nonempty (AlgEquiv K C (PowerSeries K)) := by
  let qK := AlgebraicGeometry.pointOfClosedPoint (pullback.snd π s) q hq
  let x := IsLocalRing.closedPoint K
  let V := (pullback.snd π s).smoothLocus
  have hqK : qK x = q := by
    exact AlgebraicGeometry.pointOfClosedPoint_apply (pullback.snd π s) q hq x
  have hx : qK.base x ∈ V := by
    change qK x ∈ (pullback.snd π s).smoothLocus
    rw [hqK]
    exact hqsm
  have hV : SmoothOfRelativeDimension 1 (V.ι ≫ pullback.snd π s) := by
    simpa [V] using
      (HodgeAtoms.smoothLocus_identityChartData (pullback.snd π s)).1
  -- The statement's hand-rolled base algebra is TauCeti's `Scheme.stalkBaseAlgebra`:
  -- both send `c : K` to the germ at `q` of the pullback along the fibre projection
  -- of the constant function `c` on `Spec K` (naturality of germs).
  have hR : ((pullback.snd π s).stalkMap q).hom.comp
        (((Spec.stalkIso (CommRingCat.of K) ((pullback.snd π s) q)).inv.hom.comp
          (algebraMap K (@Localization.AtPrime K _ ((pullback.snd π s) q).asIdeal
            ((pullback.snd π s) q).isPrime))))
      = @AlgebraicGeometry.Scheme.baseRingToStalk K _ (pullback π s) ⟨pullback.snd π s⟩
          q := by
    ext c
    have hcomp :
        CommRingCat.ofHom (algebraMap K (@Localization.AtPrime K _
            ((pullback.snd π s) q).asIdeal ((pullback.snd π s) q).isPrime)) ≫
          (Spec.stalkIso (CommRingCat.of K) ((pullback.snd π s) q)).inv ≫
            (pullback.snd π s).stalkMap q =
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (pullback.snd π s).app ⊤ ≫
          (pullback π s).presheaf.germ ⊤ q trivial :=
      (Spec.algebraMap_stalkIso_inv_assoc (R := CommRingCat.of K)
          ((pullback.snd π s) q) ((pullback.snd π s).stalkMap q)).trans
        (congrArg ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ ·)
          (Scheme.Hom.germ_stalkMap (pullback.snd π s) ⊤ q trivial))
    have hp := congrArg (fun f => f.hom c) hcomp
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      Scheme.baseRingToStalk_apply, Scheme.Modules.baseRingToGlobalSections_apply] at hp ⊢
    exact hp
  simp only []
  rw [hR]
  rw [← hqK]
  exact smoothPoint_geometricFiber_completion π K s qK
    (AlgebraicGeometry.pointOfClosedPoint_comp (pullback.snd π s) q hq) x V hx hV

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families

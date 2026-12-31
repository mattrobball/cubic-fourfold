module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import Hironaka.Algebra.RegularSmooth.Stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child4.local_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child4.etale_completion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child4.model_completion

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families

noncomputable section

universe u

/-- At a singular closed point of a geometric fibre of a prestable family over an algebraically
closed field, the maximal-ideal completion of the local ring is `K[[x, y]]/(xy)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child4"]
theorem prestableFamily_geometricFiber_nodalCompletion {X S : Scheme.{u}} (π : X ⟶ S)
    [TauCeti.AlgebraicGeometry.PrestableFamily π]
    (K : Type u) [Field K] [IsAlgClosed K]
    (s : Scheme.Spec.obj (op (CommRingCat.of K)) ⟶ S)
    (q : ↥(pullback π s : Scheme.{u})) (hq : IsClosed ({q} : Set ↥(pullback π s : Scheme.{u})))
    (hqsm : q ∉ (pullback.snd π s).smoothLocus) :
    let ρ := pullback.snd π s
    let R := (pullback π s).presheaf.stalk q
    let _ : (ρ q).asIdeal.IsPrime := (ρ q).isPrime
    letI : Algebra K R :=
      RingHom.toAlgebra ((ρ.stalkMap q).hom.comp
        ((Spec.stalkIso (CommRingCat.of K) (ρ q)).inv.hom.comp
          (algebraMap K (Localization.AtPrime (ρ q).asIdeal))))
    let C := AdicCompletion (IsLocalRing.maximalIdeal R) R
    Nonempty
      (AlgEquiv K C
        (MvPowerSeries (Fin 2) K ⧸
          Ideal.span
            ({MvPowerSeries.X (σ := Fin 2) (R := K) 0 *
              MvPowerSeries.X (σ := Fin 2) (R := K) 1} :
              Set (MvPowerSeries (Fin 2) K)))) := by
  intro ρ R C
  letI : (ρ q).asIdeal.IsPrime := (ρ q).isPrime
  have hEq : ρ.stalkAlgebra q = RingHom.toAlgebra ((ρ.stalkMap q).hom.comp
      ((Spec.stalkIso (CommRingCat.of K) (ρ q)).inv.hom.comp
        (algebraMap K (Localization.AtPrime (ρ q).asIdeal)))) := by
    apply Algebra.algebra_ext
    intro r
    rw [AlgebraicGeometry.Scheme.Hom.algebraMap_stalkAlgebra]
    have hcomp :
        CommRingCat.ofHom (algebraMap K (Localization.AtPrime (ρ q).asIdeal)) ≫
          (Spec.stalkIso (CommRingCat.of K) (ρ q)).inv ≫ ρ.stalkMap q =
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ ρ.app ⊤ ≫
          (pullback π s).presheaf.germ (ρ ⁻¹ᵁ ⊤) q trivial :=
      (Spec.algebraMap_stalkIso_inv_assoc (R := CommRingCat.of K) (ρ q)
        (ρ.stalkMap q)).trans
        (congrArg ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ ·)
          (Scheme.Hom.germ_stalkMap ρ ⊤ q trivial))
    exact (congrArg (fun f => f.hom r) hcomp).symm
  letI : Algebra K R := ρ.stalkAlgebra q
  obtain ⟨hR, P, hP, hu, hv, T, _, _, _, φ, ψ, _, _, hφe, hφf, hφr, hψe, hψf, hψr⟩ :=
    prestableFamily_geometricFiber_etaleNodeChart π K s q hq hqsm
  have : IsNoetherianRing (TauCeti.NodeAlgebra K 0) :=
    Algebra.FiniteType.isNoetherianRing K _
  obtain ⟨e₁⟩ := adicCompletion_algEquiv_of_formallyEtale K φ hφe hφf hφr
  obtain ⟨e₂⟩ := adicCompletion_algEquiv_of_formallyEtale K ψ hψe hψf hψr
  obtain ⟨e₃⟩ := nodeAlgebra_zero_localization_adicCompletion K P hu hv
  exact hEq ▸ ⟨(e₂.trans e₁.symm).trans e₃⟩

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families

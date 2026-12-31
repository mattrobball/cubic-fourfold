module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Hironaka.Algebra.RegularSmooth.Stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child4.local_chart.etale_node_chart_over_closed_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child4.local_chart.etale_node_chart_stalks
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families

noncomputable section

universe u

/-- Étale local chart at a node of a geometric fibre of a prestable family: the local ring `R`
at a closed point `q` outside the smooth locus of the fibre over `Spec K`, `K` algebraically
closed, is Noetherian, and there are a prime `P` of `K[u, v]/(uv)` containing `u` and `v`, a local
`K`-algebra `S` and local `K`-algebra maps `K[u, v]/(uv)_P → S` and `R → S`, each formally étale,
essentially of finite type and bijective on residue fields. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child4.local_chart"]
theorem prestableFamily_geometricFiber_etaleNodeChart {X S : Scheme.{u}} (π : X ⟶ S)
    [TauCeti.AlgebraicGeometry.PrestableFamily π]
    (K : Type u) [Field K] [IsAlgClosed K]
    (s : Scheme.Spec.obj (op (CommRingCat.of K)) ⟶ S)
    (q : ↥(pullback π s : Scheme.{u})) (hq : IsClosed ({q} : Set ↥(pullback π s : Scheme.{u})))
    (hqsm : q ∉ (pullback.snd π s).smoothLocus) :
    let ρ := pullback.snd π s
    let R := (pullback π s).presheaf.stalk q
    letI : Algebra K R := ρ.stalkAlgebra q
    IsNoetherianRing R ∧
    ∃ (P : Ideal (TauCeti.NodeAlgebra K 0)) (_ : P.IsPrime),
      TauCeti.NodeAlgebra.coord (0 : K) 0 ∈ P ∧ TauCeti.NodeAlgebra.coord (0 : K) 1 ∈ P ∧
      ∃ (T : Type u) (_ : CommRing T) (_ : IsLocalRing T) (_ : Algebra K T)
        (φ : Localization.AtPrime P →ₐ[K] T) (ψ : R →ₐ[K] T)
        (_ : IsLocalHom φ.toRingHom) (_ : IsLocalHom ψ.toRingHom),
        (letI := φ.toRingHom.toAlgebra; Algebra.FormallyEtale (Localization.AtPrime P) T) ∧
        (letI := φ.toRingHom.toAlgebra; Algebra.EssFiniteType (Localization.AtPrime P) T) ∧
        Function.Bijective (IsLocalRing.ResidueField.map φ.toRingHom) ∧
        (letI := ψ.toRingHom.toAlgebra; Algebra.FormallyEtale R T) ∧
        (letI := ψ.toRingHom.toAlgebra; Algebra.EssFiniteType R T) ∧
        Function.Bijective (IsLocalRing.ResidueField.map ψ.toRingHom) := by
  intro ρ R
  letI : Algebra K R := ρ.stalkAlgebra q
  letI : (pullback π s).Over (Spec (CommRingCat.of K)) := ⟨ρ⟩
  have hρ : ρ = pullback π s ↘ Spec (CommRingCat.of K) := rfl
  letI : TauCeti.AlgebraicGeometry.PrestableFamily ρ := inferInstance
  have hR : IsNoetherianRing R := by
    haveI : (ρ q).asIdeal.IsPrime := (ρ q).isPrime
    have hbase : IsNoetherianRing ((Spec (CommRingCat.of K)).presheaf.stalk (ρ q)) := by
      have hloc : IsNoetherianRing (Localization.AtPrime (ρ q).asIdeal) := inferInstance
      exact isNoetherianRing_of_ringEquiv (Localization.AtPrime (ρ q).asIdeal)
        ((Spec.stalkIso (CommRingCat.of K) (ρ q)).symm.commRingCatIsoToRingEquiv)
    exact
      (AlgebraicGeometry.Scheme.Hom.isNoetherianRing_stalk_iff_of_flat_of_locallyOfFiniteType
        ρ q).mp hbase
  have hprestable : TauCeti.AlgebraicGeometry.PrestableFamily ρ := inferInstance
  have hnodal : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
      (pullback π s ↘ Spec (CommRingCat.of K)) :=
    hρ ▸ hprestable.atWorstNodalOfRelativeDimensionOne
  have hqbad : letI := hnodal.syntomic;
      q ∉ (pullback π s ↘ Spec (CommRingCat.of K)).smoothLocus := by
    simpa only [← hρ] using hqsm
  obtain ⟨T₀, hCT₀, g, χ, y, hg, hχ, hgy, hbase, hcoord0, hcoord1⟩ :=
    exists_etale_node_chart_over_closed_field K
      (pullback π s ↘ Spec (CommRingCat.of K)) hnodal hqbad
  exact ⟨hR, etale_node_chart_stalks K
    (pullback π s ↘ Spec (CommRingCat.of K)) q hq T₀ g χ y hg hχ hgy hbase hcoord0 hcoord1⟩

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families

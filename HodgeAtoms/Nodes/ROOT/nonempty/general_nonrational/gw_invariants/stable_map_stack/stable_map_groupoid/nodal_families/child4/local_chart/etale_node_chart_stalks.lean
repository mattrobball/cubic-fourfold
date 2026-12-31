module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Hironaka.Algebra.RegularSmooth.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.Curves.Node.LocalNormalForm
import Hironaka.Scheme.IdealSheaf.Derivative.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child4.local_chart.etale_node_chart_stalks_formal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child4.local_chart.etale_node_chart_stalks_residue

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families

noncomputable section

universe u

/-- Stalks of an étale node chart give the common local algebra in the local chart theorem. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families.child4.local_chart.etale_node_chart_stalks"]
theorem etale_node_chart_stalks {X : Scheme.{u}} (K : Type u) [Field K] [IsAlgClosed K]
    (ρ : X ⟶ Spec (CommRingCat.of K)) [X.Over (Spec (CommRingCat.of K))]
    (q : X) (hq : IsClosed ({q} : Set X))
    (T₀ : Type u) [CommRing T₀]
    (g : Spec (CommRingCat.of T₀) ⟶ X)
    (χ : Spec (CommRingCat.of T₀) ⟶ Spec (CommRingCat.of (TauCeti.NodeAlgebra K 0)))
    (y : Spec (CommRingCat.of T₀)) (hg : Etale g) (hχ : Etale χ) (hgy : g y = q)
    (hbase : g ≫ ρ = χ ≫ Spec.algebraMap K (TauCeti.NodeAlgebra K 0))
    (hcoord0 : TauCeti.NodeAlgebra.coord (0 : K) 0 ∈ (χ y).asIdeal)
    (hcoord1 : TauCeti.NodeAlgebra.coord (0 : K) 1 ∈ (χ y).asIdeal) :
    let R := X.presheaf.stalk q
    letI : Algebra K R := ρ.stalkAlgebra q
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
  intro R
  subst hgy
  haveI : (χ y).asIdeal.IsPrime := (χ y).isPrime
  obtain ⟨hcoord0', hcoord1', hφloc, hψloc, hφK, hψK, hφf, hφt, hψf, hψt⟩ :=
    etale_node_chart_stalks_formal K ρ T₀ g χ y hg hχ hbase hcoord0 hcoord1
  letI : Algebra K R := ρ.stalkAlgebra (g y)
  letI : Algebra K (↑((Spec (CommRingCat.of T₀)).presheaf.stalk y)) :=
    (g ≫ ρ).stalkAlgebra y
  let φ : Localization.AtPrime (χ y).asIdeal →ₐ[K]
      ↑((Spec (CommRingCat.of T₀)).presheaf.stalk y) :=
    { toRingHom := (χ.stalkMap y).hom.comp
        (Spec.stalkIso (CommRingCat.of (TauCeti.NodeAlgebra K 0)) (χ y)).inv.hom
      commutes' := hφK }
  let ψ : R →ₐ[K] ↑((Spec (CommRingCat.of T₀)).presheaf.stalk y) :=
    { toRingHom := (g.stalkMap y).hom
      commutes' := hψK }
  obtain ⟨hφres, hψres⟩ :=
    etale_node_chart_stalks_residue K (inferInstance : (χ y).asIdeal.IsPrime)
      hcoord0' hcoord1' φ ψ hφf hφt hψf hψt
  exact ⟨(χ y).asIdeal, inferInstance, hcoord0', hcoord1',
    ↑((Spec (CommRingCat.of T₀)).presheaf.stalk y), inferInstance, inferInstance,
    inferInstance, φ, ψ, hφloc, hψloc,
    hφf, hφt, hφres, hψf, hψt, hψres⟩

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families

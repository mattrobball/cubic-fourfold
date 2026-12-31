module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.Topology.Sober
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.prestable_parameter_germs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.reduced_divisor_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.contraction_quotient_unit

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

/-- On the complement of the chosen attachment the vertical vanishing of the
contraction coordinate gives a quotient. It is invertible at the moving mark
and vanishes at any specialization from a component over a generic zero. -/
@[blueprint "HodgeAtoms.Stack.existsContractionQuotient"]
theorem existsContractionQuotient {B X C : Scheme.{u}} [IrreducibleSpace B]
    (π : X ⟶ B) [TauCeti.AlgebraicGeometry.PrestableFamily π] (σ : B ⟶ X)
    (φ : X ⟶ C) (ν : B ⟶ C) (hs : σ ≫ π = 𝟙 _) (hd : σ ≫ φ = ν)
    {U : C.Opens} (x : Γ(C, U)) {V : B.Opens} (hv : V ≤ ν ⁻¹ᵁ U)
    {W : X.Opens} (hu : W ≤ φ ⁻¹ᵁ U) (hw : W ≤ π ⁻¹ᵁ V)
    (p : B) (hp : p ∈ V) (hz : σ p ∈ W) [IsDomain (B.presheaf.stalk p)]
    [IsDiscreteValuationRing (B.presheaf.stalk p)]
    (hb : Irreducible (B.presheaf.germ V p hp (ν.appLE U V hv x)))
    (hg : genericPoint B ≠ p)
    (hν : ∀ t ∈ V, t ≠ p → ν t ∈ C.basicOpen x)
    (hφ : ∀ t ∈ W, π t = p → φ t ∉ C.basicOpen x) :
    ∃ h : Γ(X, W), φ.appLE U W hu x = π.appLE V W hw (ν.appLE U V hv x) * h ∧
      σ p ∈ X.basicOpen h ∧
      ∀ t y : X, t ⤳ y → φ t ∈ genericPoints C → φ t ∉ C.basicOpen x → y ∉ X.basicOpen h := by
  have hzero : ∀ t ∈ V, t ≠ p → t ∈ B.basicOpen (ν.appLE U V hv x) := by
    rw [Scheme.basicOpen_appLE]
    exact fun t ht hn ↦ ⟨ht, hν t ht hn⟩
  have hle : X.basicOpen (φ.appLE U W hu x) ≤
      X.basicOpen (π.appLE V W hw (ν.appLE U V hv x)) := by
    rw [Scheme.basicOpen_appLE, Scheme.basicOpen_appLE]
    exact fun t ht ↦ ⟨ht.1, hzero _ (hw ht.1) (fun e ↦ hφ t ht.1 e ht.2)⟩
  obtain ⟨h, he, -⟩ := existsUniqueQuotientOfReducedDivisor _ _
    (prestableParameterGerms π _ hp hb hzero hw) hle
  refine ⟨h, he, contractionQuotientUnit π σ φ ν hs hd x hv hu hw h he p hp hz hb.ne_zero, ?_⟩
  intro t y hty ht hn hy
  obtain ⟨s, hst, hsπ⟩ := Flat.generalizingMap π (genericPoint_specializes (π t))
  have hsh := (hst.trans hty).mem_open (X.basicOpen h).isOpen hy
  have hsw := X.basicOpen_le h hsh
  have hsb : s ∈ X.basicOpen (π.appLE V W hw (ν.appLE U V hv x)) := by
    rw [Scheme.basicOpen_appLE]
    exact ⟨hsw, hzero _ (hw hsw) (by rw [hsπ]; exact hg)⟩
  have hsa : s ∈ X.basicOpen (φ.appLE U W hu x) := by
    rw [he, Scheme.basicOpen_mul]
    exact ⟨hsb, hsh⟩
  rw [Scheme.basicOpen_appLE] at hsa
  apply hn
  rw [← TauCeti.mem_genericPoints_iff.mp ht _ (hst.map φ.continuous)]
  exact hsa.2

end HodgeAtoms.Stack

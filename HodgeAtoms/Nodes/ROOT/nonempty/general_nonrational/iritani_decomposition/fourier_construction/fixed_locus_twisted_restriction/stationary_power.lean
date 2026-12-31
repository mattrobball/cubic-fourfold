module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.infinite_contact_cotangent_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.finite_period
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.special_lift

public section
open CategoryTheory AlgebraicGeometry Limits HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
namespace HodgeAtoms

/-- A component of a stable map need not carry a marking for the action
on its normalization to have bounded order when it preserves the map. -/
theorem bigJFixed_stationary_power {S Y : Scheme.{0}} (sY : Y ⟶ S)
    {K : Type} [Field K] [IsAlgClosed K] (k : Spec (.of K) ⟶ S) (n : ℕ)
    (ξ : MarkedMapObject sY k n) (hs : ξ.of.obj.IsStableMap)
    {E : Set ξ.of.obj.curve.total} (hE : E ∈ irreducibleComponents ξ.of.obj.curve.total) :
    let C := ξ.of.obj.curve
    let f := C.total.fromSpecResidueField hE.1.genericPoint
    let ν := f.fromNormalization
    ∃ M : ℕ, M ≠ 0 ∧
    ∀ φ : Aut C.total, φ.asIso.hom '' E = E →
      φ.asIso.hom ≫ C.toBase = C.toBase →
      (∀ j, C.marking j ≫ φ.asIso.hom = C.marking j) →
      ν ≫ φ.asIso.hom ≫ ξ.of.obj.map = ν ≫ ξ.of.obj.map →
      ν ≫ (φ ^ M).asIso.hom = ν := by
  intro C f ν
  let W : Set f.normalization := {x | ν x ∉ C.toBase.smoothLocus ∨
    ∃ j : Fin n, ν x ∈ Set.range (C.marking j)}
  obtain ⟨M,hM,period⟩ := bigJFixed_finite_period (ν ≫ C.toBase) (ν ≫ ξ.of.obj.map) W
    (stableMap_markedComponent_aut_finite sY k n ξ hs hE)
  refine ⟨M,hM,?_⟩
  intro φ hE' hbase marks hmap
  obtain ⟨L,hL,hW⟩ := bigJFixed_special_lift sY k n ξ hE φ hE' hbase marks
  have hpow := period L (by rw [← Category.assoc,hL,Category.assoc,hbase]) hW
    (by rw [← Category.assoc,hL,Category.assoc,hmap])
  have comm (m : ℕ) : (Aut.of L ^ m).asIso.hom ≫ ν = ν ≫ (φ ^ m).asIso.hom := by
    induction m with
    | zero =>
      change 𝟙 _ ≫ ν = ν ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
    | succ m ih =>
      rw [pow_succ, pow_succ]
      change (L.hom ≫ (Aut.of L ^ m).asIso.hom) ≫ ν = ν ≫ (φ.asIso.hom ≫ (φ ^ m).asIso.hom)
      rw [Category.assoc, ih, ← Category.assoc, hL, Category.assoc]
  have result := (comm M).symm
  rw [hpow] at result
  simpa using result

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A locally quasi-finite scheme over a field is a disjoint union of finite local schemes.
Finite-dimensional global sections force this union to be finite. -/
@[blueprint "locally_quasi_finite_field_finite_of_finite_sections"]
theorem isFinite_of_locallyQuasiFinite_of_finite_sections
    {K : Type u} [Field K] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (CommRingCat.of K)) [LocallyQuasiFinite g]
    [Algebra K Γ(Y, ⊤)]
    (hg : algebraMap K Γ(Y, ⊤) = ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ g.appTop).hom)
    [Module.Finite K Γ(Y, ⊤)] : IsFinite g := by
  classical
  have : IsLocallyArtinian Y := .of_locallyQuasiFinite g
  have : DiscreteTopology Y := inferInstance
  have : IsArtinianRing Γ(Y, ⊤) := .of_finite K Γ(Y, ⊤)
  have hinj : Function.Injective Y.toSpecΓ := by
    intro x y hxy
    by_contra hne
    let U : Bool → Y.Opens := fun b =>
      if b then ⟨{x}, isOpen_discrete _⟩ else ⟨{x}ᶜ, isOpen_discrete _⟩
    let sf : ∀ b : Bool, Γ(Y, U b) := fun b => if b then 1 else 0
    have hcover : (⊤ : Y.Opens) ≤ ⨆ b, U b := by
      intro z hz
      by_cases hzx : z = x
      · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨true, by simpa [U] using hzx⟩
      · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨false, by simpa [U] using hzx⟩
    have hc : TopCat.Presheaf.IsCompatible Y.presheaf U sf := by
      intro i j
      cases i <;> cases j
      · rfl
      · have he : U false ⊓ U true = ⊥ := by ext z; simp [U]
        have : Subsingleton Γ(Y, U false ⊓ U true) := by rw [he]; infer_instance
        exact Subsingleton.elim _ _
      · have he : U true ⊓ U false = ⊥ := by ext z; simp [U]
        have : Subsingleton Γ(Y, U true ⊓ U false) := by rw [he]; infer_instance
        exact Subsingleton.elim _ _
      · rfl
    obtain ⟨s, hs, _⟩ := Y.sheaf.existsUnique_gluing' U ⊤
      (fun _ => homOfLE le_top) hcover sf hc
    change ∀ i, Y.presheaf.map (homOfLE (show U i ≤ ⊤ from le_top)).op s = sf i at hs
    have htrue : U true ⊓ Y.basicOpen s = U true := by
      rw [← Y.basicOpen_res s (homOfLE (show U true ≤ ⊤ from le_top)).op,
        hs true, show sf true = 1 from rfl, Y.basicOpen_one]
    have hfalse : U false ⊓ Y.basicOpen s = ⊥ := by
      rw [← Y.basicOpen_res s (homOfLE (show U false ≤ ⊤ from le_top)).op,
        hs false, show sf false = 0 from rfl, Y.basicOpen_zero]
    have hxs : x ∈ Y.basicOpen s := by
      have hx : x ∈ U true := by simp [U]
      exact (show x ∈ U true ⊓ Y.basicOpen s from htrue.symm ▸ hx).2
    have hys : y ∉ Y.basicOpen s := by
      intro hy
      have hyU : y ∈ U false := by simpa [U] using Ne.symm hne
      have : y ∈ U false ⊓ Y.basicOpen s := ⟨hyU, hy⟩
      rw [hfalse] at this
      exact this
    rw [← Y.toSpecΓ_preimage_basicOpen s] at hxs hys
    exact hys (show Y.toSpecΓ y ∈ PrimeSpectrum.basicOpen s from hxy ▸ hxs)
  have : Finite Y := Finite.of_injective Y.toSpecΓ hinj
  have : CompactSpace Y := inferInstance
  have : QuasiCompact g := inferInstance
  exact IsFinite.of_locallyQuasiFinite g

end HodgeAtoms

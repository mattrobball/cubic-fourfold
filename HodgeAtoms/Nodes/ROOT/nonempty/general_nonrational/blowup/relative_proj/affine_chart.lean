module
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.affine_chart

open AlgebraicGeometry HomogeneousLocalization CategoryTheory

variable {R A : Type u}
variable [CommRing R] [CommRing A] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- The affine Proj over `Spec R`, equipped with its canonical structure map.
The property records that Mathlib's standard positive-degree charts give the
specified maps to the base. -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup.relative_proj.affine_chart"]
noncomputable def affineProjConstruction :
    { π : Proj 𝒜 ⟶ Spec (CommRingCat.of R) //
      ∀ (f : A) (m : ℕ) (hf : f ∈ 𝒜 m) (hm : 0 < m),
        (Proj.basicOpenIsoSpec 𝒜 f hf hm).inv ≫ (Proj.basicOpen 𝒜 f).ι =
          Proj.awayι 𝒜 f hf hm ∧
        Proj.awayι 𝒜 f hf hm ≫ π =
          Spec.map (CommRingCat.ofHom
            ((fromZeroRingHom 𝒜 (Submonoid.powers f)).comp (algebraMap R (𝒜 0)))) } :=
  ⟨Proj.toSpecCoeff 𝒜, fun f m hf hm =>
    ⟨rfl, by rw [Proj.awayι_toSpecCoeff]⟩⟩

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.affine_chart

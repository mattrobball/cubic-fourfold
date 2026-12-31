module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.Spectral.ProConstructible
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A quasi-compact dominant morphism to an integral scheme hits its generic point. -/
@[blueprint "quasiCompact_dominant_hits_genericPoint"]
theorem quasiCompact_dominant_hits_genericPoint
    {X U : Scheme.{u}} [IrreducibleSpace U] (f : X ⟶ U)
    [QuasiCompact f] [IsDominant f] :
    ∃ x : X, f.base x = genericPoint U := by
  let η : U := genericPoint U
  obtain ⟨_, ⟨V, hVaff, rfl⟩, hηV, -⟩ :=
    U.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ η) isOpen_univ
  letI : IsAffineOpen V := hVaff
  letI : IsAffine (Scheme.Opens.toScheme V) := hVaff
  letI : Nonempty (Scheme.Opens.toScheme V) := ⟨⟨η, hηV⟩⟩
  letI : IrreducibleSpace (Scheme.Opens.toScheme V) :=
    (Scheme.Opens.ι V).isOpenEmbedding.irreducibleSpace
  let ηV : Scheme.Opens.toScheme V := genericPoint (Scheme.Opens.toScheme V)
  have hηVeq : Scheme.Opens.ι V ηV = η := by
    simpa [η] using (genericPoint_eq_of_isOpenImmersion (Scheme.Opens.ι V))
  let fV : Scheme.Opens.toScheme (f ⁻¹ᵁ V) ⟶ Scheme.Opens.toScheme V := f ∣_ V
  have hcompactV : CompactSpace (Scheme.Opens.toScheme V) := by infer_instance
  have hcompact : CompactSpace (Scheme.Opens.toScheme (f ⁻¹ᵁ V)) := by
    exact QuasiCompact.compactSpace_of_compactSpace fV
  obtain ⟨R, g, hg⟩ :=
    (compactSpace_iff_exists (X := Scheme.Opens.toScheme (f ⁻¹ᵁ V))).mp hcompact
  let h : Spec R ⟶ Scheme.Opens.toScheme V := g ≫ fV
  letI : IsDominant fV :=
    IsZariskiLocalAtTarget.restrict (P := @IsDominant) ‹IsDominant f› V
  have hDense : DenseRange h := fV.denseRange.comp hg.denseRange fV.continuous
  have hQC : QuasiCompact h := by infer_instance
  have hPro : TauCeti.IsProConstructible (Set.range h) := by
    simpa only [Set.image_univ] using
      (TauCeti.isProConstructible_univ (X := Spec R)).image h.isSpectralMap
  have hGeneric : IsGenericPoint ηV (closure (Set.range h)) := by
    rw [hDense.closure_range]
    exact genericPoint_spec (Scheme.Opens.toScheme V)
  have hηmem : ηV ∈ Set.range h := hPro.mem_of_isGenericPoint hGeneric
  obtain ⟨x, hx⟩ := hηmem
  refine ⟨Scheme.Opens.ι (f ⁻¹ᵁ V) (g x), ?_⟩
  have hxV : (fV (g x)).val = η := by
    change h x = ηV at hx
    change Scheme.Opens.ι V (fV (g x)) = η
    calc
      Scheme.Opens.ι V (fV (g x)) = Scheme.Opens.ι V (h x) := rfl
      _ = Scheme.Opens.ι V ηV := congrArg (Scheme.Opens.ι V) hx
      _ = η := hηVeq
  change f ((g x).val) = η
  simpa only [fV, morphismRestrict_base_coe] using hxV

end HodgeAtoms.Stack

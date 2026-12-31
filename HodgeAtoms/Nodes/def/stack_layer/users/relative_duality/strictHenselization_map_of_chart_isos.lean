module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RingTheory.StrictHenselization.Map

public noncomputable section

namespace HodgeAtoms

universe u

/-- The strict-henselization square for a map transported between two rings identified
with strict henselizations: by uniqueness of maps of pointed étale colimits
(`TauCeti.StrictHenselization.map_unique`), agreement over the base rings and at the
points already forces the transported map to be the induced strict-henselization map. -/
@[blueprint "strictHenselization_map_of_chart_isos"]
theorem strictHenselization_map_of_chart_isos {A B : Type u} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] {S T : Type (u + 1)} [CommRing S] [CommRing T]
    (ψ : A →+* B)
    (φr : SeparableClosure (IsLocalRing.ResidueField A) →+*
      SeparableClosure (IsLocalRing.ResidueField B))
    (hφr : φr.comp (algebraMap A (SeparableClosure (IsLocalRing.ResidueField A))) =
      (algebraMap B (SeparableClosure (IsLocalRing.ResidueField B))).comp ψ)
    (i₁ : S ≃+* ↥(TauCeti.StrictHenselization.algebra A
      (SeparableClosure (IsLocalRing.ResidueField A))))
    (i₂ : T ≃+* ↥(TauCeti.StrictHenselization.algebra B
      (SeparableClosure (IsLocalRing.ResidueField B))))
    (θ : S →+* T)
    (hbase : (i₂.toRingHom.comp (θ.comp i₁.symm.toRingHom)).comp
        (algebraMap A ↥(TauCeti.StrictHenselization.algebra A
          (SeparableClosure (IsLocalRing.ResidueField A)))) =
      (algebraMap B ↥(TauCeti.StrictHenselization.algebra B
        (SeparableClosure (IsLocalRing.ResidueField B)))).comp ψ)
    (hpoint : (TauCeti.StrictHenselization.toTarget B
        (SeparableClosure (IsLocalRing.ResidueField B))).toRingHom.comp
        (i₂.toRingHom.comp (θ.comp i₁.symm.toRingHom)) =
      φr.comp (TauCeti.StrictHenselization.toTarget A
        (SeparableClosure (IsLocalRing.ResidueField A))).toRingHom) :
    (TauCeti.StrictHenselization.map ψ φr hφr).comp i₁.toRingHom =
      i₂.toRingHom.comp θ := by
  have huniq := TauCeti.StrictHenselization.map_unique ψ φr hφr
    (i₂.toRingHom.comp (θ.comp i₁.symm.toRingHom)) hbase hpoint
  rw [← huniq]
  ext s
  simp

end HodgeAtoms

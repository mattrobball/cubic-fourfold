module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_norm
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.generize_axes
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.specialize_residue

public section
open CategoryTheory AlgebraicGeometry Order TopologicalSpace
namespace HodgeAtoms.Stack

/-- The normalized values compare also at non-generic points of a
smooth overlap. Generizing within the first fibre preserves the second
divisor point since a common parameter still vanishes. -/
theorem regularSpecialization_axisOverlap {K : Type} [Field K]
    (B C P : CommRingCat.{0}) [IsDomain B] [IsDomain C] [IsDomain P]
    [IsLocallyNoetherian (Spec B)] (p : Spec P ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    (f : B ⟶ P) (g : C ⟶ P) (hf : Smooth (Spec.map f))
    (u v : B) (a b : C) (hu : f u = g a) (hv : f v = g b) (ha : a ≠ 0)
    (y : Spec B) (z : Spec C) (hy : coheight y = 1) (hz : coheight z = 1)
    (huy : u ∈ y.asIdeal) (s : (Spec B).residueField y) (t : (Spec C).residueField z)
    (hs : ∀ (w : Spec P) (hw : coheight w = 1) (e : Spec.map f w = y),
      (Spec.map f).residueFieldMap w (((Spec B).residueFieldCongr e).inv s) =
        (regularSpecialization_chartNorm P p (f u) (f v) w hw).choose)
    (ht : ∀ (w : Spec P) (hw : coheight w = 1) (e : Spec.map g w = z),
      (Spec.map g).residueFieldMap w (((Spec C).residueFieldCongr e).inv t) =
        (regularSpecialization_chartNorm P p (g a) (g b) w hw).choose)
    (x : Spec P) (e : Spec.map f x = y) (d : Spec.map g x = z) :
    (Spec.map f).residueFieldMap x (((Spec B).residueFieldCongr e).inv s) =
      (Spec.map g).residueFieldMap x (((Spec C).residueFieldCongr d).inv t) := by
  subst y z
  have : IsLocallyNoetherian (Spec P) := LocallyOfFiniteType.isLocallyNoetherian p
  have : AlgebraicGeometry.IsIntegral (Spec C) :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral (Spec (.of C)))
  have avoid (w : Spec P) (he : Spec.map f w = Spec.map f x) :
      Spec.map g w ≠ genericPoint (Spec C) := by
    intro eq
    have h : u ∈ (Spec.map f w).asIdeal := he.symm ▸ huy
    change f u ∈ w.asIdeal at h
    rw [hu] at h
    change a ∈ (Spec.map g w).asIdeal at h
    rw [eq] at h
    exact ha ((PrimeSpectrum.le_iff_specializes (genericPoint (Spec C) : PrimeSpectrum C)
      (⟨⊥, inferInstance⟩ : PrimeSpectrum C)).mpr
        (genericPoint_specializes (⟨⊥, inferInstance⟩ : PrimeSpectrum C)) h)
  obtain ⟨w, hw, ef, eg, hd⟩ :=
    regularSpecialization_generizeAxes (Spec.map f) (Spec.map g) x hy hz avoid
  apply regularSpecialization_specializeResidue (Spec.map f) (Spec.map g) hw ef eg s t
  rw [hs w hd ef, ht w hd eg, hu, hv]

end HodgeAtoms.Stack

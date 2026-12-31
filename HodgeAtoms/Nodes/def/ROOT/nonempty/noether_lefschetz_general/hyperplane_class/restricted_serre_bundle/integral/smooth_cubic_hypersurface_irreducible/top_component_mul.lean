module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

public section

open MvPolynomial Finset

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral.smooth_cubic_hypersurface_irreducible.top_component_mul"]
theorem «def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral.smooth_cubic_hypersurface_irreducible.top_component_mul»
    {σ R : Type*} [CommRing R] (G H : MvPolynomial σ R) :
    homogeneousComponent (G.totalDegree + H.totalDegree) (G * H) =
      homogeneousComponent G.totalDegree G * homogeneousComponent H.totalDegree H := by
  classical
  ext d
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  simp_rw [coeff_homogeneousComponent]
  trans ∑ x ∈ antidiagonal d, if d.degree = G.totalDegree + H.totalDegree then G.coeff x.1 * H.coeff x.2 else 0
  · by_cases hd : d.degree = G.totalDegree + H.totalDegree <;> simp [hd]
  apply Finset.sum_congr rfl
  rintro ⟨e, f⟩ hef
  have hef : e + f = d := Finset.mem_antidiagonal.mp hef
  have hdeg : e.degree + f.degree = d.degree := by rw [← hef, map_add]
  by_cases he : G.coeff e = 0
  · simp [he]
  by_cases hf : H.coeff f = 0
  · simp [hf]
  have he' : e.degree ≤ G.totalDegree := MvPolynomial.le_totalDegree (mem_support_iff.mpr he)
  have hf' : f.degree ≤ H.totalDegree := MvPolynomial.le_totalDegree (mem_support_iff.mpr hf)
  have hh : d.degree = G.totalDegree + H.totalDegree ↔
      e.degree = G.totalDegree ∧ f.degree = H.totalDegree := by omega
  by_cases hd : d.degree = G.totalDegree + H.totalDegree
  · obtain ⟨h1, h2⟩ := hh.mp hd
    simp [hd, h1, h2]
  · have hn := mt hh.mpr hd
    by_cases h1 : e.degree = G.totalDegree <;> by_cases h2 : f.degree = H.totalDegree <;> simp_all


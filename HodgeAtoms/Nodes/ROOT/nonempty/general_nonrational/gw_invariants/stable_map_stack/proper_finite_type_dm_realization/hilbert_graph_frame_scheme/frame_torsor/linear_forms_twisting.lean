module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.pullback_sections_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.free_bundle_fibre_iso.affine_o1_section
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic

public section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

private theorem bijective_toTwistingSheaf_top_mvPolynomial_of_unique (J R : Type u) [Unique J]
    [CommRing R] :
    Function.Bijective (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule J R)
      (n := 1) (j := 1) rfl ⊤) := by
  set grading := MvPolynomial.homogeneousSubmodule J R with hgrading
  have hfX : MvPolynomial.X (default : J) ∈ grading 1 := MvPolynomial.isHomogeneous_X _ _
  have hmono : ∀ (d : ℕ) (r : MvPolynomial J R), r ∈ grading d →
      r = r.coeff (Finsupp.single default d) • MvPolynomial.X (default : J) ^ d := by
    intro d r hr
    have hrhom : r.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d r).1 hr
    apply MvPolynomial.ext
    intro m
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X_pow]
    by_cases hm : Finsupp.single (default : J) d = m
    · rw [if_pos hm, ← hm, smul_eq_mul, mul_one]
    · rw [if_neg hm, smul_zero]
      by_contra hne
      apply hm
      have h2 := hrhom hne
      have hm1 : m = Finsupp.single default (m default) := Finsupp.unique_single m
      rw [hm1, Finsupp.weight_single] at h2
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at h2
      rw [hm1, h2]
  refine ⟨(injective_iff_map_eq_zero _).mpr fun r hr => ?_, fun s => ?_⟩
  · have e := congrArg ((Proj.twistingSheaf grading 1).presheaf.map
      (homOfLE (le_top (a := Proj.basicOpen grading (MvPolynomial.X (default : J))))).op) hr
    rw [Proj.res_toTwistingSheaf, map_zero, Proj.toTwistingSheaf_eq_const,
      Proj.twistingSheaf.const_eq_zero_iff (HomogeneousIdeal.mem_irrelevant_of_mem grading
        one_pos hfX)] at e
    obtain ⟨N, hN⟩ := e
    have hr1 := hmono 1 r.1 r.2
    rw [hr1] at hN
    have hc0 : r.1.coeff (Finsupp.single default 1) = 0 := by
      have hcoeff := congrArg
        (fun p : MvPolynomial J R => p.coeff (Finsupp.single (default : J) (N + 1))) hN
      simpa [mul_smul_comm, ← pow_succ, MvPolynomial.coeff_X_pow] using hcoeff
    exact Subtype.ext (by rw [hr1, hc0, zero_smul]; rfl)
  · obtain ⟨k, j, hj, r, hr, hs⟩ := Proj.twistingSheaf.exists_eq_const_basicOpen hfX one_pos
      ((Proj.twistingSheaf grading 1).presheaf.map (homOfLE le_top).op s)
    have hjk : j = k + 1 := by omega
    subst hjk
    have hc := hmono (k + 1) r hr
    set c := r.coeff (Finsupp.single (default : J) (k + 1))
    have hXtop : Proj.basicOpen grading (MvPolynomial.X (default : J)) = ⊤ :=
      AlgebraicGeometry.Proj.basicOpen_X_eq_top R J
    refine ⟨⟨c • MvPolynomial.X (default : J), (grading 1).smul_mem c hfX⟩, ?_⟩
    have hres : (Proj.twistingSheaf grading 1).presheaf.map
          (homOfLE (le_top (a := Proj.basicOpen grading (MvPolynomial.X (default : J))))).op s =
        (Proj.twistingSheaf grading 1).presheaf.map
          (homOfLE (le_top (a := Proj.basicOpen grading (MvPolynomial.X (default : J))))).op
          (Proj.toTwistingSheaf grading (n := 1) (j := 1) rfl ⊤
            ⟨c • MvPolynomial.X (default : J), (grading 1).smul_mem c hfX⟩) := by
      rw [hs, Proj.res_toTwistingSheaf, Proj.toTwistingSheaf_eq_const]
      exact (Proj.twistingSheaf.const_eq_const_iff
        (HomogeneousIdeal.mem_irrelevant_of_mem grading one_pos hfX) _ _ _ _ _ _ _ _).2
        ⟨1, by
          change MvPolynomial.X default ^ 1 *
            (1 * r - MvPolynomial.X default ^ k * (c • MvPolynomial.X default)) = 0
          rw [one_mul, mul_smul_comm, ← pow_succ, ← hc, sub_self, mul_zero]⟩
    have hinj : Function.Injective
        ((Proj.twistingSheaf grading 1).presheaf.map
          (homOfLE (le_top (a := Proj.basicOpen grading (MvPolynomial.X (default : J))))).op) := by
      have : IsIso (homOfLE (le_top (a := Proj.basicOpen grading (MvPolynomial.X (default : J))))) :=
        ⟨homOfLE hXtop.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      exact (ConcreteCategory.bijective_of_isIso _).injective
    exact (hinj hres).symm

private theorem bijective_toTwistingSheaf_top_mvPolynomial_of_nontrivial (J R : Type u)
    [Nontrivial J] [CommRing R] :
    Function.Bijective (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule J R)
      (n := 1) (j := 1) rfl ⊤) := by
  let bJ : Module.Basis J R (J →₀ R) := Finsupp.basisSingleOne
  let eMv := SymmetricAlgebra.equivMvPolynomial bJ
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (J →₀ R)
  let grading := MvPolynomial.homogeneousSubmodule J R
  let f : 𝒜 →+*ᵍ grading :=
    { toRingHom := eMv.toRingEquiv.toRingHom
      map_mem := fun {n x} hx =>
        (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R (J →₀ R) bJ n x).2 hx }
  have hsymm : ∀ (n : ℕ) (y : MvPolynomial J R), y ∈ grading n → eMv.symm y ∈ 𝒜 n := by
    intro n y hy
    refine (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R (J →₀ R) bJ n
      (eMv.symm y)).1 ?_
    have : eMv (eMv.symm y) = y := eMv.apply_symm_apply y
    change (eMv (eMv.symm y)).IsHomogeneous n
    rw [this]
    exact (MvPolynomial.mem_homogeneousSubmodule n y).1 hy
  let gθ : grading →+*ᵍ 𝒜 :=
    { toRingHom := eMv.symm.toRingEquiv.toRingHom
      map_mem := fun {n x} hx => hsymm n x hx }
  have hf : HomogeneousIdeal.irrelevant grading ≤
      HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant 𝒜) :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective f eMv.surjective
  have ha : ∀ i, SymmetricAlgebra.ι R (J →₀ R) (bJ i) ∈ 𝒜 1 :=
    fun i => TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule _ _ (bJ i)
  have hcover : ⨆ i, Proj.basicOpen 𝒜 (SymmetricAlgebra.ι R (J →₀ R) (bJ i)) = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R (J →₀ R) bJ bJ.span_eq
  let iso1 := Proj.pullbackTwistingSheafIso f hf
    (fun i => SymmetricAlgebra.ι R (J →₀ R) (bJ i)) ha hcover 1
  have : IsIso (Proj.map f hf) := by
    let θ := Proj.mapIso f gθ eMv.apply_symm_apply eMv.symm_apply_apply
    have hθ : θ.hom = Proj.map f hf := Proj.mapIso_hom f _ _ _
    rw [← hθ]
    infer_instance
  have hP : Function.Bijective (fun s => iso1.hom.app ⊤
      ((Proj.map f hf).pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ le_top s)) :=
    (ConcreteCategory.bijective_of_isIso (iso1.hom.app ⊤)).comp
      (bijective_pullbackSectionsLE_top (Proj.map f hf) _ _)
  have hA : Function.Bijective (Proj.toTwistingSheaf 𝒜 (n := 1) (j := 1) rfl ⊤) :=
    TauCeti.SymmetricAlgebra.bijective_toTwistingSheaf_top 1 bJ
  let e1 : 𝒜 1 → grading 1 := fun x => ⟨f x.1, Graded.map_mem f x.2⟩
  have he1 : Function.Bijective e1 :=
    ⟨fun x y h => Subtype.ext (eMv.injective (congrArg Subtype.val h)),
      fun y => ⟨⟨eMv.symm y.1, hsymm 1 y.1 y.2⟩, Subtype.ext (eMv.apply_symm_apply _)⟩⟩
  have hcomp : (Proj.toTwistingSheaf grading (n := 1) (j := 1) rfl ⊤) ∘ e1 =
      (fun s => iso1.hom.app ⊤
        ((Proj.map f hf).pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ le_top s)) ∘
      (Proj.toTwistingSheaf 𝒜 (n := 1) (j := 1) rfl ⊤) :=
    funext fun x =>
      (pullbackTwistingSheafIso_hom_app_toTwistingSheaf_top f hf _ ha hcover x).symm
  have h := hP.comp hA
  rw [← hcomp] at h
  exact (Function.Bijective.of_comp_iff _ he1).1 h

/-- On the projective spectrum of a polynomial ring in a nonempty set of variables, the map
`r ↦ r / 1` from linear forms to the global sections of `𝒪(1)` is bijective. -/
@[blueprint "mv_polynomial_linear_forms_global_sections"]
theorem bijective_toTwistingSheaf_top_mvPolynomial (J R : Type u) [Nonempty J] [CommRing R] :
    Function.Bijective (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule J R)
      (n := 1) (j := 1) rfl ⊤) := by
  rcases subsingleton_or_nontrivial J with h | h
  · have : Unique J := uniqueOfSubsingleton (Classical.arbitrary J)
    exact bijective_toTwistingSheaf_top_mvPolynomial_of_unique J R
  · exact bijective_toTwistingSheaf_top_mvPolynomial_of_nontrivial J R

end HodgeAtoms

module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.child2
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.child2.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.child3.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.finite_dimension_and_empty_cases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.proj_laurent_monomial_eq_const
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.projective_space_coherent_cohomology_finite.child1.twists
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.MvPolynomial.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped BigOperators

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma globalSectionsSmul_projLaurentMonomialSection_top (N : ℕ) (k : ℤ)
    (e : Fin (N + 1) → ℤ) (he : ∑ i, e i = k)
    (W : (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)).Opens)
    (hW : ∀ i, e i < 0 →
      W ≤ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i))
    (c : ℂ) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    let p := Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))
    letI : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
    let F := Proj.twistingSheaf A k
    ((F.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections ℂ (Proj A) c)).app W)
        (projLaurentMonomialSection N k e he W hW 1) =
      projLaurentMonomialSection N k e he W hW c := by
  intro A p F
  let : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
  apply Proj.twistingSheaf.ext
  intro y
  have h1 : (((F.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections ℂ (Proj A) c)).app W)
      (projLaurentMonomialSection N k e he W hW 1)).val y =
      (((Proj A).presheaf.map (homOfLE le_top).op
        (Scheme.Modules.baseRingToGlobalSections ℂ (Proj A) c)).val y).val *
      (projLaurentMonomialSection N k e he W hW 1).val y := by
    rw [Scheme.Modules.globalSectionsSmul_app]
    exact Proj.twistingSheaf.smul_apply _ _ y
  rw [h1, projLaurentMonomialSection_eq_const, projLaurentMonomialSection_eq_const]
  erw [Proj.twistingSheaf.const_apply, Proj.twistingSheaf.const_apply]
  have hc : (((Proj A).presheaf.map (homOfLE le_top).op
      (Scheme.Modules.baseRingToGlobalSections ℂ (Proj A) c)).val y).val =
      Localization.mk (MvPolynomial.C c) 1 := by
    have hι : (Proj.basicOpen A (1 : MvPolynomial (Fin (N + 1)) ℂ)).ι ≫ Proj.toSpecZero A =
        Proj.basicOpenToSpec A (1 : MvPolynomial (Fin (N + 1)) ℂ) ≫
          Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom A _)) := by
      rw [Proj.toSpecZero]
      have h1 : (Proj.basicOpen A (1 : MvPolynomial (Fin (N + 1)) ℂ)).ι =
          (Scheme.isoOfEq (Proj A) (Proj.basicOpen_one A)).hom ≫ (Scheme.topIso (Proj A)).hom := by
        simp [Scheme.isoOfEq, Scheme.topIso]
      rw [h1, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
    have hι_app : (Scheme.ΓSpecIso (.of (A 0))).inv ≫ (Proj.toSpecZero A).appTop ≫
        (Proj A).presheaf.map (homOfLE le_top).op =
        CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom A _) ≫
          Proj.awayToSection A (1 : MvPolynomial (Fin (N + 1)) ℂ) := by
      rw [← cancel_mono (Proj.basicOpen A (1 : MvPolynomial (Fin (N + 1)) ℂ)).topIso.inv]
      have htop : (Proj.basicOpen A (1 : MvPolynomial (Fin (N + 1)) ℂ)).ι.appTop =
          (Proj A).presheaf.map (homOfLE le_top).op ≫
            (Proj.basicOpen A (1 : MvPolynomial (Fin (N + 1)) ℂ)).topIso.inv := by
        simp only [Scheme.Opens.ι_appTop, Scheme.Opens.topIso]
        rfl
      calc (Scheme.ΓSpecIso (.of (A 0))).inv ≫ ((Proj.toSpecZero A).appTop ≫
            (Proj A).presheaf.map (homOfLE le_top).op) ≫
            (Proj.basicOpen A (1 : MvPolynomial (Fin (N + 1)) ℂ)).topIso.inv
          = (Scheme.ΓSpecIso (.of (A 0))).inv ≫ ((Proj.basicOpen A (1 : MvPolynomial (Fin (N + 1)) ℂ)).ι ≫
              Proj.toSpecZero A).appTop := by
            rw [Scheme.Hom.comp_appTop, htop, Category.assoc]
        _ = (Scheme.ΓSpecIso (.of (A 0))).inv ≫
              (Proj.basicOpenToSpec A (1 : MvPolynomial (Fin (N + 1)) ℂ) ≫
                Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom A _))).appTop := by
            rw [hι]
        _ = CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom A _) ≫
              Proj.awayToSection A (1 : MvPolynomial (Fin (N + 1)) ℂ) ≫
              (Proj.basicOpen A (1 : MvPolynomial (Fin (N + 1)) ℂ)).topIso.inv := by
            rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
              Category.assoc, Proj.basicOpenToSpec, Scheme.Hom.comp_appTop,
              ← Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.Opens.toSpecΓ_appTop,
              Iso.inv_hom_id_assoc]
        _ = (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom A _) ≫
              Proj.awayToSection A (1 : MvPolynomial (Fin (N + 1)) ℂ)) ≫
              (Proj.basicOpen A (1 : MvPolynomial (Fin (N + 1)) ℂ)).topIso.inv := by
            rw [Category.assoc]
    have hsec : (Proj A).presheaf.map (homOfLE le_top).op
          (Scheme.Modules.baseRingToGlobalSections ℂ (Proj A) c) =
        (Proj A).presheaf.map (homOfLE (fun z _ => z.isPrime.one_notMem :
            W ≤ Proj.basicOpen A (1 : MvPolynomial (Fin (N + 1)) ℂ))).op
          (Proj.awayToSection A (1 : MvPolynomial (Fin (N + 1)) ℂ)
            (HomogeneousLocalization.fromZeroRingHom A _ (algebraMap ℂ (A 0) c))) := by
      rw [Scheme.Modules.baseRingToGlobalSections_apply]
      have hp : (Proj A) ↘ Spec (.of ℂ) = Proj.toSpecZero A ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0))) := rfl
      rw [hp, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      have hnat := ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ (A 0)))) c
      rw [show (Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c) =
        (Scheme.ΓSpecIso (.of (A 0))).inv (algebraMap ℂ (A 0) c) from hnat.symm]
      have hres := ConcreteCategory.congr_hom hι_app (algebraMap ℂ (A 0) c)
      change ((Proj A).presheaf.map (homOfLE le_top).op) _ =
        ((Proj A).presheaf.map (homOfLE _).op)
          ((CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom A _) ≫
            Proj.awayToSection A (1 : MvPolynomial (Fin (N + 1)) ℂ)) (algebraMap ℂ (A 0) c))
      rw [← hres]
      change ((Proj A).presheaf.map (homOfLE le_top).op) _ =
        ((Proj A).presheaf.map (homOfLE le_top).op ≫ (Proj A).presheaf.map (homOfLE _).op) _
      rw [← Functor.map_comp]
      rfl
    rw [hsec]
    change (((ProjectiveSpectrum.Proj.awayToSection A (1 : MvPolynomial (Fin (N + 1)) ℂ)).hom'
      (HomogeneousLocalization.fromZeroRingHom A _ (algebraMap ℂ (A 0) c))).val
        ⟨y.1, y.1.isPrime.one_notMem⟩).val = Localization.mk (MvPolynomial.C c) 1
    rw [ProjectiveSpectrum.Proj.awayToSection_apply]
    change IsLocalization.map _ (RingHom.id _) _ (Localization.mk (MvPolynomial.C c) 1) =
      Localization.mk (MvPolynomial.C c) 1
    rw [Localization.mk_eq_mk', Localization.mk_eq_mk', IsLocalization.map_mk']
    rfl
  rw [hc, Localization.mk_mul, one_mul, one_smul, MvPolynomial.C_mul']

private lemma proj_twistingSheaf_const_sum_den {N : ℕ} {k : ℤ} {ι : Type*} (s : Finset ι)
    {d j : ℕ} (h : (j : ℤ) = (d : ℕ) + k)
    (den : MvPolynomial (Fin (N + 1)) ℂ)
    (hden : den ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ d)
    (r : ι → MvPolynomial (Fin (N + 1)) ℂ)
    (hr : ∀ i, r i ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ j)
    (W : (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)).Opens)
    (hW : W ≤ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) den) :
    ∑ i ∈ s, Proj.twistingSheaf.const (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)
        h (r i) den (hr i) hden W hW =
      Proj.twistingSheaf.const (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)
        h (∑ i ∈ s, r i) den (Submodule.sum_mem _ fun i _ => hr i) hden W hW := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Proj.twistingSheaf.const_zero h den (zero_mem _) hden hW).symm
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [ih]
    exact Proj.twistingSheaf.const_add h _ _ _ _ _ hden hW

private lemma ab_exists_d_eq_of_homologyπ_eq_zero (C : CochainComplex AddCommGrpCat.{0} ℕ)
    (n : ℕ) (x : C.cycles (n + 1)) (hx : (C.homologyπ (n + 1)).hom x = 0) :
    ∃ w : C.X n, (C.d n (n + 1)).hom w = (C.iCycles (n + 1)).hom x := by
  let S := C.sc (n + 1)
  let h := S.abLeftHomologyData
  have h1 : h.π (h.cyclesIso.hom x) = 0 := by
    have hcomp := ConcreteCategory.congr_hom h.homologyπ_comp_homologyIso_hom x
    have h0 : h.homologyIso.hom (S.homologyπ x) = 0 := by
      change h.homologyIso.hom ((C.homologyπ (n + 1)).hom x) = 0
      rw [hx, map_zero]
    exact (ConcreteCategory.comp_apply _ _ x).symm.trans (hcomp.symm.trans h0)
  rw [show h.π = AddCommGrpCat.ofHom (QuotientAddGroup.mk' _) from rfl] at h1
  change QuotientAddGroup.mk (h.cyclesIso.hom x) = 0 at h1
  rw [QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range] at h1
  obtain ⟨w₀, hw₀⟩ := h1
  have hprev : (ComplexShape.up ℕ).prev (n + 1) = n :=
    (ComplexShape.up ℕ).prev_eq' (rfl : (ComplexShape.up ℕ).Rel n (n + 1))
  let w : C.X n := (C.XIsoOfEq hprev).hom.hom w₀
  refine ⟨w, ?_⟩
  have h2 := congrArg (fun z : AddMonoidHom.ker S.g.hom => S.iCycles (S.abCyclesIso.inv z)) hw₀
  rw [ShortComplex.abCyclesIso_inv_apply_iCycles, ShortComplex.abCyclesIso_inv_apply_iCycles] at h2
  have h3 : S.iCycles (S.abCyclesIso.inv (h.cyclesIso.hom x)) = S.iCycles x := by
    have hinv : S.abCyclesIso.inv (h.cyclesIso.hom x) = x := by
      have := ConcreteCategory.congr_hom h.cyclesIso.hom_inv_id x
      exact (ConcreteCategory.comp_apply _ _ x).symm.trans this
    rw [hinv]
  have hSf : S.f.hom w₀ = S.iCycles.hom x :=
    h2.trans ((ShortComplex.abCyclesIso_inv_apply_iCycles S (h.cyclesIso.hom x)).symm.trans h3)
  have hd_aux : ∀ p (hp : p = n), (C.XIsoOfEq hp).hom ≫ C.d n (n + 1) = C.d p (n + 1) := by
    rintro _ rfl
    simp
  have hd : (C.XIsoOfEq hprev).hom ≫ C.d n (n + 1) = S.f := hd_aux _ hprev
  exact (ConcreteCategory.congr_hom hd w₀).trans hSf

private lemma proj_finset_inf_basicOpen {N : ℕ} (s : Finset (Fin (N + 1))) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    s.inf (fun i => Proj.basicOpen A (MvPolynomial.X i)) =
      Proj.basicOpen A (∏ i ∈ s, MvPolynomial.X i) := by
  intro A
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.inf_insert, ih, Finset.prod_insert hi, Proj.basicOpen_mul]

private lemma top_finrank (n : ℕ) (k : ℤ) :
    let N := n + 1
    let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    let p := Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))
    letI : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
    let F := Proj.twistingSheaf A k
    Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F N) =
      Nat.card (TauCeti.SymmetricAlgebra.negativeExponents (Fin (N + 1)) k) := by
  intro N A p F
  let : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
  let bSym := Pi.basisFun ℂ (Fin (N + 1))
  let comparison := basisProjComparison ℂ (Fin (N + 1) → ℂ) (Fin (N + 1)) bSym
  have hp_eq : (relativeProjOverComplex (R := ℂ) (A := MvPolynomial (Fin (N + 1)) ℂ)
      (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)).hom = p := by
    dsimp only [relativeProjOverComplex, p]
    exact Proj.toSpecCoeff_def _
  have : comparison.inv.IsOver (Spec (.of ℂ)) :=
    ⟨by
      have h0 := (projMvPolynomialIsoProjSym_inv_isOver ℂ N).1
      change comparison.inv ≫ p = _
      rw [← hp_eq]
      exact h0⟩
  obtain ⟨τ⟩ := twistingSheaf_iso_pushforward_projSym ℂ N k
  let e1 := Scheme.Modules.cohomologyBaseLinearEquivOfIso ℂ τ N
  let e2 := comparison.inv.cohomologyPushforwardBaseLinearEquiv ℂ
    (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin (N + 1) → ℂ)) k) N
  rw [(e1.trans e2).finrank_eq]
  exact bSym.finrank_cohomology_top_twistingSheaf k (n := n) (by simp [N])

private lemma top_coboundary_representation (n : ℕ) (k : ℤ)
    (w : ((cechComplexFunctor (A := AddCommGrpCat.{0})
      (fun i : Fin (n + 2) => Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) ℂ)
        (MvPolynomial.X i))).obj
      ((SheafOfModules.toSheaf
        (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) ℂ)).ringCatSheaf).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 2)) ℂ) k)).obj).X n) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (n + 2)) ℂ
    let F := Proj.twistingSheaf A k
    let U : Fin (n + 2) → (Proj A).Opens := fun i => Proj.basicOpen A (MvPolynomial.X i)
    let P := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F).obj
    let C : CochainComplex AddCommGrpCat.{0} ℕ := (cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj P
    let W : (Proj A).Opens := ∏ᶜ fun j : Fin (n + 2) => U j
    let g_m : Fin (n + 2) → MvPolynomial (Fin (n + 2)) ℂ :=
      fun m => ∏ i ∈ Finset.univ.erase m, MvPolynomial.X i
    ∃ (t_m : Fin (n + 2) → ℕ)
      (j_m : Fin (n + 2) → ℕ)
      (h_m : ∀ m, (j_m m : ℤ) = (t_m m * (n + 1) : ℕ) + k)
      (r_m : Fin (n + 2) → MvPolynomial (Fin (n + 2)) ℂ)
      (hr_m : ∀ m, r_m m ∈ A (j_m m)),
      (Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => P.obj (op (∏ᶜ fun j => U (y j)))) id).hom
        ((C.d n (n + 1)).hom w) =
      ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) •
        Proj.twistingSheaf.const (h_m m) (r_m m) ((g_m m) ^ (t_m m)) (hr_m m)
          (by
            have hgm : g_m m ∈ A (n + 1) := by
              have hcard_erase : (Finset.univ.erase m : Finset (Fin (n + 2))).card = n + 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
                omega
              have hhom : (g_m m).IsHomogeneous (Finset.univ.erase m : Finset (Fin (n + 2))).card := by
                simpa [g_m] using MvPolynomial.IsHomogeneous.prod (Finset.univ.erase m)
                  (fun i => (MvPolynomial.X i : MvPolynomial (Fin (n + 2)) ℂ)) (fun _ => 1)
                  (fun i _ => MvPolynomial.isHomogeneous_X ℂ i)
              rwa [hcard_erase] at hhom
            have hpow := SetLike.pow_mem_graded (t_m m) hgm
            rwa [nsmul_eq_mul] at hpow)
          W (by
            have hWeq : W = Proj.basicOpen A (∏ i : Fin (n + 2), MvPolynomial.X i) := by
              have h1 : W = Finset.univ.inf U := by
                apply le_antisymm
                · exact Finset.le_inf fun i _ => leOfHom (Pi.π (fun j => U j) i)
                · exact leOfHom (Pi.lift fun i => homOfLE (Finset.inf_le (Finset.mem_univ i)))
              exact h1.trans (proj_finset_inf_basicOpen (N := n + 1) Finset.univ)
            intro y hy hpow
            have hmem := y.isPrime.mem_of_pow_mem (t_m m) hpow
            have hprod_le : W ≤ Proj.basicOpen A (g_m m) := by
              rw [hWeq]
              intro z hz hgz
              obtain ⟨q, hq⟩ := Finset.prod_dvd_prod_of_subset _ _
                (fun i : Fin (n + 2) => (MvPolynomial.X i : MvPolynomial (Fin (n + 2)) ℂ))
                (Finset.erase_subset m Finset.univ)
              exact hz (hq ▸ z.asHomogeneousIdeal.toIdeal.mul_mem_right q hgz)
            exact hprod_le hy hmem) := by
  intro A F U P C W g_m
  have hWeq : W = Proj.basicOpen A (∏ i : Fin (n + 2), MvPolynomial.X i) := by
    have h1 : W = Finset.univ.inf U := by
      apply le_antisymm
      · exact Finset.le_inf fun i _ => leOfHom (Pi.π (fun j => U j) i)
      · exact leOfHom (Pi.lift fun i => homOfLE (Finset.inf_le (Finset.mem_univ i)))
    exact h1.trans (proj_finset_inf_basicOpen (N := n + 1) Finset.univ)
  have hgm_mem (m : Fin (n + 2)) : g_m m ∈ A (n + 1) := by
    have hcard_erase : (Finset.univ.erase m : Finset (Fin (n + 2))).card = n + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
      omega
    have hhom : (g_m m).IsHomogeneous (Finset.univ.erase m : Finset (Fin (n + 2))).card := by
      simpa [g_m] using MvPolynomial.IsHomogeneous.prod (Finset.univ.erase m)
        (fun i => (MvPolynomial.X i : MvPolynomial (Fin (n + 2)) ℂ)) (fun _ => 1)
        (fun i _ => MvPolynomial.isHomogeneous_X ℂ i)
    rwa [hcard_erase] at hhom
  have hcomp_d :=
    TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_cechXIso_hom_π U P n (id : Fin (n + 2) → Fin (n + 2))
  have hopen_m (m : Fin (n + 2)) :
      (∏ᶜ fun j : Fin (n + 1) => U (m.succAbove j)) = Proj.basicOpen A (g_m m) := by
    have h1 : (∏ᶜ fun j : Fin (n + 1) => U (m.succAbove j)) = (Finset.univ.erase m).inf U := by
      apply le_antisymm
      · apply Finset.le_inf
        intro i hi
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hi)
        have := leOfHom (Pi.π (fun j : Fin (n + 1) => U (m.succAbove j)) j)
        simpa [hj] using this
      · exact leOfHom (Pi.lift fun j => homOfLE (Finset.inf_le
          (Finset.mem_erase.mpr ⟨Fin.succAbove_ne m j, Finset.mem_univ _⟩)))
    exact h1.trans (proj_finset_inf_basicOpen (N := n + 1) (Finset.univ.erase m))
  let wm (m : Fin (n + 2)) : Γ(F, Proj.basicOpen A (g_m m)) :=
    F.presheaf.map (eqToHom (hopen_m m).symm).op
      (((TauCeti.CategoryTheory.cechXIso U P n).hom ≫
        Pi.π (fun y : Fin (n + 1) → Fin (n + 2) => P.obj (op (∏ᶜ fun j => U (y j))))
          (m.succAbove)).hom w)
  choose t_m j_m h_m r_m hr_m hwm using fun m =>
    Proj.twistingSheaf.exists_eq_const_basicOpen (hgm_mem m) (Nat.succ_pos n) (wm m)
  refine ⟨t_m, j_m, h_m, r_m, hr_m, ?_⟩
  have hcomp_w := ConcreteCategory.congr_hom hcomp_d w
  have hL_eq : (Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => P.obj (op (∏ᶜ fun j => U (y j)))) id).hom
      ((C.d n (n + 1)).hom w) =
      (C.d n (n + 1) ≫ (TauCeti.CategoryTheory.cechXIso U P (n + 1)).hom ≫
        Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => P.obj (op (∏ᶜ fun j => U (y j)))) id).hom w := by
    rw [TauCeti.CategoryTheory.cechXIso_hom_π]
    rfl
  rw [hL_eq, hcomp_w]
  have hsum_hom : ∀ (s : Finset (Fin (n + 2)))
      (f : Fin (n + 2) → (C.X n ⟶ P.obj (op W))),
      (∑ m ∈ s, f m).hom w = ∑ m ∈ s, (f m).hom w := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (AddMonoidHom.add_apply _ _ w).trans (congrArg _ ih)
  have hsum_apply :
      (∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) •
        ((TauCeti.CategoryTheory.cechXIso U P n).hom ≫
          Pi.π (fun y : Fin (n + 1) → Fin (n + 2) => P.obj (op (∏ᶜ fun j => U (y j))))
            (id ∘ m.succAbove) ≫
          P.map (Pi.lift fun y => Pi.π (fun j => U (id j)) (m.succAbove y)).op)).hom w =
      ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) •
        (P.map (Pi.lift fun y => Pi.π (fun j => U j) (m.succAbove y)).op).hom
          (((TauCeti.CategoryTheory.cechXIso U P n).hom ≫
            Pi.π (fun y : Fin (n + 1) → Fin (n + 2) => P.obj (op (∏ᶜ fun j => U (y j))))
              m.succAbove).hom w) := by
    rw [hsum_hom]
    refine Finset.sum_congr rfl fun m _ => ?_
    rfl
  rw [hsum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  have hle_m : W ≤ Proj.basicOpen A (g_m m) := by
    rw [hWeq]
    intro z hz hgz
    obtain ⟨q, hq⟩ := Finset.prod_dvd_prod_of_subset _ _
      (fun i : Fin (n + 2) => (MvPolynomial.X i : MvPolynomial (Fin (n + 2)) ℂ))
      (Finset.erase_subset m Finset.univ)
    exact hz (hq ▸ z.asHomogeneousIdeal.toIdeal.mul_mem_right q hgz)
  have hwm' : F.presheaf.map (homOfLE hle_m).op (wm m) =
      Proj.twistingSheaf.const (h_m m) (r_m m) ((g_m m) ^ (t_m m)) (hr_m m)
        (by have hpow := SetLike.pow_mem_graded (t_m m) (hgm_mem m); rwa [nsmul_eq_mul] at hpow)
        W (fun y hy hpow => hle_m hy (y.isPrime.mem_of_pow_mem (t_m m) hpow)) :=
    congrArg (F.presheaf.map (homOfLE hle_m).op) (hwm m)
  refine (Eq.trans ?_ hwm')
  change (F.presheaf.map (Pi.lift fun y => Pi.π (fun j => U j) (m.succAbove y)).op).hom _ =
    (F.presheaf.map (eqToHom (hopen_m m).symm).op ≫ F.presheaf.map (homOfLE hle_m).op).hom _
  rw [← Functor.map_comp]
  rfl

private lemma top_polynomial_coeff_zero (N : ℕ) (hN : 1 ≤ N) (k : ℤ)
    (c : {a : Fin (N + 1) → ℤ // (∀ j, a j < 0) ∧ (∑ j, a j) = k} → ℂ)
    [Fintype {a : Fin (N + 1) → ℤ // (∀ j, a j < 0) ∧ (∑ j, a j) = k}]
    (t_m j_m : Fin (N + 1) → ℕ)
    (h_m : ∀ m, (j_m m : ℤ) = (t_m m * N : ℕ) + k)
    (r_m : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℂ)
    (hr_m : ∀ m, r_m m ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ (j_m m))
    (hsec_eq :
      let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
      let U : Fin (N + 1) → (Proj A).Opens := fun i => Proj.basicOpen A (MvPolynomial.X i)
      let W : (Proj A).Opens := ∏ᶜ fun j : Fin (N + 1) => U j
      let g_m : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℂ :=
        fun m => ∏ i ∈ Finset.univ.erase m, MvPolynomial.X i
      ∑ m : Fin (N + 1), (-1 : ℤ) ^ (m : ℕ) •
        Proj.twistingSheaf.const (h_m m) (r_m m) ((g_m m) ^ (t_m m)) (hr_m m)
          (by
            have hgm : g_m m ∈ A N := by
              have hcard_erase : (Finset.univ.erase m : Finset (Fin (N + 1))).card = N := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
                omega
              have hhom : (g_m m).IsHomogeneous (Finset.univ.erase m : Finset (Fin (N + 1))).card := by
                simpa [g_m] using MvPolynomial.IsHomogeneous.prod (Finset.univ.erase m)
                  (fun i => (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ)) (fun _ => 1)
                  (fun i _ => MvPolynomial.isHomogeneous_X ℂ i)
              rwa [hcard_erase] at hhom
            have hpow := SetLike.pow_mem_graded (t_m m) hgm
            rwa [nsmul_eq_mul] at hpow)
          W (by
            have hWeq : W = Proj.basicOpen A (∏ i : Fin (N + 1), MvPolynomial.X i) := by
              have h1 : W = Finset.univ.inf U := by
                apply le_antisymm
                · exact Finset.le_inf fun i _ => leOfHom (Pi.π (fun j => U j) i)
                · exact leOfHom (Pi.lift fun i => homOfLE (Finset.inf_le (Finset.mem_univ i)))
              exact h1.trans (proj_finset_inf_basicOpen Finset.univ)
            intro y hy hpow
            have hmem := y.isPrime.mem_of_pow_mem (t_m m) hpow
            have hprod_le : W ≤ Proj.basicOpen A (g_m m) := by
              rw [hWeq]
              intro z hz hgz
              obtain ⟨q, hq⟩ := Finset.prod_dvd_prod_of_subset _ _
                (fun i : Fin (N + 1) => (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ))
                (Finset.erase_subset m Finset.univ)
              exact hz (hq ▸ z.asHomogeneousIdeal.toIdeal.mul_mem_right q hgz)
            exact hprod_le hy hmem) =
      ∑ a : {a : Fin (N + 1) → ℤ // (∀ j, a j < 0) ∧ (∑ j, a j) = k},
        projLaurentMonomialSection N k a.1 a.2.2 W
          (fun i _ => leOfHom (Pi.π (fun j => U j) i)) (c a)) :
    ∀ a, c a = 0 := by
  let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
  let F := Proj.twistingSheaf A k
  let U : Fin (N + 1) → (Proj A).Opens := fun i => Proj.basicOpen A (MvPolynomial.X i)
  let W : (Proj A).Opens := ∏ᶜ fun j : Fin (N + 1) => U j
  let Eₙ := {a : Fin (N + 1) → ℤ // (∀ j, a j < 0) ∧ (∑ j, a j) = k}
  let g_m : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℂ :=
    fun m => ∏ i ∈ Finset.univ.erase m, MvPolynomial.X i
  let Xprod : MvPolynomial (Fin (N + 1)) ℂ := ∏ i : Fin (N + 1), MvPolynomial.X i
  have hWeq : W = Proj.basicOpen A Xprod := by
    have h1 : W = Finset.univ.inf U := by
      apply le_antisymm
      · exact Finset.le_inf fun i _ => leOfHom (Pi.π (fun j => U j) i)
      · exact leOfHom (Pi.lift fun i => homOfLE (Finset.inf_le (Finset.mem_univ i)))
    exact h1.trans (proj_finset_inf_basicOpen Finset.univ)
  let M : ℕ :=
    (Finset.univ.sup fun a : Eₙ => Finset.univ.sup fun i : Fin (N + 1) => (-a.1 i).toNat) +
    (Finset.univ.sup fun m : Fin (N + 1) => t_m m) + 1
  have hMa (a : Eₙ) (i : Fin (N + 1)) : (-a.1 i).toNat ≤ M := by
    have h1 : (-a.1 i).toNat ≤ Finset.univ.sup (fun j : Fin (N + 1) => (-a.1 j).toNat) :=
      Finset.le_sup (f := fun j : Fin (N + 1) => (-a.1 j).toNat) (Finset.mem_univ i)
    have h2 : (Finset.univ.sup fun j : Fin (N + 1) => (-a.1 j).toNat) ≤
        Finset.univ.sup (fun b : Eₙ => Finset.univ.sup fun j : Fin (N + 1) => (-b.1 j).toNat) :=
      Finset.le_sup (f := fun b : Eₙ => Finset.univ.sup fun j : Fin (N + 1) => (-b.1 j).toNat)
        (Finset.mem_univ a)
    omega
  have hMt (m : Fin (N + 1)) : t_m m ≤ M := by
    have h1 : t_m m ≤ Finset.univ.sup (fun m' : Fin (N + 1) => t_m m') :=
      Finset.le_sup (f := fun m' : Fin (N + 1) => t_m m') (Finset.mem_univ m)
    omega
  by_cases hne : Nonempty Eₙ
  swap
  · exact fun a => (hne ⟨a⟩).elim
  let J : ℕ := ((M * (N + 1) : ℤ) + k).toNat
  have hJ : (J : ℤ) = (M * (N + 1) : ℕ) + k := by
    obtain ⟨a₀⟩ := hne
    have hsum_neg : ∑ i : Fin (N + 1), ((-a₀.1 i).toNat : ℤ) = -k := by
      have h1 : ∀ i, ((-a₀.1 i).toNat : ℤ) = -a₀.1 i := fun i =>
        Int.toNat_of_nonneg (by have := a₀.2.1 i; omega)
      simp only [h1, Finset.sum_neg_distrib, a₀.2.2]
    have hle : ∑ i : Fin (N + 1), ((-a₀.1 i).toNat : ℤ) ≤ ∑ _i : Fin (N + 1), (M : ℤ) :=
      Finset.sum_le_sum fun i _ => by exact_mod_cast hMa a₀ i
    rw [hsum_neg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] at hle
    push_cast at hle ⊢
    exact Int.toNat_of_nonneg (by omega)
  have hXprod_mem : Xprod ∈ A (N + 1) := by
    have hhom : Xprod.IsHomogeneous (Finset.univ : Finset (Fin (N + 1))).card := by
      simpa [Xprod] using MvPolynomial.IsHomogeneous.prod Finset.univ
        (fun i => (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ)) (fun _ => 1)
        (fun i _ => MvPolynomial.isHomogeneous_X ℂ i)
    rw [Finset.card_univ, Fintype.card_fin] at hhom
    exact hhom
  have hden_mem : Xprod ^ M ∈ A (M * (N + 1)) := by
    have hpow := SetLike.pow_mem_graded M hXprod_mem
    rwa [nsmul_eq_mul] at hpow
  have hW_den : W ≤ Proj.basicOpen A (Xprod ^ M) := by
    rw [hWeq]
    intro y hy hpow
    exact hy (y.isPrime.mem_of_pow_mem M hpow)
  let rhsNum (a : Eₙ) : MvPolynomial (Fin (N + 1)) ℂ :=
    c a • ∏ i : Fin (N + 1), MvPolynomial.X i ^ (M - (-a.1 i).toNat)
  have hrhsNum_mem (a : Eₙ) : rhsNum a ∈ A J := by
    have hdeg : ∑ i : Fin (N + 1), (M - (-a.1 i).toNat) = J := by
      have h1 : ((∑ i : Fin (N + 1), (M - (-a.1 i).toNat) : ℕ) : ℤ) = (J : ℤ) := by
        rw [hJ]
        push_cast
        have hsub : ∀ i : Fin (N + 1), ((M - (-a.1 i).toNat : ℕ) : ℤ) = (M : ℤ) + a.1 i := fun i => by
          have h1 := hMa a i
          have h2 := a.2.1 i
          omega
        simp only [hsub, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, a.2.2]
        push_cast
        ring
      exact_mod_cast h1
    refine Submodule.smul_mem _ (c a) ?_
    have hhom : (∏ i : Fin (N + 1),
        (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ) ^ (M - (-a.1 i).toNat)).IsHomogeneous
          (∑ i : Fin (N + 1), (M - (-a.1 i).toNat)) :=
      MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X_pow i _
    rwa [hdeg] at hhom
  let lhsNum (m : Fin (N + 1)) : MvPolynomial (Fin (N + 1)) ℂ :=
    ((-1 : ℤ) ^ (m : ℕ)) • (MvPolynomial.X m ^ M * (r_m m * (g_m m) ^ (M - t_m m)))
  have hlhsNum_mem (m : Fin (N + 1)) : lhsNum m ∈ A J := by
    have hgm : g_m m ∈ A N := by
      have hcard_erase : (Finset.univ.erase m : Finset (Fin (N + 1))).card = N := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
        omega
      have hhom : (g_m m).IsHomogeneous (Finset.univ.erase m : Finset (Fin (N + 1))).card := by
        simpa [g_m] using MvPolynomial.IsHomogeneous.prod (Finset.univ.erase m)
          (fun i => (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ)) (fun _ => 1)
          (fun i _ => MvPolynomial.isHomogeneous_X ℂ i)
      rwa [hcard_erase] at hhom
    have hdeg : M + (j_m m + (M - t_m m) * N) = J := by
      have h1 : ((M + (j_m m + (M - t_m m) * N) : ℕ) : ℤ) = (J : ℤ) := by
        rw [hJ]
        push_cast
        have htm := hMt m
        have hjm := h_m m
        push_cast at hjm
        have hsub : ((M - t_m m : ℕ) : ℤ) = (M : ℤ) - (t_m m : ℤ) := by omega
        rw [hjm, hsub]
        ring
      exact_mod_cast h1
    have hmem0 : MvPolynomial.X m ^ M * (r_m m * (g_m m) ^ (M - t_m m)) ∈
        A (M + (j_m m + (M - t_m m) * N)) :=
      SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_X_pow m M)
        (SetLike.mul_mem_graded (hr_m m) (by
          have hpow := SetLike.pow_mem_graded (M - t_m m) hgm
          rwa [nsmul_eq_mul] at hpow))
    have hmem1 : MvPolynomial.X m ^ M * (r_m m * (g_m m) ^ (M - t_m m)) ∈ A J := by
      rwa [hdeg] at hmem0
    exact AddSubgroup.zsmul_mem (A J).toAddSubgroup hmem1 _
  have hrhs_const (a : Eₙ) :
      projLaurentMonomialSection N k a.1 a.2.2 W
        (fun i _ => leOfHom (Pi.π (fun j => U j) i)) (c a) =
      Proj.twistingSheaf.const hJ (rhsNum a) (Xprod ^ M) (hrhsNum_mem a) hden_mem W hW_den := by
    rw [projLaurentMonomialSection_eq_const]
    apply Proj.twistingSheaf.ext
    intro y
    erw [Proj.twistingSheaf.const_apply, Proj.twistingSheaf.const_apply]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    have hpos_prod : (∏ i : Fin (N + 1), (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ) ^ (a.1 i).toNat) = 1 :=
      Finset.prod_eq_one fun i _ => by
        have := a.2.1 i
        rw [show (a.1 i).toNat = 0 by omega, pow_zero]
    rw [hpos_prod, show rhsNum a = c a • ∏ i : Fin (N + 1), MvPolynomial.X i ^ (M - (-a.1 i).toNat) from rfl,
      mul_smul_comm, mul_smul_comm, mul_one]
    congr 1
    dsimp only [Xprod]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add, Nat.add_sub_of_le (hMa a i)]
  have hgm_pow_mem (m : Fin (N + 1)) : (g_m m) ^ (t_m m) ∈ A (t_m m * N) := by
    have hgm : g_m m ∈ A N := by
      have hcard_erase : (Finset.univ.erase m : Finset (Fin (N + 1))).card = N := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
        omega
      have hhom : (g_m m).IsHomogeneous (Finset.univ.erase m : Finset (Fin (N + 1))).card := by
        simpa [g_m] using MvPolynomial.IsHomogeneous.prod (Finset.univ.erase m)
          (fun i => (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ)) (fun _ => 1)
          (fun i _ => MvPolynomial.isHomogeneous_X ℂ i)
      rwa [hcard_erase] at hhom
    have hpow := SetLike.pow_mem_graded (t_m m) hgm
    rwa [nsmul_eq_mul] at hpow
  have hW_gm_pow (m : Fin (N + 1)) : W ≤ Proj.basicOpen A ((g_m m) ^ (t_m m)) := by
    intro y hy hpow
    have hmem := y.isPrime.mem_of_pow_mem (t_m m) hpow
    rw [hWeq] at hy
    dsimp only [Xprod] at hy
    obtain ⟨q, hq⟩ := Finset.prod_dvd_prod_of_subset _ _
      (fun i : Fin (N + 1) => (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ))
      (Finset.erase_subset m Finset.univ)
    exact hy (hq ▸ y.asHomogeneousIdeal.toIdeal.mul_mem_right q hmem)
  have hlhs_const (m : Fin (N + 1)) :
      (-1 : ℤ) ^ (m : ℕ) •
        Proj.twistingSheaf.const (h_m m) (r_m m) ((g_m m) ^ (t_m m)) (hr_m m) (hgm_pow_mem m) W (hW_gm_pow m) =
      Proj.twistingSheaf.const hJ (lhsNum m) (Xprod ^ M) (hlhsNum_mem m) hden_mem W hW_den := by
    apply Proj.twistingSheaf.ext
    intro y
    have hsmul : ((-1 : ℤ) ^ (m : ℕ) •
        Proj.twistingSheaf.const (h_m m) (r_m m) ((g_m m) ^ (t_m m)) (hr_m m) (hgm_pow_mem m) W (hW_gm_pow m)).val y =
        ((-1 : ℤ) ^ (m : ℕ)) • (Proj.twistingSheaf.const (h_m m) (r_m m) ((g_m m) ^ (t_m m)) (hr_m m) (hgm_pow_mem m) W (hW_gm_pow m)).val y := rfl
    rw [hsmul]
    erw [Proj.twistingSheaf.const_apply, Proj.twistingSheaf.const_apply]
    have hzsmul : ∀ (S : Submonoid (MvPolynomial (Fin (N + 1)) ℂ))
        (a : MvPolynomial (Fin (N + 1)) ℂ) (b : S),
        ((-1 : ℤ) ^ (m : ℕ)) • Localization.mk a b = Localization.mk (((-1 : ℤ) ^ (m : ℕ)) • a) b := by
      intro S a b
      rcases Nat.even_or_odd (m : ℕ) with ⟨q, hq⟩ | ⟨q, hq⟩
      · rw [hq, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul, one_zsmul]
      · rw [hq, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_zsmul, neg_one_zsmul]
        exact (eq_neg_of_add_eq_zero_left (by rw [Localization.add_mk_self, neg_add_cancel, Localization.mk_zero])).symm
    rw [hzsmul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, lhsNum, zsmul_eq_mul]
    have hXsplit : Xprod = MvPolynomial.X m * g_m m :=
      (Finset.mul_prod_erase Finset.univ (fun i => MvPolynomial.X i) (Finset.mem_univ m)).symm
    rw [hXsplit, mul_pow]
    have hpow : g_m m ^ M = g_m m ^ t_m m * g_m m ^ (M - t_m m) := by
      rw [← pow_add, Nat.add_sub_of_le (hMt m)]
    rw [hpow]
    ring
  have hconst_eq :
      Proj.twistingSheaf.const hJ (∑ m : Fin (N + 1), lhsNum m) (Xprod ^ M)
          (Submodule.sum_mem _ fun m _ => hlhsNum_mem m) hden_mem (Proj.basicOpen A Xprod)
          (hWeq ▸ hW_den) =
      Proj.twistingSheaf.const hJ (∑ a : Eₙ, rhsNum a) (Xprod ^ M)
          (Submodule.sum_mem _ fun a _ => hrhsNum_mem a) hden_mem (Proj.basicOpen A Xprod)
          (hWeq ▸ hW_den) := by
    have hW_eq_sec :
        Proj.twistingSheaf.const hJ (∑ m : Fin (N + 1), lhsNum m) (Xprod ^ M)
            (Submodule.sum_mem _ fun m _ => hlhsNum_mem m) hden_mem W hW_den =
        Proj.twistingSheaf.const hJ (∑ a : Eₙ, rhsNum a) (Xprod ^ M)
            (Submodule.sum_mem _ fun a _ => hrhsNum_mem a) hden_mem W hW_den := by
      have hL1 := (proj_twistingSheaf_const_sum_den Finset.univ hJ (Xprod ^ M) hden_mem lhsNum hlhsNum_mem W hW_den).symm
      have hR1 := (proj_twistingSheaf_const_sum_den Finset.univ hJ (Xprod ^ M) hden_mem rhsNum hrhsNum_mem W hW_den).symm
      have hL2 := Finset.sum_congr rfl fun m (_ : m ∈ Finset.univ) => (hlhs_const m).symm
      have hR2 := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => (hrhs_const a).symm
      exact hL1.trans (hL2.trans (hsec_eq.trans (hR2.symm.trans hR1.symm)))
    exact congrArg (F.presheaf.map (eqToHom hWeq.symm).op) hW_eq_sec
  have hpoly_eq : (∑ a : Eₙ, rhsNum a) = ∑ m : Fin (N + 1), lhsNum m := by
    obtain ⟨L, hL⟩ := (Proj.twistingSheaf.const_eq_const_iff
      (HomogeneousIdeal.mem_irrelevant_of_mem A (by omega : 0 < N + 1) hXprod_mem)
      hJ hJ _ hden_mem _ hden_mem _ _).mp hconst_eq
    have hnz : Xprod ^ L ≠ 0 := pow_ne_zero L (Finset.prod_ne_zero_iff.mpr fun i _ => MvPolynomial.X_ne_zero i)
    have hnz2 : Xprod ^ M ≠ 0 := pow_ne_zero M (Finset.prod_ne_zero_iff.mpr fun i _ => MvPolynomial.X_ne_zero i)
    have h0 : Xprod ^ M * ((∑ m : Fin (N + 1), lhsNum m) - ∑ a : Eₙ, rhsNum a) = 0 := by
      have h1 := (mul_eq_zero.mp hL).resolve_left hnz
      linear_combination h1
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hnz2)).symm
  intro a
  let mon : Fin (N + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => M - (-a.1 i).toNat
  have hcoeff := congrArg (MvPolynomial.lcoeff ℂ mon) hpoly_eq
  rw [map_sum, map_sum] at hcoeff
  have hrhs_coeff (a' : Eₙ) : MvPolynomial.lcoeff ℂ mon (rhsNum a') = if a' = a then c a else 0 := by
    dsimp only [rhsNum]
    rw [map_smul, smul_eq_mul]
    have hprod : (∏ i : Fin (N + 1), (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ) ^ (M - (-a'.1 i).toNat)) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => M - (-a'.1 i).toNat) 1 := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
      · simp
      · intro i; simp
    rw [hprod, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
    split_ifs with h1 h2 h2
    · rw [mul_one, h2]
    · exfalso
      apply h2
      ext i
      have hi := congrArg (fun f : Fin (N + 1) →₀ ℕ => f i) h1
      simp only [mon, Finsupp.coe_equivFunOnFinite_symm] at hi
      have h1' := hMa a' i
      have h2' := hMa a i
      have ha' := a'.2.1 i
      have ha := a.2.1 i
      omega
    · exfalso
      apply h1
      subst h2
      rfl
    · rw [mul_zero]
  have hlhs_coeff (m : Fin (N + 1)) : MvPolynomial.lcoeff ℂ mon (lhsNum m) = 0 := by
    dsimp only [lhsNum]
    rw [map_zsmul]
    suffices h0 : MvPolynomial.lcoeff ℂ mon (MvPolynomial.X m ^ M * (r_m m * (g_m m) ^ (M - t_m m))) = 0 by
      rw [h0, smul_zero]
    rw [MvPolynomial.lcoeff_apply, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
    have hlt : ¬ (Finsupp.single m M ≤ mon) := by
      intro hle
      have hm := hle m
      simp only [Finsupp.single_eq_same, mon, Finsupp.coe_equivFunOnFinite_symm] at hm
      have ha := a.2.1 m
      have hMa' := hMa a m
      omega
    simp [hlt]
  simpa [hrhs_coeff, hlhs_coeff] using hcoeff

theorem monomialCohomologyTopDegreeBasisOfOneLe (N : ℕ) (_hN : 1 ≤ N) (k : ℤ) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    let p := Proj.toSpecZero A ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))
    letI : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
    let F := Proj.twistingSheaf A k
    let bₙ := (cechMonomialBasisFamily N k).2
    LinearIndependent ℂ bₙ ∧ Submodule.span ℂ (Set.range bₙ) = ⊤ := by
  intro A p F bₙ
  let : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
  rcases lt_or_ge ((-N : ℤ) - 1) k with hk | hk
  · have hfin := (monomialCohomologyFiniteAndEmptyCases N (by omega) k).2.2 hk
    have : IsEmpty {a : Fin (N + 1) → ℤ // (∀ j, a j < 0) ∧ (∑ j, a j) = k} := hfin.1
    have : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F N) := hfin.2
    exact ⟨linearIndependent_empty_type, Submodule.eq_top_of_finrank_eq (by
      rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton])⟩
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    let Eₙ := {a : Fin (n + 2) → ℤ // (∀ j, a j < 0) ∧ (∑ j, a j) = k}
    let eEₙ : Eₙ ≃ TauCeti.SymmetricAlgebra.negativeExponents (Fin (n + 2)) k :=
      Equiv.subtypeEquiv (Equiv.refl _) fun a => by
        rw [TauCeti.SymmetricAlgebra.mem_negativeExponents]
        exact and_comm
    let : Fintype (TauCeti.SymmetricAlgebra.negativeExponents (Fin (n + 2)) k) :=
      Fintype.ofFinite _
    let : Fintype Eₙ := Fintype.ofEquiv _ eEₙ.symm
    have hcard : Fintype.card Eₙ = Nat.card (TauCeti.SymmetricAlgebra.negativeExponents (Fin (n + 2)) k) := by
      rw [Fintype.card_congr eEₙ, Nat.card_eq_fintype_card]
    have hfinrank :
        Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F (n + 1)) =
          Fintype.card Eₙ :=
      (top_finrank n k).trans hcard.symm
    have hlin : LinearIndependent ℂ bₙ := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let U : Fin (n + 2) → (Proj A).Opens := fun i => Proj.basicOpen A (MvPolynomial.X i)
      let P := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F).obj
      let C : CochainComplex AddCommGrpCat.{0} ℕ :=
        (cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj P
      have hprops := cechMonomialCocycleProps (n + 1) k
      have : IsLocallyNoetherian (Proj A) := hprops.1
      have : F.IsQuasicoherent := hprops.2.2.2.1
      let iso := AlgebraicGeometry.Scheme.Modules.homologyCechComplexIsoCohomology U
        hprops.2.1 hprops.2.2.1 F (n + 1)
      have hsmul_term (a : Eₙ) :
          c a • bₙ a = iso.hom ((C.liftCycles' ((cechMonomialCochains (n + 1) k).2 a) (n + 2) rfl
            (hprops.2.2.2.2.2 a) ≫ C.homologyπ (n + 1)).hom (c a)) := by
        change c a • iso.hom ((C.liftCycles' ((cechMonomialCochains (n + 1) k).2 a) (n + 2) rfl
            (hprops.2.2.2.2.2 a) ≫ C.homologyπ (n + 1)).hom (1 : ℂ)) = _
        rw [Scheme.Modules.base_smul_cohomology,
          ← Scheme.Modules.homologyCechComplexIsoCohomology_hom_globalSectionsSmul]
        congr 1
        let m : C ⟶ C := (cechComplexFunctor (A := AddCommGrpCat.{0}) U).map
          ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).map
            (F.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections ℂ (Proj A) (c a)))).hom
        have hnat : C.liftCycles' ((cechMonomialCochains (n + 1) k).2 a) (n + 2) rfl
              (hprops.2.2.2.2.2 a) ≫ C.homologyπ (n + 1) ≫ HomologicalComplex.homologyMap m (n + 1) =
            C.liftCycles' ((cechMonomialCochains (n + 1) k).2 a ≫ m.f (n + 1)) (n + 2) rfl
              (by rw [Category.assoc, m.comm (n + 1) (n + 2), ← Category.assoc, hprops.2.2.2.2.2 a, zero_comp]) ≫
              C.homologyπ (n + 1) := by
          rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc]
          congr 1
          rw [← cancel_mono (C.iCycles (n + 1)), Category.assoc,
            HomologicalComplex.cyclesMap_i, C.liftCycles_i_assoc, C.liftCycles_i]
        have hcomp_app : ((cechMonomialCochains (n + 1) k).2 a ≫ m.f (n + 1)).hom (1 : ℂ) =
            ((cechMonomialCochains (n + 1) k).2 a).hom (c a) := by
          have hpi : ∀ x : Fin (n + 2) → Fin (n + 2),
              (Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => P.obj (op (∏ᶜ fun j => U (y j)))) x).hom
                (((cechMonomialCochains (n + 1) k).2 a ≫ m.f (n + 1)).hom (1 : ℂ)) =
              (Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => P.obj (op (∏ᶜ fun j => U (y j)))) x).hom
                (((cechMonomialCochains (n + 1) k).2 a).hom (c a)) := by
            intro x
            have hnatm : m.f (n + 1) ≫ Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => P.obj (op (∏ᶜ fun j => U (y j)))) x =
                Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => P.obj (op (∏ᶜ fun j => U (y j)))) x ≫
                  ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).map
                    (F.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections ℂ (Proj A) (c a)))).hom.app _ :=
              Limits.Pi.map_π (fun y : Fin (n + 2) → Fin (n + 2) =>
                ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).map
                  (F.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections ℂ (Proj A) (c a)))).hom.app
                    (op (∏ᶜ fun j => U (y j)))) x
            have h1 := ConcreteCategory.congr_hom (cechMonomialCochains_top_component (n + 1) k a x) (1 : ℂ)
            have h2 := ConcreteCategory.congr_hom hnatm (((cechMonomialCochains (n + 1) k).2 a).hom (1 : ℂ))
            have hr := ConcreteCategory.congr_hom (cechMonomialCochains_top_component (n + 1) k a x) (c a)
            refine h2.trans (Eq.trans ?_ hr.symm)
            change ((F.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections ℂ (Proj A) (c a))).app
                (∏ᶜ fun j => U (x j)))
                ((Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => P.obj (op (∏ᶜ fun j => U (y j)))) x).hom
                  (((cechMonomialCochains (n + 1) k).2 a).hom (1 : ℂ))) = _
            erw [h1]
            by_cases hx : Function.Bijective x
            · simp only [dite_eq_left hx]
              have hWx : ∀ i : Fin (n + 2), a.1 i < 0 → (∏ᶜ fun j => U (x j)) ≤ U i := fun i _ => by
                obtain ⟨j, rfl⟩ := hx.2 i
                exact leOfHom (Pi.π (fun j => U (x j)) j)
              change ((F.globalSectionsSmul _).app _)
                  (((Equiv.Perm.sign (Equiv.ofBijective x hx) : ℤˣ) : ℤ) •
                    projLaurentMonomialSection (n + 1) k a.1 a.2.2 _ hWx 1) =
                ((Equiv.Perm.sign (Equiv.ofBijective x hx) : ℤˣ) : ℤ) •
                  projLaurentMonomialSection (n + 1) k a.1 a.2.2 _ hWx (c a)
              exact (map_zsmul
                (((F.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections ℂ (Proj A) (c a))).app
                  (∏ᶜ fun j => U (x j))).hom) _ _).trans
                (congrArg _ (globalSectionsSmul_projLaurentMonomialSection_top (n + 1) k a.1 a.2.2 _ hWx (c a)))
            · simp only [dite_eq_right hx]
              change ((F.globalSectionsSmul _).app _) 0 = 0
              exact map_zero _
          have hmor : AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun k' : ℤ => k' • (((cechMonomialCochains (n + 1) k).2 a ≫ m.f (n + 1)).hom (1 : ℂ))) (by intro x y; simp [add_zsmul])) =
              AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun k' : ℤ => k' • (((cechMonomialCochains (n + 1) k).2 a).hom (c a))) (by intro x y; simp [add_zsmul])) := by
            apply Pi.hom_ext
            intro x
            apply AddCommGrpCat.hom_ext
            ext
            change (Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => P.obj (op (∏ᶜ fun j => U (y j)))) x).hom
                ((1 : ℤ) • (((cechMonomialCochains (n + 1) k).2 a ≫ m.f (n + 1)).hom (1 : ℂ))) =
              (Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => P.obj (op (∏ᶜ fun j => U (y j)))) x).hom
                ((1 : ℤ) • (((cechMonomialCochains (n + 1) k).2 a).hom (c a)))
            rw [one_zsmul, one_zsmul]
            exact hpi x
          simpa using ConcreteCategory.congr_hom hmor (1 : ℤ)
        have hstep1 := ConcreteCategory.congr_hom hnat (1 : ℂ)
        change (HomologicalComplex.homologyMap m (n + 1)).hom
            ((C.liftCycles' ((cechMonomialCochains (n + 1) k).2 a) (n + 2) rfl (hprops.2.2.2.2.2 a) ≫
              C.homologyπ (n + 1)).hom (1 : ℂ)) = _
        have hcyc_eq :
            (C.liftCycles' ((cechMonomialCochains (n + 1) k).2 a ≫ m.f (n + 1)) (n + 2) rfl
              (by rw [Category.assoc, m.comm (n + 1) (n + 2), ← Category.assoc, hprops.2.2.2.2.2 a, zero_comp])).hom (1 : ℂ) =
              (C.liftCycles' ((cechMonomialCochains (n + 1) k).2 a) (n + 2) rfl (hprops.2.2.2.2.2 a)).hom (c a) := by
          apply (AddCommGrpCat.mono_iff_injective (C.iCycles (n + 1))).mp inferInstance
          have hL := ConcreteCategory.congr_hom (C.liftCycles_i _ (n + 2) ((ComplexShape.up ℕ).next_eq' rfl)
            (by rw [Category.assoc, m.comm (n + 1) (n + 2), ← Category.assoc, hprops.2.2.2.2.2 a, zero_comp])) (1 : ℂ)
          have hR := ConcreteCategory.congr_hom (C.liftCycles_i _ (n + 2) ((ComplexShape.up ℕ).next_eq' rfl) (hprops.2.2.2.2.2 a)) (c a)
          exact hL.trans (hcomp_app.trans hR.symm)
        exact hstep1.trans (congrArg (C.homologyπ (n + 1)).hom hcyc_eq)
      have hhom0 :
          (C.homologyπ (n + 1)).hom (∑ a : Eₙ, (C.liftCycles' ((cechMonomialCochains (n + 1) k).2 a) (n + 2) rfl
            (hprops.2.2.2.2.2 a)).hom (c a)) = 0 := by
        rw [map_sum]
        apply (ConcreteCategory.isIso_iff_bijective iso.hom).mp inferInstance |>.1
        rw [map_sum, map_zero]
        exact (Finset.sum_congr rfl fun a _ => (hsmul_term a).symm).trans hc
      obtain ⟨w, hw⟩ := ab_exists_d_eq_of_homologyπ_eq_zero C n _ hhom0
      have hw' : (C.d n (n + 1)).hom w =
          ∑ a : Eₙ, ((cechMonomialCochains (n + 1) k).2 a).hom (c a) := by
        have hi : (C.iCycles (n + 1)).hom (∑ a : Eₙ, (C.liftCycles' ((cechMonomialCochains (n + 1) k).2 a) (n + 2) rfl
            (hprops.2.2.2.2.2 a)).hom (c a)) =
            ∑ a : Eₙ, ((cechMonomialCochains (n + 1) k).2 a).hom (c a) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          exact ConcreteCategory.congr_hom (C.liftCycles_i _ (n + 2) ((ComplexShape.up ℕ).next_eq' rfl) (hprops.2.2.2.2.2 a)) (c a)
        exact hw.trans hi
      have hproj := congrArg
        (Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => P.obj (op (∏ᶜ fun j => U (y j)))) id).hom hw'
      obtain ⟨t_m, j_m, h_m, r_m, hr_m, hLHS_eq⟩ := top_coboundary_representation n k w
      have hRHS_eq :
          (Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => P.obj (op (∏ᶜ fun j => U (y j)))) id).hom
            (∑ a : Eₙ, ((cechMonomialCochains (n + 1) k).2 a).hom (c a)) =
          ∑ a : Eₙ, projLaurentMonomialSection (n + 1) k a.1 a.2.2 (∏ᶜ fun j => U j)
            (fun i _ => leOfHom (Pi.π (fun j => U j) i)) (c a) := by
        erw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h1 := ConcreteCategory.congr_hom (cechMonomialCochains_top_component (n + 1) k a id) (c a)
        erw [h1]
        have hbij : Function.Bijective (id : Fin (n + 2) → Fin (n + 2)) := Function.bijective_id
        simp only [dite_eq_left hbij]
        have hsign : (Equiv.Perm.sign (Equiv.ofBijective (id : Fin (n + 2) → Fin (n + 2)) hbij) : ℤ) = 1 := by
          have : Equiv.ofBijective (id : Fin (n + 2) → Fin (n + 2)) hbij = 1 := by ext i; rfl
          rw [this, map_one]
          rfl
        change ((Equiv.Perm.sign (Equiv.ofBijective (id : Fin (n + 2) → Fin (n + 2)) hbij) : ℤ) •
          projLaurentMonomialSection (n + 1) k a.1 a.2.2 (∏ᶜ fun j => U j)
            (fun i _ => leOfHom (Pi.π (fun j => U j) i)) (c a)) = _
        rw [hsign, one_zsmul]
      exact top_polynomial_coeff_zero (n + 1) (by omega) k c t_m j_m h_m r_m hr_m
        (hLHS_eq.symm.trans (hproj.trans hRHS_eq))
    refine ⟨hlin, ?_⟩
    have : FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F (n + 1)) :=
      (monomialCohomologyFiniteAndEmptyCases (n + 1) (by omega) k).1 (n + 1)
    exact Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hlin, hfinrank])

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.top_degree_basis"]
theorem monomialCohomologyTopDegreeBasis (N : ℕ) (_hN : 2 ≤ N) (k : ℤ) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    let p := Proj.toSpecZero A ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))
    letI : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
    let F := Proj.twistingSheaf A k
    let bₙ := (cechMonomialBasisFamily N k).2
    LinearIndependent ℂ bₙ ∧ Submodule.span ℂ (Set.range bₙ) = ⊤ := by
  exact monomialCohomologyTopDegreeBasisOfOneLe N (by omega) k

private lemma monomialMulCech_homZero (N : ℕ) (hN : 2 ≤ N) (k : ℤ) (d : ℕ) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    let p := Proj.toSpecZero A ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))
    letI : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
    let T := SheafOfModules.toSheaf (Proj A).ringCatSheaf
    let Ek := {a : Fin (N + 1) → ℤ // (∀ j, a j < 0) ∧ (∑ j, a j) = k}
    let Ekd := {a : Fin (N + 1) → ℤ // (∀ j, a j < 0) ∧ (∑ j, a j) = k + d}
    ∀ (μ : Proj.twistingSheaf A k ⟶ Proj.twistingSheaf A (k + d))
      (a : Ek) (c : Ekd → ℂ) [Fintype Ekd]
      (hc : Sheaf.H.map (T.map μ) N ((cechMonomialBasisFamily N k).2 a) =
        ∑ b : Ekd, c b • (cechMonomialBasisFamily N (k + d)).2 b),
      let Fk := Proj.twistingSheaf A k
      let Fkd := Proj.twistingSheaf A (k + d)
      let U : Fin (N + 1) → (Proj A).Opens := fun i => Proj.basicOpen A (MvPolynomial.X i)
      let Pk := (T.obj Fk).obj
      let Pkd := (T.obj Fkd).obj
      let Ck : CochainComplex AddCommGrpCat.{0} ℕ :=
        (cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj Pk
      let Ckd : CochainComplex AddCommGrpCat.{0} ℕ :=
        (cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj Pkd
      let hpropsk := cechMonomialCocycleProps N k
      let hpropsd := cechMonomialCocycleProps N (k + d)
      let m : Ck ⟶ Ckd :=
        (cechComplexFunctor (A := AddCommGrpCat.{0}) U).map (T.map μ).hom
      let src := (cechMonomialCochains N k).2 a
      let tgt : Ekd → (AddCommGrpCat.of ℂ ⟶ Ckd.X N) :=
        (cechMonomialCochains N (k + d)).2
      (Ckd.homologyπ N).hom
        ((Ckd.liftCycles' (src ≫ m.f N) (N + 1) rfl
            (by rw [Category.assoc, m.comm N (N + 1), ← Category.assoc,
              hpropsk.2.2.2.2.2 a, zero_comp])).hom (1 : ℂ) -
          ∑ b : Ekd, (Ckd.liftCycles' (tgt b) (N + 1) rfl (hpropsd.2.2.2.2.2 b)).hom (c b)) = 0
    := by
  intro A p T Ek Ekd μ a c _ hc
  let : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
  let Fk := Proj.twistingSheaf A k
  let Fkd := Proj.twistingSheaf A (k + d)
  classical
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 1 := ⟨N - 1, by omega⟩
  let U : Fin (n + 2) → (Proj A).Opens := fun i => Proj.basicOpen A (MvPolynomial.X i)
  let Pk := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj Fk).obj
  let Pkd := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj Fkd).obj
  let Ck : CochainComplex AddCommGrpCat.{0} ℕ :=
    (cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj Pk
  let Ckd : CochainComplex AddCommGrpCat.{0} ℕ :=
    (cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj Pkd
  have hpropsk := cechMonomialCocycleProps (n + 1) k
  have hpropsd := cechMonomialCocycleProps (n + 1) (k + d)
  have : IsLocallyNoetherian (Proj A) := hpropsk.1
  have : Fk.IsQuasicoherent := hpropsk.2.2.2.1
  have : Fkd.IsQuasicoherent := hpropsd.2.2.2.1
  let isoS := AlgebraicGeometry.Scheme.Modules.homologyCechComplexIsoCohomology U
    hpropsk.2.1 hpropsk.2.2.1 Fk (n + 1)
  let isoT := AlgebraicGeometry.Scheme.Modules.homologyCechComplexIsoCohomology U
    hpropsk.2.1 hpropsk.2.2.1 Fkd (n + 1)
  let m : Ck ⟶ Ckd :=
    (cechComplexFunctor (A := AddCommGrpCat.{0}) U).map (T.map μ).hom
  let src := (cechMonomialCochains (n + 1) k).2 a
  let tgt : Ekd → (AddCommGrpCat.of ℂ ⟶ Ckd.X (n + 1)) :=
    (cechMonomialCochains (n + 1) (k + d)).2
  have hcocImg : (src ≫ m.f (n + 1)) ≫ Ckd.d (n + 1) (n + 2) = 0 := by
    rw [Category.assoc, m.comm (n + 1) (n + 2), ← Category.assoc, hpropsk.2.2.2.2.2 a, zero_comp]
  have hnat :
      Ck.liftCycles' src (n + 2) rfl (hpropsk.2.2.2.2.2 a) ≫ Ck.homologyπ (n + 1) ≫
          HomologicalComplex.homologyMap m (n + 1) =
        Ckd.liftCycles' (src ≫ m.f (n + 1)) (n + 2) rfl hcocImg ≫
          Ckd.homologyπ (n + 1) := by
    rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc]
    congr 1
    rw [← cancel_mono (Ckd.iCycles (n + 1)), Category.assoc,
      HomologicalComplex.cyclesMap_i, Ck.liftCycles_i_assoc, Ckd.liftCycles_i]
  have hfamS :
      (cechMonomialBasisFamily (n + 1) k).2 a =
        isoS.hom ((Ck.liftCycles' src (n + 2) rfl (hpropsk.2.2.2.2.2 a) ≫
          Ck.homologyπ (n + 1)).hom (1 : ℂ)) :=
    cechMonomialBasisFamily_top_apply (n + 1) k a hpropsk.2.1 hpropsk.2.2.1
      hpropsk.2.2.2.1 hpropsk.2.2.2.2.2
  have hscale (b : Ekd) (z : ℂ) :
      z • isoT.hom ((Ckd.liftCycles' (tgt b) (n + 2) rfl (hpropsd.2.2.2.2.2 b) ≫
          Ckd.homologyπ (n + 1)).hom (1 : ℂ)) =
        isoT.hom ((Ckd.liftCycles' (tgt b) (n + 2) rfl (hpropsd.2.2.2.2.2 b) ≫
          Ckd.homologyπ (n + 1)).hom z) := by
    rw [Scheme.Modules.base_smul_cohomology,
      ← Scheme.Modules.homologyCechComplexIsoCohomology_hom_globalSectionsSmul]
    congr 1
    let sm : Ckd ⟶ Ckd := (cechComplexFunctor (A := AddCommGrpCat.{0}) U).map
      ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).map
        (Fkd.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections ℂ (Proj A) z))).hom
    have hnatS : Ckd.liftCycles' (tgt b) (n + 2) rfl (hpropsd.2.2.2.2.2 b) ≫
          Ckd.homologyπ (n + 1) ≫ HomologicalComplex.homologyMap sm (n + 1) =
        Ckd.liftCycles' (tgt b ≫ sm.f (n + 1)) (n + 2) rfl
          (by rw [Category.assoc, sm.comm (n + 1) (n + 2), ← Category.assoc,
            hpropsd.2.2.2.2.2 b, zero_comp]) ≫
          Ckd.homologyπ (n + 1) := by
      rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc]
      congr 1
      rw [← cancel_mono (Ckd.iCycles (n + 1)), Category.assoc,
        HomologicalComplex.cyclesMap_i, Ckd.liftCycles_i_assoc, Ckd.liftCycles_i]
    have hcomp_app : (tgt b ≫ sm.f (n + 1)).hom (1 : ℂ) = (tgt b).hom z := by
      have hpi : ∀ x : Fin (n + 2) → Fin (n + 2),
          (Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => Pkd.obj (op (∏ᶜ fun j => U (y j)))) x).hom
            ((tgt b ≫ sm.f (n + 1)).hom (1 : ℂ)) =
          (Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => Pkd.obj (op (∏ᶜ fun j => U (y j)))) x).hom
            ((tgt b).hom z) := by
        intro x
        have hnatm : sm.f (n + 1) ≫
              Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => Pkd.obj (op (∏ᶜ fun j => U (y j)))) x =
            Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => Pkd.obj (op (∏ᶜ fun j => U (y j)))) x ≫
              ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).map
                (Fkd.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections ℂ (Proj A) z))).hom.app _ :=
          Limits.Pi.map_π (fun y : Fin (n + 2) → Fin (n + 2) =>
            ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).map
              (Fkd.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections ℂ (Proj A) z))).hom.app
                (op (∏ᶜ fun j => U (y j)))) x
        have h1 := ConcreteCategory.congr_hom
          (cechMonomialCochains_top_component (n + 1) (k + d) b x) (1 : ℂ)
        have h2 := ConcreteCategory.congr_hom hnatm ((tgt b).hom (1 : ℂ))
        have hr := ConcreteCategory.congr_hom
          (cechMonomialCochains_top_component (n + 1) (k + d) b x) z
        refine h2.trans (Eq.trans ?_ hr.symm)
        change ((Fkd.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections ℂ (Proj A) z)).app
            (∏ᶜ fun j => U (x j)))
            ((Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => Pkd.obj (op (∏ᶜ fun j => U (y j)))) x).hom
              ((tgt b).hom (1 : ℂ))) = _
        erw [h1]
        by_cases hx : Function.Bijective x
        · simp only [dite_eq_left hx]
          have hWx : ∀ i : Fin (n + 2), b.1 i < 0 → (∏ᶜ fun j => U (x j)) ≤ U i := fun i _ => by
            obtain ⟨j, rfl⟩ := hx.2 i
            exact leOfHom (Pi.π (fun j => U (x j)) j)
          change ((Fkd.globalSectionsSmul _).app _)
              (((Equiv.Perm.sign (Equiv.ofBijective x hx) : ℤˣ) : ℤ) •
                projLaurentMonomialSection (n + 1) (k + d) b.1 b.2.2 _ hWx 1) =
            ((Equiv.Perm.sign (Equiv.ofBijective x hx) : ℤˣ) : ℤ) •
              projLaurentMonomialSection (n + 1) (k + d) b.1 b.2.2 _ hWx z
          exact (map_zsmul
            (((Fkd.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections ℂ (Proj A) z)).app
              (∏ᶜ fun j => U (x j))).hom) _ _).trans
            (congrArg _
              (globalSectionsSmul_projLaurentMonomialSection_top (n + 1) (k + d) b.1 b.2.2 _ hWx z))
        · simp only [dite_eq_right hx]
          change ((Fkd.globalSectionsSmul _).app _) 0 = 0
          exact map_zero _
      have hmor : AddCommGrpCat.ofHom (AddMonoidHom.mk'
            (fun k' : ℤ => k' • ((tgt b ≫ sm.f (n + 1)).hom (1 : ℂ))) (by intro x y; simp [add_zsmul])) =
          AddCommGrpCat.ofHom (AddMonoidHom.mk'
            (fun k' : ℤ => k' • ((tgt b).hom z)) (by intro x y; simp [add_zsmul])) := by
        apply Pi.hom_ext
        intro x
        apply AddCommGrpCat.hom_ext
        ext
        change (Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => Pkd.obj (op (∏ᶜ fun j => U (y j)))) x).hom
            ((1 : ℤ) • ((tgt b ≫ sm.f (n + 1)).hom (1 : ℂ))) =
          (Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => Pkd.obj (op (∏ᶜ fun j => U (y j)))) x).hom
            ((1 : ℤ) • ((tgt b).hom z))
        rw [one_zsmul, one_zsmul]
        exact hpi x
      simpa using ConcreteCategory.congr_hom hmor (1 : ℤ)
    have hstep1 := ConcreteCategory.congr_hom hnatS (1 : ℂ)
    change (HomologicalComplex.homologyMap sm (n + 1)).hom
        ((Ckd.liftCycles' (tgt b) (n + 2) rfl (hpropsd.2.2.2.2.2 b) ≫
          Ckd.homologyπ (n + 1)).hom (1 : ℂ)) = _
    have hcyc_eq :
        (Ckd.liftCycles' (tgt b ≫ sm.f (n + 1)) (n + 2) rfl
          (by rw [Category.assoc, sm.comm (n + 1) (n + 2), ← Category.assoc,
            hpropsd.2.2.2.2.2 b, zero_comp])).hom (1 : ℂ) =
          (Ckd.liftCycles' (tgt b) (n + 2) rfl (hpropsd.2.2.2.2.2 b)).hom z := by
      apply (AddCommGrpCat.mono_iff_injective (Ckd.iCycles (n + 1))).mp inferInstance
      have hL := ConcreteCategory.congr_hom (Ckd.liftCycles_i _ (n + 2) ((ComplexShape.up ℕ).next_eq' rfl)
        (by rw [Category.assoc, sm.comm (n + 1) (n + 2), ← Category.assoc,
          hpropsd.2.2.2.2.2 b, zero_comp])) (1 : ℂ)
      have hR := ConcreteCategory.congr_hom
        (Ckd.liftCycles_i _ (n + 2) ((ComplexShape.up ℕ).next_eq' rfl) (hpropsd.2.2.2.2.2 b)) z
      exact hL.trans (hcomp_app.trans hR.symm)
    exact hstep1.trans (congrArg (Ckd.homologyπ (n + 1)).hom hcyc_eq)
  have hfamT (b : Ekd) :
      (cechMonomialBasisFamily (n + 1) (k + d)).2 b =
        isoT.hom ((Ckd.liftCycles' (tgt b) (n + 2) rfl (hpropsd.2.2.2.2.2 b) ≫
          Ckd.homologyπ (n + 1)).hom (1 : ℂ)) :=
    cechMonomialBasisFamily_top_apply (n + 1) (k + d) b hpropsk.2.1 hpropsk.2.2.1
      hpropsd.2.2.2.1 hpropsd.2.2.2.2.2
  have hclass :
      isoT.hom ((Ckd.liftCycles' (src ≫ m.f (n + 1)) (n + 2) rfl hcocImg ≫
          Ckd.homologyπ (n + 1)).hom (1 : ℂ)) =
        isoT.hom ((Ckd.homologyπ (n + 1)).hom
          (∑ b : Ekd, (Ckd.liftCycles' (tgt b) (n + 2) rfl (hpropsd.2.2.2.2.2 b)).hom (c b))) := by
    have hnat1 := ConcreteCategory.congr_hom hnat (1 : ℂ)
    have hleft :
        isoT.hom ((Ckd.liftCycles' (src ≫ m.f (n + 1)) (n + 2) rfl hcocImg ≫
            Ckd.homologyπ (n + 1)).hom (1 : ℂ)) =
          Sheaf.H.map (T.map μ) (n + 1) ((cechMonomialBasisFamily (n + 1) k).2 a) := by
      refine Eq.trans (congrArg isoT.hom hnat1.symm) ?_
      have h3 :
          (Ck.liftCycles' src (n + 2) rfl (hpropsk.2.2.2.2.2 a) ≫
              Ck.homologyπ (n + 1) ≫ HomologicalComplex.homologyMap m (n + 1)).hom (1 : ℂ) =
            (HomologicalComplex.homologyMap m (n + 1)).hom
              ((Ck.liftCycles' src (n + 2) rfl (hpropsk.2.2.2.2.2 a) ≫
                Ck.homologyπ (n + 1)).hom (1 : ℂ)) := by
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      rw [h3]
      have hsq := ConcreteCategory.congr_hom
        (AlgebraicGeometry.Scheme.Modules.homologyMap_comp_homologyCechComplexIsoCohomology_hom
          U hpropsk.2.1 hpropsk.2.2.1 μ (n + 1))
        ((Ck.liftCycles' src (n + 2) rfl (hpropsk.2.2.2.2.2 a) ≫
          Ck.homologyπ (n + 1)).hom (1 : ℂ))
      have hfun :
          (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor (Proj A) (n + 1)).map μ =
            AddCommGrpCat.ofHom (Sheaf.H.map (T.map μ) (n + 1)) := by
        change (CategoryTheory.Sheaf.functorH _ (n + 1)).map (T.map μ) = _
        rw [CategoryTheory.Sheaf.functorH_map]
      have hsq' :
          isoT.hom ((HomologicalComplex.homologyMap m (n + 1)).hom
              ((Ck.liftCycles' src (n + 2) rfl (hpropsk.2.2.2.2.2 a) ≫
                Ck.homologyπ (n + 1)).hom (1 : ℂ))) =
            ((TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor (Proj A) (n + 1)).map μ).hom
              (isoS.hom ((Ck.liftCycles' src (n + 2) rfl (hpropsk.2.2.2.2.2 a) ≫
                Ck.homologyπ (n + 1)).hom (1 : ℂ))) := by
        rw [← ConcreteCategory.comp_apply, hsq]
        rfl
      rw [hsq', hfun, ← hfamS]
      rfl
    rw [hleft, hc]
    have hsum :
        (Ckd.homologyπ (n + 1)).hom
          (∑ b : Ekd, (Ckd.liftCycles' (tgt b) (n + 2) rfl (hpropsd.2.2.2.2.2 b)).hom (c b)) =
        ∑ b : Ekd, (Ckd.homologyπ (n + 1)).hom
          ((Ckd.liftCycles' (tgt b) (n + 2) rfl (hpropsd.2.2.2.2.2 b)).hom (c b)) := by
      rw [map_sum]
    rw [hsum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcomp :
        (Ckd.liftCycles' (tgt b) (n + 2) rfl (hpropsd.2.2.2.2.2 b) ≫
            Ckd.homologyπ (n + 1)).hom (c b) =
          (Ckd.homologyπ (n + 1)).hom
            ((Ckd.liftCycles' (tgt b) (n + 2) rfl (hpropsd.2.2.2.2.2 b)).hom (c b)) := by
      rw [ConcreteCategory.comp_apply]
    rw [← hcomp, ← hscale b (c b), hfamT b]
  have hhom0 :
      (Ckd.homologyπ (n + 1)).hom
        ((Ckd.liftCycles' (src ≫ m.f (n + 1)) (n + 2) rfl hcocImg).hom (1 : ℂ) -
          ∑ b : Ekd, (Ckd.liftCycles' (tgt b) (n + 2) rfl (hpropsd.2.2.2.2.2 b)).hom (c b)) = 0 := by
    rw [map_sub, sub_eq_zero]
    apply (ConcreteCategory.isIso_iff_bijective isoT.hom).mp inferInstance |>.1
    rw [← ConcreteCategory.comp_apply]
    exact hclass
  exact hhom0

private lemma monomialMulCech_finish (N : ℕ) (hN : 2 ≤ N) (k : ℤ) (d : ℕ) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    let p := Proj.toSpecZero A ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))
    letI : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
    let T := SheafOfModules.toSheaf (Proj A).ringCatSheaf
    let Ek := {a : Fin (N + 1) → ℤ // (∀ j, a j < 0) ∧ (∑ j, a j) = k}
    let Ekd := {a : Fin (N + 1) → ℤ // (∀ j, a j < 0) ∧ (∑ j, a j) = k + d}
    ∀ (μ : Proj.twistingSheaf A k ⟶ Proj.twistingSheaf A (k + d))
      (a : Ek) (c : Ekd → ℂ) [Fintype Ekd]
      (hhom0 :
      let Fk := Proj.twistingSheaf A k
      let Fkd := Proj.twistingSheaf A (k + d)
      let U : Fin (N + 1) → (Proj A).Opens := fun i => Proj.basicOpen A (MvPolynomial.X i)
      let Pk := (T.obj Fk).obj
      let Pkd := (T.obj Fkd).obj
      let Ck : CochainComplex AddCommGrpCat.{0} ℕ :=
        (cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj Pk
      let Ckd : CochainComplex AddCommGrpCat.{0} ℕ :=
        (cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj Pkd
      let hpropsk := cechMonomialCocycleProps N k
      let hpropsd := cechMonomialCocycleProps N (k + d)
      let m : Ck ⟶ Ckd :=
        (cechComplexFunctor (A := AddCommGrpCat.{0}) U).map (T.map μ).hom
      let src := (cechMonomialCochains N k).2 a
      let tgt : Ekd → (AddCommGrpCat.of ℂ ⟶ Ckd.X N) :=
        (cechMonomialCochains N (k + d)).2
      (Ckd.homologyπ N).hom
        ((Ckd.liftCycles' (src ≫ m.f N) (N + 1) rfl
            (by rw [Category.assoc, m.comm N (N + 1), ← Category.assoc,
              hpropsk.2.2.2.2.2 a, zero_comp])).hom (1 : ℂ) -
          ∑ b : Ekd, (Ckd.liftCycles' (tgt b) (N + 1) rfl (hpropsd.2.2.2.2.2 b)).hom (c b)) = 0
        ),
      ∃ (t_m : Fin (N + 1) → ℕ)
        (j_m : Fin (N + 1) → ℕ)
        (h_m : ∀ m, (j_m m : ℤ) = (t_m m * N : ℕ) + (k + d))
        (r_m : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℂ)
        (hr_m : ∀ m, r_m m ∈ A (j_m m)),
        let U : Fin (N + 1) → (Proj A).Opens := fun i => Proj.basicOpen A (MvPolynomial.X i)
        let W : (Proj A).Opens := ∏ᶜ fun j : Fin (N + 1) => U j
        let g_m : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℂ :=
          fun m => ∏ i ∈ Finset.univ.erase m, MvPolynomial.X i
        ∑ m : Fin (N + 1), (-1 : ℤ) ^ (m : ℕ) •
          Proj.twistingSheaf.const (h_m m) (r_m m) ((g_m m) ^ (t_m m)) (hr_m m)
            (by
              have hgm : g_m m ∈ A N := by
                have hcard_erase : (Finset.univ.erase m : Finset (Fin (N + 1))).card = N := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ,
                    Fintype.card_fin]
                  omega
                have hhom :
                    (g_m m).IsHomogeneous (Finset.univ.erase m : Finset (Fin (N + 1))).card := by
                  rw [show g_m m = ∏ i ∈ Finset.univ.erase m, MvPolynomial.X i from rfl]
                  have hprod := MvPolynomial.IsHomogeneous.prod (Finset.univ.erase m)
                    (fun i => (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ)) (fun _ => 1)
                    (fun i _ => MvPolynomial.isHomogeneous_X ℂ i)
                  rwa [Finset.sum_const, nsmul_eq_mul, mul_one] at hprod
                rwa [hcard_erase] at hhom
              have hpow := SetLike.pow_mem_graded (t_m m) hgm
              rwa [nsmul_eq_mul] at hpow)
            W (by
              have hWeq : W = Proj.basicOpen A (∏ i : Fin (N + 1), MvPolynomial.X i) := by
                have h1 : W = Finset.univ.inf U := by
                  apply le_antisymm
                  · exact Finset.le_inf fun i _ => leOfHom (Pi.π (fun j => U j) i)
                  · exact leOfHom (Pi.lift fun i => homOfLE (Finset.inf_le (Finset.mem_univ i)))
                exact h1.trans (proj_finset_inf_basicOpen (N := N) Finset.univ)
              intro y hy hpow
              have hmem := y.isPrime.mem_of_pow_mem (t_m m) hpow
              have hprod_le : W ≤ Proj.basicOpen A (g_m m) := by
                rw [hWeq]
                intro z hz hgz
                obtain ⟨q, hq⟩ := Finset.prod_dvd_prod_of_subset _ _
                  (fun i : Fin (N + 1) => (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ))
                  (Finset.erase_subset m Finset.univ)
                exact hz (hq ▸ z.asHomogeneousIdeal.toIdeal.mul_mem_right q hgz)
              exact hprod_le hy hmem) =
          (μ.val.app (op W)).hom
            (projLaurentMonomialSection N k a.1 a.2.2 W
              (fun i _ => leOfHom (Pi.π (fun j => U j) i)) (1 : ℂ)) -
            ∑ b : Ekd, projLaurentMonomialSection N (k + d) b.1 b.2.2 W
              (fun i _ => leOfHom (Pi.π (fun j => U j) i)) (c b) := by
  intro A p T Ek Ekd μ a c _ hhom0
  let : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
  let Fk := Proj.twistingSheaf A k
  let Fkd := Proj.twistingSheaf A (k + d)
  classical
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 1 := ⟨N - 1, by omega⟩
  let U : Fin (n + 2) → (Proj A).Opens := fun i => Proj.basicOpen A (MvPolynomial.X i)
  let Pk := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj Fk).obj
  let Pkd := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj Fkd).obj
  let Ck : CochainComplex AddCommGrpCat.{0} ℕ :=
    (cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj Pk
  let Ckd : CochainComplex AddCommGrpCat.{0} ℕ :=
    (cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj Pkd
  have hpropsk := cechMonomialCocycleProps (n + 1) k
  have hpropsd := cechMonomialCocycleProps (n + 1) (k + d)
  let m : Ck ⟶ Ckd :=
    (cechComplexFunctor (A := AddCommGrpCat.{0}) U).map (T.map μ).hom
  let src := (cechMonomialCochains (n + 1) k).2 a
  let tgt : Ekd → (AddCommGrpCat.of ℂ ⟶ Ckd.X (n + 1)) :=
    (cechMonomialCochains (n + 1) (k + d)).2
  have hcocImg : (src ≫ m.f (n + 1)) ≫ Ckd.d (n + 1) (n + 2) = 0 := by
    rw [Category.assoc, m.comm (n + 1) (n + 2), ← Category.assoc, hpropsk.2.2.2.2.2 a, zero_comp]
  obtain ⟨w, hw⟩ := ab_exists_d_eq_of_homologyπ_eq_zero Ckd n _ hhom0
  obtain ⟨t_m, j_m, h_m, r_m, hr_m, hLHS⟩ := top_coboundary_representation n (k + d) w
  have hi :
      (Ckd.iCycles (n + 1)).hom
        ((Ckd.liftCycles' (src ≫ m.f (n + 1)) (n + 2) rfl hcocImg).hom (1 : ℂ) -
          ∑ b : Ekd, (Ckd.liftCycles' (tgt b) (n + 2) rfl (hpropsd.2.2.2.2.2 b)).hom (c b)) =
        (src ≫ m.f (n + 1)).hom (1 : ℂ) - ∑ b : Ekd, (tgt b).hom (c b) := by
    rw [map_sub, map_sum]
    congr 1
    · exact ConcreteCategory.congr_hom
        (Ckd.liftCycles_i _ (n + 2) ((ComplexShape.up ℕ).next_eq' rfl) hcocImg) (1 : ℂ)
    · refine Finset.sum_congr rfl fun b _ => ?_
      exact ConcreteCategory.congr_hom
        (Ckd.liftCycles_i _ (n + 2) ((ComplexShape.up ℕ).next_eq' rfl) (hpropsd.2.2.2.2.2 b)) (c b)
  have hw' : (Ckd.d n (n + 1)).hom w =
      (src ≫ m.f (n + 1)).hom (1 : ℂ) - ∑ b : Ekd, (tgt b).hom (c b) :=
    hw.trans hi
  have hproj := congrArg
    (Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => Pkd.obj (op (∏ᶜ fun j => U (y j)))) id).hom hw'
  have hRHS :
      (Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => Pkd.obj (op (∏ᶜ fun j => U (y j)))) id).hom
        (∑ b : Ekd, (tgt b).hom (c b)) =
      ∑ b : Ekd, projLaurentMonomialSection (n + 1) (k + d) b.1 b.2.2 (∏ᶜ fun j => U j)
        (fun i _ => leOfHom (Pi.π (fun j => U j) i)) (c b) := by
    erw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 := ConcreteCategory.congr_hom
      (cechMonomialCochains_top_component (n + 1) (k + d) b id) (c b)
    erw [h1]
    have hbij : Function.Bijective (id : Fin (n + 2) → Fin (n + 2)) := Function.bijective_id
    simp only [dite_eq_left hbij]
    have hsign : (Equiv.Perm.sign (Equiv.ofBijective (id : Fin (n + 2) → Fin (n + 2)) hbij) : ℤ) = 1 := by
      have : Equiv.ofBijective (id : Fin (n + 2) → Fin (n + 2)) hbij = 1 := by ext i; rfl
      rw [this, map_one]
      rfl
    change ((Equiv.Perm.sign (Equiv.ofBijective (id : Fin (n + 2) → Fin (n + 2)) hbij) : ℤ) •
      projLaurentMonomialSection (n + 1) (k + d) b.1 b.2.2 (∏ᶜ fun j => U j)
        (fun i _ => leOfHom (Pi.π (fun j => U j) i)) (c b)) = _
    rw [hsign, one_zsmul]
  let W : (Proj A).Opens := ∏ᶜ fun j : Fin (n + 2) => U j
  have hmul_id :
      (Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => Pkd.obj (op (∏ᶜ fun j => U (y j)))) id).hom
        ((src ≫ m.f (n + 1)).hom (1 : ℂ)) =
      (μ.val.app (op W)).hom
        (projLaurentMonomialSection (n + 1) k a.1 a.2.2 W
          (fun i _ => leOfHom (Pi.π (fun j => U j) i)) (1 : ℂ)) := by
    have hnatm :=
      Limits.Pi.map_π (fun y : Fin (n + 2) → Fin (n + 2) =>
        (T.map μ).hom.app (op (∏ᶜ fun j => U (y j)))) id
    have h2 := ConcreteCategory.congr_hom hnatm (src.hom (1 : ℂ))
    refine h2.trans ?_
    have hsrc := ConcreteCategory.congr_hom
      (cechMonomialCochains_top_component (n + 1) k a id) (1 : ℂ)
    have hreassoc :
        ((Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => Pk.obj (op (∏ᶜ fun j => U (y j)))) id ≫
            (T.map μ).hom.app (op (∏ᶜ fun j => U (id j)))).hom (src.hom (1 : ℂ))) =
          ((T.map μ).hom.app (op (∏ᶜ fun j => U (id j)))).hom
            (((src ≫ Pi.π (fun y : Fin (n + 2) → Fin (n + 2) =>
              Pk.obj (op (∏ᶜ fun j => U (y j)))) id).hom (1 : ℂ))) := by
      erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    rw [hreassoc]
    erw [hsrc]
    have hbij : Function.Bijective (id : Fin (n + 2) → Fin (n + 2)) := Function.bijective_id
    simp only [dite_eq_left hbij]
    have hsign : (Equiv.Perm.sign (Equiv.ofBijective (id : Fin (n + 2) → Fin (n + 2)) hbij) : ℤ) = 1 := by
      have : Equiv.ofBijective (id : Fin (n + 2) → Fin (n + 2)) hbij = 1 := by ext i; rfl
      rw [this, map_one]
      rfl
    rw [hsign, one_zsmul]
    rfl
  have hsplit := map_sub
    (Pi.π (fun y : Fin (n + 2) → Fin (n + 2) => Pkd.obj (op (∏ᶜ fun j => U (y j)))) id).hom
    ((src ≫ m.f (n + 1)).hom (1 : ℂ))
    (∑ b : Ekd, (tgt b).hom (c b))
  have hleft := congrArg
    (fun x => x - (Pi.π (fun y : Fin (n + 2) → Fin (n + 2) =>
      Pkd.obj (op (∏ᶜ fun j => U (y j)))) id).hom (∑ b : Ekd, (tgt b).hom (c b)))
    hmul_id
  have hright := congrArg
    (fun y => (μ.val.app (op W)).hom
      (projLaurentMonomialSection (n + 1) k a.1 a.2.2 W
        (fun i _ => leOfHom (Pi.π (fun j => U j) i)) (1 : ℂ)) - y)
    hRHS
  have hdelta := ((hLHS.symm.trans hproj).trans hsplit).trans (hleft.trans hright)
  exact ⟨t_m, j_m, h_m, r_m, hr_m, hdelta⟩

/-- The identity component of the Čech coboundary comparing the image of a top-degree
monomial cocycle under a twisting-sheaf map with a target linear combination: there are
homogeneous numerators whose alternating missing-index sum on the full basic-open
intersection equals the image of the Laurent unit source section minus the target sum
with coefficients `c`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.monomial_mul_cech_difference_id_component"]
theorem monomialMulCechDifferenceIdComponent (N : ℕ) (hN : 2 ≤ N) (k : ℤ) (d : ℕ) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    let p := Proj.toSpecZero A ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))
    letI : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
    let T := SheafOfModules.toSheaf (Proj A).ringCatSheaf
    let Ek := {a : Fin (N + 1) → ℤ // (∀ j, a j < 0) ∧ (∑ j, a j) = k}
    let Ekd := {a : Fin (N + 1) → ℤ // (∀ j, a j < 0) ∧ (∑ j, a j) = k + d}
    ∀ (μ : Proj.twistingSheaf A k ⟶ Proj.twistingSheaf A (k + d))
      (a : Ek) (c : Ekd → ℂ) [Fintype Ekd]
      (hc : Sheaf.H.map (T.map μ) N ((cechMonomialBasisFamily N k).2 a) =
        ∑ b : Ekd, c b • (cechMonomialBasisFamily N (k + d)).2 b),
      ∃ (t_m : Fin (N + 1) → ℕ)
        (j_m : Fin (N + 1) → ℕ)
        (h_m : ∀ m, (j_m m : ℤ) = (t_m m * N : ℕ) + (k + d))
        (r_m : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℂ)
        (hr_m : ∀ m, r_m m ∈ A (j_m m)),
        let U : Fin (N + 1) → (Proj A).Opens := fun i => Proj.basicOpen A (MvPolynomial.X i)
        let W : (Proj A).Opens := ∏ᶜ fun j : Fin (N + 1) => U j
        let g_m : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℂ :=
          fun m => ∏ i ∈ Finset.univ.erase m, MvPolynomial.X i
        ∑ m : Fin (N + 1), (-1 : ℤ) ^ (m : ℕ) •
          Proj.twistingSheaf.const (h_m m) (r_m m) ((g_m m) ^ (t_m m)) (hr_m m)
            (by
              have hgm : g_m m ∈ A N := by
                have hcard_erase : (Finset.univ.erase m : Finset (Fin (N + 1))).card = N := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ,
                    Fintype.card_fin]
                  omega
                have hhom :
                    (g_m m).IsHomogeneous (Finset.univ.erase m : Finset (Fin (N + 1))).card := by
                  rw [show g_m m = ∏ i ∈ Finset.univ.erase m, MvPolynomial.X i from rfl]
                  have hprod := MvPolynomial.IsHomogeneous.prod (Finset.univ.erase m)
                    (fun i => (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ)) (fun _ => 1)
                    (fun i _ => MvPolynomial.isHomogeneous_X ℂ i)
                  rwa [Finset.sum_const, nsmul_eq_mul, mul_one] at hprod
                rwa [hcard_erase] at hhom
              have hpow := SetLike.pow_mem_graded (t_m m) hgm
              rwa [nsmul_eq_mul] at hpow)
            W (by
              have hWeq : W = Proj.basicOpen A (∏ i : Fin (N + 1), MvPolynomial.X i) := by
                have h1 : W = Finset.univ.inf U := by
                  apply le_antisymm
                  · exact Finset.le_inf fun i _ => leOfHom (Pi.π (fun j => U j) i)
                  · exact leOfHom (Pi.lift fun i => homOfLE (Finset.inf_le (Finset.mem_univ i)))
                exact h1.trans (proj_finset_inf_basicOpen (N := N) Finset.univ)
              intro y hy hpow
              have hmem := y.isPrime.mem_of_pow_mem (t_m m) hpow
              have hprod_le : W ≤ Proj.basicOpen A (g_m m) := by
                rw [hWeq]
                intro z hz hgz
                obtain ⟨q, hq⟩ := Finset.prod_dvd_prod_of_subset _ _
                  (fun i : Fin (N + 1) => (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ))
                  (Finset.erase_subset m Finset.univ)
                exact hz (hq ▸ z.asHomogeneousIdeal.toIdeal.mul_mem_right q hgz)
              exact hprod_le hy hmem) =
          (μ.val.app (op W)).hom
            (projLaurentMonomialSection N k a.1 a.2.2 W
              (fun i _ => leOfHom (Pi.π (fun j => U j) i)) (1 : ℂ)) -
            ∑ b : Ekd, projLaurentMonomialSection N (k + d) b.1 b.2.2 W
              (fun i _ => leOfHom (Pi.π (fun j => U j) i)) (c b) := by
  intro A p T Ek Ekd μ a c _ hc
  exact monomialMulCech_finish N hN k d μ a c
    (monomialMulCech_homZero N hN k d μ a c hc)

end HodgeAtoms

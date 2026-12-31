module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.child2
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.child3.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.finite_dimension_and_empty_cases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.proj_laurent_monomial_eq_const
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.projective_space_coherent_cohomology_finite.child1.twists
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Sym.Card

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped BigOperators

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma globalSectionsSmul_projLaurentMonomialSection (N : ℕ) (k : ℤ)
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

private lemma proj_twistingSheaf_const_sum {N : ℕ} {k : ℤ} {ι : Type*} (s : Finset ι)
    {j : ℕ} (h : (j : ℤ) = (0 : ℕ) + k)
    (r : ι → MvPolynomial (Fin (N + 1)) ℂ)
    (hr : ∀ i, r i ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ j)
    (W : (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)).Opens)
    (hW : W ≤ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (1 : MvPolynomial (Fin (N + 1)) ℂ)) :
    ∑ i ∈ s, Proj.twistingSheaf.const (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)
        h (r i) 1 (hr i) (SetLike.one_mem_graded _) W hW =
      Proj.twistingSheaf.const (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)
        h (∑ i ∈ s, r i) 1 (Submodule.sum_mem _ fun i _ => hr i) (SetLike.one_mem_graded _) W hW := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Proj.twistingSheaf.const_zero h (1 : MvPolynomial (Fin (N + 1)) ℂ)
      (zero_mem _) (SetLike.one_mem_graded _) hW).symm
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [ih]
    exact Proj.twistingSheaf.const_add h _ _ _ _ _ _ hW

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.degree_zero_basis"]
theorem monomialCohomologyDegreeZeroBasis (N : ℕ) (_hN : 1 ≤ N) (k : ℤ) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    let p := Proj.toSpecZero A ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))
    letI : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
    let F := Proj.twistingSheaf A k
    let b₀ := (cechMonomialBasisFamily N k).1
    LinearIndependent ℂ b₀ ∧ Submodule.span ℂ (Set.range b₀) = ⊤ := by
  intro A p F b₀
  let : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
  rcases lt_or_ge k 0 with hk | hk
  · have hfin := (monomialCohomologyFiniteAndEmptyCases N _hN k).2.1 hk
    have : IsEmpty {a : Fin (N + 1) → ℤ // (∀ j, 0 ≤ a j) ∧ (∑ j, a j) = k} := hfin.1
    have : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 0) := hfin.2
    exact ⟨linearIndependent_empty_type, Submodule.eq_top_of_finrank_eq (by
      rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton])⟩
  · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have : Nontrivial (Fin (N + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    let E₀ := {a : Fin (N + 1) → ℤ // (∀ j, 0 ≤ a j) ∧ (∑ j, a j) = (d : ℤ)}
    let eE₀ : E₀ ≃ Sym (Fin (N + 1)) d :=
      { toFun := fun a => (Sym.equivFinsuppDegree (Fin (N + 1)) d).symm
          ⟨Finsupp.equivFunOnFinite.symm (fun i => (a.1 i).toNat), by
            rw [Finsupp.degree_eq_sum]
            have hsum : ((∑ i : Fin (N + 1), (a.1 i).toNat : ℕ) : ℤ) = (d : ℤ) := by
              push_cast
              calc
                ∑ i : Fin (N + 1), ((a.1 i).toNat : ℤ) = ∑ i : Fin (N + 1), a.1 i :=
                  Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (a.2.1 i)
                _ = (d : ℤ) := a.2.2
            exact_mod_cast hsum⟩
        invFun := fun s =>
          ⟨fun i => (((Sym.equivFinsuppDegree (Fin (N + 1)) d s : Fin (N + 1) →₀ ℕ) i) : ℤ),
            ⟨fun i => Nat.cast_nonneg _, by
              have hd' := (Sym.equivFinsuppDegree (Fin (N + 1)) d s).2
              rw [Finsupp.degree_eq_sum] at hd'
              have hcast :
                  (∑ i : Fin (N + 1),
                    (((Sym.equivFinsuppDegree (Fin (N + 1)) d s : Fin (N + 1) →₀ ℕ) i) : ℤ)) =
                  ((∑ i : Fin (N + 1),
                    (Sym.equivFinsuppDegree (Fin (N + 1)) d s : Fin (N + 1) →₀ ℕ) i : ℕ) : ℤ) := by
                push_cast; rfl
              rw [hcast, hd']⟩⟩
        left_inv := fun a => by
          ext i
          simp only [Equiv.apply_symm_apply, Finsupp.coe_equivFunOnFinite_symm]
          exact Int.toNat_of_nonneg (a.2.1 i)
        right_inv := fun s => by
          apply (Sym.equivFinsuppDegree (Fin (N + 1)) d).injective
          apply Subtype.ext
          ext i
          simp }
    let : Fintype E₀ := Fintype.ofEquiv _ eE₀.symm
    have hcard : Fintype.card E₀ = (N + 1).multichoose d := by
      rw [Fintype.card_congr eE₀, Sym.card_sym_eq_multichoose, Fintype.card_fin]
    have hfinrank :
        Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 0) =
          Fintype.card E₀ := by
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
      obtain ⟨τ⟩ := twistingSheaf_iso_pushforward_projSym ℂ N (d : ℤ)
      let e1 := Scheme.Modules.cohomologyBaseLinearEquivOfIso ℂ τ 0
      let e2 := comparison.inv.cohomologyPushforwardBaseLinearEquiv ℂ
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin (N + 1) → ℂ)) d) 0
      rw [(e1.trans e2).finrank_eq,
        TauCeti.SymmetricAlgebra.finrank_cohomology_zero_twistingSheaf d bSym,
        Fintype.card_fin, hcard]
    have hlin : LinearIndependent ℂ b₀ := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let U : Fin (N + 1) → (Proj A).Opens := fun i => Proj.basicOpen A (MvPolynomial.X i)
      let P := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F).obj
      let C : CochainComplex AddCommGrpCat.{0} ℕ :=
        (cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj P
      have hprops := cechMonomialCocycleProps N (d : ℤ)
      have : IsLocallyNoetherian (Proj A) := hprops.1
      have : F.IsQuasicoherent := hprops.2.2.2.1
      let iso := AlgebraicGeometry.Scheme.Modules.homologyCechComplexIsoCohomology U
        hprops.2.1 hprops.2.2.1 F 0
      have hsmul_term (a : E₀) :
          c a • b₀ a = iso.hom ((C.liftCycles' ((cechMonomialCochains N (d : ℤ)).1 a) 1 rfl
            (hprops.2.2.2.2.1 a) ≫ C.homologyπ 0).hom (c a)) := by
        change c a • iso.hom ((C.liftCycles' ((cechMonomialCochains N (d : ℤ)).1 a) 1 rfl
            (hprops.2.2.2.2.1 a) ≫ C.homologyπ 0).hom (1 : ℂ)) = _
        rw [Scheme.Modules.base_smul_cohomology,
          ← Scheme.Modules.homologyCechComplexIsoCohomology_hom_globalSectionsSmul]
        congr 1
        let m : C ⟶ C := (cechComplexFunctor (A := AddCommGrpCat.{0}) U).map
          ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).map
            (F.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections ℂ (Proj A) (c a)))).hom
        have hnat : C.liftCycles' ((cechMonomialCochains N (d : ℤ)).1 a) 1 rfl
              (hprops.2.2.2.2.1 a) ≫ C.homologyπ 0 ≫ HomologicalComplex.homologyMap m 0 =
            C.liftCycles' ((cechMonomialCochains N (d : ℤ)).1 a ≫ m.f 0) 1 rfl
              (by rw [Category.assoc, m.comm 0 1, ← Category.assoc, hprops.2.2.2.2.1 a, zero_comp]) ≫
              C.homologyπ 0 := by
          rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc]
          congr 1
          rw [← cancel_mono (C.iCycles 0), Category.assoc,
            HomologicalComplex.cyclesMap_i, C.liftCycles_i_assoc, C.liftCycles_i]
        have hcomp_app : ((cechMonomialCochains N (d : ℤ)).1 a ≫ m.f 0).hom (1 : ℂ) =
            ((cechMonomialCochains N (d : ℤ)).1 a).hom (c a) := by
          have hpi : ∀ x : Fin 1 → Fin (N + 1),
              (Pi.π (fun y : Fin 1 → Fin (N + 1) => P.obj (op (∏ᶜ fun j => U (y j)))) x).hom
                (((cechMonomialCochains N (d : ℤ)).1 a ≫ m.f 0).hom (1 : ℂ)) =
              (Pi.π (fun y : Fin 1 → Fin (N + 1) => P.obj (op (∏ᶜ fun j => U (y j)))) x).hom
                (((cechMonomialCochains N (d : ℤ)).1 a).hom (c a)) := by
            intro x
            have hnatm : m.f 0 ≫ Pi.π (fun y : Fin 1 → Fin (N + 1) => P.obj (op (∏ᶜ fun j => U (y j)))) x =
                Pi.π (fun y : Fin 1 → Fin (N + 1) => P.obj (op (∏ᶜ fun j => U (y j)))) x ≫
                  ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).map
                    (F.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections ℂ (Proj A) (c a)))).hom.app _ :=
              Limits.Pi.map_π (fun y : Fin 1 → Fin (N + 1) =>
                ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).map
                  (F.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections ℂ (Proj A) (c a)))).hom.app
                    (op (∏ᶜ fun j => U (y j)))) x
            have h1 := ConcreteCategory.congr_hom (cechMonomialCochains_zero_component N (d : ℤ) a x) (1 : ℂ)
            have h2 := ConcreteCategory.congr_hom hnatm (((cechMonomialCochains N (d : ℤ)).1 a).hom (1 : ℂ))
            have hr := ConcreteCategory.congr_hom (cechMonomialCochains_zero_component N (d : ℤ) a x) (c a)
            exact h2.trans (by
              change ((F.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections ℂ (Proj A) (c a))).app
                  (∏ᶜ fun j => U (x j)))
                  ((Pi.π (fun y : Fin 1 → Fin (N + 1) => P.obj (op (∏ᶜ fun j => U (y j)))) x).hom
                    (((cechMonomialCochains N (d : ℤ)).1 a).hom (1 : ℂ))) = _
              erw [h1, globalSectionsSmul_projLaurentMonomialSection N (d : ℤ) a.1 a.2.2 _
                (fun i hi => absurd hi (not_lt.mpr (a.2.1 i))) (c a), ← hr]
              rfl)
          have hmor : AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun n : ℤ => n • (((cechMonomialCochains N (d : ℤ)).1 a ≫ m.f 0).hom (1 : ℂ))) (by intro x y; simp [add_zsmul])) =
              AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun n : ℤ => n • (((cechMonomialCochains N (d : ℤ)).1 a).hom (c a))) (by intro x y; simp [add_zsmul])) := by
            apply Pi.hom_ext
            intro x
            apply AddCommGrpCat.hom_ext
            ext
            change (Pi.π (fun y : Fin 1 → Fin (N + 1) => P.obj (op (∏ᶜ fun j => U (y j)))) x).hom
                ((1 : ℤ) • (((cechMonomialCochains N (d : ℤ)).1 a ≫ m.f 0).hom (1 : ℂ))) =
              (Pi.π (fun y : Fin 1 → Fin (N + 1) => P.obj (op (∏ᶜ fun j => U (y j)))) x).hom
                ((1 : ℤ) • (((cechMonomialCochains N (d : ℤ)).1 a).hom (c a)))
            rw [one_zsmul, one_zsmul]
            exact hpi x
          simpa using ConcreteCategory.congr_hom hmor (1 : ℤ)
        have hstep1 := ConcreteCategory.congr_hom hnat (1 : ℂ)
        change (HomologicalComplex.homologyMap m 0).hom
            ((C.liftCycles' ((cechMonomialCochains N (d : ℤ)).1 a) 1 rfl (hprops.2.2.2.2.1 a) ≫
              C.homologyπ 0).hom (1 : ℂ)) = _
        have hcyc_eq :
            (C.liftCycles' ((cechMonomialCochains N (d : ℤ)).1 a ≫ m.f 0) 1 rfl
              (by rw [Category.assoc, m.comm 0 1, ← Category.assoc, hprops.2.2.2.2.1 a, zero_comp])).hom (1 : ℂ) =
              (C.liftCycles' ((cechMonomialCochains N (d : ℤ)).1 a) 1 rfl (hprops.2.2.2.2.1 a)).hom (c a) := by
          apply (AddCommGrpCat.mono_iff_injective (C.iCycles 0)).mp inferInstance
          have hL := ConcreteCategory.congr_hom (C.liftCycles_i _ 1 ((ComplexShape.up ℕ).next_eq' rfl)
            (by rw [Category.assoc, m.comm 0 1, ← Category.assoc, hprops.2.2.2.2.1 a, zero_comp])) (1 : ℂ)
          have hR := ConcreteCategory.congr_hom (C.liftCycles_i _ 1 ((ComplexShape.up ℕ).next_eq' rfl) (hprops.2.2.2.2.1 a)) (c a)
          exact hL.trans (hcomp_app.trans hR.symm)
        exact hstep1.trans (congrArg (C.homologyπ 0).hom hcyc_eq)
      have hsum_zero : ∑ a : E₀, ((cechMonomialCochains N (d : ℤ)).1 a).hom (c a) = 0 := by
        have hhom0 :
            ∑ a : E₀, (C.liftCycles' ((cechMonomialCochains N (d : ℤ)).1 a) 1 rfl
              (hprops.2.2.2.2.1 a) ≫ C.homologyπ 0).hom (c a) = 0 := by
          apply (ConcreteCategory.isIso_iff_bijective iso.hom).mp inferInstance |>.1
          rw [map_sum, map_zero]
          simpa [hsmul_term] using hc
        have hcyc0 :
            ∑ a : E₀, (C.liftCycles' ((cechMonomialCochains N (d : ℤ)).1 a) 1 rfl
              (hprops.2.2.2.2.1 a)).hom (c a) = 0 := by
          simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at hhom0
          rw [← map_sum] at hhom0
          exact ((ConcreteCategory.isIso_iff_bijective (C.homologyπ 0)).mp inferInstance).1
            (hhom0.trans (map_zero _).symm)
        have hi0 := congrArg (C.iCycles 0).hom hcyc0
        rw [map_sum, map_zero] at hi0
        have hlift (a : E₀) : (C.iCycles 0).hom
            ((C.liftCycles' ((cechMonomialCochains N (d : ℤ)).1 a) 1 rfl
              (hprops.2.2.2.2.1 a)).hom (c a)) =
            ((cechMonomialCochains N (d : ℤ)).1 a).hom (c a) :=
          ConcreteCategory.congr_hom
            (C.liftCycles_i ((cechMonomialCochains N (d : ℤ)).1 a) 1
              ((ComplexShape.up ℕ).next_eq' rfl) (hprops.2.2.2.2.1 a)) (c a)
        simpa only [hlift] using hi0
      let x₀ : Fin 1 → Fin (N + 1) := fun _ => 0
      have hchart := congrArg
        (Pi.π (fun y : Fin 1 → Fin (N + 1) => P.obj (op (∏ᶜ fun j => U (y j)))) x₀).hom hsum_zero
      erw [map_sum, map_zero] at hchart
      have hterm (a : E₀) :
          (Pi.π (fun y : Fin 1 → Fin (N + 1) => P.obj (op (∏ᶜ fun j => U (y j)))) x₀).hom
            (((cechMonomialCochains N (d : ℤ)).1 a).hom (c a)) =
          Proj.twistingSheaf.const (𝒜 := A) (by omega : (d : ℤ) = (0 : ℕ) + (d : ℤ))
            (c a • ∏ i, MvPolynomial.X i ^ (a.1 i).toNat) 1
            (Submodule.smul_mem _ (c a) (by
              have hdeg : ∑ i : Fin (N + 1), (a.1 i).toNat = d := by
                have h1 : ((∑ i : Fin (N + 1), (a.1 i).toNat : ℕ) : ℤ) = (d : ℤ) := by
                  push_cast
                  calc
                    ∑ i : Fin (N + 1), ((a.1 i).toNat : ℤ) = ∑ i : Fin (N + 1), a.1 i :=
                      Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (a.2.1 i)
                    _ = (d : ℤ) := a.2.2
                exact_mod_cast h1
              have hhom : (∏ i : Fin (N + 1),
                  (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ) ^ (a.1 i).toNat).IsHomogeneous
                    (∑ i : Fin (N + 1), (a.1 i).toNat) :=
                MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ =>
                  MvPolynomial.isHomogeneous_X_pow i _
              rwa [hdeg] at hhom))
            (SetLike.one_mem_graded _) (∏ᶜ fun j => U (x₀ j))
            (fun y _ => y.isPrime.one_notMem) := by
        have h1 := ConcreteCategory.congr_hom (cechMonomialCochains_zero_component N (d : ℤ) a x₀) (c a)
        erw [h1, projLaurentMonomialSection_eq_const N (d : ℤ) a.1 a.2.2 _
          (fun i hi => absurd hi (not_lt.mpr (a.2.1 i))) (c a)]
        apply Proj.twistingSheaf.ext
        intro y
        erw [Proj.twistingSheaf.const_apply, Proj.twistingSheaf.const_apply]
        have hden : (∏ i : Fin (N + 1), (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ) ^ (-a.1 i).toNat) = 1 :=
          Finset.prod_eq_one fun i _ => by
            have := a.2.1 i
            rw [show (-a.1 i).toNat = 0 by omega, pow_zero]
        simp only [hden]
      have hchart' :
          Proj.twistingSheaf.const (𝒜 := A) (by omega : (d : ℤ) = (0 : ℕ) + (d : ℤ))
            (∑ a : E₀, c a • ∏ i, MvPolynomial.X i ^ (a.1 i).toNat) 1
            (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ (c a) (by
              have hdeg : ∑ i : Fin (N + 1), (a.1 i).toNat = d := by
                have h1 : ((∑ i : Fin (N + 1), (a.1 i).toNat : ℕ) : ℤ) = (d : ℤ) := by
                  push_cast
                  calc
                    ∑ i : Fin (N + 1), ((a.1 i).toNat : ℤ) = ∑ i : Fin (N + 1), a.1 i :=
                      Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (a.2.1 i)
                    _ = (d : ℤ) := a.2.2
                exact_mod_cast h1
              have hhom : (∏ i : Fin (N + 1),
                  (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ) ^ (a.1 i).toNat).IsHomogeneous
                    (∑ i : Fin (N + 1), (a.1 i).toNat) :=
                MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ =>
                  MvPolynomial.isHomogeneous_X_pow i _
              rwa [hdeg] at hhom))
            (SetLike.one_mem_graded _) (U 0) (fun y _ => y.isPrime.one_notMem) = 0 := by
        have hle : U 0 ≤ ∏ᶜ fun j => U (x₀ j) :=
          leOfHom (Pi.lift fun j => 𝟙 (U 0))
        have hres := congrArg (F.presheaf.map (homOfLE hle).op) hchart
        erw [map_sum, map_zero] at hres
        have hr_mem (a : E₀) : c a • ∏ i : Fin (N + 1),
            (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ) ^ (a.1 i).toNat ∈ A d :=
          Submodule.smul_mem _ (c a) (by
            have hdeg : ∑ i : Fin (N + 1), (a.1 i).toNat = d := by
              have h1 : ((∑ i : Fin (N + 1), (a.1 i).toNat : ℕ) : ℤ) = (d : ℤ) := by
                push_cast
                calc
                  ∑ i : Fin (N + 1), ((a.1 i).toNat : ℤ) = ∑ i : Fin (N + 1), a.1 i :=
                    Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (a.2.1 i)
                  _ = (d : ℤ) := a.2.2
              exact_mod_cast h1
            have hhom : (∏ i : Fin (N + 1),
                (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ) ^ (a.1 i).toNat).IsHomogeneous
                  (∑ i : Fin (N + 1), (a.1 i).toNat) :=
              MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ =>
                MvPolynomial.isHomogeneous_X_pow i _
            rwa [hdeg] at hhom)
        have hres' : ∑ a : E₀, Proj.twistingSheaf.const (𝒜 := A) (by omega : (d : ℤ) = (0 : ℕ) + (d : ℤ))
            (c a • ∏ i, MvPolynomial.X i ^ (a.1 i).toNat) 1 (hr_mem a) (SetLike.one_mem_graded _) (U 0)
            (fun y _ => y.isPrime.one_notMem) = 0 := by
          refine (Finset.sum_congr rfl fun a _ => ?_).symm.trans hres
          exact congrArg (F.presheaf.map (homOfLE hle).op) (hterm a)
        exact (proj_twistingSheaf_const_sum Finset.univ (by omega : (d : ℤ) = (0 : ℕ) + (d : ℤ))
          (fun a : E₀ => c a • ∏ i : Fin (N + 1), (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ) ^ (a.1 i).toNat)
          hr_mem (U 0) (fun y _ => y.isPrime.one_notMem)).symm.trans hres'
      have hpoly0 : ∑ a : E₀, c a • (∏ i : Fin (N + 1), (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ) ^ (a.1 i).toNat) = 0 := by
        obtain ⟨M, hM⟩ := (Proj.twistingSheaf.const_eq_zero_iff
          (HomogeneousIdeal.mem_irrelevant_of_mem A (by omega : 0 < 1)
            (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (N + 1)))) _ _ _ _).mp hchart'
        exact (mul_eq_zero.mp hM).resolve_left (pow_ne_zero M (MvPolynomial.X_ne_zero 0))
      intro a
      let mon : Fin (N + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (a.1 i).toNat
      have hcoeff := congrArg (MvPolynomial.lcoeff ℂ mon) hpoly0
      rw [map_sum, map_zero] at hcoeff
      have hterm_coeff (a' : E₀) :
          MvPolynomial.lcoeff ℂ mon (c a' • ∏ i : Fin (N + 1),
            (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ) ^ (a'.1 i).toNat) =
          if a' = a then c a else 0 := by
        rw [map_smul, smul_eq_mul]
        have hprod : (∏ i : Fin (N + 1), (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℂ) ^ (a'.1 i).toNat) =
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (a'.1 i).toNat) 1 := by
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
          have ha' := a'.2.1 i
          have ha := a.2.1 i
          omega
        · exfalso
          apply h1
          subst h2
          rfl
        · rw [mul_zero]
      simpa [hterm_coeff] using hcoeff
    refine ⟨hlin, ?_⟩
    have : FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 0) :=
      (monomialCohomologyFiniteAndEmptyCases N _hN d).1 0
    exact Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hlin, hfinrank])

end HodgeAtoms

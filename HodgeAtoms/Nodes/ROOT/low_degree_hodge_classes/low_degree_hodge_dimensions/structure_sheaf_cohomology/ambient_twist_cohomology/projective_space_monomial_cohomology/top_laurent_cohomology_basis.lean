module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.child3.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.proj_laurent_monomial_eq_const
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.projective_space_coherent_cohomology_finite.child1.twists
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.closed_immersion_cohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Monotonicity.Lemmas

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped BigOperators

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def projZeroPoint :
    ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) where
  asHomogeneousIdeal := ⊥
  isPrime := Ideal.isPrime_bot
  not_irrelevant_le := by
    intro hle
    have hX : MvPolynomial.X (R := ℂ) (0 : Fin 6) ∈
        HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
      HomogeneousIdeal.mem_irrelevant_of_mem _ (by decide : 0 < 1) (MvPolynomial.isHomogeneous_X ℂ 0)
    have hmem : MvPolynomial.X (R := ℂ) (0 : Fin 6) ∈ (⊥ : Ideal (MvPolynomial (Fin 6) ℂ)) :=
      hle hX
    exact MvPolynomial.X_ne_zero (0 : Fin 6) (Ideal.mem_bot.mp hmem)

private lemma projZeroPoint_mem_basicOpen_X (i : Fin 6) :
    projZeroPoint ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
      (MvPolynomial.X i) := by
  show MvPolynomial.X (R := ℂ) i ∉ (⊥ : Ideal (MvPolynomial (Fin 6) ℂ))
  rw [Ideal.mem_bot]
  exact MvPolynomial.X_ne_zero i

private lemma projZeroPoint_mem_basicOpen_prod (s : Finset (Fin 6)) :
    projZeroPoint ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
      (∏ i ∈ s, MvPolynomial.X i) := by
  show (∏ i ∈ s, MvPolynomial.X (R := ℂ) i) ∉ (⊥ : Ideal (MvPolynomial (Fin 6) ℂ))
  rw [Ideal.mem_bot]
  exact Finset.prod_ne_zero_iff.2 fun i _ => MvPolynomial.X_ne_zero i

private lemma coeff_mul_X_pow_eq_zero_of_lt {p : MvPolynomial (Fin 6) ℂ}
    {m : Fin 6} {M : ℕ} {d : Fin 6 →₀ ℕ} (hd : d m < M) :
    (p * MvPolynomial.X m ^ M).coeff d = 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
  split_ifs with h
  · exfalso
    have hle := h m
    simp only [Finsupp.single_eq_same] at hle
    omega
  · rfl

private lemma prod_X_mem_homogeneousSubmodule (t : Finset (Fin 6)) :
    (∏ i ∈ t, MvPolynomial.X (R := ℂ) i) ∈
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ t.card := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using (MvPolynomial.mem_homogeneousSubmodule 0 (1 : MvPolynomial (Fin 6) ℂ)).2
      (MvPolynomial.isHomogeneous_one (Fin 6) ℂ)
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_comm]
    have hXi : MvPolynomial.X (R := ℂ) i ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 1 :=
      (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ i)
    exact SetLike.mul_mem_graded hXi ih

private lemma prod_X_pow_eq_monomial (f : Fin 6 → ℕ) :
    (∏ i : Fin 6, MvPolynomial.X (R := ℂ) i ^ f i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f) 1 := by
  have h : ∀ t : Finset (Fin 6),
      (∏ i ∈ t, MvPolynomial.X (R := ℂ) i ^ f i) =
        MvPolynomial.monomial (∑ i ∈ t, Finsupp.single i (f i)) 1 := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi, ih, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, Finset.sum_insert hi]
  rw [h Finset.univ]
  have hsum : (∑ i : Fin 6, Finsupp.single i (f i)) = Finsupp.equivFunOnFinite.symm f := by
    ext i
    change (Finsupp.applyAddHom i) (∑ j : Fin 6, Finsupp.single j (f j)) = f i
    rw [map_sum]
    simp [Finsupp.single_apply]
  rw [hsum]

set_option maxHeartbeats 400000 in
private lemma topLaurent_linearIndependent (k : ℤ) :
    let A := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let p := Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))
    letI : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
    let F := Proj.twistingSheaf A k
    letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 5) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ (Proj A) F 5
    LinearIndependent ℂ (cechMonomialBasisFamily 5 k).2 := by
  classical
  intro A p F
  let : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
  let : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 5) :=
    AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ (Proj A) F 5
  let U : Fin 6 → (Proj A).Opens := fun i => Proj.basicOpen A (MvPolynomial.X i)
  let P := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F).obj
  let C : CochainComplex AddCommGrpCat.{0} ℕ :=
    (cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj P
  have hprops := cechMonomialCocycleProps 5 k
  have : IsLocallyNoetherian (Proj A) := hprops.1
  have : F.IsQuasicoherent := hprops.2.2.2.1
  let hAff := hprops.2.1
  let hCov := hprops.2.2.1
  let hCyc := hprops.2.2.2.2.2
  let iso := AlgebraicGeometry.Scheme.Modules.homologyCechComplexIsoCohomology U hAff hCov F 5
  let Eneg := {a : Fin 6 → ℤ // (∀ i, a i < 0) ∧ ∑ i, a i = k}
  let φ : Eneg → (AddCommGrpCat.of ℂ ⟶ C.X 5) := (cechMonomialCochains 5 k).2
  let zClass (a : Eneg) (c : ℂ) : C.homology 5 :=
    (C.liftCycles' (φ a) 6 rfl (hCyc a) ≫ C.homologyπ 5).hom c
  -- Step 1: Scalar multiplication on cohomology agrees with evaluating the ℂ-linear cocycle at `c`.
  have hsmul_class (a : Eneg) (c : ℂ) :
      c • (cechMonomialBasisFamily 5 k).2 a = iso.hom (zClass a c) := by
    let r : Γ(Proj A, ⊤) := Scheme.Modules.baseRingToGlobalSections ℂ (Proj A) c
    have h1 : c • (cechMonomialBasisFamily 5 k).2 a = r • (cechMonomialBasisFamily 5 k).2 a := rfl
    rw [h1]
    change r • iso.hom (zClass a 1) = iso.hom (zClass a c)
    rw [← AlgebraicGeometry.Scheme.Modules.homologyCechComplexIsoCohomology_hom_globalSectionsSmul
      U hAff hCov F 5 r (zClass a 1)]
    congr 1
    let g := (cechComplexFunctor (A := AddCommGrpCat.{0}) U).map
      ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).map (F.globalSectionsSmul r)).hom
    have hmap : φ a ≫ g.f 5 = AddCommGrpCat.ofHom (AddMonoidHom.mulLeft c) ≫ φ a := by
      apply (CategoryTheory.cancel_mono (TauCeti.CategoryTheory.cechXIso U P 5).hom).mp
      apply Pi.hom_ext
      intro x
      simp only [Category.assoc]
      have hcomm : g.f 5 ≫ (TauCeti.CategoryTheory.cechXIso U P 5).hom ≫ Pi.π _ x =
          (TauCeti.CategoryTheory.cechXIso U P 5).hom ≫ Pi.π _ x ≫
            ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).map
              (F.globalSectionsSmul r)).hom.app (op (∏ᶜ fun j => U (x j))) :=
        TauCeti.CategoryTheory.cechComplexFunctor_map_f_comp_cechXIso_hom_π U _ 5 x
      rw [hcomm, TauCeti.CategoryTheory.cechXIso_hom_π_assoc,
        TauCeti.CategoryTheory.cechXIso_hom_π]
      erw [← Category.assoc, cechMonomialCochains_top_component 5 k a x]
      split_ifs with hx
      · ext y
        change ((F.globalSectionsSmul r).val.app _
            ((Equiv.Perm.sign (Equiv.ofBijective x hx) : ℤ) • _)) =
          (Equiv.Perm.sign (Equiv.ofBijective x hx) : ℤ) • _
        rw [map_zsmul]
        congr 1
        refine Proj.twistingSheaf.ext (𝒜 := A) fun pt => ?_
        let Wx : (Proj A).Opens := ∏ᶜ fun j => U (x j)
        have hW : ∀ i : Fin 6, a.1 i < 0 → Wx ≤ U i := fun i _ => by
          obtain ⟨j, hj⟩ := hx.2 i
          simpa [hj] using leOfHom (Pi.π (fun j => U (x j)) j)
        have hsm : ((F.globalSectionsSmul r).app Wx)
            (projLaurentMonomialSection 5 k a.1 a.2.2 Wx hW y) =
            ((Proj A).presheaf.map Wx.leTop.op r) •
              projLaurentMonomialSection 5 k a.1 a.2.2 Wx hW y := by
          rw [Scheme.Modules.globalSectionsSmul_app]
          exact F.smul_apply _ _
        change (((F.globalSectionsSmul r).app Wx)
          (projLaurentMonomialSection 5 k a.1 a.2.2 Wx hW y)).1 pt =
          (projLaurentMonomialSection 5 k a.1 a.2.2 Wx hW (c * y)).1 pt
        rw [hsm]
        erw [Proj.twistingSheaf.smul_apply,
          projLaurentMonomialSection_eq_const, projLaurentMonomialSection_eq_const,
          Proj.twistingSheaf.const_apply, Proj.twistingSheaf.const_apply]
        have hrpt : ((r.val ⟨pt.1, trivial⟩).val :
            Localization (@Ideal.primeCompl (MvPolynomial (Fin 6) ℂ) _
              pt.1.asHomogeneousIdeal.toIdeal pt.1.isPrime)) =
            Localization.mk (algebraMap ℂ (MvPolynomial (Fin 6) ℂ) c) 1 := by
          rw [show r = Scheme.Modules.baseRingToGlobalSections ℂ (Proj A) c from rfl,
            Scheme.Modules.baseRingToGlobalSections_apply]
          have hpt' := Proj.val_toSpecCoeff_appTop_apply A c ⟨pt.1, trivial⟩
          rw [Proj.toSpecCoeff_def] at hpt'
          exact hpt'
        change ((r.val ⟨pt.1, trivial⟩).val) * _ = _
        rw [hrpt, Localization.mk_mul, one_mul]
        congr 1
        rw [← Algebra.smul_def, ← mul_smul]
      · ext y
        change (((SheafOfModules.toSheaf (Proj A).ringCatSheaf).map
          (F.globalSectionsSmul r)).hom.app (op (∏ᶜ fun j => U (x j)))).hom 0 = 0
        exact map_zero _
    have hcyc_comm :
        C.liftCycles' (φ a) 6 rfl (hCyc a) ≫ HomologicalComplex.cyclesMap g 5 =
          AddCommGrpCat.ofHom (AddMonoidHom.mulLeft c) ≫ C.liftCycles' (φ a) 6 rfl (hCyc a) := by
      rw [← cancel_mono (C.iCycles 5), Category.assoc, Category.assoc,
        HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i_assoc,
        HomologicalComplex.liftCycles_i, hmap]
    have hhom_comm := congrArg (fun f => (f ≫ C.homologyπ 5).hom (1 : ℂ)) hcyc_comm
    have hstep : (HomologicalComplex.homologyMap g 5).hom (zClass a 1) =
        (C.liftCycles' (φ a) 6 rfl (hCyc a) ≫ HomologicalComplex.cyclesMap g 5 ≫ C.homologyπ 5).hom 1 := by
      have hnat : HomologicalComplex.cyclesMap g 5 ≫ C.homologyπ 5 =
          C.homologyπ 5 ≫ HomologicalComplex.homologyMap g 5 :=
        (HomologicalComplex.homologyπ_naturality g 5).symm
      rw [hnat]
      rfl
    rw [hstep, ← Category.assoc]
    simpa [zClass, mul_one, ConcreteCategory.comp_apply] using hhom_comm
  -- Step 2: Prove linear independence via Finset sum.
  rw [linearIndependent_iff']
  intro s c hsum a ha
  -- Rewrite the sum in `Cohomology F 5` as the image of a single cycle in `C.homology 5`.
  have hsum_hom : ∑ b ∈ s, zClass b (c b) = 0 := by
    apply (ConcreteCategory.bijective_of_isIso iso.hom).1
    rw [map_sum, map_zero]
    simpa only [hsmul_class] using hsum
  let zTotal : C.cycles 5 := ∑ b ∈ s, (C.liftCycles' (φ b) 6 rfl (hCyc b)).hom (c b)
  have hzTotal_hom : (C.homologyπ 5).hom zTotal = 0 := by
    simpa [zTotal, zClass, map_sum] using hsum_hom
  -- Since `(C.homologyπ 5) zTotal = 0`, `zTotal` is a coboundary `C.d 4 5 w`.
  have hmem_im : ∃ w : C.X 4, (C.d 4 5).hom w = (C.iCycles 5).hom zTotal := by
    let S_ex : ShortComplex AddCommGrpCat.{0} :=
      ShortComplex.mk (C.toCycles 4 5) (C.homologyπ 5) (C.toCycles_comp_homologyπ 4 5)
    have hEx : S_ex.Exact :=
      S_ex.exact_of_g_is_cokernel
        (C.homologyIsCokernel 4 5 ((ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel 4 5 from rfl)))
    have hker := (ShortComplex.ab_exact_iff_function_exact S_ex).mp hEx
    obtain ⟨w, hw⟩ := (hker zTotal).mp hzTotal_hom
    refine ⟨w, ?_⟩
    have hEq := congrArg (C.iCycles 5).hom hw
    change ((C.toCycles 4 5 ≫ C.iCycles 5).hom w) = (C.iCycles 5).hom zTotal at hEq
    simpa only [HomologicalComplex.toCycles_i] using hEq
  obtain ⟨w, hw⟩ := hmem_im
  -- Evaluate `(C.d 4 5).hom w = ∑ b ∈ s, (φ b).hom (c b)` at the identity tuple `id : Fin 6 → Fin 6`.
  have hval_iCycles : (C.iCycles 5).hom zTotal = ∑ b ∈ s, (φ b).hom (c b) := by
    simp [zTotal, map_sum, ← ConcreteCategory.comp_apply, HomologicalComplex.liftCycles_i]
  have hd_eq : (C.d 4 5).hom w = ∑ b ∈ s, (φ b).hom (c b) := hw.trans hval_iCycles
  let W : (Proj A).Opens := ∏ᶜ fun j : Fin 6 => U j
  have hprod : ∀ t : Finset (Fin 6), t.inf U = Proj.basicOpen A (∏ i ∈ t, MvPolynomial.X i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.inf_insert, ih, ← Proj.basicOpen_mul, Finset.prod_insert hi]
  have hW_eq : W = Proj.basicOpen A (∏ i : Fin 6, MvPolynomial.X i) := by
    have hinf : W = (Finset.univ : Finset (Fin 6)).inf U := by
      apply le_antisymm
      · exact Finset.le_inf fun i _ => leOfHom (Pi.π U i)
      · exact leOfHom (Pi.lift fun i => homOfLE (Finset.inf_le (Finset.mem_univ i)))
    rw [hinf]
    exact hprod Finset.univ
  have hπ_eq := congrArg (fun v => ((TauCeti.CategoryTheory.cechXIso U P 5).hom ≫ Pi.π _ id).hom v) hd_eq
  -- Compute RHS at `id`.
  have hRHS :
      ((TauCeti.CategoryTheory.cechXIso U P 5).hom ≫ Pi.π _ id).hom (∑ b ∈ s, (φ b).hom (c b)) =
        ∑ b ∈ s, projLaurentMonomialSection 5 k b.1 b.2.2 W
          (fun i _ => leOfHom (Pi.π U i)) (c b) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change (φ b ≫ (TauCeti.CategoryTheory.cechXIso U P 5).hom ≫ Pi.π _ id).hom (c b) = _
    rw [TauCeti.CategoryTheory.cechXIso_hom_π]
    erw [cechMonomialCochains_top_component 5 k b id]
    have hbij : Function.Bijective (id : Fin 6 → Fin 6) := Function.bijective_id
    rw [dite_eq_left hbij]
    have hsign : (Equiv.Perm.sign (Equiv.ofBijective id hbij) : ℤ) = 1 := by
      have : Equiv.ofBijective (id : Fin 6 → Fin 6) hbij = 1 := by ext i; rfl
      rw [this, map_one]; rfl
    simp [hsign]
    rfl
  -- Compute LHS at `id`.
  let Wface (m : Fin 6) : (Proj A).Opens := ∏ᶜ fun j : Fin 5 => U (m.succAbove j)
  have hWface_eq (m : Fin 6) :
      Wface m = Proj.basicOpen A (∏ i ∈ Finset.univ.erase m, MvPolynomial.X i) := by
    have hinf : Wface m = (Finset.univ.erase m).inf U := by
      apply le_antisymm
      · refine Finset.le_inf fun i hi => ?_
        have hne : i ≠ m := (Finset.mem_erase.mp hi).1
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        exact leOfHom (Pi.π (fun j : Fin 5 => U (m.succAbove j)) j)
      · exact leOfHom (Pi.lift fun j => homOfLE (Finset.inf_le
          (Finset.mem_erase.mpr ⟨Fin.succAbove_ne m j, Finset.mem_univ _⟩)))
    rw [hinf]
    exact hprod (Finset.univ.erase m)
  have hLHS :
      ((TauCeti.CategoryTheory.cechXIso U P 5).hom ≫ Pi.π _ id).hom ((C.d 4 5).hom w) =
        ∑ m : Fin 6, (-1 : ℤ) ^ (m : ℕ) •
          (F.presheaf.map (Pi.lift fun y : Fin 5 => Pi.π U (m.succAbove y)).op)
            (((TauCeti.CategoryTheory.cechXIso U P 4).hom ≫ Pi.π _ (id ∘ m.succAbove)).hom w) := by
    change (C.d 4 5 ≫ (TauCeti.CategoryTheory.cechXIso U P 5).hom ≫ Pi.π _ id).hom w = _
    dsimp only [C]
    rw [TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_cechXIso_hom_π]
    have hsum_app : ∀ {G H : AddCommGrpCat.{0}} (t : Finset (Fin 6)) (f : Fin 6 → (G ⟶ H)) (x : G),
        (∑ m ∈ t, f m).hom x = ∑ m ∈ t, (f m).hom x := by
      intro G H t f x
      induction t using Finset.induction_on with
      | empty => simp
      | @insert i t hi ih => simp [Finset.sum_insert hi, ih]
    rw [hsum_app]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [AddCommGrpCat.hom_zsmul]
    rfl
  have hsec_eq :
      ∑ m : Fin 6, (-1 : ℤ) ^ (m : ℕ) •
          (F.presheaf.map (Pi.lift fun y : Fin 5 => Pi.π U (m.succAbove y)).op)
            (((TauCeti.CategoryTheory.cechXIso U P 4).hom ≫ Pi.π _ (id ∘ m.succAbove)).hom w) =
        ∑ b ∈ s, projLaurentMonomialSection 5 k b.1 b.2.2 W
          (fun i _ => leOfHom (Pi.π U i)) (c b) :=
    hLHS.symm.trans (hπ_eq.trans hRHS)
  -- Express each face section as a fraction `r m / (∏ i ≠ m, X i)^(d m)`.
  let fm (m : Fin 6) : MvPolynomial (Fin 6) ℂ := ∏ i ∈ Finset.univ.erase m, MvPolynomial.X i
  have hfm_hom (m : Fin 6) : fm m ∈ A 5 := by
    have hcard : (Finset.univ.erase m : Finset (Fin 6)).card = 5 := by simp
    exact hcard ▸ prod_X_mem_homogeneousSubmodule (Finset.univ.erase m)
  have hface_frac (m : Fin 6) :
      ∃ (dm : ℕ) (rm : MvPolynomial (Fin 6) ℂ),
        ∀ (hW0 : projZeroPoint ∈ W),
          ((F.presheaf.map (Pi.lift fun y : Fin 5 => Pi.π U (m.succAbove y)).op)
            (((TauCeti.CategoryTheory.cechXIso U P 4).hom ≫ Pi.π _ (id ∘ m.succAbove)).hom w)).val
            ⟨projZeroPoint, hW0⟩ =
          Localization.mk rm ⟨fm m ^ dm, by
            show fm m ^ dm ∉ (⊥ : Ideal (MvPolynomial (Fin 6) ℂ))
            rw [Ideal.mem_bot]
            exact pow_ne_zero dm (Finset.prod_ne_zero_iff.2 fun i _ => MvPolynomial.X_ne_zero i)⟩ := by
    let sec : Γ(F, Wface m) :=
      ((TauCeti.CategoryTheory.cechXIso U P 4).hom ≫ Pi.π _ (id ∘ m.succAbove)).hom w
    let sec' : Γ(F, Proj.basicOpen A (fm m)) := F.presheaf.map (eqToHom (hWface_eq m).symm).op sec
    obtain ⟨dm, jm, hjm, rm, hrm, hsec'⟩ :=
      Proj.twistingSheaf.exists_eq_const_basicOpen (n := k) (hfm_hom m) (by decide : 0 < 5) sec'
    refine ⟨dm, rm, fun hW0 => ?_⟩
    have hpt : projZeroPoint ∈ Proj.basicOpen A (fm m) := projZeroPoint_mem_basicOpen_prod _
    have heval := congrArg (fun t => t.val ⟨projZeroPoint, hpt⟩) hsec'
    erw [Proj.twistingSheaf.const_apply] at heval
    exact heval
  choose dm rm hrm_eq using hface_frac
  -- Evaluate `hsec_eq` at `projZeroPoint`.
  have hW0 : projZeroPoint ∈ W := hW_eq ▸ projZeroPoint_mem_basicOpen_prod Finset.univ
  have hpt_eq := congrArg (fun t => t.val ⟨projZeroPoint, hW0⟩) hsec_eq
  let S0 : Submonoid (MvPolynomial (Fin 6) ℂ) :=
    @Ideal.primeCompl (MvPolynomial (Fin 6) ℂ) _
      projZeroPoint.asHomogeneousIdeal.toIdeal projZeroPoint.isPrime
  let evalPt : Γ(F, W) →+ Localization S0 :=
    { toFun := fun t => t.val ⟨projZeroPoint, hW0⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hpt_LHS :
      (∑ m : Fin 6, (-1 : ℤ) ^ (m : ℕ) •
        (F.presheaf.map (Pi.lift fun y : Fin 5 => Pi.π U (m.succAbove y)).op)
          (((TauCeti.CategoryTheory.cechXIso U P 4).hom ≫ Pi.π _ (id ∘ m.succAbove)).hom w)).val
          ⟨projZeroPoint, hW0⟩ =
      ∑ m : Fin 6, (-1 : ℤ) ^ (m : ℕ) •
        Localization.mk (rm m) ⟨fm m ^ dm m, by
          show fm m ^ dm m ∉ (⊥ : Ideal (MvPolynomial (Fin 6) ℂ))
          rw [Ideal.mem_bot]
          exact pow_ne_zero (dm m) (Finset.prod_ne_zero_iff.2 fun i _ => MvPolynomial.X_ne_zero i)⟩ := by
    erw [Proj.twistingSheaf.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hz : ∀ (n : ℤ) (t : Γ(F, W)), (n • t).val ⟨projZeroPoint, hW0⟩ = n • t.val ⟨projZeroPoint, hW0⟩ :=
      fun n t => evalPt.map_zsmul n t
    rw [hz]
    exact congrArg ((-1 : ℤ) ^ (m : ℕ) • ·) (hrm_eq m hW0)
  have hpt_RHS :
      (∑ b ∈ s, projLaurentMonomialSection 5 k b.1 b.2.2 W
        (fun i _ => leOfHom (Pi.π U i)) (c b)).val ⟨projZeroPoint, hW0⟩ =
      ∑ b ∈ s, Localization.mk (c b • (1 : MvPolynomial (Fin 6) ℂ))
        ⟨∏ i : Fin 6, MvPolynomial.X i ^ (-b.1 i).toNat, by
          show (∏ i : Fin 6, MvPolynomial.X (R := ℂ) i ^ (-b.1 i).toNat) ∉
            (⊥ : Ideal (MvPolynomial (Fin 6) ℂ))
          rw [Ideal.mem_bot]
          exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (MvPolynomial.X_ne_zero i)⟩ := by
    erw [Proj.twistingSheaf.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    change (projLaurentMonomialSection 5 k b.1 b.2.2 W _ (c b)).val ⟨projZeroPoint, hW0⟩ = _
    rw [projLaurentMonomialSection_eq_const]
    erw [Proj.twistingSheaf.const_apply]
    have hpos_zero : (∏ i : Fin 6, MvPolynomial.X (R := ℂ) i ^ (b.1 i).toNat) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      have hi : b.1 i < 0 := b.2.1 i
      have h0 : (b.1 i).toNat = 0 := Int.toNat_of_nonpos (le_of_lt hi)
      rw [h0, pow_zero]
    simp [hpos_zero]
  rw [hpt_LHS, hpt_RHS] at hpt_eq
  -- Clear all denominators by multiplying by `(∏ i, X i) ^ M` for large `M`.
  let M : ℕ :=
    (Finset.univ.sup dm) + (s.sup fun b => Finset.univ.sup fun i => (-b.1 i).toNat) + 1
  have hM_dm (m : Fin 6) : dm m ≤ M := by
    have : dm m ≤ Finset.univ.sup dm := Finset.le_sup (Finset.mem_univ m)
    omega
  have hM_b (b : Eneg) (hb : b ∈ s) (i : Fin 6) : (-b.1 i).toNat < M := by
    have h1 : (-b.1 i).toNat ≤ Finset.univ.sup (fun j => (-b.1 j).toNat) :=
      Finset.le_sup (f := fun j => (-b.1 j).toNat) (Finset.mem_univ i)
    have h2 : Finset.univ.sup (fun j => (-b.1 j).toNat) ≤
        s.sup (fun b' => Finset.univ.sup fun j => (-b'.1 j).toNat) :=
      Finset.le_sup (f := fun b' : Eneg => Finset.univ.sup fun j => (-b'.1 j).toNat) hb
    omega
  let Xprod : MvPolynomial (Fin 6) ℂ := ∏ i : Fin 6, MvPolynomial.X i
  have hmul := congrArg (fun t => algebraMap (MvPolynomial (Fin 6) ℂ) (Localization S0) (Xprod ^ M) * t) hpt_eq
  rw [Finset.mul_sum, Finset.mul_sum] at hmul
  have hLHS_clear :
      ∑ m : Fin 6, algebraMap (MvPolynomial (Fin 6) ℂ) (Localization S0) (Xprod ^ M) *
          ((-1 : ℤ) ^ (m : ℕ) • Localization.mk (rm m) ⟨fm m ^ dm m, by
            show fm m ^ dm m ∉ (⊥ : Ideal (MvPolynomial (Fin 6) ℂ))
            rw [Ideal.mem_bot]
            exact pow_ne_zero (dm m) (Finset.prod_ne_zero_iff.2 fun i _ => MvPolynomial.X_ne_zero i)⟩) =
        algebraMap (MvPolynomial (Fin 6) ℂ) (Localization S0)
          (∑ m : Fin 6, (-1 : ℤ) ^ (m : ℕ) • (rm m * fm m ^ (M - dm m) * MvPolynomial.X m ^ M)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_smul_comm, map_zsmul]
    congr 1
    have hfac : Xprod ^ M = (fm m ^ (M - dm m) * MvPolynomial.X m ^ M) * fm m ^ dm m := by
      have hsplit : Xprod = fm m * MvPolynomial.X m := by
        dsimp only [Xprod, fm]
        rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ m)]
      rw [hsplit, mul_pow]
      have hpow : fm m ^ M = fm m ^ (M - dm m) * fm m ^ dm m := by
        rw [← pow_add, Nat.sub_add_cancel (hM_dm m)]
      rw [hpow]; ring
    let dsub : S0 := ⟨fm m ^ dm m, by
      show fm m ^ dm m ∉ (⊥ : Ideal (MvPolynomial (Fin 6) ℂ))
      rw [Ideal.mem_bot]
      exact pow_ne_zero (dm m) (Finset.prod_ne_zero_iff.2 fun i _ => MvPolynomial.X_ne_zero i)⟩
    rw [hfac, map_mul, mul_assoc, Localization.mk_eq_mk', IsLocalization.mul_mk'_eq_mk'_of_mul]
    have hcan : IsLocalization.mk' (Localization S0) ((dsub : MvPolynomial (Fin 6) ℂ) * rm m) dsub =
        algebraMap (MvPolynomial (Fin 6) ℂ) (Localization S0) (rm m) :=
      IsLocalization.mk'_mul_cancel_left (M := S0) (rm m) dsub
    rw [show IsLocalization.mk' (Localization S0) (fm m ^ dm m * rm m) dsub =
        algebraMap (MvPolynomial (Fin 6) ℂ) (Localization S0) (rm m) from hcan]
    simp only [map_mul]
    ring
  have hRHS_clear :
      ∑ b ∈ s, algebraMap (MvPolynomial (Fin 6) ℂ) (Localization S0) (Xprod ^ M) *
          Localization.mk (c b • (1 : MvPolynomial (Fin 6) ℂ))
            ⟨∏ i : Fin 6, MvPolynomial.X i ^ (-b.1 i).toNat, by
              show (∏ i : Fin 6, MvPolynomial.X (R := ℂ) i ^ (-b.1 i).toNat) ∉
                (⊥ : Ideal (MvPolynomial (Fin 6) ℂ))
              rw [Ideal.mem_bot]
              exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (MvPolynomial.X_ne_zero i)⟩ =
        algebraMap (MvPolynomial (Fin 6) ℂ) (Localization S0)
          (∑ b ∈ s, c b • (∏ i : Fin 6, MvPolynomial.X i ^ (M - (-b.1 i).toNat))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hfac : Xprod ^ M =
        (∏ i : Fin 6, MvPolynomial.X (R := ℂ) i ^ (M - (-b.1 i).toNat)) *
          (∏ i : Fin 6, MvPolynomial.X (R := ℂ) i ^ (-b.1 i).toNat) := by
      dsimp only [Xprod]
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt (hM_b b hb i))]
    let dsub : S0 := ⟨∏ i : Fin 6, MvPolynomial.X i ^ (-b.1 i).toNat, by
      show (∏ i : Fin 6, MvPolynomial.X (R := ℂ) i ^ (-b.1 i).toNat) ∉
        (⊥ : Ideal (MvPolynomial (Fin 6) ℂ))
      rw [Ideal.mem_bot]
      exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (MvPolynomial.X_ne_zero i)⟩
    rw [hfac, map_mul, mul_assoc, Localization.mk_eq_mk', IsLocalization.mul_mk'_eq_mk'_of_mul]
    have hcancel :
        IsLocalization.mk' (Localization S0)
          ((dsub : MvPolynomial (Fin 6) ℂ) * c b • (1 : MvPolynomial (Fin 6) ℂ)) dsub =
        algebraMap (MvPolynomial (Fin 6) ℂ) (Localization S0) (c b • 1) :=
      IsLocalization.mk'_mul_cancel_left (M := S0) (c b • (1 : MvPolynomial (Fin 6) ℂ)) dsub
    rw [show IsLocalization.mk' (Localization S0)
        ((∏ i : Fin 6, MvPolynomial.X (R := ℂ) i ^ (-b.1 i).toNat) * c b • 1) dsub =
        algebraMap (MvPolynomial (Fin 6) ℂ) (Localization S0) (c b • 1) from hcancel, ← map_mul]
    congr 1
    rw [mul_smul_comm, mul_one]
  rw [hLHS_clear, hRHS_clear] at hmul
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 6) ℂ) (Localization S0)) :=
    IsLocalization.injective (Localization S0) (M := S0) (by
      intro x hx
      rw [mem_nonZeroDivisors_iff_ne_zero]
      intro h0
      have hx' : x ∉ (⊥ : Ideal (MvPolynomial (Fin 6) ℂ)) := hx
      exact hx' (h0 ▸ Ideal.zero_mem _))
  have hpoly := hinj hmul
  -- Read off the coefficient of `d₀ := fun i => M - (-a.1 i).toNat`.
  let d₀ : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => M - (-a.1 i).toNat
  have hcoeff := congrArg (fun q : MvPolynomial (Fin 6) ℂ => q.coeff d₀) hpoly
  have hLHS_zero :
      (∑ m : Fin 6, (-1 : ℤ) ^ (m : ℕ) • (rm m * fm m ^ (M - dm m) * MvPolynomial.X m ^ M)).coeff d₀ = 0 := by
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℂ, MvPolynomial.coeff_smul, coeff_mul_X_pow_eq_zero_of_lt]
    · simp
    · have hpos : 0 < (-a.1 m).toNat := by have := a.2.1 m; omega
      have hlt := hM_b a ha m
      change M - (-a.1 m).toNat < M
      omega
  have hRHS_ca :
      (∑ b ∈ s, c b • (∏ i : Fin 6, MvPolynomial.X (R := ℂ) i ^ (M - (-b.1 i).toNat))).coeff d₀ = c a := by
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single a]
    · rw [MvPolynomial.coeff_smul, smul_eq_mul, prod_X_pow_eq_monomial]
      change c a * (MvPolynomial.monomial d₀ (1 : ℂ)).coeff d₀ = c a
      rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_one]
    · intro b hb hba
      rw [MvPolynomial.coeff_smul, smul_eq_mul, prod_X_pow_eq_monomial]
      let db : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => M - (-b.1 i).toNat
      change c b * (MvPolynomial.monomial db (1 : ℂ)).coeff d₀ = 0
      have hne : db ≠ d₀ := by
        intro hdb
        apply hba
        apply Subtype.ext
        funext i
        have hi : M - (-b.1 i).toNat = M - (-a.1 i).toNat :=
          congrArg (fun f : Fin 6 →₀ ℕ => f i) hdb
        have ha_neg := a.2.1 i
        have hb_neg := b.2.1 i
        have ha_lt := hM_b a ha i
        have hb_lt := hM_b b hb i
        omega
      rw [MvPolynomial.coeff_monomial, ite_eq_right hne, mul_zero]
    · intro hna; exact absurd ha hna
  rw [hLHS_zero, hRHS_ca] at hcoeff
  exact hcoeff.symm

@[blueprint "top_laurent_cohomology_basis"]
theorem projectiveSpaceTopLaurentCohomologyBasis (k : ℤ) :
    let A := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let p := Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))
    letI : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
    let F := Proj.twistingSheaf A k
    letI : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 5) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ (Proj A) F 5
    let E5 := {a : Fin 6 → ℤ // (∀ i, 0 < a i) ∧ ∑ i, a i = -k}
    let Eneg := {a : Fin 6 → ℤ // (∀ i, a i < 0) ∧ ∑ i, a i = k}
    let neg : E5 → Eneg := fun a =>
      ⟨fun i => -a.1 i, (fun i => neg_lt_zero.mpr (a.2.1 i)),
        by simp [Finset.sum_neg_distrib, a.2.2]⟩
    ∃ b : Module.Basis E5 ℂ
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 5),
      ∀ a, b a = (cechMonomialBasisFamily 5 k).2 (neg a) := by
  classical
  intro A p F E5 Eneg neg
  let : (Proj A).Over (Spec (.of ℂ)) := ⟨p⟩
  let : Module ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 5) :=
    AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ (Proj A) F 5
  -- Step 1: Compute `finrank ℂ (Cohomology F 5) = Fintype.card Eneg` via TauCeti `HigherCohomology`.
  let bSym := Pi.basisFun ℂ (Fin 6)
  let fSym := (basisProjComparison ℂ (Fin 6 → ℂ) (Fin 6) bSym).inv
  let Fsym := Proj.twistingSheaf
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 6 → ℂ)) k
  obtain ⟨τ⟩ := twistingSheaf_iso_pushforward_projSym ℂ 5 k
  have hfSym_over : fSym ≫ p = TauCeti.SymmetricAlgebra.projToSpec ℂ (Fin 6 → ℂ) := by
    have h0 : fSym ≫ (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) A).hom =
        TauCeti.SymmetricAlgebra.projToSpec ℂ (Fin 6 → ℂ) :=
      (projMvPolynomialIsoProjSym_inv_isOver ℂ 5).comp_over
    simpa only [relativeProjOverComplex, Over.mk_hom, Proj.toSpecCoeff_def, p] using h0
  let e1 : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 5 ≃ₗ[ℂ]
      TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        ((Scheme.Modules.pushforward fSym).obj Fsym) 5 :=
    Scheme.Modules.cohomologyBaseLinearEquivOfIso ℂ τ 5
  let isoPush := TauCeti.AlgebraicGeometry.cohomologyPushforwardIso fSym Fsym 5
  let e2Add : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Fsym 5 ≃+
      TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        ((Scheme.Modules.pushforward fSym).obj Fsym) 5 :=
    { toFun := isoPush.inv.hom
      invFun := isoPush.hom.hom
      left_inv := fun x => by change (isoPush.inv ≫ isoPush.hom) x = x; simp
      right_inv := fun x => by change (isoPush.hom ≫ isoPush.inv) x = x; simp
      map_add' := (isoPush.inv.hom).map_add }
  have h2smul := closed_immersion_cohomology_complex_linear fSym hfSym_over Fsym 5
  let e2 : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology Fsym 5 ≃ₗ[ℂ]
      TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        ((Scheme.Modules.pushforward fSym).obj Fsym) 5 :=
    e2Add.toLinearEquiv fun c x => h2smul c x
  obtain ⟨e3⟩ := bSym.nonempty_linearEquiv_cohomology_top_twistingSheaf k (n := 4) (by simp)
  let eNegEquiv : TauCeti.SymmetricAlgebra.negativeExponents (Fin 6) k ≃ Eneg :=
    { toFun := fun x => ⟨x.1, (TauCeti.SymmetricAlgebra.mem_negativeExponents.1 x.2).2,
        (TauCeti.SymmetricAlgebra.mem_negativeExponents.1 x.2).1⟩
      invFun := fun x => ⟨x.1, TauCeti.SymmetricAlgebra.mem_negativeExponents.2 ⟨x.2.2, x.2.1⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Fintype (TauCeti.SymmetricAlgebra.negativeExponents (Fin 6) k) := Fintype.ofFinite _
  have : Fintype Eneg := Fintype.ofEquiv _ eNegEquiv
  let eTotal : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 5 ≃ₗ[ℂ] (Eneg →₀ ℂ) :=
    e1.trans (e2.symm.trans (e3.trans (Finsupp.domLCongr eNegEquiv)))
  have : FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 5) :=
    eTotal.symm.finiteDimensional
  have hfinrank : Module.finrank ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 5) =
      Fintype.card Eneg := by
    rw [eTotal.finrank_eq, Module.finrank_finsupp_self]
  -- Step 2: Combine linear independence with `finrank = Fintype.card Eneg`.
  have hli : LinearIndependent ℂ (cechMonomialBasisFamily 5 k).2 :=
    topLaurent_linearIndependent k
  have hspan : Submodule.span ℂ (Set.range (cechMonomialBasisFamily 5 k).2) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, hfinrank]
  let bneg : Module.Basis Eneg ℂ
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F 5) :=
    Module.Basis.mk hli (by rw [hspan])
  let negEquiv : E5 ≃ Eneg :=
    { toFun := neg
      invFun := fun a =>
        ⟨fun i => -a.1 i, (fun i => neg_pos.mpr (a.2.1 i)),
          by simp [Finset.sum_neg_distrib, a.2.2]⟩
      left_inv := by intro a; apply Subtype.ext; funext i; exact Int.neg_neg _
      right_inv := by intro a; apply Subtype.ext; funext i; exact Int.neg_neg _ }
  refine ⟨bneg.reindex negEquiv.symm, ?_⟩
  intro a
  simp [negEquiv, bneg]

end HodgeAtoms

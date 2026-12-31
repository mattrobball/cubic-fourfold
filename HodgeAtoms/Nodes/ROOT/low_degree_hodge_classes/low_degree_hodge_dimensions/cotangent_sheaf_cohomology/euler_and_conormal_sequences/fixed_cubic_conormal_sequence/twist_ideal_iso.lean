module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.fixed_cubic_conormal_sequence.chart_quotient.ideal_sections
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
import TauCeti.AlgebraicGeometry.Modules.Sheaf

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

private lemma proj_mem_basicOpen_X (x : Proj A) :
    ∃ j : Fin 6, x ∈ Proj.basicOpen A (MvPolynomial.X j) := by
  by_contra h
  push Not at h
  obtain ⟨i, hi, s, hs, hsx⟩ := x.exists_le_mem_notMem 1
  apply hsx
  rw [MvPolynomial.as_sum s]
  refine Ideal.sum_mem _ fun d hd => ?_
  have hdeg : (Finsupp.weight 1) d = i := by
    have hs' : s.IsHomogeneous i := (MvPolynomial.mem_homogeneousSubmodule i s).1 hs
    exact hs' (MvPolynomial.mem_support_iff.1 hd)
  have hne : d ≠ 0 := by
    intro h0
    subst h0
    simp at hdeg
    omega
  obtain ⟨j, hj⟩ : ∃ j : Fin 6, d j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finsupp.ext hall)
  have hXj : (MvPolynomial.X j : MvPolynomial (Fin 6) ℂ) ∈ x.asHomogeneousIdeal.toIdeal :=
    not_not.1 (h j)
  have hadd : Finsupp.single j 1 + (d - Finsupp.single j 1) = d := by
    ext k
    by_cases hk : k = j
    · subst hk
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply]
      omega
    · simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hk, Finsupp.tsub_apply]
  have hmon : MvPolynomial.monomial d (s.coeff d) =
      MvPolynomial.X j * MvPolynomial.monomial (d - Finsupp.single j 1) (s.coeff d) := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hadd]
  rw [hmon]
  exact Ideal.mul_mem_right _ _ hXj

/-- Let R = ℂ[x₀,…,x₅] with its total-degree grading A, P = Proj(R), F a nonzero homogeneous
cubic, X = Proj(R/(F)) and i : X → P the canonical closed immersion cubicHypersurfaceInclusion
with ideal sheaf I_X = ker(O_P → i_*O_X), in Lean (cubicHypersurfaceInclusion F hF hhom).ker.sheaf.
Let O_P(-3) be Proj.twistingSheaf A (-3). Then there is an isomorphism of O_P-modules
e : O_P(-3) ≅ I_X given by multiplication by F such that, for each j, on the chart
U_j = D₊(x_j) the composite O_P(-3) → I_X → O_P sends the standard generator x_j^{-3} of
O_P(-3)(U_j), in Lean Proj.twistingSheaf.chartGenerator (-3) (MvPolynomial.X j) hx U le_rfl,
to the section F/x_j³ of O_P(U_j), in Lean (Proj.awayToSection A (MvPolynomial.X j)).hom
(HomogeneousLocalization.Away.mk A hx 3 F hhom). -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.fixed_cubic_conormal_sequence.twist_ideal_iso"]
theorem fixed_cubic_twist_ideal_iso
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0) (hhom : F ∈ A 3) :
    ∃ e : Proj.twistingSheaf A (-3) ≅ (cubicHypersurfaceInclusion F hF hhom).ker.sheaf,
      ∀ j : Fin 6,
        let U : (Proj A).Opens := Proj.basicOpen A (MvPolynomial.X j)
        let hx : MvPolynomial.X j ∈ A 1 :=
          (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ j)
        Scheme.Modules.Hom.app (e.hom ≫ (cubicHypersurfaceInclusion F hF hhom).ker.sheafι) U
            (Proj.twistingSheaf.chartGenerator (-3) (MvPolynomial.X j) hx U le_rfl) =
          (Proj.awayToSection A (MvPolynomial.X j)).hom
            (HomogeneousLocalization.Away.mk A hx 3 F hhom) := by
  let : IsClosedImmersion (cubicHypersurfaceInclusion F hF hhom) :=
    cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  let I := (cubicHypersurfaceInclusion F hF hhom).ker
  -- Multiplication by F : O_P(-3) → O_P
  let φApp (U : (Proj A).Opens) :
      Γ(Proj.twistingSheaf A (-3), U) →ₗ[Γ(Proj A, U)] Γ(Proj A, U) :=
    (Proj.sectionsLinearEquivTwistingSheafZero A U).symm.toLinearMap.comp
      (Proj.twistingSheaf.mul A U 3 (-3) (Proj.toTwistingSheaf A rfl U ⟨F, hhom⟩))
  have hφApp_val (U : (Proj A).Opens) (s : Γ(Proj.twistingSheaf A (-3), U)) (x : U) :
      let := x.val.isPrime
      ((φApp U s).val x).val =
        Localization.mk F (1 : x.val.asHomogeneousIdeal.toIdeal.primeCompl) * s.val x :=
    Proj.sectionsLinearEquivTwistingSheafZero_symm_apply_val U _ x
  have hφ_nat {U V : (Proj A).Opens} (i : V ⟶ U) (s : Γ(Proj.twistingSheaf A (-3), U)) :
      (Proj A).presheaf.map i.op (φApp U s) =
        φApp V ((Proj.twistingSheaf A (-3)).presheaf.map i.op s) := by
    apply Subtype.ext
    funext x
    apply HomogeneousLocalization.val_injective
    exact (hφApp_val U s (i x)).trans
      (hφApp_val V ((Proj.twistingSheaf A (-3)).presheaf.map i.op s) x).symm
  let φAppHom (U : (Proj A).Opensᵒᵖ) :
      (Proj.twistingSheaf A (-3)).val.obj U ⟶
        (SheafOfModules.unit (Proj A).ringCatSheaf).val.obj U :=
    ConcreteCategory.ofHom (C := ModuleCat ((Proj A).ringCatSheaf.obj.obj U))
      { toFun := fun s => φApp U.unop s
        map_add' := fun s t => (φApp U.unop).map_add s t
        map_smul' := fun r s => (φApp U.unop).map_smul r s }
  let φ : Proj.twistingSheaf A (-3) ⟶ SheafOfModules.unit (Proj A).ringCatSheaf :=
    ⟨{ app := φAppHom
       naturality := fun {U V} i => by
         ext s
         exact (hφ_nat i.unop s).symm }⟩
  have hφ_app (U : (Proj A).Opens) (s : Γ(Proj.twistingSheaf A (-3), U)) :
      Scheme.Modules.Hom.app φ U s = φApp U s := rfl
  -- Formula on standard chart generators
  have hφ_chart (j : Fin 6) :
      let U : (Proj A).Opens := Proj.basicOpen A (MvPolynomial.X j)
      let hx : MvPolynomial.X j ∈ A 1 :=
        (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ j)
      φApp U (Proj.twistingSheaf.chartGenerator (-3) (MvPolynomial.X j) hx U le_rfl) =
        (Proj.awayToSection A (MvPolynomial.X j)).hom
          (HomogeneousLocalization.Away.mk A hx 3 F hhom) := by
    intro U hx
    apply Subtype.ext
    funext x
    let := x.val.isPrime
    apply HomogeneousLocalization.val_injective
    erw [hφApp_val, Proj.twistingSheaf.chartGenerator_apply, Proj.val_awayToSection_mk_apply]
    rw [Localization.mk_mul]
    apply Localization.mk_eq_mk_iff.2
    apply Localization.r_of_eq
    simp
  -- Standard chart ideal equals span of f_j
  have hI_chart (j : Fin 6) :
      let U : (Proj A).Opens := Proj.basicOpen A (MvPolynomial.X j)
      let hx : MvPolynomial.X j ∈ A 1 :=
        (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ j)
      let fj : Γ(Proj A, U) := (Proj.awayToSection A (MvPolynomial.X j)).hom
        (HomogeneousLocalization.Away.mk A hx 3 F hhom)
      I.sections U = Ideal.span ({fj} : Set Γ(Proj A, U)) := by
    intro U hx fj
    have hsec : I.sections U = RingHom.ker ((cubicHypersurfaceInclusion F hF hhom).app U).hom := by
      ext s
      exact Scheme.Hom.mem_ker_sections_iff (cubicHypersurfaceInclusion F hF hhom)
    rw [hsec, chart_quotient_ideal_sections F hF hhom j, Ideal.map_span, Set.image_singleton]
    rfl
  -- φ lands in I.sections on every open
  have hmem : ∀ (U : (Proj A).Opens) (s : Γ(Proj.twistingSheaf A (-3), U)),
      Scheme.Modules.Hom.app φ U s ∈ I.sections U := by
    intro U s
    refine I.mem_sections_of_forall_exists fun x hxU => ?_
    obtain ⟨j, hxj⟩ := proj_mem_basicOpen_X x
    let Uj : (Proj A).Opens := Proj.basicOpen A (MvPolynomial.X j)
    have hx : MvPolynomial.X j ∈ A 1 :=
      (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ j)
    let V : (Proj A).Opens := U ⊓ Uj
    refine ⟨V, homOfLE inf_le_left, ⟨hxU, hxj⟩, ?_⟩
    rw [hφ_app, hφ_nat]
    let eV := Proj.twistingSheaf.chartSectionsLinearEquiv (-3) (MvPolynomial.X j) hx V inf_le_right
    let a : Γ(Proj A, V) := eV.symm ((Proj.twistingSheaf A (-3)).presheaf.map (homOfLE inf_le_left).op s)
    have hsV : (Proj.twistingSheaf A (-3)).presheaf.map (homOfLE inf_le_left).op s =
        a • Proj.twistingSheaf.chartGenerator (-3) (MvPolynomial.X j) hx V inf_le_right :=
      (eV.apply_symm_apply _).symm.trans
        (Proj.twistingSheaf.chartSectionsLinearEquiv_apply (-3) (MvPolynomial.X j) hx V inf_le_right a)
    rw [hsV, map_smul, smul_eq_mul]
    refine Ideal.mul_mem_left _ a ?_
    have hgen : φApp V (Proj.twistingSheaf.chartGenerator (-3) (MvPolynomial.X j) hx V inf_le_right) =
        (Proj A).presheaf.map (homOfLE inf_le_right).op
          (φApp Uj (Proj.twistingSheaf.chartGenerator (-3) (MvPolynomial.X j) hx Uj le_rfl)) := by
      rw [hφ_nat, Proj.twistingSheaf.res_chartGenerator]
    rw [hgen]
    refine I.map_mem_sections (homOfLE inf_le_right) ?_
    rw [hφ_chart j, hI_chart j]
    exact Ideal.subset_span (Set.mem_singleton _)
  -- Lift φ to ψ : O_P(-3) → I.sheaf
  let ψ : Proj.twistingSheaf A (-3) ⟶ I.sheaf := I.sheafLift φ hmem
  -- φApp is injective on every open since MvPolynomial is an integral domain and F ≠ 0
  have hφ_inj (U : (Proj A).Opens) : Function.Injective (φApp U) := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    apply Proj.twistingSheaf.ext
    intro x
    let : x.val.asHomogeneousIdeal.toIdeal.IsPrime := x.val.isPrime
    have hle : x.val.asHomogeneousIdeal.toIdeal.primeCompl ≤
        nonZeroDivisors (MvPolynomial (Fin 6) ℂ) :=
      Ideal.primeCompl_le_nonZeroDivisors _
    let : IsDomain (Localization.AtPrime x.val.asHomogeneousIdeal.toIdeal) :=
      IsLocalization.isDomain_localization hle
    have hmul : Localization.mk F (1 : x.val.asHomogeneousIdeal.toIdeal.primeCompl) * s.val x = 0 := by
      rw [← hφApp_val U s x, hs]
      exact HomogeneousLocalization.val_zero
    have hFne : Localization.mk F (1 : x.val.asHomogeneousIdeal.toIdeal.primeCompl) ≠ 0 := by
      intro h0
      have hinj := IsLocalization.injective (Localization.AtPrime x.val.asHomogeneousIdeal.toIdeal) hle
      apply hF
      apply hinj
      rw [map_zero]
      exact (Localization.mk_one_eq_algebraMap F).symm.trans h0
    exact (mul_eq_zero.mp hmul).resolve_left hFne
  -- Show ψ is an iso on the basis of affine opens contained in some standard chart D_+(X j)
  let ι := { W : (Proj A).affineOpens // ∃ j : Fin 6, W.1 ≤ Proj.basicOpen A (MvPolynomial.X j) }
  let B : ι → (Proj A).Opens := fun W => W.1.1
  have hB : TopologicalSpace.Opens.IsBasis (Set.range B) := by
    rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
    intro U x hxU
    obtain ⟨j, hxj⟩ := proj_mem_basicOpen_X x
    obtain ⟨W, hWaff, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset (U := U ⊓ Proj.basicOpen A (MvPolynomial.X j)) ⟨hxU, hxj⟩
    refine ⟨W, ⟨⟨⟨W, hWaff⟩, ⟨j, hWU.trans inf_le_right⟩⟩, rfl⟩, hxW, hWU.trans inf_le_left⟩
  have hψ_iso : IsIso ψ := by
    refine Scheme.Modules.Hom.isIso_of_isBasis ψ hB fun W => ?_
    rw [ConcreteCategory.isIso_iff_bijective]
    constructor
    · intro s₁ s₂ hEq
      apply hφ_inj W.1.1
      have hfac := congrArg (Scheme.Modules.Hom.app I.sheafι W.1.1) hEq
      change Scheme.Modules.Hom.app (ψ ≫ I.sheafι) W.1.1 s₁ =
        Scheme.Modules.Hom.app (ψ ≫ I.sheafι) W.1.1 s₂ at hfac
      rw [I.sheafLift_ι] at hfac
      exact hfac
    · intro t
      obtain ⟨j, hWj⟩ := W.2
      let Uj : (Proj A).Opens := Proj.basicOpen A (MvPolynomial.X j)
      have hx : MvPolynomial.X j ∈ A 1 :=
        (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ j)
      let Uj' : (Proj A).affineOpens := ⟨Uj, Proj.isAffineOpen_basicOpen A (MvPolynomial.X j) hx Nat.one_pos⟩
      have htmem : (Scheme.Modules.Hom.app I.sheafι W.1.1 t : Γ(Proj A, W.1.1)) ∈ I.ideal W.1 := by
        rw [← I.sections_eq_ideal W.1]
        exact I.sheafι_app_mem W.1.1 t
      rw [← I.map_ideal (U := W.1) (V := Uj') hWj, ← I.sections_eq_ideal Uj', hI_chart j,
        Ideal.map_span, Set.image_singleton] at htmem
      obtain ⟨a, ha⟩ := (Ideal.mem_span_singleton (α := Γ(Proj A, W.1.1))).1 htmem
      refine ⟨a • Proj.twistingSheaf.chartGenerator (-3) (MvPolynomial.X j) hx W.1.1 hWj, ?_⟩
      apply I.sheafι_app_injective W.1.1
      have hcomp : Scheme.Modules.Hom.app I.sheafι W.1.1
          (Scheme.Modules.Hom.app ψ W.1.1
            (a • Proj.twistingSheaf.chartGenerator (-3) (MvPolynomial.X j) hx W.1.1 hWj)) =
          φApp W.1.1 (a • Proj.twistingSheaf.chartGenerator (-3) (MvPolynomial.X j) hx W.1.1 hWj) := by
        change Scheme.Modules.Hom.app (ψ ≫ I.sheafι) W.1.1 _ = _
        rw [I.sheafLift_ι]
        rfl
      rw [hcomp, map_smul, smul_eq_mul, ha, mul_comm]
      congr 1
      have hgen : φApp W.1.1 (Proj.twistingSheaf.chartGenerator (-3) (MvPolynomial.X j) hx W.1.1 hWj) =
          (Proj A).presheaf.map (homOfLE hWj).op
            (φApp Uj (Proj.twistingSheaf.chartGenerator (-3) (MvPolynomial.X j) hx Uj le_rfl)) := by
        rw [hφ_nat, Proj.twistingSheaf.res_chartGenerator]
      rw [hgen, hφ_chart j]
      rfl
  refine ⟨asIso ψ, fun j => ?_⟩
  intro U hx
  change Scheme.Modules.Hom.app (ψ ≫ I.sheafι) U _ = _
  rw [I.sheafLift_ι, hφ_app]
  exact hφ_chart j

end HodgeAtoms

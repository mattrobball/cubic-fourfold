module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.CategoryTheory TauCeti.AlgebraicGeometry.Scheme.Modules
open SymmetricAlgebra (ι)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule ι_mem_homogeneousSubmodule)

namespace HodgeAtoms

universe u

local notation "pc[" x "]" =>
  (@Ideal.primeCompl _ _ (HomogeneousIdeal.toIdeal (ProjectiveSpectrum.asHomogeneousIdeal x))
    (ProjectiveSpectrum.isPrime x))

/-- A section of `𝒪(-n-1)` on the intersection of all standard charts of `ℙⁿ` is a constant
multiple of `1/(x_0⋯x_n)` plus a sum of sections each regular on the intersection of all charts
but one. -/
private theorem twistingSheaf_full_intersection_decomposition
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (V : (Proj (homogeneousSubmodule R M)).Opens)
    (hqV : Proj.basicOpen (homogeneousSubmodule R M) (∏ i, ι R M (b i)) ≤ V)
    (hVq : V ≤ Proj.basicOpen (homogeneousSubmodule R M) (∏ i, ι R M (b i)))
    (s : Γ(Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)), V)) :
    ∃ (c : R) (t : ∀ i : ULift.{u} (Fin (n + 1)),
        Γ(Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)),
          Proj.basicOpen (homogeneousSubmodule R M)
            (∏ j ∈ Finset.univ.erase i, ι R M (b j))))
      (hle : ∀ i : ULift.{u} (Fin (n + 1)), V ≤ Proj.basicOpen (homogeneousSubmodule R M)
        (∏ j ∈ Finset.univ.erase i, ι R M (b j))),
      (n = 0 → ∀ i, t i = 0) ∧
      ∀ x : V, (s.val x : Localization pc[x.1]) =
        Localization.mk (algebraMap R (_root_.SymmetricAlgebra R M) c)
          (⟨∏ i, ι R M (b i), hVq x.2⟩ : pc[x.1]) +
          ∑ i, ((t i).val ⟨x.1, hle i x.2⟩ : Localization pc[x.1]) := by
  classical
  let A := homogeneousSubmodule R M
  let I := ULift.{u} (Fin (n + 1))
  let y (i : I) : _root_.SymmetricAlgebra R M := ι R M (b i)
  let q := ∏ i : I, y i
  let p (i : I) := ∏ j ∈ Finset.univ.erase i, y j
  have hy (i : I) : y i ∈ A 1 := ι_mem_homogeneousSubmodule R M _
  have hprod (w : Finset I) (d : I → ℕ) : (∏ i ∈ w, y i ^ d i) ∈ A (∑ i ∈ w, d i) := by
    refine SetLike.prod_mem_graded A d (fun i ↦ y i ^ d i) (F := w) (fun i _ ↦ ?_)
    simpa using SetLike.pow_mem_graded (d i) (hy i)
  have hq : q ∈ A (n + 1) := by simpa [q, I] using hprod Finset.univ (fun _ ↦ 1)
  have hp (i : I) : p i ∈ A n := by
    simpa [p, I, Finset.card_erase_of_mem] using hprod (Finset.univ.erase i) (fun _ ↦ 1)
  have hqp (i : I) : q = y i * p i := (Finset.mul_prod_erase _ y (Finset.mem_univ i)).symm
  have hle (i : I) : V ≤ Proj.basicOpen A (p i) := by
    refine hVq.trans ?_
    change Proj.basicOpen A q ≤ _
    rw [hqp i, Proj.basicOpen_mul]
    exact inf_le_right
  obtain ⟨k, j, h, r, hr, hs⟩ := Proj.twistingSheaf.exists_eq_const_basicOpen (𝒜 := A)
    (n := -(n + 1 : ℤ)) hq (Nat.succ_pos n)
    ((Proj.twistingSheaf A (-(n + 1 : ℤ))).presheaf.map (homOfLE hqV).op s)
  have hqk (m : ℕ) : q ^ m ∈ A (m * (n + 1)) := by
    simpa [mul_comm] using SetLike.pow_mem_graded m hq
  have hsval (x : V) : (s.val x : Localization pc[x.1]) =
      Localization.mk r (⟨q ^ k, pow_mem (show q ∈ pc[x.1] from hVq x.2) k⟩ : pc[x.1]) := by
    have := congrArg (fun z ↦ z.val ⟨x.1, hVq x.2⟩) hs
    exact ((Proj.twistingSheaf.res_apply (homOfLE hqV) s ⟨x.1, hVq x.2⟩).symm.trans this).trans
      (Proj.twistingSheaf.const_apply ..)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 ↦ ?_
    subst h0
    push_cast at h
    omega
  obtain rfl : j = k' * (n + 1) := by
    have : (j : ℤ) = ((k' * (n + 1) : ℕ) : ℤ) := by
      rw [h]
      push_cast
      ring
    exact_mod_cast this
  let e := SymmetricAlgebra.equivMvPolynomial b
  have hhom : (e r).IsHomogeneous (k' * (n + 1)) :=
    (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M b _ _).2 hr
  have hsum : r = ∑ d ∈ (e r).support,
      algebraMap R (_root_.SymmetricAlgebra R M) ((e r).coeff d) * ∏ i, y i ^ d i := by
    apply e.injective
    rw [map_sum]
    conv_lhs => rw [(e r).as_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_mul, AlgEquiv.commutes, map_prod, MvPolynomial.monomial_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), MvPolynomial.algebraMap_eq]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_pow]
    simp only [y, e, SymmetricAlgebra.equivMvPolynomial_ι_apply]
  have hmono : ∀ d ∈ (e r).support, ∃ (c : R)
      (t : ∀ i : I, Γ(Proj.twistingSheaf A (-(n + 1 : ℤ)), Proj.basicOpen A (p i))),
      (n = 0 → ∀ i, t i = 0) ∧
      ∀ x : V, Localization.mk
          (algebraMap R (_root_.SymmetricAlgebra R M) ((e r).coeff d) * ∏ i, y i ^ d i)
          (⟨q ^ (k' + 1), pow_mem (show q ∈ pc[x.1] from hVq x.2) _⟩ : pc[x.1]) =
        Localization.mk (algebraMap R (_root_.SymmetricAlgebra R M) c) (⟨q, hVq x.2⟩ : pc[x.1]) +
          ∑ i, ((t i).val ⟨x.1, hle i x.2⟩ : Localization pc[x.1]) := by
    intro d hd
    have hdeg : ∑ i, d i = k' * (n + 1) := by
      have := hhom (MvPolynomial.mem_support_iff.1 hd)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at this
      simpa using this
    set c0 := (e r).coeff d
    by_cases hex : ∃ i, k' + 1 ≤ d i
    · obtain ⟨i, hi⟩ := hex
      have hn : n ≠ 0 := by
        rintro rfl
        have h1 : d i ≤ ∑ i, d i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
        omega
      set m := algebraMap R (_root_.SymmetricAlgebra R M) c0 *
        (y i ^ (d i - (k' + 1)) * ∏ l ∈ Finset.univ.erase i, y l ^ d l) with hmdef
      have hsplit : (d i - (k' + 1)) + ∑ l ∈ Finset.univ.erase i, d l + (k' + 1) =
          k' * (n + 1) := by
        have := Finset.add_sum_erase Finset.univ (fun l ↦ d l) (Finset.mem_univ i)
        omega
      have hm : m ∈ A ((d i - (k' + 1)) + ∑ l ∈ Finset.univ.erase i, d l) := by
        have h0 : algebraMap R (_root_.SymmetricAlgebra R M) c0 ∈ A 0 :=
          SetLike.algebraMap_mem_graded A c0
        have h1 : y i ^ (d i - (k' + 1)) ∈ A (d i - (k' + 1)) := by
          simpa using SetLike.pow_mem_graded (d i - (k' + 1)) (hy i)
        simpa using SetLike.mul_mem_graded h0 (SetLike.mul_mem_graded h1 (hprod _ d))
      have hpk : p i ^ (k' + 1) ∈ A ((k' + 1) * n) := by
        simpa using SetLike.pow_mem_graded (k' + 1) (hp i)
      have hdegm : (((d i - (k' + 1)) + ∑ l ∈ Finset.univ.erase i, d l : ℕ) : ℤ) =
          (((k' + 1) * n : ℕ) : ℤ) + -(n + 1 : ℤ) := by
        have : (d i - (k' + 1)) + ∑ l ∈ Finset.univ.erase i, d l + (n + 1) = (k' + 1) * n := by
          have h1 : k' * (n + 1) = k' * n + k' := by ring
          have h2 : (k' + 1) * n = k' * n + n := by ring
          omega
        omega
      let τ := Proj.twistingSheaf.const (𝒜 := A) (n := -(n + 1 : ℤ)) hdegm m (p i ^ (k' + 1))
        hm hpk (Proj.basicOpen A (p i)) (Proj.le_basicOpen_pow A (p i) (k' + 1))
      refine ⟨0, Pi.single i τ, fun h0 ↦ absurd h0 hn, fun x ↦ ?_⟩
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, map_zero, Localization.mk_zero, zero_add]
        refine Eq.trans ?_ (Proj.twistingSheaf.const_apply hdegm m (p i ^ (k' + 1)) hm hpk
          (Proj.le_basicOpen_pow A (p i) (k' + 1)) ⟨x.1, hle i x.2⟩).symm
        refine Localization.mk_eq_mk_iff.2 (Localization.r_of_eq ?_)
        change p i ^ (k' + 1) * (algebraMap R (_root_.SymmetricAlgebra R M) c0 * ∏ i, y i ^ d i) =
          q ^ (k' + 1) * m
        have hpow : y i ^ d i = y i ^ (k' + 1) * y i ^ (d i - (k' + 1)) := by
          rw [← pow_add, Nat.add_sub_cancel' hi]
        rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ y l ^ d l) (Finset.mem_univ i), hqp i,
          hmdef, hpow]
        ring
      · intro l _ hl
        rw [Pi.single_eq_of_ne hl]
        rfl
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    · push Not at hex
      have hall (i : I) : d i = k' := by
        by_contra hne
        have hlt : d i < k' := by have := hex i; omega
        have h1 : ∑ l, d l < ∑ _l : I, k' :=
          Finset.sum_lt_sum (fun l _ ↦ by have := hex l; omega) ⟨i, Finset.mem_univ i, hlt⟩
        rw [hdeg, Finset.sum_const, Finset.card_univ] at h1
        simp [I, mul_comm] at h1
      refine ⟨c0, 0, fun _ _ ↦ rfl, fun x ↦ ?_⟩
      rw [Finset.sum_eq_zero fun i _ ↦ by rw [Pi.zero_apply]; rfl, add_zero]
      refine Localization.mk_eq_mk_iff.2 (Localization.r_of_eq ?_)
      change q * (algebraMap R (_root_.SymmetricAlgebra R M) c0 * ∏ i, y i ^ d i) =
        q ^ (k' + 1) * algebraMap R (_root_.SymmetricAlgebra R M) c0
      rw [Finset.prod_congr rfl fun i _ ↦ by rw [hall i], Finset.prod_pow]
      change q * (_ * q ^ k') = _
      ring
  choose! c t ht0 ht using hmono
  refine ⟨∑ d ∈ (e r).support, c d, fun i ↦ ∑ d ∈ (e r).support, t d i, hle,
    fun h0 i ↦ Finset.sum_eq_zero fun d hd ↦ ht0 d hd h0 i, fun x ↦ ?_⟩
  have hmk (w : Finset (I →₀ ℕ)) (f : (I →₀ ℕ) → _root_.SymmetricAlgebra R M)
      (den : pc[x.1]) :
      Localization.mk (∑ d ∈ w, f d) den = ∑ d ∈ w, Localization.mk (f d) den := by
    induction w using Finset.induction_on with
    | empty => simp [Localization.mk_zero]
    | insert a w ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, Localization.add_mk_self]
  have key : (s.val x : Localization pc[x.1]) = ∑ d ∈ (e r).support, (Localization.mk
        (algebraMap R (_root_.SymmetricAlgebra R M) (c d)) (⟨q, hVq x.2⟩ : pc[x.1]) +
      ∑ i, ((t d i).val ⟨x.1, hle i x.2⟩ : Localization pc[x.1])) := by
    rw [hsval x]
    conv_lhs => rw [hsum]
    rw [hmk]
    exact Finset.sum_congr rfl fun d hd ↦ ht d hd x
  rw [key, Finset.sum_add_distrib, map_sum, hmk, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (Proj.twistingSheaf.sum_apply _ _ _).symm

/-- The ordered top Čech class is the image of the class of the Čech cocycle with value
`1/(x_0⋯x_n)` on the intersection of all standard charts. -/
private theorem projectiveSpaceTopCechClass_eq_cech
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M) :
    let A := homogeneousSubmodule R M
    let U (i : ULift.{u} (Fin (n + 1))) := Proj.basicOpen A (ι R M (b i))
    let F := Proj.twistingSheaf A (-(n + 1 : ℤ))
    let P := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F).obj
    let K := (strictMonoCechComplexFunctor U).obj P
    ∃ (hAffine : ∀ s : Finset (ULift.{u} (Fin (n + 1))), s.Nonempty → IsAffineOpen (s.inf U))
      (hcover : ⨆ i, U i = ⊤)
      (z : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ K.X n) (hz : z ≫ K.d n (n + 1) = 0),
      (∀ a : {a : Fin (n + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a},
        ∀ x : (∏ᶜ fun j ↦ U (a.val j) : (Proj A).Opens),
        ∀ hx : (∏ i, ι R M (b i)) ∈ pc[x.1],
        ((show Γ(F, ∏ᶜ fun j ↦ U (a.val j)) from
            (strictMonoCechComplexπ U P a) (z (ULift.up 1))).val x : Localization pc[x.1]) =
          Localization.mk 1 (⟨_, hx⟩ : pc[x.1])) ∧
      projectiveSpaceTopCechClass n b =
        (AlgebraicGeometry.Scheme.Modules.homologyCechComplexIsoCohomology U hAffine hcover F n).hom
          (HomologicalComplex.homologyMap (strictMonoCechComplexHomotopyEquiv U P).inv n
            ((K.liftCycles' z (n + 1) (by simp) hz ≫ K.homologyπ n) (ULift.up (1 : ℤ)))) := by
  classical
  intro A U F P K
  let I := ULift.{u} (Fin (n + 1))
  let x (i : I) := ι R M (b i)
  have hx (i : I) : x i ∈ A 1 := ι_mem_homogeneousSubmodule R M _
  have hprod (s : Finset I) : (∏ i ∈ s, x i) ∈ A s.card := by
    simpa using SetLike.prod_mem_graded A (fun _ ↦ 1) (fun i ↦ x i) (F := s) (fun i _ ↦ hx i)
  have hOpen (s : Finset I) : Proj.basicOpen A (∏ i ∈ s, x i) = s.inf U := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Proj.basicOpen_mul, ih, Finset.inf_insert]
  have hAffine (s : Finset I) (hs : s.Nonempty) : IsAffineOpen (s.inf U) := by
    rw [← hOpen]
    exact Proj.isAffineOpen_basicOpen A _ (hprod s) (Finset.card_pos.mpr hs)
  have hcover : ⨆ i, U i = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M b b.span_eq
  let q := ∏ i : I, x i
  have hq : q ∈ A (n + 1) := by simpa [q, I] using hprod Finset.univ
  let z : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ K.X n :=
    strictMonoCechComplexLift U P fun a ↦ by
      have ha : Function.Surjective a.1 := by
        have h := Finite.surjective_of_injective (f := fun j ↦ (a.1 j).down)
          (ULift.down_injective.comp a.2.injective)
        intro i
        obtain ⟨j, hj⟩ := h i.down
        exact ⟨j, ULift.down_injective hj⟩
      let V := ∏ᶜ fun j ↦ U (a.1 j)
      have hV : V ≤ Proj.basicOpen A q := by
        change V ≤ Proj.basicOpen A (∏ i ∈ Finset.univ, x i)
        rw [hOpen]
        apply Finset.le_inf
        intro i _
        obtain ⟨j, rfl⟩ := ha i
        exact (Limits.Pi.π (fun j ↦ U (a.1 j)) j).le
      let frac := Proj.twistingSheaf.const (𝒜 := A) (n := -(n + 1 : ℤ))
        (i := n + 1) (j := 0) (by push_cast; omega) 1 q SetLike.GradedOne.one_mem hq V hV
      exact AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun k : ULift.{u} ℤ ↦ k.down • frac)
        (fun a b ↦ add_zsmul frac a.down b.down))
  have hz : z ≫ K.d n (n + 1) = 0 := by
    exact (isZero_strictMonoCechComplexFunctor_obj_X U (n := n + 1)
      (by simp) P).eq_of_tgt _ _
  refine ⟨hAffine, hcover, z, hz, fun a w hw ↦ ?_, rfl⟩
  have h1 := ConcreteCategory.congr_hom (strictMonoCechComplexLift_π U P _ a :
    z ≫ strictMonoCechComplexπ U P a = _) (ULift.up (1 : ℤ))
  rw [ConcreteCategory.comp_apply] at h1
  rw [h1]
  change ((1 : ℤ) • Proj.twistingSheaf.const (𝒜 := A) (n := -(n + 1 : ℤ))
    (i := n + 1) (j := 0) _ 1 q _ hq _ _).val w = _
  rw [one_zsmul, Proj.twistingSheaf.const_apply]

/-- The ordered top Čech class generates the top cohomology of `𝒪(-n-1)` on projective space
over any commutative ring. -/
theorem projectiveSpaceTopCechClass_generates
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M) :
    ∀ y : Cohomology (Proj.twistingSheaf (homogeneousSubmodule R M)
        (-(n + 1 : ℤ))) n,
      ∃ r : R, y = r • projectiveSpaceTopCechClass n b := by
  classical
  intro y
  obtain ⟨hAffine, hcover, z, hz, hzval, hc⟩ := projectiveSpaceTopCechClass_eq_cech n b
  let A := homogeneousSubmodule R M
  let I := ULift.{u} (Fin (n + 1))
  let U (i : I) := Proj.basicOpen A (ι R M (b i))
  let F := Proj.twistingSheaf A (-(n + 1 : ℤ))
  let P := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F).obj
  let K := (strictMonoCechComplexFunctor U).obj P
  let C := (cechComplexFunctor U).obj P
  let full := strictMonoCechComplexHomotopyEquiv U P
  let E := AlgebraicGeometry.Scheme.Modules.homologyCechComplexIsoCohomology U hAffine hcover F n
  have hOpen (s : Finset I) : Proj.basicOpen A (∏ i ∈ s, ι R M (b i)) = s.inf U := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Proj.basicOpen_mul, ih, Finset.inf_insert]
  let a0 : {a : Fin (n + 1) → I // StrictMono a} :=
    ⟨fun j ↦ ULift.up j, fun _ _ h ↦ h⟩
  have huniq (a : {a : Fin (n + 1) → I // StrictMono a}) : a = a0 := by
    have h : (fun j ↦ (a.1 j).down) = id := StrictMono.eq_id (fun _ _ h ↦ a.2 h)
    apply Subtype.ext
    funext j
    exact ULift.down_injective (congrFun h j)
  have hXext (w w' : ToType (K.X n))
      (h : strictMonoCechComplexπ U P a0 w = strictMonoCechComplexπ U P a0 w') : w = w' := by
    let g (v : ToType (K.X n)) : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ K.X n :=
      AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun k : ULift.{u} ℤ ↦ k.down • v)
        (fun a b ↦ add_zsmul v a.down b.down))
    have hg : g w = g w' := by
      refine strictMonoCechComplexFunctor_obj_X_hom_ext U P fun a ↦ ?_
      rw [huniq a]
      refine ConcreteCategory.hom_ext _ _ fun k ↦ ?_
      change strictMonoCechComplexπ U P a0 (k.down • w) =
        strictMonoCechComplexπ U P a0 (k.down • w')
      rw [map_zsmul, map_zsmul, h]
    have h1 := ConcreteCategory.congr_hom hg (ULift.up (1 : ℤ))
    change (1 : ℤ) • w = (1 : ℤ) • w' at h1
    rwa [one_zsmul, one_zsmul] at h1
  let V := ∏ᶜ fun j ↦ U (a0.1 j)
  have hVq : V ≤ Proj.basicOpen A (∏ i, ι R M (b i)) := by
    rw [hOpen]
    exact Finset.le_inf fun i _ ↦ (Limits.Pi.π (fun j ↦ U (a0.1 j)) i.down).le
  have hqV : Proj.basicOpen A (∏ i, ι R M (b i)) ≤ V := by
    rw [hOpen]
    exact (Limits.Pi.lift (f := fun j ↦ U (a0.1 j)) fun j ↦
      homOfLE (Finset.inf_le (Finset.mem_univ _))).le
  -- lift `y` to a cocycle of the ordered Čech complex
  let y0 := HomologicalComplex.homologyMap full.hom n (E.inv y)
  obtain ⟨w', hw'⟩ := (AddCommGrpCat.epi_iff_surjective (K.homologyπ n)).1 inferInstance y0
  let s : Γ(F, V) := strictMonoCechComplexπ U P a0 (K.iCycles n w')
  obtain ⟨c, t, hle, ht0, hval⟩ :=
    twistingSheaf_full_intersection_decomposition n b V hqV hVq s
  refine ⟨c, ?_⟩
  let g := AlgebraicGeometry.Scheme.Modules.baseRingToGlobalSections R (Proj A) c
  let φ : P ⟶ P := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).map
    (F.globalSectionsSmul g)).hom
  let z1 := K.liftCycles' z (n + 1) (by simp) hz (ULift.up (1 : ℤ))
  let c2 := HomologicalComplex.cyclesMap ((strictMonoCechComplexFunctor U).map φ) n z1
  have hz1 : K.iCycles n z1 = z (ULift.up 1) := by
    rw [← ConcreteCategory.comp_apply]
    exact ConcreteCategory.congr_hom (K.liftCycles_i _ _ _ _) _
  have hc2 : K.iCycles n c2 =
      ((strictMonoCechComplexFunctor U).map φ).f n (z (ULift.up 1)) := by
    rw [← hz1]
    exact ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i ((strictMonoCechComplexFunctor U).map φ) n) z1
  -- the value of `c • (1/q)`
  have hc2val (x : V) : ((show Γ(F, V) from
        strictMonoCechComplexπ U P a0 (K.iCycles n c2)).val x : Localization pc[x.1]) =
      Localization.mk (algebraMap R (_root_.SymmetricAlgebra R M) c) (⟨_, hVq x.2⟩ : pc[x.1]) := by
    have h1 : strictMonoCechComplexπ U P a0 (K.iCycles n c2) =
        (F.globalSectionsSmul g).app V
          (strictMonoCechComplexπ U P a0 (z (ULift.up 1))) := by
      rw [hc2]
      exact ConcreteCategory.congr_hom
        (strictMonoCechComplexFunctor_map_f_π U φ n a0) (z (ULift.up 1))
    rw [h1, AlgebraicGeometry.Scheme.Modules.globalSectionsSmul_app]
    change (((Proj A).presheaf.map V.leTop.op g) •
      (show Γ(F, V) from strictMonoCechComplexπ U P a0 (z (ULift.up 1)))).val x = _
    rw [Proj.twistingSheaf.smul_apply, hzval a0 x (hVq x.2)]
    have h2 : ((((Proj A).presheaf.map V.leTop.op g).val x).val :
        Localization pc[x.1]) =
        Localization.mk (algebraMap R (_root_.SymmetricAlgebra R M) c) 1 :=
      TauCeti.SymmetricAlgebra.val_baseRingToGlobalSections_apply c ⟨x.1, trivial⟩
    rw [h2, Localization.mk_mul, one_mul, mul_one]
  -- the cocycles `w'` and `c • (1/q)` differ by a coboundary
  have hclass : K.homologyπ n w' = K.homologyπ n c2 := by
    cases n with
    | zero =>
      have : w' = c2 := by
        apply (AddCommGrpCat.mono_iff_injective (K.iCycles 0)).1 inferInstance
        refine hXext _ _ (Proj.twistingSheaf.ext fun x ↦ ?_)
        refine (hval x).trans (Eq.trans ?_ (hc2val x).symm)
        rw [Finset.sum_eq_zero fun i _ ↦ by rw [ht0 rfl i]; rfl, add_zero]
      rw [this]
    | succ m =>
      let face (i : I) : Fin (m + 1) → I := fun j ↦ ULift.up (i.down.succAbove j)
      have hface (i : I) (a : {a : Fin (m + 1) → I // StrictMono a}) (h : a.1 = face i) :
          (∏ᶜ fun j ↦ U (a.1 j)) ≤
            Proj.basicOpen A (∏ j ∈ Finset.univ.erase i, ι R M (b j)) := by
        rw [hOpen]
        refine Finset.le_inf fun l hl ↦ ?_
        obtain ⟨o, ho⟩ := Fin.exists_succAbove_eq
          (x := l.down) (y := i.down) (fun e ↦ (Finset.mem_erase.1 hl).1 (ULift.down_injective e))
        have hlo : a.1 o = l := by
          rw [h]
          exact ULift.down_injective ho
        exact hlo ▸ (Limits.Pi.π (fun j ↦ U (a.1 j)) o).le
      let comp (a : {a : Fin (m + 1) → I // StrictMono a}) : Γ(F, ∏ᶜ fun j ↦ U (a.1 j)) :=
        ∑ i, if h : a.1 = face i then
          (-1 : ℤ) ^ (i.down : ℕ) • F.presheaf.map (homOfLE (hface i a h)).op (t i) else 0
      let τ : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ K.X m := strictMonoCechComplexLift U P
        (fun a ↦ AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun k : ULift.{u} ℤ ↦ k.down • comp a)
          (fun x y ↦ add_zsmul (comp a) x.down y.down)))
      let T : ToType (K.X m) := τ (ULift.up 1)
      have hT (a : {a : Fin (m + 1) → I // StrictMono a}) :
          strictMonoCechComplexπ U P a T = comp a := by
        have := ConcreteCategory.congr_hom (strictMonoCechComplexLift_π U P _ a :
          τ ≫ strictMonoCechComplexπ U P a = _) (ULift.up (1 : ℤ))
        rw [ConcreteCategory.comp_apply] at this
        exact this.trans (one_zsmul (comp a))
      have hfaceinj : Function.Injective face := fun i i' h ↦ by
        have h' : i.down.succAbove = i'.down.succAbove :=
          funext fun j ↦ congrArg ULift.down (congrFun h j)
        exact ULift.down_injective (Fin.succAbove_left_injective h')
      have hdT : strictMonoCechComplexπ U P a0 (K.d m (m + 1) T) =
          ∑ l : Fin (m + 2), F.presheaf.map (homOfLE (hle (ULift.up l))).op
            (t (ULift.up l)) := by
        have h := ConcreteCategory.congr_hom
          (strictMonoCechComplexFunctor_obj_d_comp_π U P m a0) T
        rw [ConcreteCategory.comp_apply] at h
        refine h.trans ?_
        have hsumap : ∀ (X Y : AddCommGrpCat.{u}) (f : Fin (m + 2) → (X ⟶ Y)) (v : ToType X),
            (∑ i, f i) v = ∑ i, f i v := fun X Y f v ↦
          map_sum (AddMonoidHom.mk' (fun h : X ⟶ Y ↦ h v) fun _ _ ↦ rfl) f Finset.univ
        refine (hsumap _ _ _ _).trans (Finset.sum_congr rfl fun l _ ↦ ?_)
        let al : {a : Fin (m + 1) → I // StrictMono a} :=
          ⟨a0.1 ∘ l.succAbove, a0.2.comp (Fin.strictMono_succAbove l)⟩
        have hal : al.1 = face (ULift.up l) := rfl
        have hcomp : comp al = (-1 : ℤ) ^ (l : ℕ) •
            F.presheaf.map (homOfLE (hface _ al hal)).op (t (ULift.up l)) := by
          change (∑ i, _) = _
          rw [Finset.sum_eq_single (ULift.up l : I)]
          · exact dite_eq_left hal
          · intro i _ hi
            exact dite_eq_right fun h ↦ hi (hfaceinj (h.symm.trans hal))
          · exact fun h ↦ absurd (Finset.mem_univ _) h
        change (-1 : ℤ) ^ (l : ℕ) • F.presheaf.map (Pi.lift fun o ↦
            Pi.π (fun j ↦ U (a0.1 j)) (l.succAbove o)).op (strictMonoCechComplexπ U P al T) = _
        rw [hT al, hcomp, map_zsmul, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
          one_smul]
        rfl
      have hsub : K.iCycles (m + 1) w' = K.iCycles (m + 1) c2 + K.d m (m + 1) T := by
        refine hXext _ _ ?_
        rw [map_add, hdT]
        refine Proj.twistingSheaf.ext fun x ↦ ?_
        refine (hval x).trans ?_
        refine Eq.trans ?_ (Proj.twistingSheaf.add_apply (𝒜 := A)
          (show Γ(F, V) from strictMonoCechComplexπ U P a0 (K.iCycles (m + 1) c2)) _ x).symm
        rw [hc2val x, Proj.twistingSheaf.sum_apply]
        congr 1
        exact Fintype.sum_equiv Equiv.ulift _ _ fun i ↦ rfl
      have : w' = c2 + K.toCycles m (m + 1) T := by
        apply (AddCommGrpCat.mono_iff_injective (K.iCycles (m + 1))).1 inferInstance
        rw [map_add, hsub, ← ConcreteCategory.comp_apply (K.toCycles m (m + 1)), K.toCycles_i]
      have h0 : K.homologyπ (m + 1) (K.toCycles m (m + 1) T) = 0 := by
        rw [← ConcreteCategory.comp_apply, K.toCycles_comp_homologyπ]
        rfl
      rw [this, map_add, h0, add_zero]
  -- transport back to cohomology
  have hinv : HomologicalComplex.homologyMap full.inv n y0 = E.inv y := by
    have h := (full.toHomologyIso n).hom_inv_id
    exact ConcreteCategory.congr_hom h (E.inv y)
  have hnat : (strictMonoCechComplexFunctor U).map φ ≫ (fromStrictMonoCechComplex U).app P =
      (fromStrictMonoCechComplex U).app P ≫ (cechComplexFunctor U).map φ :=
    (fromStrictMonoCechComplex U).naturality φ
  rw [← strictMonoCechComplexHomotopyEquiv_inv] at hnat
  have hz2 : K.homologyπ n c2 = HomologicalComplex.homologyMap
      ((strictMonoCechComplexFunctor U).map φ) n (K.homologyπ n z1) := by
    exact (ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality ((strictMonoCechComplexFunctor U).map φ) n)
      z1).symm
  have hcls : (K.liftCycles' z (n + 1) (by simp) hz ≫ K.homologyπ n) (ULift.up (1 : ℤ)) =
      K.homologyπ n z1 := by
    rw [ConcreteCategory.comp_apply]
  have key : HomologicalComplex.homologyMap ((cechComplexFunctor U).map φ) n
      (HomologicalComplex.homologyMap full.inv n (K.homologyπ n z1)) = E.inv y := by
    have h := congrArg (fun f ↦ HomologicalComplex.homologyMap f n) hnat
    simp only [HomologicalComplex.homologyMap_comp] at h
    have h' := ConcreteCategory.congr_hom h (K.homologyπ n z1)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h'
    refine h'.symm.trans ?_
    rw [← hinv, ← hw', hclass, hz2]
  have hsmul := AlgebraicGeometry.Scheme.Modules.homologyCechComplexIsoCohomology_hom_globalSectionsSmul
    U hAffine hcover F n g
    (HomologicalComplex.homologyMap full.inv n (K.homologyπ n z1))
  have hE : E.hom (E.inv y) = y := ConcreteCategory.congr_hom E.inv_hom_id y
  rw [AlgebraicGeometry.Scheme.Modules.base_smul_cohomology, hc, hcls]
  exact hE.symm.trans ((congrArg E.hom key).symm.trans hsmul)

/-- The ordered top Čech class is the image of the class of the Čech cocycle with value
`1/(x_0⋯x_n)` on the intersection of all standard charts. Public restatement of the private
`projectiveSpaceTopCechClass_eq_cech`, for use by the base change of the top Čech class. -/
theorem projectiveSpaceTopCechClass_eq_cech_public
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M) :
    let A := homogeneousSubmodule R M
    let U (i : ULift.{u} (Fin (n + 1))) := Proj.basicOpen A (ι R M (b i))
    let F := Proj.twistingSheaf A (-(n + 1 : ℤ))
    let P := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F).obj
    let K := (strictMonoCechComplexFunctor U).obj P
    ∃ (hAffine : ∀ s : Finset (ULift.{u} (Fin (n + 1))), s.Nonempty → IsAffineOpen (s.inf U))
      (hcover : ⨆ i, U i = ⊤)
      (z : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ K.X n) (hz : z ≫ K.d n (n + 1) = 0),
      (∀ a : {a : Fin (n + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a},
        ∀ x : (∏ᶜ fun j ↦ U (a.val j) : (Proj A).Opens),
        ∀ hx : (∏ i, ι R M (b i)) ∈ pc[x.1],
        ((show Γ(F, ∏ᶜ fun j ↦ U (a.val j)) from
            (strictMonoCechComplexπ U P a) (z (ULift.up 1))).val x : Localization pc[x.1]) =
          Localization.mk 1 (⟨_, hx⟩ : pc[x.1])) ∧
      projectiveSpaceTopCechClass n b =
        (AlgebraicGeometry.Scheme.Modules.homologyCechComplexIsoCohomology U hAffine hcover F n).hom
          (HomologicalComplex.homologyMap (strictMonoCechComplexHomotopyEquiv U P).inv n
            ((K.liftCycles' z (n + 1) (by simp) hz ≫ K.homologyπ n) (ULift.up (1 : ℤ)))) :=
  projectiveSpaceTopCechClass_eq_cech n b

end HodgeAtoms

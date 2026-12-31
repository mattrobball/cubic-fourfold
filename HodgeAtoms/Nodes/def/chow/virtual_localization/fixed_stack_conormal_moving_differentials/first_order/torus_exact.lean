module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.affine_scheme_conormal_diff
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
public import Mathlib.CategoryTheory.Monoidal.Mod
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.affine_exact_intertwining
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.general_comodule_action
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.affine_presentation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.torus_iso_hopf_spec
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.weight_action_functions
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.fixed_points_ideal
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.factor_ideal
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.differential_square_ideal
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_conormal_bridge.ideal_api.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.quotient_sq_comodule.fixed_point_ideal_api.api
import TauCeti.AlgebraicGeometry.AffineGroupScheme.ComoduleAction
import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
import TauCeti.Algebra.Coalgebra.Comodule.OfInjective
import TauCeti.Algebra.TensorProduct.MapLinear
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.FixedPointIdeal
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The conormal differential of a fixed closed subscheme, for a torus action on the first-order neighbourhood
-/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj TensorProduct

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

/-- The split torus of rank `r` over `R`. -/
local notation "Tor(" R ", " r ")" => splitTorusOver (Spec (CommRingCat.of R)) (ULift (Fin r))
/-- The global functions vanishing on a closed subscheme of an affine scheme. -/
local notation "van(" j ")" =>
  (Scheme.Hom.ker j).ideal ⟨⊤, isAffineOpen_top _⟩

open scoped Classical in
/-- Let the split torus act on the first-order neighbourhood `P₁` of a closed subscheme `U` of an affine
scheme `P`, fixing `U`, and suppose that every fixed point of `P₁` lies in `U`. Let `P_C` and `P_M` be
compatible endomorphisms of the conormal module and of the restricted differentials, where `P_M` is the
projector to the trivial character on the differentials of functions which are semi-invariant on `P₁`.
Then `P_C` is zero, the conormal differential is injective and its image contains the kernel of
`P_M`. -/
theorem ordinaryConormalDifferential_exact_of_firstOrderAction (r : ℕ) {R : Type u} [CommRing R]
    (P : Over (Spec (CommRingCat.of R))) [IsAffine P.left]
    [P.left.Over (Spec (CommRingCat.of R))] (hP : (P.left ↘ Spec (CommRingCat.of R)) = P.hom)
    {Z : Scheme.{u}} (f : Z ⟶ P.left) [IsClosedImmersion f] (z : Z ⟶ Spec (CommRingCat.of R))
    {P₁ : Over (Spec (CommRingCat.of R))} (κ : P₁ ⟶ P) [IsClosedImmersion κ.left]
    (hι : van(κ.left) = van(f) ^ 2) [ModObj Tor(R, r).X P₁] (j : Over.mk z ⟶ P₁)
    (hj : j.left ≫ κ.left = f)
    (hfix : (Tor(R, r).X ◁ j) ≫ γ[Tor(R, r).X, P₁] = snd _ _ ≫ j)
    (hfactor : ∀ (T : Over (Spec (CommRingCat.of R))) (x : T ⟶ P₁),
      (Tor(R, r).X ◁ x) ≫ γ[Tor(R, r).X, P₁] = snd _ _ ≫ x →
        ∃ g : T.left ⟶ Z, g ≫ f = (x ≫ κ).left)
    (P_C : Γ(f.conormal.obj, ⊤) →ₗ[Γ(Z, ⊤)] Γ(f.conormal.obj, ⊤))
    (P_M : Γ((Scheme.Modules.pullback f).obj (P.left.relativeDifferentials R), ⊤)
      →ₗ[Γ(Z, ⊤)] Γ((Scheme.Modules.pullback f).obj (P.left.relativeDifferentials R), ⊤))
    (hPM : ∀ (b : Γ(P.left, ⊤)) (ψ : TauCeti.SplitTorus.characterGroup (Fin r)),
      (γ[Tor(R, r).X, P₁]).left.appTop (κ.left.appTop b) =
        (fst Tor(R, r).X P₁).left.appTop (splitTorusMonomial (Spec (CommRingCat.of R)) ψ) *
          (snd Tor(R, r).X P₁).left.appTop (κ.left.appTop b) →
      P_M (f.pullbackSections (P.left.relativeDifferentials R) ⊤
          ((P.left.universalDerivation R).d (X := op ⊤) b)) =
        if ψ = 1 then f.pullbackSections (P.left.relativeDifferentials R) ⊤
          ((P.left.universalDerivation R).d (X := op ⊤) b) else 0) :
    let d := (HodgeAtoms.Stack.existsOrdinaryConormalDifferential (R := R) f).exists.choose
    (∀ x : Γ(f.conormal.obj, ⊤), Scheme.Modules.Hom.app d ⊤ (P_C x) =
      P_M (Scheme.Modules.Hom.app d ⊤ x)) →
    P_C = 0 ∧
      Function.Injective (Scheme.Modules.Hom.app d ⊤) ∧
      ∀ t : Γ((Scheme.Modules.pullback f).obj (P.left.relativeDifferentials R), ⊤),
        P_M t = 0 → ∃ x : Γ(f.conormal.obj, ⊤), Scheme.Modules.Hom.app d ⊤ x = t := by
  obtain ⟨Λ, hΛ, hdec, e, he, hchar⟩ := exists_splitTorusOver_iso_hopfSpec r R
  haveI : P₁.left.Over (Spec (CommRingCat.of R)) := ⟨P₁.hom⟩
  haveI : IsAffine P₁.left := isAffine_of_isAffineHom κ.left
  haveI : IsClosedImmersion j.left := by
    haveI : IsClosedImmersion (j.left ≫ κ.left) := by
      rw [hj]
      infer_instance
    exact IsClosedImmersion.of_comp_isClosedImmersion j.left κ.left
  haveI : IsAffine Z := isAffine_of_isAffineHom j.left
  haveI : Mono κ.left := inferInstance
  let A := Γ(P.left, ⊤)
  let A₁ := Γ(P₁.left, ⊤)
  let alg : Algebra R A :=
    (P.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra
  letI alg₁ : Algebra R A₁ :=
    (P₁.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra
  obtain ⟨i₁, hi₁⟩ := HodgeAtoms.Stack.affine_over_presentation P₁
  obtain ⟨inst₁, hinst₁⟩ := HodgeAtoms.exists_comoduleAlgebra_specModObj_eq_gen
    (Λ := Multiplicative Λ) (A := A₁) (ModObj.ofIso e i₁)
  letI := inst₁
  have hw := action_appTop_of_mem_weightSpace e (W := P₁) i₁ hi₁ hinst₁
  have hf := fixed_iff_fixedPointIdeal_le_ker e (W := P₁) i₁ hi₁ hinst₁
  let I : Ideal A := van(f)
  let I₁ : Ideal A₁ := van(j.left)
  let φ : A →+* A₁ := κ.left.appTop.hom
  have hcompapp : ∀ a : A, f.appTop.hom a = j.left.appTop.hom (φ a) := by
    intro a
    rw [← hj, Scheme.Hom.comp_appTop]
    rfl
  have hkerφ : RingHom.ker φ = I ^ 2 := by
    have h := closedImmersion_ker_app_top κ.left
    rw [hι] at h
    exact h
  have hsurjφ : Function.Surjective φ := closedImmersion_app_top_surjective κ.left
  have hkerj : RingHom.ker j.left.appTop.hom = I₁ := closedImmersion_ker_app_top j.left
  have hkerf : RingHom.ker f.appTop.hom = I := closedImmersion_ker_app_top f
  have h1le : Comodule.fixedPointIdeal R (Multiplicative Λ) A₁ ≤ I₁ := by
    haveI : IsAffine (Over.mk z).left := isAffine_of_isAffineHom j.left
    have h := (hf (Over.mk z) j).mp hfix
    rwa [hkerj] at h
  have h2le : I₁ ≤ Comodule.fixedPointIdeal R (Multiplicative Λ) A₁ ⊔ I₁ ^ 2 := by
    refine ker_le_sup_sq_of_factor j.left _ ?_
    intro T hT x hx _
    haveI : IsAffine (Over.mk (x ≫ P₁.hom)).left := hT
    have hfixx := (hf (Over.mk (x ≫ P₁.hom)) (Over.homMk x rfl)).mpr hx
    obtain ⟨g, hg⟩ := hfactor (Over.mk (x ≫ P₁.hom)) (Over.homMk x rfl) hfixx
    refine ⟨g, ?_⟩
    simp only [Over.comp_left, Over.homMk_left] at hg
    apply (cancel_mono κ.left).mp
    rw [Category.assoc, hj]
    exact hg
  have hliftI : ∀ y ∈ I₁, ∃ a ∈ I, φ a = y := by
    intro y hy
    obtain ⟨a, ha⟩ := hsurjφ y
    refine ⟨a, ?_, ha⟩
    have hy0 : j.left.appTop.hom y = 0 := by
      have hyk : y ∈ RingHom.ker j.left.appTop.hom := by
        rw [hkerj]
        exact hy
      exact RingHom.mem_ker.mp hyk
    have hak : a ∈ RingHom.ker f.appTop.hom :=
      RingHom.mem_ker.mpr (by rw [hcompapp, ha]; exact hy0)
    rwa [hkerf] at hak
  have hI₁sq : I₁ ^ 2 = ⊥ := by
    apply le_antisymm _ bot_le
    intro y hy
    rw [pow_two] at hy
    rw [Submodule.mem_bot]
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro x hx z hz
      obtain ⟨a, haI, rfl⟩ := hliftI x hx
      obtain ⟨b, hbI, rfl⟩ := hliftI z hz
      rw [← map_mul]
      have hmem : a * b ∈ RingHom.ker φ := by
        rw [hkerφ, pow_two]
        exact Ideal.mul_mem_mul haI hbI
      exact RingHom.mem_ker.mp hmem
    · intro x z hx hz
      rw [hx, hz, add_zero]
  have hfixed₁ : Comodule.fixedPointIdeal R (Multiplicative Λ) A₁ = I₁ := by
    apply le_antisymm h1le
    have h := h2le
    rw [hI₁sq] at h
    simpa using h
  let φalg : A →ₐ[R] A₁ :=
    { toRingHom := φ
      commutes' := by
        intro r
        have h1 : algebraMap R A r =
            P.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r) := rfl
        have h2 : algebraMap R A₁ r =
            P₁.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r) := rfl
        rw [h1, h2, show P₁.hom = κ.left ≫ P.hom from (Over.w κ).symm,
          Scheme.Hom.comp_appTop]
        rfl }
  have hkerφalg : I ^ 2 = RingHom.ker φalg.toRingHom := hkerφ.symm
  let eQ : (A ⧸ I ^ 2) ≃ₐ[R] A₁ :=
    (Ideal.quotientEquivAlgOfEq R hkerφalg).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := φalg) hsurjφ)
  have heQmk : ∀ a : A, eQ (Ideal.Quotient.mk (I ^ 2) a) = φ a := by
    intro a
    have h1 : Ideal.quotientEquivAlgOfEq R hkerφalg (Ideal.Quotient.mk (I ^ 2) a) =
        Ideal.Quotient.mk (RingHom.ker φalg.toRingHom) a :=
      Ideal.quotientEquivAlgOfEq_mk R hkerφalg a
    have h2 : Ideal.quotientKerAlgEquivOfSurjective (f := φalg) hsurjφ
        (Ideal.Quotient.mk (RingHom.ker φalg.toRingHom) a) = φalg a :=
      Ideal.quotientKerAlgEquivOfSurjective_mk hsurjφ a
    have h3 : Ideal.quotientKerAlgEquivOfSurjective (f := φalg) hsurjφ
        (Ideal.quotientEquivAlgOfEq R hkerφalg (Ideal.Quotient.mk (I ^ 2) a)) = φalg a :=
      h1.symm ▸ h2
    exact h3
  let ρ : (A ⧸ I ^ 2) →ₗ[R] (A ⧸ I ^ 2) ⊗[R] MonoidAlgebra R (Multiplicative Λ) :=
    (TensorProduct.map eQ.symm.toAlgHom.toLinearMap LinearMap.id) ∘ₗ
      (Comodule.coact (R := R) (C := MonoidAlgebra R (Multiplicative Λ))) ∘ₗ
      eQ.toAlgHom.toLinearMap
  have hρ : ∀ q, ρ q = TensorProduct.map eQ.symm.toAlgHom.toLinearMap LinearMap.id
      (Comodule.coact (R := R) (C := MonoidAlgebra R (Multiplicative Λ)) (eQ q)) :=
    fun q => rfl
  have hρint : (eQ.toAlgHom.toLinearMap).rTensor (MonoidAlgebra R (Multiplicative Λ)) ∘ₗ ρ =
      Comodule.coact (R := R) (C := MonoidAlgebra R (Multiplicative Λ)) ∘ₗ
        eQ.toAlgHom.toLinearMap := by
    have hcomp : eQ.toAlgHom.toLinearMap ∘ₛₗ eQ.symm.toAlgHom.toLinearMap =
        LinearMap.id := by
      ext x
      simp
    apply LinearMap.ext
    intro q
    simp only [LinearMap.comp_apply]
    show TensorProduct.map eQ.toAlgHom.toLinearMap LinearMap.id (ρ q) = _
    rw [hρ, TensorProduct.map_map, hcomp]
    simp
  have hinj : Function.Injective eQ.toAlgHom.toLinearMap := eQ.toLinearEquiv.injective
  have hinjCC : Function.Injective
      ((eQ.toAlgHom.toLinearMap).rTensor
        (MonoidAlgebra R (Multiplicative Λ) ⊗[R] MonoidAlgebra R (Multiplicative Λ))) := by
    exact (TensorProduct.congr eQ.toLinearEquiv (LinearEquiv.refl R _)).injective
  letI instQ : ComoduleAlgebra R (MonoidAlgebra R (Multiplicative Λ)) (A ⧸ I ^ 2) :=
    { toComodule := Comodule.ofInjective ρ eQ.toAlgHom.toLinearMap hinj hinjCC hρint
      coact_one := by
        simp only [Comodule.ofInjective_coact, hρ, map_one, ComoduleAlgebra.coact_one,
          Algebra.TensorProduct.one_def, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
          AlgEquiv.coe_toAlgHom, LinearMap.id_apply]
      coact_mul := by
        intro a b
        simp only [Comodule.ofInjective_coact, hρ, map_mul, ComoduleAlgebra.coact_mul,
          ← AlgHom.toLinearMap_id, ← Algebra.TensorProduct.map_apply_eq_map] }
  have hcoactQ : ∀ q, Comodule.coact (R := R) (C := MonoidAlgebra R (Multiplicative Λ))
      (M := A ⧸ I ^ 2) q = ρ q := by
    intro q
    have h := Comodule.ofInjective_coact ρ eQ.toAlgHom.toLinearMap hinj hinjCC hρint
    exact LinearMap.congr_fun h q
  have hwtQ : ∀ (χ : Multiplicative Λ) (q : A ⧸ I ^ 2),
      Comodule.weightProj R (Multiplicative Λ) (A ⧸ I ^ 2) χ q =
        eQ.symm (Comodule.weightProj R (Multiplicative Λ) A₁ χ (eQ q)) := by
    intro χ q
    simp only [Comodule.weightProj_apply, hcoactQ, hρ, Algebra.TensorProduct.map_apply_eq_map,
      AlgHom.toLinearMap_id, LinearMap.tensorComponent_map, LinearMap.comp_id,
      AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom]
  have hws : ∀ (χ : Multiplicative Λ) (q : A ⧸ I ^ 2),
      q ∈ Comodule.weightSpace R (Multiplicative Λ) (A ⧸ I ^ 2) χ ↔
        eQ q ∈ Comodule.weightSpace R (Multiplicative Λ) A₁ χ := by
    intro χ q
    rw [Comodule.mem_weightSpace, Comodule.mem_weightSpace, hcoactQ, hρ]
    constructor
    · intro h
      have h2 := congrArg (TensorProduct.map eQ.toAlgHom.toLinearMap LinearMap.id) h
      rw [TensorProduct.map_map] at h2
      have hcomp : eQ.toAlgHom.toLinearMap ∘ₛₗ eQ.symm.toAlgHom.toLinearMap =
          LinearMap.id := by
        ext x
        simp
      rw [hcomp] at h2
      simpa using h2
    · intro h
      have h2 := congrArg (TensorProduct.map eQ.symm.toAlgHom.toLinearMap LinearMap.id) h
      rw [TensorProduct.map_tmul] at h2
      simpa using h2
  have hfixedQ : Comodule.fixedPointIdeal R (Multiplicative Λ) (A ⧸ I ^ 2) =
      firstOrderIdeal I := by
    rw [firstOrderIdeal_eq_map]
    apply le_antisymm
    · rw [comoduleFixedPointIdeal_eq_span]
      refine Ideal.span_le.mpr ?_
      intro y hy
      simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff, SetLike.mem_coe] at hy
      obtain ⟨χ, hχ, hy⟩ := hy
      have hy1 : eQ y ∈ I₁ := by
        have hmem : eQ y ∈ Comodule.weightSpace R (Multiplicative Λ) A₁ χ :=
          (hws χ y).mp hy
        have hproj : Comodule.weightProj R (Multiplicative Λ) A₁ χ (eQ y) ∈
            Comodule.fixedPointIdeal R (Multiplicative Λ) A₁ :=
          Comodule.weightProj_mem_fixedPointIdeal hχ (eQ y)
        rw [Comodule.weightProj_of_mem hmem, hfixed₁] at hproj
        exact hproj
      obtain ⟨a, haI, ha⟩ := hliftI (eQ y) hy1
      have hy_eq : y = Ideal.Quotient.mk (I ^ 2) a := by
        apply eQ.injective
        rw [heQmk]
        exact ha.symm
      rw [hy_eq]
      exact Ideal.mem_map_of_mem _ haI
    · rw [Ideal.map_le_iff_le_comap]
      intro a haI
      rw [Ideal.mem_comap]
      have hmk : Ideal.Quotient.mk (I ^ 2) a = eQ.symm (φ a) := by
        apply eQ.injective
        rw [heQmk]
        simp
      rw [hmk]
      have hmem1 : φ a ∈ Comodule.fixedPointIdeal R (Multiplicative Λ) A₁ := by
        rw [hfixed₁, ← hkerj, RingHom.mem_ker, ← hcompapp]
        have hak : a ∈ RingHom.ker f.appTop.hom := by
          rw [hkerf]
          exact haI
        exact RingHom.mem_ker.mp hak
      rw [comoduleFixedPointIdeal_eq_span] at hmem1
      refine Submodule.span_induction (p := fun x _ => eQ.symm x ∈
        Comodule.fixedPointIdeal R (Multiplicative Λ) (A ⧸ I ^ 2)) ?_ ?_ ?_ ?_ hmem1
      · intro x hx
        simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff,
          SetLike.mem_coe] at hx
        obtain ⟨χ, hχ, hx⟩ := hx
        apply Comodule.weightSpace_subset_fixedPointIdeal hχ
        rw [SetLike.mem_coe, hws]
        simpa using hx
      · simp
      · intro x y _ _ hx hy
        rw [map_add]
        exact add_mem hx hy
      · intro r x _ hx
        rw [smul_eq_mul, map_mul]
        exact Ideal.mul_mem_left _ _ hx
  refine ordinaryConormalDifferential_exact_of_intertwining (R := R) (Λ := Λ) f alg ?_
    hfixedQ P_C P_M ?_
  · intro x
    rw [hP]
    rfl
  · intro b b₀ hb
    let δ : A →+ Γ((Scheme.Modules.pullback f).obj (P.left.relativeDifferentials R), ⊤) :=
      { toFun := fun a => f.pullbackSections (P.left.relativeDifferentials R) ⊤
          ((P.left.universalDerivation R).d (X := op ⊤) a)
        map_zero' := by rw [map_zero, map_zero]
        map_add' := fun a a' => by rw [map_add, map_add] }
    have hb' : φ b₀ = Comodule.weightProj R (Multiplicative Λ) A₁ 1 (φ b) := by
      have h := congrArg eQ hb
      rw [heQmk, hwtQ, heQmk] at h
      simpa using h
    have hsurj' : ∀ w : A₁, ∃ a : A, φ a = w := fun w => hsurjφ w
    choose lift hlift using hsurj'
    have hδeq : ∀ (w : A₁) (a : A), φ a = w → δ a = δ (lift w) := by
      intro w a ha
      have hmem : a - lift w ∈ I ^ 2 := by
        rw [← hkerφ, RingHom.mem_ker, map_sub, ha, hlift w, sub_self]
      have h0 : δ (a - lift w) = 0 := pullbackSections_d_eq_zero_of_mem_sq f _ hmem
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    let δ₁ : A₁ →+ Γ((Scheme.Modules.pullback f).obj (P.left.relativeDifferentials R), ⊤) :=
      { toFun := fun w => δ (lift w)
        map_zero' := by
          have h := hδeq 0 0 (map_zero φ)
          simpa using h.symm
        map_add' := fun w₁ w₂ => by
          have h := hδeq (w₁ + w₂) (lift w₁ + lift w₂) (by rw [map_add, hlift w₁, hlift w₂])
          rw [map_add] at h
          exact h.symm }
    have hw1 : ∀ χ : Multiplicative Λ,
        P_M (δ₁ (Comodule.weightProj R (Multiplicative Λ) A₁ χ (φ b))) =
          if χ = 1 then δ₁ (Comodule.weightProj R (Multiplicative Λ) A₁ 1 (φ b)) else 0 := by
      intro χ
      obtain ⟨ψ, hψ, hm⟩ := hchar χ
      have hact : (γ[Tor(R, r).X, P₁]).left.appTop
            (φ (lift (Comodule.weightProj R (Multiplicative Λ) A₁ χ (φ b)))) =
          (fst Tor(R, r).X P₁).left.appTop (splitTorusMonomial (Spec (CommRingCat.of R)) ψ) *
            (snd Tor(R, r).X P₁).left.appTop
              (φ (lift (Comodule.weightProj R (Multiplicative Λ) A₁ χ (φ b)))) := by
        rw [hlift, ← hm]
        exact hw χ _ (Comodule.weightProj_mem_weightSpace χ (φ b))
      have hPMχ := hPM _ ψ hact
      refine hPMχ.trans ?_
      by_cases hχ : χ = 1
      · rw [ite_eq_left hχ, ite_eq_left (hψ.mpr hχ), hχ]
        rfl
      · rw [ite_eq_right hχ, ite_eq_right (fun h => hχ (hψ.mp h))]
    have hw2 : P_M (δ₁ (φ b)) =
        δ₁ (Comodule.weightProj R (Multiplicative Λ) A₁ 1 (φ b)) := by
      have hs := Comodule.weightDecomposition_sum (R := R) (G := Multiplicative Λ)
        (V := A₁) (φ b)
      calc P_M (δ₁ (φ b)) = ((Comodule.weightDecomposition R (Multiplicative Λ) A₁)
            (φ b)).sum (fun _ a => P_M (δ₁ a)) := by
              conv_lhs => rw [← hs]
              rw [Finsupp.sum, map_sum, map_sum]
              rfl
        _ = δ₁ (Comodule.weightProj R (Multiplicative Λ) A₁ 1 (φ b)) := by
              rw [Finsupp.sum_eq_single 1]
              · rw [Comodule.weightDecomposition_apply]
                exact (hw1 1).trans (ite_eq_left rfl)
              · intro χ _ hχ
                rw [Comodule.weightDecomposition_apply]
                exact (hw1 χ).trans (ite_eq_right hχ)
              · intro _
                rw [map_zero, map_zero]
    have hδb : δ₁ (φ b) = δ b := (hδeq (φ b) b rfl).symm
    rw [hδb] at hw2
    refine hw2.trans ?_
    rw [← hb']
    exact (hδeq (φ b₀) b₀ rfl).symm

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.affine_scheme_conormal_diff
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.ComoduleAction
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.FixedPointIdeal
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.affine_exact_intertwining
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.general_comodule_action
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.affine_presentation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.torus_iso_hopf_spec
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.weight_action_functions
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.fixed_points_ideal
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.quotient_sq_comodule
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.factor_ideal
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.differential_square_ideal

/-!
# The conormal differential of a fixed closed subscheme of an affine scheme with a torus action
-/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj CategoryTheory.Obj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open scoped Classical in
/-- Let the split torus act on an affine scheme `P` over `Spec R` and let `j : U ⟶ P` be a closed
immersion fixed by the torus through which every fixed point near `U` factors. Let `P_C` and `P_M`
be compatible endomorphisms of the conormal module and of the restricted differentials, where `P_M`
is the projector to the trivial character on the differentials of semi-invariant functions. Then
`P_C` is zero, the conormal differential is injective and its image contains the kernel of `P_M`. -/
theorem ordinaryConormalDifferential_exact_of_torusAction (r : ℕ) {R : Type u} [CommRing R]
    (P : Over (Spec (CommRingCat.of R))) [IsAffine P.left]
    [ModObj (splitTorusOver (Spec (CommRingCat.of R)) (ULift.{u} (Fin r))).X P]
    [P.left.Over (Spec (CommRingCat.of R))] (hP : (P.left ↘ Spec (CommRingCat.of R)) = P.hom)
    {U : Scheme.{u}} (j : U ⟶ P.left) [IsClosedImmersion j]
    (hfix : ((splitTorusOver (Spec (CommRingCat.of R)) (ULift.{u} (Fin r))).X ◁
        (Over.homMk j rfl : Over.mk (j ≫ P.hom) ⟶ P)) ≫
          γ[(splitTorusOver (Spec (CommRingCat.of R)) (ULift.{u} (Fin r))).X, P] =
        snd _ _ ≫ Over.homMk j rfl)
    (hfactor : ∀ (T : Over (Spec (CommRingCat.of R))) (x : T ⟶ P),
        ((splitTorusOver (Spec (CommRingCat.of R)) (ULift.{u} (Fin r))).X ◁ x) ≫
          γ[(splitTorusOver (Spec (CommRingCat.of R)) (ULift.{u} (Fin r))).X, P] = snd _ _ ≫ x →
        Set.range x.left ⊆ Set.range j → ∃ g : T.left ⟶ U, g ≫ j = x.left)
    (P_C : Γ(j.conormal.obj, ⊤) →ₗ[Γ(U, ⊤)] Γ(j.conormal.obj, ⊤))
    (P_M : Γ((Scheme.Modules.pullback j).obj (P.left.relativeDifferentials R), ⊤) →ₗ[Γ(U, ⊤)]
      Γ((Scheme.Modules.pullback j).obj (P.left.relativeDifferentials R), ⊤))
    (hPM : ∀ (b : Γ(P.left, ⊤)) (ψ : TauCeti.SplitTorus.characterGroup (Fin r)),
      (γ[(splitTorusOver (Spec (CommRingCat.of R)) (ULift.{u} (Fin r))).X, P]).left.appTop b =
        (fst (splitTorusOver (Spec (CommRingCat.of R)) (ULift.{u} (Fin r))).X P).left.appTop
            (splitTorusMonomial (Spec (CommRingCat.of R)) ψ) *
          (snd (splitTorusOver (Spec (CommRingCat.of R)) (ULift.{u} (Fin r))).X P).left.appTop b →
      P_M (j.pullbackSections (P.left.relativeDifferentials R) ⊤
          ((P.left.universalDerivation R).d (X := op ⊤) b)) =
        if ψ = 1 then j.pullbackSections (P.left.relativeDifferentials R) ⊤
          ((P.left.universalDerivation R).d (X := op ⊤) b) else 0) :
    let d := (HodgeAtoms.Stack.existsOrdinaryConormalDifferential (R := R) j).exists.choose
    (∀ x : Γ(j.conormal.obj, ⊤), Scheme.Modules.Hom.app d ⊤ (P_C x) =
      P_M (Scheme.Modules.Hom.app d ⊤ x)) →
    P_C = 0 ∧
      Function.Injective (Scheme.Modules.Hom.app d ⊤) ∧
      ∀ u : Γ((Scheme.Modules.pullback j).obj (P.left.relativeDifferentials R), ⊤),
        P_M u = 0 → ∃ x : Γ(j.conormal.obj, ⊤), Scheme.Modules.Hom.app d ⊤ x = u := by
  obtain ⟨Λ, hΛ, hdec, e, he, hchar⟩ := exists_splitTorusOver_iso_hopfSpec r R
  let A := Γ(P.left, ⊤)
  let alg : Algebra R A :=
    (P.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra
  obtain ⟨i, hi⟩ := HodgeAtoms.Stack.affine_over_presentation P
  obtain ⟨inst, hinst⟩ := HodgeAtoms.exists_comoduleAlgebra_specModObj_eq_gen
    (Λ := Multiplicative Λ) (A := A) (ModObj.ofIso e i)
  have hw := action_appTop_of_mem_weightSpace e (W := P) i hi hinst
  have hf := fixed_iff_fixedPointIdeal_le_ker e (W := P) i hi hinst
  let I := j.ker.ideal ⟨⊤, isAffineOpen_top P.left⟩
  have h₁ : Comodule.fixedPointIdeal R (Multiplicative Λ) A ≤ I := by
    have : IsAffine (Over.mk (j ≫ P.hom)).left := isAffine_of_isAffineHom j
    have h := (hf (Over.mk (j ≫ P.hom)) (Over.homMk j rfl)).mp hfix
    exact h.trans (le_of_eq (closedImmersion_ker_app_top j))
  have h₂ : I ≤ Comodule.fixedPointIdeal R (Multiplicative Λ) A ⊔ I ^ 2 := by
    refine ker_le_sup_sq_of_factor j _ fun T hT x hx hr => ?_
    have : IsAffine (Over.mk (x ≫ P.hom)).left := hT
    exact hfactor (Over.mk (x ≫ P.hom)) (Over.homMk x rfl) ((hf _ _).mpr hx) hr
  obtain ⟨instQ, hQ, hQw⟩ := exists_comoduleAlgebra_quotient_sq I h₁ h₂
  refine ordinaryConormalDifferential_exact_of_intertwining (R := R) (Λ := Λ) j alg ?_ hQ P_C P_M ?_
  · intro x
    rw [hP]
    rfl
  · intro b b₀ hb
    let δ : A →+ Γ((Scheme.Modules.pullback j).obj (P.left.relativeDifferentials R), ⊤) :=
      { toFun := fun a => j.pullbackSections (P.left.relativeDifferentials R) ⊤
          ((P.left.universalDerivation R).d (X := op ⊤) a)
        map_zero' := by rw [map_zero, map_zero]
        map_add' := fun a a' => by rw [map_add, map_add] }
    let w := Comodule.weightProj R (Multiplicative Λ) A
    have hw1 : ∀ χ, P_M (δ (w χ b)) = if χ = 1 then δ (w 1 b) else 0 := by
      intro χ
      obtain ⟨ψ, hψ, hm⟩ := hchar χ
      have h := hPM (w χ b) ψ (by
        rw [← hm]
        exact hw χ _ (Comodule.weightProj_mem_weightSpace χ b))
      refine h.trans ?_
      by_cases hχ : χ = 1
      · rw [ite_eq_left hχ, ite_eq_left (hψ.mpr hχ), hχ]
        rfl
      · rw [ite_eq_right hχ, ite_eq_right (fun h => hχ (hψ.mp h))]
    have hw2 : P_M (δ b) = δ (w 1 b) := by
      have hs := Comodule.weightDecomposition_sum (R := R) (G := Multiplicative Λ) b
      calc P_M (δ b) = ((Comodule.weightDecomposition R (Multiplicative Λ) A) b).sum
            (fun _ a => P_M (δ a)) := by
              conv_lhs => rw [← hs]
              rw [Finsupp.sum, map_sum, map_sum]
              rfl
        _ = δ (w 1 b) := by
              rw [Finsupp.sum_eq_single 1]
              · rw [Comodule.weightDecomposition_apply]
                exact (hw1 1).trans (ite_eq_left rfl)
              · intro χ _ hχ
                rw [Comodule.weightDecomposition_apply]
                exact (hw1 χ).trans (ite_eq_right hχ)
              · intro _
                rw [map_zero, map_zero]
    refine hw2.trans ?_
    have h0 : δ (b₀ - w 1 b) = 0 := by
      refine pullbackSections_d_eq_zero_of_mem_sq j _ ?_
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact hb.trans (hQw 1 b)
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm

end HodgeAtoms

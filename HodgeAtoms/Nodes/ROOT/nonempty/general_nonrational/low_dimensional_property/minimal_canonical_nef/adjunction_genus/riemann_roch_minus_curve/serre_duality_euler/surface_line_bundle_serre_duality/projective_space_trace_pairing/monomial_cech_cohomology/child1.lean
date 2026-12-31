module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.child3
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence.pushforward_finite_kernel_type.projective_space_locally_noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.proj_laurent_monomial_eq_const
import Oka.RingTheory.MvPolynomial.HomogeneousLocalization
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.TupleSign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.child3.api

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped BigOperators

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma cechTupleSign_eq_permSign {n : ℕ} (f : Fin n → Fin n)
    (hf : Function.Bijective f) :
    Equiv.tupleSign ℤ (Equiv.refl (Fin n)) f =
      ((Equiv.Perm.sign (Equiv.ofBijective f hf) : ℤ)) := by
  have h := Equiv.tupleSign_comp_perm (R := ℤ) (Equiv.refl (Fin n))
    id (Equiv.ofBijective f hf)
  have hcomp : id ∘ Equiv.ofBijective f hf = f := by
    funext i
    simp
  have hid : Equiv.tupleSign ℤ (Equiv.refl (Fin n)) id = 1 :=
    Equiv.tupleSign_symm (R := ℤ) (Equiv.refl (Fin n))
  rw [hcomp, hid, mul_one] at h
  exact h

/-- For `N : ℕ` and `k : ℤ`, let `A = MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ`, let
`F = Proj.twistingSheaf A k` be the twisting sheaf `𝒪(k)` on `ℙ^N_ℂ = Proj A`, let
`U_i = D₊(X_i)` be the standard coordinate open cover of `Proj A`, and let `Calg` be the Čech
cochain complex `(cechComplexFunctor U).obj ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F).obj`
of the underlying abelian sheaf of `F` with respect to `U`. Let `φ₀` and `φₙ` be the explicit Čech
Laurent-monomial cochain families in degrees `0` and `N` given by `cechMonomialCochains N k`.
Then `Proj A` is locally Noetherian, every nonempty finite intersection `s.inf U` is an affine open,
`U` covers `Proj A`, `F` is a quasi-coherent `𝒪_{Proj A}`-module, every `φ₀ a` is a `0`-cocycle
(`φ₀ a ≫ Calg.d 0 1 = 0`), and every `φₙ a` is an `N`-cocycle (`φₙ a ≫ Calg.d N (N + 1) = 0`). -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.child1"]
lemma cechMonomialCocycleProps (N : ℕ) (k : ℤ) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    let F := Proj.twistingSheaf A k
    let U : Fin (N + 1) → (Proj A).Opens := fun i => Proj.basicOpen A (MvPolynomial.X i)
    let P := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F).obj
    let Calg : CochainComplex AddCommGrpCat.{0} ℕ :=
      (cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj P
    let E₀ := {a : Fin (N + 1) → ℤ // (∀ j, 0 ≤ a j) ∧ (∑ j, a j) = k}
    let Eₙ := {a : Fin (N + 1) → ℤ // (∀ j, a j < 0) ∧ (∑ j, a j) = k}
    let φ₀ : E₀ → (AddCommGrpCat.of ℂ ⟶ Calg.X 0) := (cechMonomialCochains N k).1
    let φₙ : Eₙ → (AddCommGrpCat.of ℂ ⟶ Calg.X N) := (cechMonomialCochains N k).2
    IsLocallyNoetherian (Proj A) ∧
    (∀ s : Finset (Fin (N + 1)), s.Nonempty → IsAffineOpen (s.inf U)) ∧
    (⨆ i : Fin (N + 1), U i = ⊤) ∧
    F.IsQuasicoherent ∧
    (∀ a : E₀, φ₀ a ≫ Calg.d 0 1 = 0) ∧
    (∀ a : Eₙ, φₙ a ≫ Calg.d N (N + 1) = 0) := by
  exact ⟨HodgeAtoms.projective_space_locally_noetherian ℂ N,
    by
      classical
      intro s hs
      let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
      change IsAffineOpen (s.inf fun i => Proj.basicOpen A (MvPolynomial.X i))
      have hEq : ∀ s : Finset (Fin (N + 1)),
          s.inf (fun i => Proj.basicOpen A (MvPolynomial.X i)) =
            Proj.basicOpen A (∏ i ∈ s, MvPolynomial.X i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
            simp only [Finset.inf_insert, ih, Proj.basicOpen_mul,
              Finset.prod_insert hi]
      rw [hEq]
      exact Proj.isAffineOpen_basicOpen (𝒜 := A)
        (f := ∏ i ∈ s, MvPolynomial.X i)
        (MvPolynomial.prod_X_mem_homogeneousSubmodule s)
        (Finset.card_pos.mpr hs),
    by
      let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
      change (⨆ i : Fin (N + 1), Proj.basicOpen A (MvPolynomial.X i)) = ⊤
      exact Proj.iSup_basicOpen_eq_top (𝒜 := A) (MvPolynomial.X)
        (le_of_eq (MvPolynomial.irrelevant_eq_span_X (Fin (N + 1)) ℂ)),
    by
      let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
      change (Proj.twistingSheaf A k).IsQuasicoherent
      infer_instance,
    by
      classical
      intro a
      let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
      let F := Proj.twistingSheaf A k
      let U : Fin (N + 1) → (Proj A).Opens := fun i => Proj.basicOpen A (MvPolynomial.X i)
      let P := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F).obj
      let C : CochainComplex AddCommGrpCat.{0} ℕ :=
        (cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj P
      let V₀ : (Fin 1 → Fin (N + 1)) → AddCommGrpCat.{0} :=
        fun y => P.obj (op (∏ᶜ fun j => U (y j)))
      change ((cechMonomialCochains N k).1 a ≫ C.d 0 1) = 0
      apply (CategoryTheory.cancel_mono
        (TauCeti.CategoryTheory.cechXIso U P 1).hom).mp
      apply Pi.hom_ext
      intro x
      calc
        ((cechMonomialCochains N k).1 a ≫ C.d 0 1 ≫
            (TauCeti.CategoryTheory.cechXIso U P 1).hom) ≫ Pi.π _ x =
            (cechMonomialCochains N k).1 a ≫
              (C.d 0 1 ≫ (TauCeti.CategoryTheory.cechXIso U P 1).hom ≫ Pi.π _ x) := by
                simp [Category.assoc]
        _ = (cechMonomialCochains N k).1 a ≫
              (∑ m : Fin 2, (-1 : ℤ) ^ (m : ℕ) •
                ((TauCeti.CategoryTheory.cechXIso U P 0).hom ≫
                  Pi.π V₀ (x ∘ m.succAbove) ≫
                    P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                      (m.succAbove y)).op)) := by
              dsimp only [C]
              rw [TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_cechXIso_hom_π]
        _ = 0 := by
              rw [CategoryTheory.Preadditive.comp_sum]
              let g := AddCommGrpCat.ofHom
                (projLaurentMonomialSection N k a.1 a.2.2
                  (∏ᶜ fun j => U (x j))
                  (fun i hi => absurd (a.2.1 i) (not_le.mpr hi)))
              have hcoord (m : Fin 2) :
                  (TauCeti.CategoryTheory.cechXIso U P 0).hom ≫
                    Pi.π V₀ (x ∘ m.succAbove) = Pi.π _ (x ∘ m.succAbove) :=
                TauCeti.CategoryTheory.cechXIso_hom_π U P 0 (x ∘ m.succAbove)
              have hnative (m : Fin 2) :
                  ((cechMonomialCochains N k).1 a ≫
                    Pi.π _ (x ∘ m.succAbove)) ≫
                    P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                      (m.succAbove y)).op = g := by
                rw [HodgeAtoms.cechMonomialCochains_zero_component]
                apply AddCommGrpCat.hom_ext
                ext c
                change (AddCommGrpCat.Hom.hom
                    (P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                      (m.succAbove y)).op))
                    (projLaurentMonomialSection N k a.1 a.2.2
                      (∏ᶜ fun j => U (x (m.succAbove j)))
                      (fun i hi => absurd (a.2.1 i) (not_le.mpr hi)) c) =
                  projLaurentMonomialSection N k a.1 a.2.2
                    (∏ᶜ fun j => U (x j))
                    (fun i hi => absurd (a.2.1 i) (not_le.mpr hi)) c
                rw [HodgeAtoms.projLaurentMonomialSection_eq_const,
                  HodgeAtoms.projLaurentMonomialSection_eq_const]
                change ConcreteCategory.hom
                  ((Proj.twistingSheaf A k).presheaf.map
                    (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                      (m.succAbove y)).op)
                  (Proj.twistingSheaf.const _ _ _ _ _ _ _) =
                  Proj.twistingSheaf.const _ _ _ _ _ _ _
                exact AlgebraicGeometry.Proj.twistingSheaf.res_const _ _ _ _ _ _ _
              have hcommon (m : Fin 2) :
                  (cechMonomialCochains N k).1 a ≫
                    (((TauCeti.CategoryTheory.cechXIso U P 0).hom ≫
                      Pi.π V₀ (x ∘ m.succAbove)) ≫
                      P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                        (m.succAbove y)).op) = g := by
                have h₁ :
                    (cechMonomialCochains N k).1 a ≫
                      (((TauCeti.CategoryTheory.cechXIso U P 0).hom ≫
                        Pi.π V₀ (x ∘ m.succAbove)) ≫
                        P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                          (m.succAbove y)).op) =
                      ((cechMonomialCochains N k).1 a ≫
                        ((TauCeti.CategoryTheory.cechXIso U P 0).hom ≫
                          Pi.π V₀ (x ∘ m.succAbove))) ≫
                        P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                          (m.succAbove y)).op := by
                  exact (Category.assoc _ _ _).symm
                have h₂ :
                    ((cechMonomialCochains N k).1 a ≫
                      ((TauCeti.CategoryTheory.cechXIso U P 0).hom ≫
                        Pi.π V₀ (x ∘ m.succAbove))) ≫
                      P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                        (m.succAbove y)).op =
                    ((cechMonomialCochains N k).1 a ≫
                      Pi.π _ (x ∘ m.succAbove)) ≫
                      P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                        (m.succAbove y)).op := by
                  exact congrArg (fun q =>
                    ((cechMonomialCochains N k).1 a ≫ q) ≫
                      P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                        (m.succAbove y)).op) (hcoord m)
                exact h₁.trans (h₂.trans (hnative m))
              simp_rw [CategoryTheory.Preadditive.comp_zsmul]
              change (∑ m : Fin 2, (-1 : ℤ) ^ (m : ℕ) •
                ((cechMonomialCochains N k).1 a ≫
                  (((TauCeti.CategoryTheory.cechXIso U P 0).hom ≫
                    Pi.π V₀ (x ∘ m.succAbove)) ≫
                    P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                      (m.succAbove y)).op))) = 0
              calc
                _ = ∑ m : Fin 2, (-1 : ℤ) ^ (m : ℕ) • g := by
                  apply Finset.sum_congr rfl
                  intro m hm
                  exact congrArg (fun q => (-1 : ℤ) ^ (m : ℕ) • q)
                    (hcommon m)
                _ = 0 := by simp [Fin.sum_univ_two]
      simp,
    by
      classical
      intro a
      let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
      let F := Proj.twistingSheaf A k
      let U : Fin (N + 1) → (Proj A).Opens :=
        fun i => Proj.basicOpen A (MvPolynomial.X i)
      let P := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F).obj
      let C : CochainComplex AddCommGrpCat.{0} ℕ :=
        (cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj P
      let Vtop : (Fin (N + 2) → Fin (N + 1)) → AddCommGrpCat.{0} :=
        fun y => P.obj (op (∏ᶜ fun j => U (y j)))
      let Vface : (Fin (N + 1) → Fin (N + 1)) → AddCommGrpCat.{0} :=
        fun y => P.obj (op (∏ᶜ fun j => U (y j)))
      change ((cechMonomialCochains N k).2 a ≫ C.d N (N + 1)) = 0
      apply (CategoryTheory.cancel_mono
        (TauCeti.CategoryTheory.cechXIso U P (N + 1)).hom).mp
      apply Pi.hom_ext
      intro x
      calc
        ((cechMonomialCochains N k).2 a ≫ C.d N (N + 1) ≫
            (TauCeti.CategoryTheory.cechXIso U P (N + 1)).hom) ≫
              Pi.π Vtop x =
          (cechMonomialCochains N k).2 a ≫
            (C.d N (N + 1) ≫
              (TauCeti.CategoryTheory.cechXIso U P (N + 1)).hom ≫
                Pi.π Vtop x) := by
                  simp [Category.assoc]
        _ = (cechMonomialCochains N k).2 a ≫
              (∑ m : Fin (N + 2), (-1 : ℤ) ^ (m : ℕ) •
                ((TauCeti.CategoryTheory.cechXIso U P N).hom ≫
                  Pi.π _ (x ∘ m.succAbove) ≫
                    P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                      (m.succAbove y)).op)) := by
              dsimp only [C]
              rw [TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_cechXIso_hom_π]
        _ = 0 := by
              rw [CategoryTheory.Preadditive.comp_sum]
              by_cases hx : Function.Surjective x
              · let g := AddCommGrpCat.ofHom
                  (projLaurentMonomialSection N k a.1 a.2.2
                    (∏ᶜ fun j => U (x j))
                    (fun i hi => by
                      obtain ⟨j, hj⟩ := hx i
                      obtain rfl := hj
                      exact leOfHom (Pi.π (fun j => U (x j)) j)))
                let t (m : Fin (N + 2)) :=
                  Equiv.tupleSign ℤ (Equiv.refl (Fin (N + 1)))
                    (x ∘ m.succAbove)
                have hcoeff :=
                  Equiv.sum_neg_one_pow_mul_tupleSign_comp_succAbove
                    (R := ℤ) (n := N) (Equiv.refl (Fin (N + 1))) x
                have hnative (m : Fin (N + 2)) :
                    ((cechMonomialCochains N k).2 a ≫
                      Pi.π _ (x ∘ m.succAbove)) ≫
                      P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                        (m.succAbove y)).op = t m • g := by
                  rw [HodgeAtoms.cechMonomialCochains_top_component]
                  by_cases hb : Function.Bijective (x ∘ m.succAbove)
                  · simp only [dif_pos hb]
                    let s := AddCommGrpCat.ofHom
                      (projLaurentMonomialSection N k a.1 a.2.2
                        (∏ᶜ fun j => U (x (m.succAbove j)))
                        (fun i hi => by
                          obtain ⟨j, rfl⟩ := hb.2 i
                          exact leOfHom (Pi.π (fun j ↦ U (x (m.succAbove j))) j)))
                    have hsection : s ≫
                        P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                          (m.succAbove y)).op = g := by
                      apply AddCommGrpCat.hom_ext
                      ext c
                      change (AddCommGrpCat.Hom.hom
                          (P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                            (m.succAbove y)).op))
                          (projLaurentMonomialSection N k a.1 a.2.2
                            (∏ᶜ fun j => U (x (m.succAbove j)))
                            (fun i hi => by
                              obtain ⟨j, rfl⟩ := hb.2 i
                              exact leOfHom (Pi.π (fun j ↦ U (x (m.succAbove j))) j)) c) =
                        projLaurentMonomialSection N k a.1 a.2.2
                          (∏ᶜ fun j => U (x j)) (fun i hi => by
                            obtain ⟨j, rfl⟩ := hx i
                            exact leOfHom (Pi.π (fun j ↦ U (x j)) j)) c
                      rw [HodgeAtoms.projLaurentMonomialSection_eq_const,
                        HodgeAtoms.projLaurentMonomialSection_eq_const]
                      change ConcreteCategory.hom
                        ((Proj.twistingSheaf A k).presheaf.map
                          (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                            (m.succAbove y)).op)
                        (Proj.twistingSheaf.const _ _ _ _ _ _ _) =
                        Proj.twistingSheaf.const _ _ _ _ _ _ _
                      exact AlgebraicGeometry.Proj.twistingSheaf.res_const _ _ _ _ _ _ _
                    change ((Equiv.Perm.sign (Equiv.ofBijective
                      (x ∘ m.succAbove) hb) : ℤ) • s) ≫
                      P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                        (m.succAbove y)).op = t m • g
                    rw [CategoryTheory.Preadditive.zsmul_comp
                      (C := AddCommGrpCat.{0})
                      (f := s)
                      (g := P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                        (m.succAbove y)).op)
                      (n := ((Equiv.Perm.sign (Equiv.ofBijective
                        (x ∘ m.succAbove) hb) : ℤ)))]
                    rw [hsection, ← HodgeAtoms.cechTupleSign_eq_permSign]
                    rfl
                  · have hns : ¬ Function.Surjective (x ∘ m.succAbove) := by
                      intro hs
                      exact hb ⟨
                        (Finite.injective_iff_surjective_of_equiv
                          (Equiv.refl (Fin (N + 1)))).2 hs, hs⟩
                    have hzero := Equiv.tupleSign_eq_zero_of_not_surjective
                      (R := ℤ) (Equiv.refl (Fin (N + 1))) hns
                    rw [dif_neg hb]
                    simp only [t, hzero, zero_smul]
                    exact zero_comp
                have hterm (m : Fin (N + 2)) :
                    (cechMonomialCochains N k).2 a ≫
                      (((TauCeti.CategoryTheory.cechXIso U P N).hom ≫
                        Pi.π Vface (x ∘ m.succAbove)) ≫
                        P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                          (m.succAbove y)).op) = t m • g := by
                  have hcoord :
                      (TauCeti.CategoryTheory.cechXIso U P N).hom ≫
                        Pi.π Vface (x ∘ m.succAbove) =
                      Pi.π _ (x ∘ m.succAbove) :=
                    TauCeti.CategoryTheory.cechXIso_hom_π U P N
                      (x ∘ m.succAbove)
                  have h₁ :
                      (cechMonomialCochains N k).2 a ≫
                        (((TauCeti.CategoryTheory.cechXIso U P N).hom ≫
                          Pi.π Vface (x ∘ m.succAbove)) ≫
                          P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                            (m.succAbove y)).op) =
                      ((cechMonomialCochains N k).2 a ≫
                        ((TauCeti.CategoryTheory.cechXIso U P N).hom ≫
                          Pi.π Vface (x ∘ m.succAbove))) ≫
                        P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                          (m.succAbove y)).op := by
                    exact (Category.assoc _ _ _).symm
                  have h₂ :
                      ((cechMonomialCochains N k).2 a ≫
                        ((TauCeti.CategoryTheory.cechXIso U P N).hom ≫
                          Pi.π Vface (x ∘ m.succAbove))) ≫
                        P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                          (m.succAbove y)).op =
                      ((cechMonomialCochains N k).2 a ≫
                        Pi.π _ (x ∘ m.succAbove)) ≫
                        P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                          (m.succAbove y)).op := by
                    exact congrArg (fun q =>
                      ((cechMonomialCochains N k).2 a ≫ q) ≫
                        P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                          (m.succAbove y)).op) hcoord
                  exact h₁.trans (h₂.trans (hnative m))
                simp_rw [CategoryTheory.Preadditive.comp_zsmul]
                change (∑ m : Fin (N + 2), (-1 : ℤ) ^ (m : ℕ) •
                  ((cechMonomialCochains N k).2 a ≫
                    (((TauCeti.CategoryTheory.cechXIso U P N).hom ≫
                      Pi.π Vface (x ∘ m.succAbove)) ≫
                      P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                        (m.succAbove y)).op))) = 0
                calc
                  _ = ∑ m : Fin (N + 2), (-1 : ℤ) ^ (m : ℕ) • (t m • g) := by
                    apply Finset.sum_congr rfl
                    intro m hm
                    exact congrArg (fun q => (-1 : ℤ) ^ (m : ℕ) • q) (hterm m)
                  _ = 0 := by
                    calc
                      _ = ∑ m : Fin (N + 2),
                          ((-1 : ℤ) ^ (m : ℕ) * t m) • g := by
                            apply Finset.sum_congr rfl
                            intro m hm
                            rw [smul_smul]
                      _ = 0 := by
                            rw [← Finset.sum_smul, hcoeff, zero_smul]
              · have hnotbij (m : Fin (N + 2)) :
                    ¬ Function.Bijective (x ∘ m.succAbove) := by
                  intro hb
                  apply hx
                  intro i
                  obtain ⟨j, hj⟩ := hb.2 i
                  exact ⟨m.succAbove j, hj⟩
                have hzero (m : Fin (N + 2)) :
                    (cechMonomialCochains N k).2 a ≫
                      (((TauCeti.CategoryTheory.cechXIso U P N).hom ≫
                        Pi.π Vface (x ∘ m.succAbove)) ≫
                        P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                          (m.succAbove y)).op) = 0 := by
                  have hcoord := TauCeti.CategoryTheory.cechXIso_hom_π
                    U P N (x ∘ m.succAbove)
                  calc
                    _ = ((cechMonomialCochains N k).2 a ≫
                        ((TauCeti.CategoryTheory.cechXIso U P N).hom ≫
                          Pi.π Vface (x ∘ m.succAbove))) ≫
                        P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                          (m.succAbove y)).op := (Category.assoc _ _ _).symm
                    _ = ((cechMonomialCochains N k).2 a ≫
                        Pi.π _ (x ∘ m.succAbove)) ≫
                        P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                          (m.succAbove y)).op := congrArg (fun q =>
                            ((cechMonomialCochains N k).2 a ≫ q) ≫
                              P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                                (m.succAbove y)).op) hcoord
                    _ = 0 := by
                      rw [HodgeAtoms.cechMonomialCochains_top_component]
                      rw [dif_neg (hnotbij m)]
                      exact zero_comp
                simp_rw [CategoryTheory.Preadditive.comp_zsmul]
                apply Finset.sum_eq_zero
                intro m hm
                have hmzero :
                    (-1 : ℤ) ^ (m : ℕ) •
                      ((cechMonomialCochains N k).2 a ≫
                        (TauCeti.CategoryTheory.cechXIso U P N).hom ≫
                          Pi.π _ (x ∘ m.succAbove) ≫
                            P.map (Pi.lift fun y ↦ Pi.π (fun j ↦ U (x j))
                              (m.succAbove y)).op) = 0 := by
                  have h' := hzero m
                  simp only [Category.assoc] at h' ⊢
                  rw [h']
                  simp
                exact hmzero
      simp⟩

end HodgeAtoms

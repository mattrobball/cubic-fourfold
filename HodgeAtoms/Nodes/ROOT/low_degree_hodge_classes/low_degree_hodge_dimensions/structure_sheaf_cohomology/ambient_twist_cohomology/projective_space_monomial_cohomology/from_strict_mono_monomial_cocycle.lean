module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.projective_space_trace_pairing.monomial_cech_cohomology.child3
public import HodgeAtoms.Nodes.«def».ordered_cech_complex.degree_iso
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv
import TauCeti.GroupTheory.Perm.Inversion

@[expose] public section

open TauCeti.CategoryTheory (strictMonoCechComplexFunctor)
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped BigOperators

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For `N : ℕ` and `k : ℤ`, let `A = ℂ[x_0,…,x_N]` graded by total degree, `F = O(k)` on
`P^N = Proj A`, `F_sh` its underlying sheaf of abelian groups, `U_i = D_+(X_i)` the standard
coordinate opens and `U_all = ⋂_i U_i`. For each tuple of positive integers `a` with
`∑ a_i = -k`, let `x^{-a}` be the section `1 / ∏_i X_i^{a_i}` of `F` over `U_all` (the
twisting-sheaf constant with numerator `1` and denominator `∏_i X_i^{a_i}`), and let `c_a` be the
ordered Čech `N`-cochain of `F_sh` for `U` whose component at every strictly increasing tuple is
the restriction of `x^{-a}` to that intersection (via `orderedCechDegreeIso`). Then the image of
`c_a` under the canonical map `fromStrictMonoCechComplex` from the ordered Čech complex to the
alternating Čech complex, taken in degree `N`, is the alternating Čech `N`-cocycle
`(cechMonomialCochains N k).2` at the all-negative exponent vector `-a`: applied to the
coefficient `1` it is the cochain whose component at each bijective `(N + 1)`-tuple `x` is
`sign(x) · x^{-a}` on `∩_j U_{x j}` and `0` at non-bijective tuples. -/
@[blueprint "from_strict_mono_monomial_cocycle"]
theorem fromStrictMonoMonomialCocycle (N : ℕ) (k : ℤ) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    let F := Proj.twistingSheaf A k
    let F_sh : Sheaf (Opens.grothendieckTopology (Proj A).toTopCat) AddCommGrpCat.{0} :=
      (SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F
    let U : Fin (N + 1) → Opens (Proj A).toTopCat := fun i => Proj.basicOpen A (MvPolynomial.X i)
    let Uall : Opens (Proj A).toTopCat := ⨅ i : Fin (N + 1), U i
    let E5 := {a : Fin (N + 1) → ℤ // (∀ i, 0 < a i) ∧ ∑ i, a i = -k}
    let xinv : E5 → Γ(F, Uall) := fun a =>
      projLaurentMonomialSection N k (fun i => -a.1 i)
        (by simp [Finset.sum_neg_distrib, a.2.2]) Uall (fun i _ => iInf_le U i) (1 : ℂ)
    let K := (strictMonoCechComplexFunctor U).obj F_sh.obj
    let c : E5 → K.X N := fun a => (orderedCechDegreeIso F_sh.obj U N).hom.hom fun t =>
      F.presheaf.map (homOfLE (show (⨅ b : Fin (N + 1), U (t b)) ≤ Uall from le_iInf fun i => by
          obtain ⟨b, rfl⟩ := Finite.injective_iff_surjective.mp t.injective i
          exact iInf_le (fun b : Fin (N + 1) => U (t b)) b)).op (xinv a)
    ∀ a : E5,
      ConcreteCategory.hom
        (((TauCeti.CategoryTheory.fromStrictMonoCechComplex U).app F_sh.obj).f N) (c a)
        = ConcreteCategory.hom
            ((cechMonomialCochains N k).2
              ⟨fun i => -a.1 i, (fun i => neg_lt_zero.mpr (a.2.1 i)),
                by simp [Finset.sum_neg_distrib, a.2.2]⟩)
            (1 : ℂ) := by
  intro A F F_sh U Uall E5 xinv K c a
  let P := F_sh.obj
  let lhs : ((cechComplexFunctor U).obj P).X N :=
    (((TauCeti.CategoryTheory.fromStrictMonoCechComplex U).app P).f N).hom (c a)
  let rhs : ((cechComplexFunctor U).obj P).X N :=
    ((cechMonomialCochains N k).2
      ⟨fun i => -a.1 i, (fun i => neg_lt_zero.mpr (a.2.1 i)),
        by simp [Finset.sum_neg_distrib, a.2.2]⟩).hom (1 : ℂ)
  have hpi : ∀ b : Fin (N + 1) → Fin (N + 1),
      (Limits.Pi.π (fun x : Fin (N + 1) → Fin (N + 1) => P.obj (op (Limits.piObj fun j => U (x j)))) b).hom lhs =
      (Limits.Pi.π (fun x : Fin (N + 1) → Fin (N + 1) => P.obj (op (Limits.piObj fun j => U (x j)))) b).hom rhs := by
    intro b
    let πb : ((cechComplexFunctor U).obj P).X N ⟶ P.obj (op (Limits.piObj fun j => U (b j))) :=
      Limits.Pi.π (fun x : Fin (N + 1) → Fin (N + 1) => P.obj (op (Limits.piObj fun j => U (x j)))) b
    change ((((TauCeti.CategoryTheory.fromStrictMonoCechComplex U).app P).f N) ≫ πb).hom (c a) =
      (((cechMonomialCochains N k).2
          ⟨fun i => -a.1 i, (fun i => neg_lt_zero.mpr (a.2.1 i)),
            by simp [Finset.sum_neg_distrib, a.2.2]⟩) ≫ πb).hom (1 : ℂ)
    have hcech_pi :
        (cechMonomialCochains N k).2
          ⟨fun i => -a.1 i, (fun i => neg_lt_zero.mpr (a.2.1 i)),
            by simp [Finset.sum_neg_distrib, a.2.2]⟩ ≫ πb =
        if hb : Function.Bijective b then
          (((Equiv.Perm.sign (Equiv.ofBijective b hb) : ℤˣ) : ℤ) •
            AddCommGrpCat.ofHom
              (HodgeAtoms.projLaurentMonomialSection N k (fun i => -a.1 i)
                (by simp [Finset.sum_neg_distrib, a.2.2])
                (Limits.piObj fun j => U (b j))
                (fun i _ => by
                  obtain ⟨j, rfl⟩ := hb.2 i
                  exact leOfHom (Limits.Pi.π (fun j => U (b j)) j))))
        else 0 := by
      dsimp only [cechMonomialCochains, Iso.refl, πb]
      erw [Category.comp_id, Limits.Pi.lift_comp_π]
      split_ifs <;> rfl
    rw [hcech_pi]
    by_cases hb : Function.Injective b
    · have hbij : Function.Bijective b := Finite.injective_iff_bijective.mp hb
      have hfrom : (((TauCeti.CategoryTheory.fromStrictMonoCechComplex U).app P).f N) ≫ πb =
          (-1 : ℤ) ^ (Finset.univ.inversions b).card •
            (TauCeti.CategoryTheory.strictMonoCechComplexπ U P
              ⟨b ∘ Tuple.sort b, Tuple.strictMono_comp_sort hb⟩ ≫
              P.map (Limits.Pi.lift fun j => Limits.Pi.π (fun j => U (b j)) (Tuple.sort b j)).op) :=
        TauCeti.CategoryTheory.fromStrictMonoCechComplex_app_f_π U P N hb
      rw [hfrom]
      simp only [hbij, ↓reduceDIte]
      have hsign : (-1 : ℤ) ^ (Finset.univ.inversions b).card =
          ((Equiv.Perm.sign (Equiv.ofBijective b hbij) : ℤˣ) : ℤ) := by
        rw [TauCeti.sign_eq_neg_one_pow_card_inversion (Equiv.ofBijective b hbij)]
        simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
        rfl
      change ((-1 : ℤ) ^ (Finset.univ.inversions b).card) •
        (P.map _).hom ((TauCeti.CategoryTheory.strictMonoCechComplexπ U P
          ⟨b ∘ Tuple.sort b, Tuple.strictMono_comp_sort hb⟩).hom (c a)) =
        (((Equiv.Perm.sign (Equiv.ofBijective b hbij) : ℤˣ) : ℤ) •
          projLaurentMonomialSection N k (fun i => -a.1 i)
            (by simp [Finset.sum_neg_distrib, a.2.2])
            (Limits.piObj fun j => U (b j))
            (fun i _ => by
              obtain ⟨j, rfl⟩ := hbij.2 i
              exact leOfHom (Limits.Pi.π (fun j => U (b j)) j)) (1 : ℂ))
      rw [hsign]
      congr 1
      have hc :
          (TauCeti.CategoryTheory.strictMonoCechComplexπ U P
            ⟨b ∘ Tuple.sort b, Tuple.strictMono_comp_sort hb⟩).hom (c a) =
          (P.map (homOfLE (le_iInf fun i => (Limits.Pi.π (fun j => U ((b ∘ Tuple.sort b) j)) i).le)).op).hom
            (F.presheaf.map (homOfLE (show (⨅ j : Fin (N + 1), U ((b ∘ Tuple.sort b) j)) ≤ Uall from
              le_iInf fun i => by
                obtain ⟨j, rfl⟩ := Finite.injective_iff_surjective.mp (Tuple.strictMono_comp_sort hb).injective i
                exact iInf_le (fun j : Fin (N + 1) => U ((b ∘ Tuple.sort b) j)) j)).op (xinv a)) := by
        change ((orderedCechDegreeIso P U N).hom ≫
          TauCeti.CategoryTheory.strictMonoCechComplexπ U P
            ⟨b ∘ Tuple.sort b, Tuple.strictMono_comp_sort hb⟩).hom _ = _
        dsimp only [orderedCechDegreeIso]
        rw [TauCeti.CategoryTheory.strictMonoCechComplexLift_π]
        rfl
      rw [hc]
      refine Proj.twistingSheaf.ext fun y => ?_
      rfl
    · have hnbij : ¬ Function.Bijective b := fun h => hb h.1
      have hfrom : (((TauCeti.CategoryTheory.fromStrictMonoCechComplex U).app P).f N) ≫ πb = 0 :=
        TauCeti.CategoryTheory.fromStrictMonoCechComplex_app_f_π_of_not_injective U P N hb
      rw [hfrom]
      simp only [hnbij, ↓reduceDIte]
      rfl
  have hhom : AddCommGrpCat.ofHom (zmultiplesHom _ lhs) = AddCommGrpCat.ofHom (zmultiplesHom _ rhs) := by
    refine Limits.Pi.hom_ext _ _ fun b => ?_
    let b' : Fin (N + 1) → Fin (N + 1) := b
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun n => ?_)
    let πb' : ((cechComplexFunctor U).obj P).X N ⟶ P.obj (op (Limits.piObj fun j => U (b' j))) :=
      Limits.Pi.π (fun x : Fin (N + 1) → Fin (N + 1) => P.obj (op (Limits.piObj fun j => U (x j)))) b'
    change πb'.hom (n • lhs) = πb'.hom (n • rhs)
    rw [map_zsmul, map_zsmul]
    exact congrArg (n • ·) (hpi b')
  simpa [zmultiplesHom_apply] using congrArg (fun f : AddCommGrpCat.of ℤ ⟶ _ => f.hom (1 : ℤ)) hhom

end HodgeAtoms

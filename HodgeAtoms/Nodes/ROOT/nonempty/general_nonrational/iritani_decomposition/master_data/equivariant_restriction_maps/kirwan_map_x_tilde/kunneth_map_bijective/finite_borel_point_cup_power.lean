module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
public import Mathlib.Algebra.Field.Equiv
public import Mathlib.Algebra.Field.IsField
public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.AlgebraicTopology.Singular.Contractible
public import TauCeti.Topology.Algebra.Module.FiniteDimension
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.api.singularCohomologyCupPower_succ
import TauCeti.AlgebraicTopology.Cohomology.Cup.Values

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped Simplicial

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

/-- A representative-compatible projective-projection equivalence preserves cup powers:
it carries the `j`-th cup power of a degree-two complex class to the `j`-th cup power of
its image. -/
@[blueprint "finite_borel_point_cup_power"]
theorem finiteBorelPointCupPower (A : Type u) [CommRing A] (e : ℂ ≃+* A)
    [RingHomInvPair (e : ℂ →+* A) (e.symm : A →+* ℂ)]
    [RingHomInvPair (e.symm : A →+* ℂ) (e : ℂ →+* A)] :
    letI : Field A := (MulEquiv.isField (Field.toIsField ℂ) e.symm.toMulEquiv).toField
    let B := borelApproximation (PUnit.{u + 1})
    let P := fun n ↦ TopCat.of (TauCeti.ComplexProjectiveSpace n)
    let C := ModuleCat.of ℂ ℂ
    let R := ModuleCat.of A A
    ∀ E : ∀ (n : ℕ) (d : ℕ),
        ((P n).singularCohomology C ℂ C d) ≃ₛₗ[(e : ℂ →+* A)] ((B n).singularCohomology R A R d),
      (∀ (n : ℕ) (d : ℕ) (φ : ((P n).singularCochainComplex C ℂ C).cycles d),
        ∃ ψ : ((B n).singularCochainComplex R A R).cycles d,
          ((B n).singularCochainComplex R A R).homologyπ d ψ =
              E n d (((P n).singularCochainComplex C ℂ C).homologyπ d φ) ∧
          ∀ σ : (TopCat.toSSet.obj (B n)) _⦋d⦌,
            let s := (B n).toSSetObjEquiv (.op (SimplexCategory.mk d)) σ
            let τ := ((P n).toSSetObjEquiv (.op (SimplexCategory.mk d))).symm
              ((finiteModelProjectiveProjection (PUnit.{u + 1}) n).comp s)
            TauCeti.cochainValuesEquiv A R (TopCat.toSSet.obj (B n)) d
                (((B n).singularCochainComplex R A R).iCycles d ψ) σ =
              e (TauCeti.cochainValuesEquiv ℂ C (TopCat.toSSet.obj (P n)) d
                (((P n).singularCochainComplex C ℂ C).iCycles d φ) τ)) →
      ∀ (n j : ℕ) (c : (P n).singularCohomology C ℂ C 2),
        E n (2 * j) ((singularCohomologyCupPower (P n) c).1 j) =
          (singularCohomologyCupPower (B n) (E n 2 c)).1 j := by
  have key : ∀ E : ∀ (n : ℕ) (d : ℕ),
        ((TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d) ≃ₛₗ[(e : ℂ →+* A)]
          ((borelApproximation (PUnit.{u + 1}) n).singularCohomology
            (ModuleCat.of A A) A (ModuleCat.of A A) d),
      (∀ (n : ℕ) (d : ℕ)
          (φ : ((TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCochainComplex
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).cycles d),
        ∃ ψ : ((borelApproximation (PUnit.{u + 1}) n).singularCochainComplex
            (ModuleCat.of A A) A (ModuleCat.of A A)).cycles d,
          ((borelApproximation (PUnit.{u + 1}) n).singularCochainComplex
              (ModuleCat.of A A) A (ModuleCat.of A A)).homologyπ d ψ =
              E n d (((TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCochainComplex
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ d φ) ∧
          ∀ σ : (TopCat.toSSet.obj (borelApproximation (PUnit.{u + 1}) n)) _⦋d⦌,
            let s := (borelApproximation (PUnit.{u + 1}) n).toSSetObjEquiv
              (.op (SimplexCategory.mk d)) σ
            let τ := ((TopCat.of (TauCeti.ComplexProjectiveSpace n)).toSSetObjEquiv
              (.op (SimplexCategory.mk d))).symm
              ((finiteModelProjectiveProjection (PUnit.{u + 1}) n).comp s)
            TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
                (TopCat.toSSet.obj (borelApproximation (PUnit.{u + 1}) n)) d
                (((borelApproximation (PUnit.{u + 1}) n).singularCochainComplex
                  (ModuleCat.of A A) A (ModuleCat.of A A)).iCycles d ψ) σ =
              e (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
                (TopCat.toSSet.obj (TopCat.of (TauCeti.ComplexProjectiveSpace n))) d
                (((TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCochainComplex
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).iCycles d φ) τ)) →
      ∀ (n j : ℕ)
          (c : (TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2),
        E n (2 * j) ((singularCohomologyCupPower
            (TopCat.of (TauCeti.ComplexProjectiveSpace n)) c).1 j) =
          (@singularCohomologyCupPower (borelApproximation (PUnit.{u + 1}) n) A
            (MulEquiv.isField (Field.toIsField ℂ) e.symm.toMulEquiv).toField
            (E n 2 c)).1 j := by
    intro E hE n
    letI : Field A := (MulEquiv.isField (Field.toIsField ℂ) e.symm.toMulEquiv).toField
    set Bn := borelApproximation (PUnit.{u + 1}) n with hBn
    set Pn := TopCat.of (TauCeti.ComplexProjectiveSpace n) with hPn
    set KB := Bn.singularCochainComplex (ModuleCat.of A A) A (ModuleCat.of A A) with hKB
    set KC := Pn.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) with hKC
    let projCM : C(↥Bn, ↥Pn) := finiteModelProjectiveProjection (PUnit.{u + 1}) n
    let projS : ∀ {m : ℕ}, (TopCat.toSSet.obj Bn) _⦋m⦌ → (TopCat.toSSet.obj Pn) _⦋m⦌ :=
      fun {m} σ => (Pn.toSSetObjEquiv (.op (SimplexCategory.mk m))).symm
        (projCM.comp ((Bn.toSSetObjEquiv (.op (SimplexCategory.mk m))) σ))
    have hprojS : ∀ {m : ℕ} (σ : (TopCat.toSSet.obj Bn) _⦋m⦌),
        projS σ = (Pn.toSSetObjEquiv (.op (SimplexCategory.mk m))).symm
          (projCM.comp ((Bn.toSSetObjEquiv (.op (SimplexCategory.mk m))) σ)) :=
      fun {m} σ => rfl
    have hproj_map : ∀ {p N : ℕ} (f : SimplexCategory.mk p ⟶ SimplexCategory.mk N)
        (σ : (TopCat.toSSet.obj Bn) _⦋N⦌),
        projS ((TopCat.toSSet.obj Bn).map f.op σ) =
          (TopCat.toSSet.obj Pn).map f.op (projS σ) := by
      intro p N f σ
      apply (Pn.toSSetObjEquiv (.op (SimplexCategory.mk p))).injective
      ext z
      simp only [hprojS, TopCat.toSSetObjEquiv_naturality_apply,
        Equiv.apply_symm_apply, ContinuousMap.comp_apply]
    intro j c
    induction j with
    | zero =>
      have h0CP := (singularCohomologyCupPower Pn c).2.1
      have h0B := (singularCohomologyCupPower Bn (E n 2 c)).2.1
      obtain ⟨ψ0, hψ0class, hψ0val⟩ := hE n 0 (Pn.constSingularCocycle ℂ (𝟙 _))
      have hψ0eq : ψ0 = Bn.constSingularCocycle A (𝟙 _) := by
        have hinj := (ModuleCat.mono_iff_injective (KB.iCycles 0)).1 inferInstance
        apply hinj
        apply (TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
          (TopCat.toSSet.obj Bn) 0).injective
        funext σ
        have hval : TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
              (TopCat.toSSet.obj Bn) 0 ((KB.iCycles 0).hom ψ0) σ =
            e (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
              (TopCat.toSSet.obj Pn) 0
                ((KC.iCycles 0).hom (Pn.constSingularCocycle ℂ (𝟙 _))) (projS σ)) :=
          hψ0val σ
        have hconstCP : TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
              (TopCat.toSSet.obj Pn) 0
              ((KC.iCycles 0).hom (Pn.constSingularCocycle ℂ (𝟙 _))) (projS σ) = 1 := by
          show TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
              (TopCat.toSSet.obj Pn) 0
              (((Pn.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
                (ModuleCat.of ℂ ℂ)).iCycles 0).hom
                (Pn.constSingularCocycle ℂ (𝟙 _))) (projS σ) = 1
          simp only [TauCeti.cochainValuesEquiv_apply]
          simp [TopCat.iCycles_constSingularCocycle]
          rw [← ModuleCat.comp_apply, SSet.ιChainComplex_constCochain]
          simp
        have hconstB : TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
              (TopCat.toSSet.obj Bn) 0
              ((KB.iCycles 0).hom (Bn.constSingularCocycle A (𝟙 _))) σ = 1 := by
          show TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
              (TopCat.toSSet.obj Bn) 0
              (((Bn.singularCochainComplex (ModuleCat.of A A) A
                (ModuleCat.of A A)).iCycles 0).hom
                (Bn.constSingularCocycle A (𝟙 _))) σ = 1
          simp only [TauCeti.cochainValuesEquiv_apply]
          simp [TopCat.iCycles_constSingularCocycle]
          rw [← ModuleCat.comp_apply, SSet.ιChainComplex_constCochain]
          simp
        rw [hval, hconstCP, hconstB, map_one]
      show E n 0 ((singularCohomologyCupPower Pn c).1 0) =
        (singularCohomologyCupPower Bn (E n 2 c)).1 0
      rw [h0CP, h0B, ← hψ0class, hψ0eq]
    | succ j ih =>
      obtain ⟨φ2, hφ2⟩ := (ModuleCat.epi_iff_surjective (KC.homologyπ 2)).1 inferInstance c
      obtain ⟨φj, hφj⟩ := (ModuleCat.epi_iff_surjective (KC.homologyπ (2 * j))).1 inferInstance
        ((singularCohomologyCupPower Pn c).1 j)
      obtain ⟨ψj, hψjclass, hψjval⟩ := hE n (2 * j) φj
      obtain ⟨ψ2, hψ2class, hψ2val⟩ := hE n 2 φ2
      have hψjclass' : (KB.homologyπ (2 * j)).hom ψj =
          (singularCohomologyCupPower Bn (E n 2 c)).1 j := by
        rw [hψjclass, hφj, ih]
      have hψ2class' : (KB.homologyπ 2).hom ψ2 = E n 2 c := by
        rw [hψ2class, hφ2]
      have hvalj : ∀ σ, TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
            (TopCat.toSSet.obj Bn) (2 * j) ((KB.iCycles (2 * j)).hom ψj) σ =
          e (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
            (TopCat.toSSet.obj Pn) (2 * j) ((KC.iCycles (2 * j)).hom φj) (projS σ)) :=
        fun σ => hψjval σ
      have hval2 : ∀ σ, TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
            (TopCat.toSSet.obj Bn) 2 ((KB.iCycles 2).hom ψ2) σ =
          e (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
            (TopCat.toSSet.obj Pn) 2 ((KC.iCycles 2).hom φ2) (projS σ)) :=
        fun σ => hψ2val σ
      let φsucc := TauCeti.ChainComplex.cupCycles ℂ
        (Pn.alexanderWhitneyDiagonal (λ_ _).inv) (λ_ _).hom (2 * j) 2 (2 * (j + 1))
        (by ring) φj φ2
      let ψcup := TauCeti.ChainComplex.cupCycles A
        (Bn.alexanderWhitneyDiagonal (λ_ _).inv) (λ_ _).hom (2 * j) 2 (2 * (j + 1))
        (by ring) ψj ψ2
      obtain ⟨ψsucc, hψsuccclass, hψsuccval⟩ := hE n (2 * (j + 1)) φsucc
      have hφsuccclass : (KC.homologyπ (2 * (j + 1))).hom φsucc =
          (singularCohomologyCupPower Pn c).1 (j + 1) := by
        have hcup := TopCat.singularCup_homologyπ Pn ℂ (λ_ _).inv (λ_ _).hom
          (2 * j) 2 (2 * (j + 1)) (by ring) φj φ2
        rw [singularCohomologyCupPower_succ, ← hφj, ← hφ2]
        exact hcup.symm
      have hvalsucc : ∀ σ, TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
            (TopCat.toSSet.obj Bn) (2 * (j + 1))
            ((KB.iCycles (2 * (j + 1))).hom ψsucc) σ =
          e (TauCeti.cochainValuesEquiv ℂ (ModuleCat.of ℂ ℂ)
            (TopCat.toSSet.obj Pn) (2 * (j + 1))
            ((KC.iCycles (2 * (j + 1))).hom φsucc) (projS σ)) :=
        fun σ => hψsuccval σ
      have hψcup_i : (KB.iCycles (2 * (j + 1))).hom ψcup =
          TauCeti.ChainComplex.cupCochain A
            (Bn.alexanderWhitneyDiagonal (λ_ _).inv) (λ_ _).hom (2 * j) 2 (2 * (j + 1))
            (by ring) ((KB.iCycles (2 * j)).hom ψj) ((KB.iCycles 2).hom ψ2) :=
        TauCeti.ChainComplex.iCycles_cupCycles _ _ _ _ _ _ ψj ψ2
      have hφsucc_i : (KC.iCycles (2 * (j + 1))).hom φsucc =
          TauCeti.ChainComplex.cupCochain ℂ
            (Pn.alexanderWhitneyDiagonal (λ_ _).inv) (λ_ _).hom (2 * j) 2 (2 * (j + 1))
            (by ring) ((KC.iCycles (2 * j)).hom φj) ((KC.iCycles 2).hom φ2) :=
        TauCeti.ChainComplex.iCycles_cupCycles _ _ _ _ _ _ φj φ2
      have hψsucc_eq : ψsucc = ψcup := by
        have hinj := (ModuleCat.mono_iff_injective (KB.iCycles (2 * (j + 1)))).1
          inferInstance
        apply hinj
        apply (TauCeti.cochainValuesEquiv A (ModuleCat.of A A)
          (TopCat.toSSet.obj Bn) (2 * (j + 1))).injective
        funext σ
        rw [hvalsucc σ, hψcup_i, TopCat.cochainValuesEquiv_cupCochain]
        simp only [hvalj, hval2, hproj_map]
        rw [hφsucc_i, TopCat.cochainValuesEquiv_cupCochain, ← map_mul]
      calc E n (2 * (j + 1)) ((singularCohomologyCupPower Pn c).1 (j + 1))
          = (KB.homologyπ (2 * (j + 1))).hom ψsucc := by
            rw [hψsuccclass, hφsuccclass]
        _ = (KB.homologyπ (2 * (j + 1))).hom ψcup := by rw [hψsucc_eq]
        _ = Bn.singularCup A (λ_ _).inv (λ_ _).hom (2 * j) 2 (2 * (j + 1)) (by ring)
              ((singularCohomologyCupPower Bn (E n 2 c)).1 j) (E n 2 c) := by
            rw [← hψjclass', ← hψ2class']
            exact (TopCat.singularCup_homologyπ Bn A (λ_ _).inv (λ_ _).hom
              (2 * j) 2 (2 * (j + 1)) (by ring) ψj ψ2).symm
        _ = (singularCohomologyCupPower Bn (E n 2 c)).1 (j + 1) :=
            (singularCohomologyCupPower_succ Bn (E n 2 c) j).symm
  exact key

end HodgeAtoms

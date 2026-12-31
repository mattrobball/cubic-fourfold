module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# The coefficient map `j : H^*(-;ℚ) → H^*(-;ℂ)` commutes with pullback, cup product and unit

Singular cohomology is Tau Ceti's (`TopCat.singularCohomology`) with chains and values in `ℚ`,
resp. `ℂ` (`ModuleCat.of K K`, the unit object used by the cup product `TopCat.singularCup`).
The map `j` is the change of coefficients along `ℚ → ℂ` (`singularCoefficientChange`, which
applies `ℚ → ℂ` to the value of a cochain on every singular simplex), read through the
identification `singularCochainULiftIso` of `ULift`-coefficients with `K`-coefficients.

Tau Ceti's cup product needs the monoidal structure of `ModuleCat K`, which Mathlib provides
for `K : Type`; hence the spaces are in `TopCat.{0}`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped Simplicial

namespace HodgeAtoms

/-- The change of coefficients `j : Hⁿ(-; ℚ) → Hⁿ(-; ℂ)` on Tau Ceti singular cohomology commutes
with pullback along a continuous map `f : X ⟶ Y` (`f^* ∘ j = j ∘ f^*`), with the
Alexander–Whitney cup product (`j (α ⌣ β) = j α ⌣ j β`) and with the unit
(`j 1 = 1`, the class of the constant cocycle `1`). -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.cochain_coefficient_naturality.pullback_cup_unit"]
theorem rationalToComplex_pullback_cup_unit {X Y : TopCat.{0}} (f : X ⟶ Y) :
    let BQ := ModuleCat.of ℚ ℚ
    let BC := ModuleCat.of ℂ ℂ
    let R := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
    let j : ∀ (W : TopCat.{0}) (n : ℕ),
        W.singularCohomology BQ ℚ BQ n ⟶ R.obj (W.singularCohomology BC ℂ BC n) :=
      fun W n =>
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso ℚ W).1).inv ≫
          (singularCoefficientChange (algebraMap ℚ ℂ) W).1.2 n ≫
            R.map ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ)
              n).mapIso (singularCochainULiftIso ℂ W).1).hom
    (∀ n : ℕ,
      TopCat.singularCohomologyMap (R := BQ) (k := ℚ) (M := BQ) f n ≫ j X n =
        j Y n ≫ R.map (TopCat.singularCohomologyMap (R := BC) (k := ℂ) (M := BC) f n)) ∧
    (∀ (p q : ℕ) (α : X.singularCohomology BQ ℚ BQ p) (β : X.singularCohomology BQ ℚ BQ q),
      ((j X (p + q)).hom
          (X.singularCup ℚ (R := BQ) (S := BQ) (T := BQ) (M := BQ) (N := BQ) (P := BQ)
            (λ_ _).inv (λ_ _).hom p q (p + q) rfl α β) :
          X.singularCohomology BC ℂ BC (p + q)) =
        X.singularCup ℂ (R := BC) (S := BC) (T := BC) (M := BC) (N := BC) (P := BC)
          (λ_ _).inv (λ_ _).hom p q (p + q) rfl ((j X p).hom α) ((j X q).hom β)) ∧
    ((j X 0).hom ((X.singularCochainComplex BQ ℚ BQ).homologyπ 0
        (X.constSingularCocycle ℚ (𝟙 BQ))) : X.singularCohomology BC ℂ BC 0) =
      (X.singularCochainComplex BC ℂ BC).homologyπ 0 (X.constSingularCocycle ℂ (𝟙 BC)) := by
  intro BQ BC R j
  -- a `K`-valued cochain is determined by its values on the singular simplices
  have cext : ∀ {K : Type} [CommRing K] (W : TopCat.{0}) (n : ℕ)
      (h h' : ((TopCat.toSSet.obj W).chainComplex (ModuleCat.of K K)).X n ⟶ ModuleCat.of K K),
      (∀ σ : (TopCat.toSSet.obj W) _⦋n⦌,
        (SSet.ιChainComplex (R := ModuleCat.of K K) (TopCat.toSSet.obj W) σ ≫ h).hom 1 =
          (SSet.ιChainComplex (R := ModuleCat.of K K) (TopCat.toSSet.obj W) σ ≫ h').hom 1) →
      h = h' := by
    intro K _ W n h h' H
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    exact LinearMap.ext_ring (H σ)
  -- the cochain-level map
  let J : ∀ W : TopCat.{0}, W.singularCochainComplex BQ ℚ BQ ⟶
      (R.mapHomologicalComplex (ComplexShape.up ℕ)).obj (W.singularCochainComplex BC ℂ BC) :=
    fun W => (singularCochainULiftIso ℚ W).1.inv ≫
      (singularCoefficientChange (algebraMap ℚ ℂ) W).1.1 ≫
        (R.mapHomologicalComplex (ComplexShape.up ℕ)).map (singularCochainULiftIso ℂ W).1.hom
  have Jval : ∀ (W : TopCat.{0}) (n : ℕ)
      (x : ((TopCat.toSSet.obj W).chainComplex BQ).X n ⟶ BQ) (σ : (TopCat.toSSet.obj W) _⦋n⦌),
      (SSet.ιChainComplex (R := BC) (TopCat.toSSet.obj W) σ ≫
          (((J W).f n).hom x : ((TopCat.toSSet.obj W).chainComplex BC).X n ⟶ BC)).hom 1 =
        algebraMap ℚ ℂ ((SSet.ιChainComplex (R := BQ) (TopCat.toSSet.obj W) σ ≫ x).hom 1) := by
    intro W n x σ
    have e1 : ((J W).f n).hom x = ((singularCochainULiftIso ℂ W).1.hom.f n).hom
        (((singularCoefficientChange (algebraMap ℚ ℂ) W).1.1.f n).hom
          (((singularCochainULiftIso ℚ W).1.inv.f n).hom x)) := rfl
    rw [e1]
    refine ((singularCochainULiftIso ℂ W).2 n _ σ).trans ?_
    refine ((singularCoefficientChange (algebraMap ℚ ℂ) W).2.1 n _ σ).trans ?_
    congr 1
    refine ((singularCochainULiftIso ℚ W).2 n
      (((singularCochainULiftIso ℚ W).1.inv.f n).hom x) σ).symm.trans ?_
    have e2 : ((singularCochainULiftIso ℚ W).1.hom.f n).hom
        (((singularCochainULiftIso ℚ W).1.inv.f n).hom x) = x := by
      exact congrArg (fun g => (g.f n).hom x) (singularCochainULiftIso ℚ W).1.inv_hom_id
    rw [e2]
  -- `j` is the homology map of `J`, read through `R` preserving homology
  have jeq : ∀ (W : TopCat.{0}) (n : ℕ), j W n = HomologicalComplex.homologyMap (J W) n ≫
      (((W.singularCochainComplex BC ℂ BC).sc n).mapHomologyIso R).hom := by
    intro W n
    have hnat := ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).map
        (singularCochainULiftIso ℂ W).1.hom) R
    simp only [j, J, Functor.mapIso_inv, Functor.mapIso_hom,
      HomologicalComplex.homologyFunctor_map, HomologicalComplex.homologyMap_comp,
      (singularCoefficientChange (algebraMap ℚ ℂ) W).2.2 n]
    exact whisker_eq _ (whisker_eq _ hnat.symm)
  -- `homologyπ` through `mapHomologyIso`
  have G : ∀ (S : ShortComplex (ModuleCat.{0} ℂ)),
      (S.map R).homologyπ ≫ (S.mapHomologyIso R).hom =
        (S.mapCyclesIso R).hom ≫ R.map S.homologyπ := by
    intro S
    have h1 : (S.mapHomologyIso R).hom = (S.leftHomologyData.map R).homologyIso.hom ≫
        R.map S.leftHomologyData.homologyIso.inv :=
      congrArg Iso.hom (S.leftHomologyData.mapHomologyIso_eq R)
    have h2 : (S.mapCyclesIso R).hom = (S.leftHomologyData.map R).cyclesIso.hom ≫
        R.map S.leftHomologyData.cyclesIso.inv :=
      congrArg Iso.hom (S.leftHomologyData.mapCyclesIso_eq R)
    rw [h1, h2]
    have h3 := (S.leftHomologyData.map R).homologyπ_comp_homologyIso_hom
    have h4 : (S.leftHomologyData.map R).π ≫ R.map S.leftHomologyData.homologyIso.inv =
        R.map S.leftHomologyData.cyclesIso.inv ≫ R.map S.homologyπ :=
      (R.map_comp _ _).symm.trans
        ((congrArg R.map S.leftHomologyData.π_comp_homologyIso_inv).trans (R.map_comp _ _))
    calc _ = ((S.map R).homologyπ ≫ (S.leftHomologyData.map R).homologyIso.hom) ≫
          R.map S.leftHomologyData.homologyIso.inv := (Category.assoc _ _ _).symm
      _ = ((S.leftHomologyData.map R).cyclesIso.hom ≫ (S.leftHomologyData.map R).π) ≫
          R.map S.leftHomologyData.homologyIso.inv := by rw [h3]
      _ = (S.leftHomologyData.map R).cyclesIso.hom ≫ ((S.leftHomologyData.map R).π ≫
          R.map S.leftHomologyData.homologyIso.inv) := Category.assoc _ _ _
      _ = (S.leftHomologyData.map R).cyclesIso.hom ≫ (R.map S.leftHomologyData.cyclesIso.inv ≫
          R.map S.homologyπ) := whisker_eq _ h4
      _ = _ := (Category.assoc _ _ _).symm
  -- `j` on the class of a cocycle `z` is the class of the cocycle `J z`
  have πJ : ∀ (W : TopCat.{0}) (n : ℕ) (z : (W.singularCochainComplex BQ ℚ BQ).cycles n),
      ∃ z' : (W.singularCochainComplex BC ℂ BC).cycles n,
        ((W.singularCochainComplex BC ℂ BC).iCycles n).hom z' =
          ((J W).f n).hom (((W.singularCochainComplex BQ ℚ BQ).iCycles n).hom z) ∧
        (j W n).hom (((W.singularCochainComplex BQ ℚ BQ).homologyπ n).hom z) =
          ((W.singularCochainComplex BC ℂ BC).homologyπ n).hom z' := by
    intro W n z
    let S := (W.singularCochainComplex BC ℂ BC).sc n
    refine ⟨(S.mapCyclesIso R).hom.hom ((HomologicalComplex.cyclesMap (J W) n).hom z), ?_, ?_⟩
    · have e := congrArg (fun g => g.hom ((HomologicalComplex.cyclesMap (J W) n).hom z))
        (S.mapCyclesIso_hom_iCycles R)
      have e' := congrArg (fun g => g.hom z) (HomologicalComplex.cyclesMap_i (J W) n)
      exact e.trans e'
    · rw [jeq]
      have e := congrArg (fun g => g.hom z) (HomologicalComplex.homologyπ_naturality (J W) n)
      have e2 := congrArg (fun g => g.hom ((HomologicalComplex.cyclesMap (J W) n).hom z)) (G S)
      exact (congrArg (S.mapHomologyIso R).hom.hom e).trans e2
  refine ⟨fun n => ?_, fun p q α β => ?_, ?_⟩
  · -- pullback
    have hc : TopCat.singularCochainComplexMap (R := BQ) (k := ℚ) (M := BQ) f ≫ J X =
        J Y ≫ (R.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (TopCat.singularCochainComplexMap (R := BC) (k := ℂ) (M := BC) f) := by
      apply HomologicalComplex.hom_ext
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      change ((J X).f n).hom ((SSet.chainComplexMap (TopCat.toSSet.map f) BQ).f n ≫ c) =
        (SSet.chainComplexMap (TopCat.toSSet.map f) BC).f n ≫ ((J Y).f n).hom c
      apply cext
      intro σ
      refine (Jval X n _ σ).trans ?_
      erw [SSet.ι_chainComplexMap_f_assoc, SSet.ι_chainComplexMap_f_assoc]
      exact (Jval Y n c _).symm
    rw [jeq, jeq]
    have hnat := ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).map
        (TopCat.singularCochainComplexMap (R := BC) (k := ℂ) (M := BC) f)) R
    have e1 : TopCat.singularCohomologyMap (R := BQ) (k := ℚ) (M := BQ) f n ≫
        HomologicalComplex.homologyMap (J X) n =
        HomologicalComplex.homologyMap (J Y) n ≫
          HomologicalComplex.homologyMap ((R.mapHomologicalComplex (ComplexShape.up ℕ)).map
            (TopCat.singularCochainComplexMap (R := BC) (k := ℂ) (M := BC) f)) n := by
      refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans ?_
      refine Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ n)
      exact congrArg (fun h => HomologicalComplex.homologyMap h n) hc
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (eq_whisker e1 _).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact whisker_eq _ hnat
  · -- cup
    obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective
      ((X.singularCochainComplex BQ ℚ BQ).homologyπ p)).1 inferInstance α
    obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective
      ((X.singularCochainComplex BQ ℚ BQ).homologyπ q)).1 inferInstance β
    obtain ⟨a', ha', hja⟩ := πJ X p a
    obtain ⟨b', hb', hjb⟩ := πJ X q b
    rw [hja, hjb, TopCat.singularCup_homologyπ, TopCat.singularCup_homologyπ]
    obtain ⟨c', hc', hjc⟩ := πJ X (p + q) (TauCeti.ChainComplex.cupCycles ℚ
      (X.alexanderWhitneyDiagonal (λ_ _).inv) (λ_ _).hom p q (p + q) rfl a b)
    rw [hjc]
    congr 1
    apply (ModuleCat.mono_iff_injective ((X.singularCochainComplex BC ℂ BC).iCycles (p + q))).1
      inferInstance
    rw [hc', TauCeti.ChainComplex.iCycles_cupCycles, TauCeti.ChainComplex.iCycles_cupCycles,
      ha', hb']
    have cupJ : ∀ (φ : ((TopCat.toSSet.obj X).chainComplex BQ).X p ⟶ BQ)
        (ψ : ((TopCat.toSSet.obj X).chainComplex BQ).X q ⟶ BQ),
        ((J X).f (p + q)).hom (TauCeti.ChainComplex.cupCochain ℚ
          (X.alexanderWhitneyDiagonal (λ_ BQ).inv) (λ_ BQ).hom p q (p + q) rfl φ ψ) =
        TauCeti.ChainComplex.cupCochain ℂ
          (X.alexanderWhitneyDiagonal (λ_ BC).inv) (λ_ BC).hom p q (p + q) rfl
          (((J X).f p).hom φ) (((J X).f q).hom ψ) := by
      intro φ ψ
      apply cext
      intro σ
      refine (Jval X (p + q) _ σ).trans ?_
      have h1 := TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal (k := ℚ) X
        (λ_ BQ).inv (λ_ BQ).hom p q (p + q) rfl φ ψ σ
      have h2 := TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal (k := ℂ) X
        (λ_ BC).inv (λ_ BC).hom p q (p + q) rfl (((J X).f p).hom φ) (((J X).f q).hom ψ) σ
      rw [h1, h2]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
        ModuleCat.MonoidalCategory.tensorHom_tmul,
        ModuleCat.MonoidalCategory.leftUnitor_hom_apply, smul_eq_mul]
      have tens : ∀ g h : BC ⟶ BC,
          (λ_ BC).hom.hom ((g ⊗ₘ h).hom ((λ_ BC).inv.hom 1)) = g.hom 1 * h.hom 1 := by
        intro g h
        simp only [ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
          ModuleCat.MonoidalCategory.tensorHom_tmul]
        exact ModuleCat.MonoidalCategory.leftUnitor_hom_apply (M := BC) (g.hom 1) (h.hom 1)
      rw [map_mul]
      refine Eq.trans ?_ (tens _ _).symm
      exact congrArg₂ (· * ·) (Jval X p φ _).symm (Jval X q ψ _).symm
    exact cupJ _ _
  · -- unit
    obtain ⟨z', hz', hjz⟩ := πJ X 0 (X.constSingularCocycle ℚ (𝟙 BQ))
    rw [hjz]
    congr 1
    apply (ModuleCat.mono_iff_injective ((X.singularCochainComplex BC ℂ BC).iCycles 0)).1
      inferInstance
    refine hz'.trans ?_
    have e1 := TopCat.iCycles_constSingularCocycle (R := BQ) (M := BQ) X ℚ (𝟙 BQ)
    have e2 := TopCat.iCycles_constSingularCocycle (R := BC) (M := BC) X ℂ (𝟙 BC)
    rw [e1, e2]
    apply cext
    intro σ
    refine (Jval X 0 _ σ).trans ?_
    rw [SSet.ιChainComplex_constCochain, SSet.ιChainComplex_constCochain]
    exact map_one _

end HodgeAtoms

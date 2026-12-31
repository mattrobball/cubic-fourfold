module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2.api.coefficient_fundamental_class_value
import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map_public.rationalToComplexBettiCoefficients
public import Mathlib.Analysis.CStarAlgebra.Classes
import TauCeti.Algebra.Category.ModuleCat.Algebra

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology AlgebraicTopology.Singular
open scoped Simplicial

namespace HodgeAtoms

local notation "H[" K "," T "," m "]" =>
  TopCat.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) T m
set_option quotPrecheck false

local notation "H↑[" K "," T "," m "]" =>
  TopCat.singularCohomology (ModuleCat.of K (ULift.{0} K)) K (ModuleCat.of K (ULift.{0} K)) T m

/-- The unlifted rational-to-complex coefficient map on singular cohomology commutes with
the Betti oriented Gysin pushforward along any continuous map between oriented compact
Hausdorff topological manifolds. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.coefficient_naturality.gysin_naturality"]
theorem coefficientNaturality_gysin
    (d x : ℕ) (D X : Type) [TopologicalSpace D] [T2Space D]
    [ChartedSpace (Fin d → ℝ) D] [CompactSpace D]
    [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin x → ℝ) X] [CompactSpace X]
    (oD : TauCeti.HomologicalOrientation D (Fin d → ℝ) d)
    (oX : TauCeti.HomologicalOrientation X (Fin x → ℝ) x)
    (j : TopCat.of D ⟶ TopCat.of X) (m t : ℕ) (hshift : m + x = t + d) :
    let unlift (K : Type) [Field K] (T : TopCat.{0}) (n : ℕ) :
        H↑[K,T,n] ≅ H[K,T,n] :=
      (HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso K T).1
    let coeff (T : TopCat.{0}) (n : ℕ) (a : H[ℚ,T,n]) : H[ℂ,T,n] :=
      (unlift ℂ T n).hom ((rationalToComplexBettiCoefficients T).1.2.1 n
        ((unlift ℚ T n).inv a))
    ∀ (a : H[ℚ, TopCat.of D, m]),
      coeff (TopCat.of X) t
          (bettiOrientedGysinPushforward ℚ d x D X oD oX j m t hshift a) =
        bettiOrientedGysinPushforward ℂ d x D X oD oX j m t hshift
          (coeff (TopCat.of D) m a) := by
  intro unlift coeff a
  let R := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
  let DQ (T : TopCat.{0}) := T.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
  let DC (T : TopCat.{0}) := T.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
  let cUnlift (T : TopCat.{0}) :
      DQ T ⟶ (R.mapHomologicalComplex (ComplexShape.up ℕ)).obj (DC T) :=
    (singularCochainULiftIso ℚ T).1.inv ≫
      (singularCoefficientChange (algebraMap ℚ ℂ) T).1.1 ≫
      (R.mapHomologicalComplex (ComplexShape.up ℕ)).map (singularCochainULiftIso ℂ T).1.hom
  have hcUnlift_val :
      ∀ (T : TopCat.{0}) (n : ℕ) (f : (DQ T).X n) (σ : (TopCat.toSSet.obj T) _⦋n⦌),
        ((SSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj T) σ ≫
            (((cUnlift T).f n).hom f :
              ((TopCat.toSSet.obj T).chainComplex (ModuleCat.of ℂ ℂ)).X n ⟶
                ModuleCat.of ℂ ℂ)).hom 1) =
          algebraMap ℚ ℂ
            ((SSet.ιChainComplex (R := ModuleCat.of ℚ ℚ) (TopCat.toSSet.obj T) σ ≫
              (f : ((TopCat.toSSet.obj T).chainComplex (ModuleCat.of ℚ ℚ)).X n ⟶
                ModuleCat.of ℚ ℚ)).hom 1) := by
    intro T n f σ
    let fLift := (((singularCochainULiftIso ℚ T).1.inv).f n).hom f
    have hf : (((singularCochainULiftIso ℚ T).1.hom).f n).hom fLift = f :=
      ConcreteCategory.congr_hom
        (HomologicalComplex.congr_hom (singularCochainULiftIso ℚ T).1.inv_hom_id n) f
    have hQ := (singularCochainULiftIso ℚ T).2 n fLift σ
    rw [hf] at hQ
    have hmid := (singularCoefficientChange (algebraMap ℚ ℂ) T).2.1 n fLift σ
    let gLift := (((singularCoefficientChange (algebraMap ℚ ℂ) T).1.1).f n).hom fLift
    have hC := (singularCochainULiftIso ℂ T).2 n gLift σ
    change ((SSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) (TopCat.toSSet.obj T) σ ≫
        (((singularCochainULiftIso ℂ T).1.hom.f n).hom gLift)).hom 1) = _
    rw [hC, hmid, ← hQ]
  have hcoeff_hom : ∀ (T : TopCat.{0}) (n : ℕ),
      (unlift ℚ T n).inv ≫
        (rationalToComplexBettiCoefficients T).1.2.1 n ≫
        R.map (unlift ℂ T n).hom =
      HomologicalComplex.homologyMap (cUnlift T) n ≫ (((DC T).sc n).mapHomologyIso R).hom := by
    intro T n
    rw [(rationalToComplexBettiCoefficients T).2.2.1 n,
      (singularCoefficientChange (algebraMap ℚ ℂ) T).2.2 n]
    have hnat := ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).map
        (singularCochainULiftIso ℂ T).1.hom) R
    have h1 :
        HomologicalComplex.homologyMap (singularCochainULiftIso ℚ T).1.inv n ≫
          (HomologicalComplex.homologyMap (singularCoefficientChange (algebraMap ℚ ℂ) T).1.1 n ≫
            (((T.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
                (ModuleCat.of ℂ (ULift.{0} ℂ))).sc n).mapHomologyIso R).hom) ≫
          R.map (HomologicalComplex.homologyMap (singularCochainULiftIso ℂ T).1.hom n) =
        HomologicalComplex.homologyMap (singularCochainULiftIso ℚ T).1.inv n ≫
          HomologicalComplex.homologyMap (singularCoefficientChange (algebraMap ℚ ℂ) T).1.1 n ≫
          HomologicalComplex.homologyMap
            ((R.mapHomologicalComplex (ComplexShape.up ℕ)).map
              (singularCochainULiftIso ℂ T).1.hom) n ≫
          (((DC T).sc n).mapHomologyIso R).hom := by
      simp only [Category.assoc]
      congr 2
      exact hnat.symm
    refine h1.trans ?_
    simp only [← HomologicalComplex.homologyMap_comp_assoc, cUnlift]
  -- Step 1: Simplify `bettiOrientedGysinPushforward` in terms of `complexOrientedGysinPushforwardNat`
  have heX_gysin : ∀ (K : Type) [CommRing K]
      (α : (TopCat.of D).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) m),
      let eD := ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) m).mapIso
        (bettiHcCochainIso K (TopCat.of D))).toLinearEquiv
      let eX := ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) t).mapIso
        (bettiHcCochainIso K (TopCat.of X))).toLinearEquiv
      eX (bettiOrientedGysinPushforward K d x D X oD oX j m t hshift α) =
        complexOrientedGysinPushforwardNat K d x D X oD oX j m t hshift (eD α) := by
    intro K _ α eD eX
    dsimp only [bettiOrientedGysinPushforward]
    change eX (eX.symm _) = _
    rw [eX.apply_symm_apply]
    have hm0 : 0 ≤ (m : ℤ) := by omega
    have ht0 : 0 ≤ (m : ℤ) - ((d : ℤ) - (x : ℤ)) := by omega
    have hcog : complexOrientedGysinPushforward K d x D X oD oX j (m : ℤ) =
        (@eqToHom (ModuleCat K) _ _ _ (dite_eq_left ht0).symm).hom.comp
          ((complexOrientedGysinPushforwardNat K d x D X oD oX j (m : ℤ).toNat
            ((m : ℤ) - ((d : ℤ) - (x : ℤ))).toNat (by omega)).comp
            (@eqToHom (ModuleCat K) _ _ _ (dite_eq_left hm0)).hom) := by
      simp only [complexOrientedGysinPushforward, dite_eq_left hm0, dite_eq_left ht0]
    rw [hcog]
    simp only [LinearMap.comp_apply]
    have hsrc : ∀ (x0 : Cohomology K (TopCat.of D) m),
        (@eqToHom (ModuleCat K) _ _ _ (dite_eq_left hm0)).hom
          ((@eqToHom (ModuleCat K) _ _ _
            (by simp [hm0] : (if _hm : 0 ≤ (m : ℤ) then
              Cohomology K (TopCat.of D) (m : ℤ).toNat else ModuleCat.of K PUnit) =
              Cohomology K (TopCat.of D) m).symm).hom x0) = x0 := by
      intro x0
      rw [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl]
      rfl
    have hteq :
        (if ht : 0 ≤ (m : ℤ) - ((d : ℤ) - (x : ℤ)) then
          Cohomology K (TopCat.of X) ((m : ℤ) - ((d : ℤ) - (x : ℤ))).toNat
        else ModuleCat.of K PUnit) =
          Cohomology K (TopCat.of X) ((m : ℤ) - ((d : ℤ) - (x : ℤ))).toNat :=
      dite_eq_left ht0
    have htgt : ∀ (y : Cohomology K (TopCat.of X) ((m : ℤ) - ((d : ℤ) - (x : ℤ))).toNat),
        (@eqToHom (ModuleCat K) _ _ _ hteq).hom
          ((@eqToHom (ModuleCat K) _ _ _ hteq.symm).hom y) = y := by
      intro y
      rw [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl]
      rfl
    rw [hsrc, htgt]
    have hnat_eq : ∀ (t' : ℕ) (ht' : t' = t) (hsh' : m + x = t' + d),
        (@eqToHom (ModuleCat K) _ _ _
          (congrArg (fun n => Cohomology K (TopCat.of X) n) ht')).hom
          (complexOrientedGysinPushforwardNat K d x D X oD oX j m t' hsh' (eD α)) =
          complexOrientedGysinPushforwardNat K d x D X oD oX j m t hshift (eD α) := by
      intro t' ht' hsh'
      subst ht'
      simp
    exact hnat_eq ((m : ℤ) - ((d : ℤ) - (x : ℤ))).toNat (by omega) (by omega)
  -- Step 2: Cochain coefficient change on HC `SingularCochainComplex`
  let hcCochainChange (T : TopCat.{0}) :
      SingularCochainComplex ℚ T ⟶
        (R.mapHomologicalComplex (ComplexShape.up ℕ)).obj (SingularCochainComplex ℂ T) :=
    (bettiHcCochainIso ℚ T).inv ≫ cUnlift T ≫
      (R.mapHomologicalComplex (ComplexShape.up ℕ)).map (bettiHcCochainIso ℂ T).hom
  let hcCoeffCohom (T : TopCat.{0}) (n : ℕ) :
      Cohomology ℚ T n ⟶ R.obj (Cohomology ℂ T n) :=
    HomologicalComplex.homologyMap (hcCochainChange T) n ≫
      (((SingularCochainComplex ℂ T).sc n).mapHomologyIso R).hom
  have hcCochainChange_val :
      ∀ (T : TopCat.{0}) (n : ℕ) (φ : Module.Dual ℚ ((SingularChainComplex ℚ T).X n))
        (σ : (TopCat.toSSet.obj T) _⦋n⦌),
        let ψ : Module.Dual ℂ ((SingularChainComplex ℂ T).X n) := ((hcCochainChange T).f n).hom φ
        ψ (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℂ ℂ) σ).hom 1) =
          algebraMap ℚ ℂ
            (φ (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℚ ℚ) σ).hom 1)) := by
    intro T n φ σ
    have h := hcUnlift_val T n (((bettiHcCochainIso ℚ T).inv.f n).hom φ) σ
    exact h
  have he_coeff : ∀ (T : TopCat.{0}) (n : ℕ) (u : H[ℚ,T,n]),
      let eQ := ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
        (bettiHcCochainIso ℚ T)).toLinearEquiv
      let eC := ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
        (bettiHcCochainIso ℂ T)).toLinearEquiv
      eC (coeff T n u) = (hcCoeffCohom T n).hom (eQ u) := by
    intro T n u eQ eC
    have hnat := ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).map
        (bettiHcCochainIso ℂ T).hom) R
    have hcomp :
        ((unlift ℚ T n).inv ≫
          (rationalToComplexBettiCoefficients T).1.2.1 n ≫
          R.map (unlift ℂ T n).hom) ≫
          R.map (HomologicalComplex.homologyMap (bettiHcCochainIso ℂ T).hom n) =
        HomologicalComplex.homologyMap (bettiHcCochainIso ℚ T).hom n ≫
          hcCoeffCohom T n := by
      rw [hcoeff_hom T n, Category.assoc]
      dsimp only [hcCoeffCohom, hcCochainChange]
      simp only [HomologicalComplex.homologyMap_comp, Category.assoc]
      have hcancel :
          HomologicalComplex.homologyMap (bettiHcCochainIso ℚ T).hom n ≫
            HomologicalComplex.homologyMap (bettiHcCochainIso ℚ T).inv n = 𝟙 _ := by
        rw [← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id, HomologicalComplex.homologyMap_id]
      rw [← Category.assoc (HomologicalComplex.homologyMap (bettiHcCochainIso ℚ T).hom n),
        hcancel, Category.id_comp]
      congr 1
      exact hnat.symm
    exact ConcreteCategory.congr_hom hcomp u
  -- Step 3: Chain coefficient change `ℚ → ℂ` on HC `SingularChainComplex`
  let qToC : ModuleCat.of ℚ ℚ ⟶ R.obj (ModuleCat.of ℂ ℂ) :=
    ConcreteCategory.ofHom
      { toFun := algebraMap ℚ ℂ
        map_add' := map_add (algebraMap ℚ ℂ)
        map_smul' := fun r s => by
          change algebraMap ℚ ℂ (r * s) = algebraMap ℚ ℂ r * algebraMap ℚ ℂ s
          exact map_mul (algebraMap ℚ ℂ) r s }
  let hcChainChange (T : TopCat.{0}) :
      SingularChainComplex ℚ T ⟶
        (R.mapHomologicalComplex (ComplexShape.down ℕ)).obj (SingularChainComplex ℂ T) :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map qToC).app (TopCat.toSSet.obj T) ≫
      (SSet.chainComplexFunctorObjCompMapIso R (ModuleCat.of ℂ ℂ)).inv.app (TopCat.toSSet.obj T)
  have hcChainChange_simplex :
      ∀ (T : TopCat.{0}) (n : ℕ) (σ : (TopCat.toSSet.obj T) _⦋n⦌) (r : ℚ),
        ((hcChainChange T).f n).hom
            (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℚ ℚ) σ).hom r) =
          ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℂ ℂ) σ).hom
            (algebraMap ℚ ℂ r) := by
    intro T n σ r
    let S := TopCat.toSSet.obj T
    have h1 := SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f
      S R (R := ModuleCat.of ℂ ℂ) σ
    have h1' : S.ιChainComplex (R := R.obj (ModuleCat.of ℂ ℂ)) σ ≫
        ((SSet.chainComplexFunctorObjCompMapIso R (ModuleCat.of ℂ ℂ)).inv.app S).f n =
        R.map (S.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ) := by
      calc _ = (R.map (S.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ) ≫
              ((SSet.chainComplexFunctorObjCompMapIso R (ModuleCat.of ℂ ℂ)).hom.app S).f n) ≫
              ((SSet.chainComplexFunctorObjCompMapIso R (ModuleCat.of ℂ ℂ)).inv.app S).f n := by
            rw [h1]
        _ = _ := by
            rw [Category.assoc, ← HomologicalComplex.comp_f, Iso.hom_inv_id_app]
            simp
    have h2 : S.ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫
        (((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map qToC).app S).f n =
        qToC ≫ S.ιChainComplex (R := R.obj (ModuleCat.of ℂ ℂ)) σ := by
      simp [SSet.chainComplexFunctor, SSet.ιChainComplex]
    have h3 : S.ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫ (hcChainChange T).f n =
        qToC ≫ R.map (S.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ) := by
      change S.ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫
          ((((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map qToC).app S).f n ≫
            ((SSet.chainComplexFunctorObjCompMapIso R (ModuleCat.of ℂ ℂ)).inv.app S).f n) = _
      rw [← Category.assoc, h2, Category.assoc, h1']
    exact (ModuleCat.comp_apply (S.ιChainComplex (R := ModuleCat.of ℚ ℚ) σ)
      ((hcChainChange T).f n) r).symm.trans
      ((ConcreteCategory.congr_hom h3 r).trans
        (ModuleCat.comp_apply qToC (R.map (S.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ)) r))
  let hcCoeffHom (T : TopCat.{0}) (n : ℕ) :
      Homology ℚ T n ⟶ R.obj (Homology ℂ T n) :=
    HomologicalComplex.homologyMap (hcChainChange T) n ≫
      (((SingularChainComplex ℂ T).sc n).mapHomologyIso R).hom
  have hcCoeffHom_naturality :
      ∀ {T₁ T₂ : TopCat.{0}} (f : T₁ ⟶ T₂) (n : ℕ) (c : Homology ℚ T₁ n),
        (hcCoeffHom T₂ n).hom (homologyMap ℚ n f c) =
          homologyMap ℂ n f ((hcCoeffHom T₁ n).hom c) := by
    intro T₁ T₂ f n c
    have hch :
        singularChainComplexMap ℚ f ≫ hcChainChange T₂ =
          hcChainChange T₁ ≫
            (R.mapHomologicalComplex (ComplexShape.down ℕ)).map (singularChainComplexMap ℂ f) := by
      have e1 := ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map qToC).naturality
        (TopCat.toSSet.map f)
      have e2 := (SSet.chainComplexFunctorObjCompMapIso R (ModuleCat.of ℂ ℂ)).inv.naturality
        (TopCat.toSSet.map f)
      dsimp only [hcChainChange, singularChainComplexMap]
      erw [← Category.assoc, e1, Category.assoc, e2]
      rfl
    have hnat := ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℂ) (ComplexShape.down ℕ) n).map
        (singularChainComplexMap ℂ f)) R
    have hhom :
        HomologicalComplex.homologyMap (singularChainComplexMap ℚ f) n ≫
            (HomologicalComplex.homologyMap (hcChainChange T₂) n ≫
              (((SingularChainComplex ℂ T₂).sc n).mapHomologyIso R).hom) =
          (HomologicalComplex.homologyMap (hcChainChange T₁) n ≫
              (((SingularChainComplex ℂ T₁).sc n).mapHomologyIso R).hom) ≫
            R.map (HomologicalComplex.homologyMap (singularChainComplexMap ℂ f) n) := by
      rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, hch,
        HomologicalComplex.homologyMap_comp, Category.assoc, Category.assoc]
      exact whisker_eq _ hnat
    exact ConcreteCategory.congr_hom hhom c
  -- Step 4: `hcCoeffHom` sends `coefficientFundamentalClass ℚ` to `coefficientFundamentalClass ℂ`
  have hpi_map_gen : ∀ {k k' : Type} [CommRing k] [CommRing k'] (ρ : k →+* k')
      (S : ShortComplex (ModuleCat.{0} k')),
      (S.map (ModuleCat.restrictScalars.{0} ρ)).homologyπ ≫
          (S.mapHomologyIso (ModuleCat.restrictScalars.{0} ρ)).hom =
        (S.mapCyclesIso (ModuleCat.restrictScalars.{0} ρ)).hom ≫
          (ModuleCat.restrictScalars.{0} ρ).map S.homologyπ := by
    intro k k' _ _ ρ S
    let F := ModuleCat.restrictScalars.{0} ρ
    let h := S.leftHomologyData
    exact (congrArg ((S.map F).homologyπ ≫ ·)
        (congrArg Iso.hom (ShortComplex.LeftHomologyData.mapHomologyIso_eq h F))).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ F.map h.homologyIso.inv) (h.map F).homologyπ_comp_homologyIso_hom).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg ((h.map F).cyclesIso.hom ≫ ·) ((F.map_comp _ _).symm.trans
        ((congrArg F.map h.π_comp_homologyIso_inv).trans (F.map_comp _ _)))).trans <|
      (Category.assoc _ _ _).symm.trans <|
      congrArg (· ≫ F.map S.homologyπ)
        (congrArg Iso.hom (ShortComplex.LeftHomologyData.mapCyclesIso_eq h F)).symm
  have hcCoeffHom_gen :
      ∀ (T : TopCat.{0}) (n : ℕ) (z : Homology ℤ T n),
        (hcCoeffHom T n).hom
            ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T n z) =
          (generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 T n z := by
    intro T n z
    have hsurj : Function.Surjective ((SingularChainComplex ℤ T).homologyπ n) :=
      (ModuleCat.epi_iff_surjective ((SingularChainComplex ℤ T).homologyπ n)).1 inferInstance
    obtain ⟨z', rfl⟩ := hsurj z
    let FQ := ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)
    let FC := ModuleCat.restrictScalars.{0} (Int.castRingHom ℂ)
    let cZQ : SingularChainComplex ℤ T ⟶
        (FQ.mapHomologicalComplex (ComplexShape.down ℕ)).obj (SingularChainComplex ℚ T) :=
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.1 T
    let cZC : SingularChainComplex ℤ T ⟶
        (FC.mapHomologicalComplex (ComplexShape.down ℕ)).obj (SingularChainComplex ℂ T) :=
      (generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.1 T
    have hZQ_eq :
        (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T n
            (((SingularChainComplex ℤ T).homologyπ n).hom z') =
          (((SingularChainComplex ℚ T).homologyπ n).hom
            (((HomologicalComplex.cyclesMap cZQ n ≫
              (((SingularChainComplex ℚ T).sc n).mapCyclesIso FQ).hom)).hom z')) := by
      rw [(generalChainCoefficientChange.2.1 (Int.castRingHom ℚ)).2.2.2.2.2.2.2.2.2.2.1 T n]
      simp only [Iso.symm_inv,
        CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app]
      have hcomp :
          (SingularChainComplex ℤ T).homologyπ n ≫
              HomologicalComplex.homologyMap cZQ n ≫
              (((SingularChainComplex ℚ T).sc n).mapHomologyIso FQ).hom =
            (HomologicalComplex.cyclesMap cZQ n ≫
              (((SingularChainComplex ℚ T).sc n).mapCyclesIso FQ).hom) ≫
              FQ.map ((SingularChainComplex ℚ T).homologyπ n) := by
        rw [HomologicalComplex.homologyπ_naturality_assoc]
        erw [hpi_map_gen (Int.castRingHom ℚ) ((SingularChainComplex ℚ T).sc n)]
        rw [Category.assoc]
        rfl
      exact ConcreteCategory.congr_hom hcomp z'
    have hZC_eq :
        (generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 T n
            (((SingularChainComplex ℤ T).homologyπ n).hom z') =
          (((SingularChainComplex ℂ T).homologyπ n).hom
            (((HomologicalComplex.cyclesMap cZC n ≫
              (((SingularChainComplex ℂ T).sc n).mapCyclesIso FC).hom)).hom z')) := by
      rw [(generalChainCoefficientChange.2.1 (Int.castRingHom ℂ)).2.2.2.2.2.2.2.2.2.2.1 T n]
      simp only [Iso.symm_inv,
        CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app]
      have hcomp :
          (SingularChainComplex ℤ T).homologyπ n ≫
              HomologicalComplex.homologyMap cZC n ≫
              (((SingularChainComplex ℂ T).sc n).mapHomologyIso FC).hom =
            (HomologicalComplex.cyclesMap cZC n ≫
              (((SingularChainComplex ℂ T).sc n).mapCyclesIso FC).hom) ≫
              FC.map ((SingularChainComplex ℂ T).homologyπ n) := by
        rw [HomologicalComplex.homologyπ_naturality_assoc]
        erw [hpi_map_gen (Int.castRingHom ℂ) ((SingularChainComplex ℂ T).sc n)]
        rw [Category.assoc]
        rfl
      exact ConcreteCategory.congr_hom hcomp z'
    have hQC_eq :
        ∀ (w : (SingularChainComplex ℚ T).cycles n),
          (hcCoeffHom T n).hom (((SingularChainComplex ℚ T).homologyπ n).hom w) =
            ((SingularChainComplex ℂ T).homologyπ n).hom
              (((HomologicalComplex.cyclesMap (hcChainChange T) n ≫
                (((SingularChainComplex ℂ T).sc n).mapCyclesIso R).hom)).hom w) := by
      intro w
      have hcomp :
          (SingularChainComplex ℚ T).homologyπ n ≫
              (HomologicalComplex.homologyMap (hcChainChange T) n ≫
                (((SingularChainComplex ℂ T).sc n).mapHomologyIso R).hom) =
            (HomologicalComplex.cyclesMap (hcChainChange T) n ≫
              (((SingularChainComplex ℂ T).sc n).mapCyclesIso R).hom) ≫
              R.map ((SingularChainComplex ℂ T).homologyπ n) := by
        rw [HomologicalComplex.homologyπ_naturality_assoc]
        erw [hpi_map_gen (algebraMap ℚ ℂ) ((SingularChainComplex ℂ T).sc n)]
        rw [Category.assoc]
        rfl
      exact ConcreteCategory.congr_hom hcomp w
    let wQ : (SingularChainComplex ℚ T).cycles n :=
      ((HomologicalComplex.cyclesMap cZQ n ≫
        (((SingularChainComplex ℚ T).sc n).mapCyclesIso FQ).hom)).hom z'
    rw [hZQ_eq, hZC_eq]
    change (hcCoeffHom T n).hom (((SingularChainComplex ℚ T).homologyπ n).hom wQ) = _
    rw [hQC_eq wQ]
    congr 1
    apply HomologicalComplex.moduleCat_iCycles_injective (SingularChainComplex ℂ T) n
    have hi_QC : ∀ (w : (SingularChainComplex ℚ T).cycles n),
        ((SingularChainComplex ℂ T).iCycles n).hom
            (((HomologicalComplex.cyclesMap (hcChainChange T) n ≫
              (((SingularChainComplex ℂ T).sc n).mapCyclesIso R).hom)).hom w) =
          ((hcChainChange T).f n).hom (((SingularChainComplex ℚ T).iCycles n).hom w) := by
      intro w
      have hcomp :
          (HomologicalComplex.cyclesMap (hcChainChange T) n ≫
              (((SingularChainComplex ℂ T).sc n).mapCyclesIso R).hom) ≫
            R.map ((SingularChainComplex ℂ T).iCycles n) =
          (SingularChainComplex ℚ T).iCycles n ≫ (hcChainChange T).f n := by
        dsimp only [HomologicalComplex.iCycles]
        rw [Category.assoc, ShortComplex.mapCyclesIso_hom_iCycles]
        exact HomologicalComplex.cyclesMap_i (hcChainChange T) n
      exact ConcreteCategory.congr_hom hcomp w
    have hi_ZQ :
        ((SingularChainComplex ℚ T).iCycles n).hom
            (((HomologicalComplex.cyclesMap cZQ n ≫
              (((SingularChainComplex ℚ T).sc n).mapCyclesIso FQ).hom)).hom z') =
          (cZQ.f n).hom (((SingularChainComplex ℤ T).iCycles n).hom z') := by
      have hcomp :
          (HomologicalComplex.cyclesMap cZQ n ≫
              (((SingularChainComplex ℚ T).sc n).mapCyclesIso FQ).hom) ≫
            FQ.map ((SingularChainComplex ℚ T).iCycles n) =
          (SingularChainComplex ℤ T).iCycles n ≫ cZQ.f n := by
        dsimp only [HomologicalComplex.iCycles]
        rw [Category.assoc, ShortComplex.mapCyclesIso_hom_iCycles]
        exact HomologicalComplex.cyclesMap_i cZQ n
      exact ConcreteCategory.congr_hom hcomp z'
    have hi_ZC :
        ((SingularChainComplex ℂ T).iCycles n).hom
            (((HomologicalComplex.cyclesMap cZC n ≫
              (((SingularChainComplex ℂ T).sc n).mapCyclesIso FC).hom)).hom z') =
          (cZC.f n).hom (((SingularChainComplex ℤ T).iCycles n).hom z') := by
      have hcomp :
          (HomologicalComplex.cyclesMap cZC n ≫
              (((SingularChainComplex ℂ T).sc n).mapCyclesIso FC).hom) ≫
            FC.map ((SingularChainComplex ℂ T).iCycles n) =
          (SingularChainComplex ℤ T).iCycles n ≫ cZC.f n := by
        dsimp only [HomologicalComplex.iCycles]
        rw [Category.assoc, ShortComplex.mapCyclesIso_hom_iCycles]
        exact HomologicalComplex.cyclesMap_i cZC n
      exact ConcreteCategory.congr_hom hcomp z'
    rw [hi_QC, hi_ZQ, hi_ZC]
    -- Now check equality of the two ℤ-linear maps on `(SingularChainComplex ℤ T).X n`
    let f1 : (SingularChainComplex ℤ T).X n ⟶ FC.obj ((SingularChainComplex ℂ T).X n) :=
      ConcreteCategory.ofHom
        { toFun := fun u => ((hcChainChange T).f n).hom ((cZQ.f n).hom u)
          map_add' := fun u v => by
            let u' : (SingularChainComplex ℚ T).X n := (cZQ.f n).hom u
            let v' : (SingularChainComplex ℚ T).X n := (cZQ.f n).hom v
            have h1 : (cZQ.f n).hom (u + v) = u' + v' := map_add (cZQ.f n).hom u v
            change ((hcChainChange T).f n).hom ((cZQ.f n).hom (u + v)) =
              ((hcChainChange T).f n).hom u' + ((hcChainChange T).f n).hom v'
            rw [h1]
            exact map_add ((hcChainChange T).f n).hom u' v'
          map_smul' := fun k u => by
            let u' : (SingularChainComplex ℚ T).X n := (cZQ.f n).hom u
            let w : (SingularChainComplex ℂ T).X n := ((hcChainChange T).f n).hom u'
            have h1 := (cZQ.f n).hom.map_smul k u
            have h2 := ((hcChainChange T).f n).hom.map_smul (k : ℚ) u'
            refine (congrArg ((hcChainChange T).f n).hom h1).trans (h2.trans ?_)
            change (algebraMap ℚ ℂ (k : ℚ)) • w = (k : ℂ) • w
            rw [map_intCast] }
    have hf1 : f1 = cZC.f n := by
      refine ((TopCat.toSSet.obj T).isColimitChainComplexXCofan (ModuleCat.of ℤ ℤ) n).hom_ext
        fun ⟨σ⟩ => ?_
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro k
      change ((hcChainChange T).f n).hom
          ((cZQ.f n).hom (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom k)) =
        (cZC.f n).hom (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom k)
      rw [(generalChainCoefficientChange.2.1 (Int.castRingHom ℚ)).2.2.2.1 T n σ k,
        (generalChainCoefficientChange.2.1 (Int.castRingHom ℂ)).2.2.2.1 T n σ k,
        hcChainChange_simplex T n σ]
      simp only [Int.coe_castRingHom, map_intCast]
      rfl
    exact ConcreteCategory.congr_hom hf1 (((SingularChainComplex ℤ T).iCycles n).hom z')
  have hcCoeffHom_fund :
      ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (Fin n → ℝ) M] [CompactSpace M]
        (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n),
        (hcCoeffHom (TopCat.of M) n).hom (coefficientFundamentalClass ℚ n M o) =
          coefficientFundamentalClass ℂ n M o := by
    intro n M _ _ _ _ o
    simp only [coefficientFundamentalClass_value]
    exact hcCoeffHom_gen (TopCat.of M) n _
  -- Step 5: Cap product compatibility
  have hcCoeff_cap :
      ∀ (T : TopCat.{0}) (p q : ℕ) (α : Cohomology ℚ T p) (z : Homology ℚ T (p + q)),
        (hcCoeffHom T q).hom (standardCapCohomologyLinear ℚ T p q α z) =
          standardCapCohomologyLinear ℂ T p q ((hcCoeffCohom T p).hom α)
            ((hcCoeffHom T (p + q)).hom z) := by
    intro T p q α z
    let TQ := ((SingularChainComplex ℚ T).sc p).linearDual
    let TC := ((SingularChainComplex ℂ T).sc p).linearDual
    let scQ := HomologicalComplex.linearDualCochainComplexScIso (SingularChainComplex ℚ T) p
    let scC := HomologicalComplex.linearDualCochainComplexScIso (SingularChainComplex ℂ T) p
    let scMap : TQ ⟶ TC.map R :=
      scQ.inv ≫
        (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) p).map
          (hcCochainChange T) ≫
        R.mapShortComplex.map scC.hom
    have hscMap_τ₂ : scMap.τ₂ = (hcCochainChange T).f p := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro φ
      rfl
    let βQ : CochainCohomology ℚ T p := (cochainCohomologyEquiv ℚ T p).symm α
    obtain ⟨φQ, hφQ⟩ := TQ.moduleCatHomologyClass_surjective βQ
    let φQ_cyc : TQ.cycles := TQ.moduleCatCyclesIso.inv.hom φQ
    have hφQ_pi : TQ.homologyπ.hom φQ_cyc = βQ := by
      have h2 : TQ.moduleCatCyclesIso.inv ≫ TQ.homologyπ =
          TQ.moduleCatLeftHomologyData.π ≫ TQ.moduleCatHomologyIso.inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact TQ.moduleCatLeftHomologyData.homologyπ_comp_homologyIso_hom
      exact (ConcreteCategory.congr_hom h2 φQ).trans hφQ
    have hφQ_i : TQ.iCycles.hom φQ_cyc = φQ.1 :=
      ConcreteCategory.congr_hom TQ.moduleCatLeftHomologyData.cyclesIso_inv_comp_iCycles φQ
    let φC_val : TC.X₂ := ((hcCochainChange T).f p).hom φQ.1
    have hφC_mem : φC_val ∈ LinearMap.ker TC.g.hom := by
      rw [LinearMap.mem_ker]
      have hcomm := ConcreteCategory.congr_hom scMap.comm₂₃ φQ.1
      rw [hscMap_τ₂] at hcomm
      have hzero : TQ.g.hom φQ.1 = 0 := φQ.2
      change TC.g.hom φC_val = scMap.τ₃.hom (TQ.g.hom φQ.1) at hcomm
      rw [hcomm, hzero, map_zero]
      rfl
    let φC : LinearMap.ker TC.g.hom := ⟨φC_val, hφC_mem⟩
    let φC_cyc : TC.cycles := TC.moduleCatCyclesIso.inv.hom φC
    have hφC_i : TC.iCycles.hom φC_cyc = φC.1 :=
      ConcreteCategory.congr_hom TC.moduleCatLeftHomologyData.cyclesIso_inv_comp_iCycles φC
    have hφC_pi : TC.homologyπ.hom φC_cyc = TC.moduleCatHomologyClass φC := by
      have h2 : TC.moduleCatCyclesIso.inv ≫ TC.homologyπ =
          TC.moduleCatLeftHomologyData.π ≫ TC.moduleCatHomologyIso.inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact TC.moduleCatLeftHomologyData.homologyπ_comp_homologyIso_hom
      exact ConcreteCategory.congr_hom h2 φC
    have hβC :
        (cochainCohomologyEquiv ℂ T p).symm ((hcCoeffCohom T p).hom α) =
          TC.moduleCatHomologyClass φC := by
      have hsc_hom :
          ShortComplex.homologyMap scQ.inv ≫
              hcCoeffCohom T p ≫
              R.map (ShortComplex.homologyMap scC.hom) =
            ShortComplex.homologyMap scMap ≫ (TC.mapHomologyIso R).hom := by
        dsimp only [hcCoeffCohom, scMap]
        rw [ShortComplex.homologyMap_comp, ShortComplex.homologyMap_comp, Category.assoc,
          Category.assoc]
        congr 1
        rw [Category.assoc]
        congr 1
        exact (ShortComplex.mapHomologyIso_hom_naturality scC.hom R).symm
      have h1 :
          (cochainCohomologyEquiv ℂ T p).symm ((hcCoeffCohom T p).hom α) =
            (ShortComplex.homologyMap scMap ≫ (TC.mapHomologyIso R).hom).hom βQ := by
        have hstep := ConcreteCategory.congr_hom hsc_hom βQ
        have hQinv : (ShortComplex.homologyMap scQ.inv).hom βQ = α := by
          change (cochainCohomologyEquiv ℚ T p) ((cochainCohomologyEquiv ℚ T p).symm α) = α
          exact (cochainCohomologyEquiv ℚ T p).apply_symm_apply α
        change (ShortComplex.homologyMap scC.hom).hom
            ((hcCoeffCohom T p).hom ((ShortComplex.homologyMap scQ.inv).hom βQ)) = _ at hstep
        rw [hQinv] at hstep
        exact hstep
      rw [h1, ← hφQ_pi]
      have hpi :
          TQ.homologyπ ≫ ShortComplex.homologyMap scMap ≫ (TC.mapHomologyIso R).hom =
            (ShortComplex.cyclesMap scMap ≫ (TC.mapCyclesIso R).hom) ≫ R.map TC.homologyπ := by
        rw [ShortComplex.homologyπ_naturality_assoc, hpi_map_gen (algebraMap ℚ ℂ) TC, Category.assoc]
      have hpi_app := ConcreteCategory.congr_hom hpi φQ_cyc
      change (ShortComplex.homologyMap scMap ≫ (TC.mapHomologyIso R).hom).hom (TQ.homologyπ.hom φQ_cyc) =
        TC.homologyπ.hom (((ShortComplex.cyclesMap scMap ≫ (TC.mapCyclesIso R).hom)).hom φQ_cyc) at hpi_app
      rw [hpi_app, ← hφC_pi]
      congr 1
      apply (ModuleCat.mono_iff_injective TC.iCycles).1 inferInstance
      have hi :
          (ShortComplex.cyclesMap scMap ≫ (TC.mapCyclesIso R).hom) ≫ R.map TC.iCycles =
            TQ.iCycles ≫ scMap.τ₂ := by
        rw [Category.assoc, ShortComplex.mapCyclesIso_hom_iCycles, ShortComplex.cyclesMap_i]
      have hi_app := ConcreteCategory.congr_hom hi φQ_cyc
      rw [hscMap_τ₂] at hi_app
      change TC.iCycles.hom _ = ((hcCochainChange T).f p).hom (TQ.iCycles.hom φQ_cyc) at hi_app
      exact hi_app.trans (by rw [hφQ_i, hφC_i])
    let φQ_coc := AlgebraicTopology.Simplicial.cohomologyCycleToCocycle ℚ p φQ
    let φC_coc := AlgebraicTopology.Simplicial.cohomologyCycleToCocycle ℂ p φC
    have hcapQ :
        standardCapCohomologyLinear ℚ T p q α =
          (ShortComplex.homologyMap
            (AlgebraicTopology.Simplicial.capShortComplexHom ℚ p q φQ_coc.1 φQ_coc.2)).hom := by
      change AlgebraicTopology.Simplicial.capCohomologyLinear ℚ p q βQ = _
      rw [← hφQ]
      exact AlgebraicTopology.Simplicial.capCohomologyLinear_on_cycle ℚ p q φQ
    have hcapC :
        standardCapCohomologyLinear ℂ T p q ((hcCoeffCohom T p).hom α) =
          (ShortComplex.homologyMap
            (AlgebraicTopology.Simplicial.capShortComplexHom ℂ p q φC_coc.1 φC_coc.2)).hom := by
      change AlgebraicTopology.Simplicial.capCohomologyLinear ℂ p q
        ((cochainCohomologyEquiv ℂ T p).symm ((hcCoeffCohom T p).hom α)) = _
      rw [hβC]
      exact AlgebraicTopology.Simplicial.capCohomologyLinear_on_cycle ℂ p q φC
    rw [hcapQ, hcapC]
    let capQ := AlgebraicTopology.Simplicial.capShortComplexHom ℚ p q φQ_coc.1 φQ_coc.2
    let capC := AlgebraicTopology.Simplicial.capShortComplexHom ℂ p q φC_coc.1 φC_coc.2
    have hτ₂ :
        (capQ ≫ (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℚ)
            (ComplexShape.down ℕ) q).map (hcChainChange T)).τ₂ =
          ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℚ)
            (ComplexShape.down ℕ) (p + q)).map (hcChainChange T) ≫
            R.mapShortComplex.map capC).τ₂ := by
      have hcapQ_τ₂ : capQ.τ₂ = AlgebraicTopology.Simplicial.capHom ℚ p q φQ_coc.1 :=
        AlgebraicTopology.Simplicial.capShortComplexHom_τ₂ ℚ p q φQ_coc.1 φQ_coc.2
      have hcapC_τ₂ : capC.τ₂ = AlgebraicTopology.Simplicial.capHom ℂ p q φC_coc.1 :=
        AlgebraicTopology.Simplicial.capShortComplexHom_τ₂ ℂ p q φC_coc.1 φC_coc.2
      have hmid :
          AlgebraicTopology.Simplicial.capHom ℚ p q φQ_coc.1 ≫ (hcChainChange T).f q =
            (hcChainChange T).f (p + q) ≫
              R.map (AlgebraicTopology.Simplicial.capHom ℂ p q φC_coc.1) := by
        refine ((TopCat.toSSet.obj T).isColimitChainComplexXCofan
          (ModuleCat.of ℚ ℚ) (p + q)).hom_ext fun ⟨σ⟩ => ?_
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        let r' : ℚ := r
        change ((hcChainChange T).f q).hom
            ((AlgebraicTopology.Simplicial.capHom ℚ p q φQ_coc.1).hom
              (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℚ ℚ) σ).hom r')) =
          (AlgebraicTopology.Simplicial.capHom ℂ p q φC_coc.1).hom
            (((hcChainChange T).f (p + q)).hom
              (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℚ ℚ) σ).hom r'))
        rw [hcChainChange_simplex T (p + q) σ r']
        have hL := ConcreteCategory.congr_hom
          (AlgebraicTopology.Simplicial.iota_capHom ℚ p q φQ_coc.1 σ) r'
        have hR := ConcreteCategory.congr_hom
          (AlgebraicTopology.Simplicial.iota_capHom ℂ p q φC_coc.1 σ) (algebraMap ℚ ℂ r')
        change ((hcChainChange T).f q).hom
            (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫
              AlgebraicTopology.Simplicial.capHom ℚ p q φQ_coc.1).hom r') =
          (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℂ ℂ) σ ≫
            AlgebraicTopology.Simplicial.capHom ℂ p q φC_coc.1).hom (algebraMap ℚ ℂ r'))
        rw [hL, hR]
        change ((hcChainChange T).f q).hom
            (r' • (φQ_coc.1 (AlgebraicTopology.Simplicial.chainOfSimplex ℚ
              (AlgebraicTopology.Simplicial.frontFace (TopCat.toSSet.obj T) σ)) •
              AlgebraicTopology.Simplicial.chainOfSimplex ℚ
                (AlgebraicTopology.Simplicial.backFace (TopCat.toSSet.obj T) σ))) =
          (algebraMap ℚ ℂ r') • (φC_coc.1 (AlgebraicTopology.Simplicial.chainOfSimplex ℂ
              (AlgebraicTopology.Simplicial.frontFace (TopCat.toSSet.obj T) σ)) •
              AlgebraicTopology.Simplicial.chainOfSimplex ℂ
                (AlgebraicTopology.Simplicial.backFace (TopCat.toSSet.obj T) σ))
        dsimp only [AlgebraicTopology.Simplicial.chainOfSimplex]
        rw [smul_smul, ← map_smul, smul_eq_mul, mul_one,
          hcChainChange_simplex T q _ _, map_mul,
          smul_smul, ← map_smul, smul_eq_mul, mul_one]
        congr 2
        exact (hcCochainChange_val T p φQ.1 _).symm
      exact (congrArg (· ≫ (hcChainChange T).f q) hcapQ_τ₂).trans
        (hmid.trans (congrArg (fun m => (hcChainChange T).f (p + q) ≫ R.map m) hcapC_τ₂.symm))
    have hsc_eq :
        ShortComplex.homologyMap capQ ≫
            ShortComplex.homologyMap
              ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℚ)
                (ComplexShape.down ℕ) q).map (hcChainChange T)) =
          ShortComplex.homologyMap
              ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℚ)
                (ComplexShape.down ℕ) (p + q)).map (hcChainChange T)) ≫
            ShortComplex.homologyMap (R.mapShortComplex.map capC) := by
      have h :
          ShortComplex.homologyMap
              (capQ ≫ (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℚ)
                (ComplexShape.down ℕ) q).map (hcChainChange T)) =
            ShortComplex.homologyMap
              ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℚ)
                (ComplexShape.down ℕ) (p + q)).map (hcChainChange T) ≫
                R.mapShortComplex.map capC) := by
        apply AlgebraicTopology.Simplicial.homologyMap_eq_of_τ₂_eq
        exact hτ₂
      exact (ShortComplex.homologyMap_comp _ _).symm.trans
        (h.trans (ShortComplex.homologyMap_comp _ _))
    have hfull :
        ShortComplex.homologyMap capQ ≫
            (ShortComplex.homologyMap
                ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℚ)
                  (ComplexShape.down ℕ) q).map (hcChainChange T)) ≫
              (((SingularChainComplex ℂ T).sc q).mapHomologyIso R).hom) =
          (ShortComplex.homologyMap
                ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℚ)
                  (ComplexShape.down ℕ) (p + q)).map (hcChainChange T)) ≫
              (((SingularChainComplex ℂ T).sc (p + q)).mapHomologyIso R).hom) ≫
            R.map (ShortComplex.homologyMap capC) :=
      (Category.assoc _ _ _).symm.trans <|
        (eq_whisker hsc_eq _).trans <|
          (Category.assoc _ _ _).trans <|
            (whisker_eq _ (ShortComplex.mapHomologyIso_hom_naturality capC R)).trans
              (Category.assoc _ _ _).symm
    exact ConcreteCategory.congr_hom hfull z
  -- Step 6: Conclude Gysin naturality by injectivity of `capFundamentalClass ℂ`
  have hcast_fund : ∀ (n p q : ℕ) (hpq : p + q = n) (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (Fin n → ℝ) M] [CompactSpace M]
      (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n),
      (hcCoeffHom (TopCat.of M) (p + q)).hom
        (cast (congrArg (fun i => (Homology ℚ (TopCat.of M) i : Type)) hpq.symm)
          (coefficientFundamentalClass ℚ n M o)) =
        cast (congrArg (fun i => (Homology ℂ (TopCat.of M) i : Type)) hpq.symm)
          (coefficientFundamentalClass ℂ n M o) := by
    intro n p q hpq M _ _ _ _ o
    subst hpq
    exact hcCoeffHom_fund (p + q) M o
  let eD_Q := ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) m).mapIso
    (bettiHcCochainIso ℚ (TopCat.of D))).toLinearEquiv
  let eD_C := ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) m).mapIso
    (bettiHcCochainIso ℂ (TopCat.of D))).toLinearEquiv
  let eX_Q := ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) t).mapIso
    (bettiHcCochainIso ℚ (TopCat.of X))).toLinearEquiv
  let eX_C := ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) t).mapIso
    (bettiHcCochainIso ℂ (TopCat.of X))).toLinearEquiv
  apply eX_C.injective
  rw [he_coeff (TopCat.of X) t, heX_gysin ℚ a, heX_gysin ℂ (coeff (TopCat.of D) m a),
    he_coeff (TopCat.of D) m a]
  let bD : Cohomology ℂ (TopCat.of D) m := (hcCoeffCohom (TopCat.of D) m).hom (eD_Q a)
  let bX : Cohomology ℂ (TopCat.of X) t :=
    (hcCoeffCohom (TopCat.of X) t).hom
      (complexOrientedGysinPushforwardNat ℚ d x D X oD oX j m t hshift (eD_Q a))
  change bX = complexOrientedGysinPushforwardNat ℂ d x D X oD oX j m t hshift bD
  by_cases hmd : m ≤ d
  · let k := d - m
    have hd : m + k = d := Nat.add_sub_cancel' hmd
    have hx : t + k = x := by dsimp [k]; omega
    apply (capFundamentalClass_bijective ℂ x X oX t k hx).1
    rw [complexOrientedGysinPushforwardNat_cap ℂ d x D X oD oX j m t hshift hmd]
    have hcap_nat_D :
        capFundamentalClass ℂ d D oD m k hd bD =
          (hcCoeffHom (TopCat.of D) k).hom (capFundamentalClass ℚ d D oD m k hd (eD_Q a)) := by
      dsimp only [capFundamentalClass, bD]
      change standardCapCohomologyLinear ℂ (TopCat.of D) m k _ _ =
        (hcCoeffHom (TopCat.of D) k).hom (standardCapCohomologyLinear ℚ (TopCat.of D) m k _ _)
      rw [hcCoeff_cap (TopCat.of D) m k, hcast_fund d m k hd D oD]
    have hcap_nat_X :
        capFundamentalClass ℂ x X oX t k hx bX =
          (hcCoeffHom (TopCat.of X) k).hom
            (capFundamentalClass ℚ x X oX t k hx
              (complexOrientedGysinPushforwardNat ℚ d x D X oD oX j m t hshift (eD_Q a))) := by
      dsimp only [capFundamentalClass, bX]
      change standardCapCohomologyLinear ℂ (TopCat.of X) t k _ _ =
        (hcCoeffHom (TopCat.of X) k).hom (standardCapCohomologyLinear ℚ (TopCat.of X) t k _ _)
      rw [hcCoeff_cap (TopCat.of X) t k, hcast_fund x t k hx X oX]
    rw [hcap_nat_X, complexOrientedGysinPushforwardNat_cap ℚ d x D X oD oX j m t hshift hmd,
      hcCoeffHom_naturality j k, ← hcap_nat_D]
  · dsimp only [bX]
    rw [complexOrientedGysinPushforwardNat, dite_eq_right hmd,
      complexOrientedGysinPushforwardNat, dite_eq_right hmd]
    change (hcCoeffCohom (TopCat.of X) t).hom 0 =
      (0 : Cohomology ℂ (TopCat.of D) m →ₗ[ℂ] Cohomology ℂ (TopCat.of X) t) bD
    rw [map_zero, LinearMap.zero_apply]
    rfl

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicTopology.Singular.Cap.Naturality
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import HodgeAtoms.Nodes.def.relative_homology_tau_ceti_comparison.ulift_int_homology_iso_eq_map_iso
import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.ulift_homology_coefficient_map_comparison

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicTopology.Singular

-- As in `poincareCapIsomorphism`: the monoidal-linear structure the cap product needs is stated
-- for this `ℤ`-linear structure on `ModuleCat ℤ`.
attribute [local instance high] ModuleCat.instLinear

namespace HodgeAtoms

/-- Strong form of `capCoefficientComparison`: besides the additive isomorphisms `A` and `B`
and the cap identity, the construction returns the cochain short-complex isomorphism used to
build `A`, its simplex law, the formula for `A` through that isomorphism, and the formula for
`B` on coefficient-changed integral homology classes. -/
@[blueprint "cap_coefficient_change_concrete"]
theorem capCoefficientComparisonStrong (R : Type) [CommRing R] (X : TopCat.{0}) (p q : ℕ) :
    ∃ (A : Cohomology R X p ≃+
        X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R) p)
      (B : Homology R X q ≃+
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
          (ModuleCat.of ℤ R)).obj X)
      (cochainScIso :
        (ModuleCat.restrictScalars (Int.castRingHom R)).mapShortComplex.obj
            (((SingularChainComplex R X).sc p).linearDual) ≅
          (X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).sc p),
      (∀ (g : (X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).X p)
          (σ : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk p))),
        (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of R R) σ ≫
            ModuleCat.ofHom (cochainScIso.inv.τ₂.hom g)).hom 1) =
          g.hom (((TopCat.toSSet.obj X).ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ).hom 1)) ∧
      (∀ α : Cohomology R X p,
        A α = ((((((SingularChainComplex R X).sc p).linearDual).mapHomologyIso
            (ModuleCat.restrictScalars (Int.castRingHom R))).symm ≪≫
          ShortComplex.homologyMapIso cochainScIso).hom.hom
          ((cochainCohomologyEquiv R X p).symm α))) ∧
      (∀ (α : Cohomology R X p)
        (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (p + q)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X),
        B (standardCapCohomologyLinear R X p q α
            ((generalChainCoefficientChange.1 (Int.castRingHom R)).2.2.2.1 X (p + q)
              ((TauCeti.uliftIntHomologyIso X (p + q)).hom z))) =
          (X.singularCap ℤ (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
            ((ModuleCat.of ℤ R ◁ (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.hom) ≫
              (ρ_ (ModuleCat.of ℤ R)).hom) p q (p + q) rfl (A α)).hom z) ∧
      (∀ y : Homology ℤ X q,
        B ((generalChainCoefficientChange.1 (Int.castRingHom R)).2.2.2.1 X q y) =
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map
            (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ R (1 : R) ∘ₗ
              ULift.moduleEquiv.toLinearMap))).app X).hom
            ((TauCeti.uliftIntHomologyIso X q).inv y)) := by
  let ρ : ℤ →+* R := Int.castRingHom R
  let F : ModuleCat.{0} R ⥤ ModuleCat.{0} ℤ := ModuleCat.restrictScalars ρ
  let S : SSet.{0} := TopCat.toSSet.obj X
  let eR : F.obj (ModuleCat.of R R) ≅ ModuleCat.of ℤ R :=
    { hom := ModuleCat.ofHom (X := F.obj (ModuleCat.of R R)) (Y := ModuleCat.of ℤ R)
        { toFun := id
          map_add' := fun _ _ => rfl
          map_smul' := fun n r => by
            let r' : R := r
            change (n : R) * r' = n • r'
            rw [zsmul_eq_mul] }
      inv := ModuleCat.ofHom (X := ModuleCat.of ℤ R) (Y := F.obj (ModuleCat.of R R))
        { toFun := id
          map_add' := fun _ _ => rfl
          map_smul' := fun n r => by
            let r' : R := r
            change n • r' = (n : R) * r'
            rw [zsmul_eq_mul] }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  let chainIsoR :
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (SingularChainComplex R X) ≅
        S.chainComplex (ModuleCat.of ℤ R) :=
    (SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of R R)).app S ≪≫
      ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso eR).app S
  let Biso (k : ℕ) :
      F.obj (Homology R X k) ≅
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
          (ModuleCat.of ℤ R)).obj X :=
    (((SingularChainComplex R X).sc k).mapHomologyIso F).symm ≪≫
      HomologicalComplex.homologyMapIso chainIsoR k
  let B : Homology R X q ≃+
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
        (ModuleCat.of ℤ R)).obj X :=
    (Biso q).toLinearEquiv.toAddEquiv
  let cChange :
      S.chainComplex (𝟙_ (ModuleCat.{0} ℤ)) ⟶
        (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (SingularChainComplex R X) :=
    (generalChainCoefficientChange.1 ρ).2.1 X
  have hcChange_simplex :
      ∀ (k : ℕ) (σ : S.obj (Opposite.op (SimplexCategory.mk k))) (a : ℤ),
        (cChange.f k).hom ((S.ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ).hom a) =
          (S.ιChainComplex (R := ModuleCat.of R R) σ).hom (ρ a) :=
    fun k σ a => (generalChainCoefficientChange.2.1 ρ).2.2.2.1 X k σ a
  let cochainInv (k : ℕ)
      (g : (X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).X k) :
      (S.chainComplex (ModuleCat.of R R)).X k ⟶ ModuleCat.of R R :=
    (S.isColimitChainComplexXCofan (ModuleCat.of R R) k).desc
      (Limits.Cofan.mk _ fun σ => ModuleCat.ofHom <|
        LinearMap.toSpanSingleton R R <|
          g.hom ((S.ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ).hom (1 : ℤ)))
  have hcochainInv_fac :
      ∀ (k : ℕ)
        (g : (X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).X k)
        (σ : S.obj (Opposite.op (SimplexCategory.mk k))),
        S.ιChainComplex (R := ModuleCat.of R R) σ ≫ cochainInv k g =
          ModuleCat.ofHom (LinearMap.toSpanSingleton R R <|
            g.hom ((S.ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ).hom (1 : ℤ))) :=
    fun k g σ => (S.isColimitChainComplexXCofan (ModuleCat.of R R) k).fac _ (Discrete.mk σ)
  let cochainIsoDegree (k : ℕ) :
      F.obj (ModuleCat.of R (Module.Dual R ((SingularChainComplex R X).X k))) ≅
        (X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).X k :=
    { hom := ModuleCat.ofHom
        (X := F.obj (ModuleCat.of R (Module.Dual R ((SingularChainComplex R X).X k))))
        (Y := (X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).X k)
        { toFun := fun φ => cChange.f k ≫ F.map (ModuleCat.ofHom φ) ≫ eR.hom
          map_add' := fun φ ψ => by
            let φ' : Module.Dual R ((SingularChainComplex R X).X k) := φ
            let ψ' : Module.Dual R ((SingularChainComplex R X).X k) := ψ
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro x
            change (φ' + ψ') ((cChange.f k).hom x) =
              φ' ((cChange.f k).hom x) + ψ' ((cChange.f k).hom x)
            rfl
          map_smul' := fun n φ => by
            let φ' : Module.Dual R ((SingularChainComplex R X).X k) := φ
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro x
            change (n : R) * φ' ((cChange.f k).hom x) = n • φ' ((cChange.f k).hom x)
            rw [zsmul_eq_mul] }
      inv := ModuleCat.ofHom
        (X := (X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).X k)
        (Y := F.obj (ModuleCat.of R (Module.Dual R ((SingularChainComplex R X).X k))))
        { toFun := fun g => (cochainInv k g).hom
          map_add' := fun g₁ g₂ => by
            have h : cochainInv k (g₁ + g₂) = cochainInv k g₁ + cochainInv k g₂ := by
              refine (S.isColimitChainComplexXCofan (ModuleCat.of R R) k).hom_ext fun ⟨σ⟩ => ?_
              change S.ιChainComplex (R := ModuleCat.of R R) σ ≫ cochainInv k (g₁ + g₂) =
                S.ιChainComplex (R := ModuleCat.of R R) σ ≫ (cochainInv k g₁ + cochainInv k g₂)
              rw [Preadditive.comp_add, hcochainInv_fac, hcochainInv_fac, hcochainInv_fac]
              apply ModuleCat.hom_ext
              apply LinearMap.ext
              intro r
              change r * (g₁.hom ((S.ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ).hom 1) +
                  g₂.hom ((S.ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ).hom 1)) =
                r * g₁.hom ((S.ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ).hom 1) +
                r * g₂.hom ((S.ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ).hom 1)
              rw [mul_add]
            exact congrArg ModuleCat.Hom.hom h
          map_smul' := fun n g => by
            have h : cochainInv k (n • g) = (n : R) • cochainInv k g := by
              refine (S.isColimitChainComplexXCofan (ModuleCat.of R R) k).hom_ext fun ⟨σ⟩ => ?_
              change S.ιChainComplex (R := ModuleCat.of R R) σ ≫ cochainInv k (n • g) =
                S.ιChainComplex (R := ModuleCat.of R R) σ ≫ ((n : R) • cochainInv k g)
              rw [Linear.comp_smul, hcochainInv_fac, hcochainInv_fac]
              apply ModuleCat.hom_ext
              apply LinearMap.ext
              intro r
              change r * (n • g.hom ((S.ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ).hom 1)) =
                (n : R) * (r * g.hom ((S.ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ).hom 1))
              rw [zsmul_eq_mul]
              ring
            exact congrArg ModuleCat.Hom.hom h }
      hom_inv_id := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro φ
        let φ' : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X k) := φ
        let g0 : (X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).X k :=
          cChange.f k ≫ F.map (ModuleCat.ofHom (X := (SingularChainComplex R X).X k)
            (Y := ModuleCat.of R R) φ) ≫ eR.hom
        change (cochainInv k g0).hom = φ'
        have h : cochainInv k g0 = ModuleCat.ofHom φ' := by
          refine (S.isColimitChainComplexXCofan (ModuleCat.of R R) k).hom_ext fun ⟨σ⟩ => ?_
          change S.ιChainComplex (R := ModuleCat.of R R) σ ≫ cochainInv k g0 =
            S.ιChainComplex (R := ModuleCat.of R R) σ ≫ ModuleCat.ofHom φ'
          rw [hcochainInv_fac k g0 σ]
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro r
          change r • φ' ((cChange.f k).hom ((S.ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ).hom 1)) =
            φ' ((S.ιChainComplex (R := ModuleCat.of R R) σ).hom r)
          rw [hcChange_simplex k σ 1, map_one, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
        exact congrArg ModuleCat.Hom.hom h
      inv_hom_id := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro g
        change cChange.f k ≫ F.map (ModuleCat.ofHom (cochainInv k g).hom) ≫ eR.hom = g
        refine (S.isColimitChainComplexXCofan (𝟙_ (ModuleCat.{0} ℤ)) k).hom_ext fun ⟨σ⟩ => ?_
        change S.ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ ≫ _ =
          S.ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ ≫ g
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        let a' : ℤ := a
        change (cochainInv k g).hom
            ((cChange.f k).hom ((S.ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ).hom a')) =
          g.hom ((S.ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ).hom a')
        rw [hcChange_simplex k σ a']
        have hfac := ConcreteCategory.congr_hom (hcochainInv_fac k g σ) (ρ a')
        change (cochainInv k g).hom ((S.ιChainComplex (R := ModuleCat.of R R) σ).hom (ρ a')) =
          (ρ a') • g.hom ((S.ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ).hom 1) at hfac
        rw [hfac]
        change (a' : R) * g.hom ((S.ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ)) σ).hom 1) = _
        rw [← zsmul_eq_mul, ← map_zsmul, ← map_zsmul, zsmul_eq_mul, mul_one, Int.cast_id] }
  have hcochainIsoDegree_d :
      ∀ (i j : ℕ),
        F.map (ModuleCat.ofHom ((SingularChainComplex R X).d i j).hom.dualMap) ≫
            (cochainIsoDegree i).hom =
          (cochainIsoDegree j).hom ≫
            (X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).d j i := by
    intro i j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    let φ' : Module.Dual R ((SingularChainComplex R X).X j) := φ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change φ' (((SingularChainComplex R X).d i j).hom ((cChange.f i).hom x)) =
      φ' ((cChange.f j).hom (((S.chainComplex (𝟙_ (ModuleCat.{0} ℤ))).d i j).hom x))
    exact congrArg φ' (ConcreteCategory.congr_hom (cChange.comm i j) x)
  have hprev : (ComplexShape.down ℕ).next p = (ComplexShape.up ℕ).prev p := by
    cases p <;> rfl
  have hnext : (ComplexShape.down ℕ).prev p = (ComplexShape.up ℕ).next p := rfl
  let cochainScIso :
      F.mapShortComplex.obj (((SingularChainComplex R X).sc p).linearDual) ≅
        (X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).sc p :=
    ShortComplex.isoMk
      (cochainIsoDegree ((ComplexShape.down ℕ).next p) ≪≫
        (X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).XIsoOfEq hprev)
      (cochainIsoDegree p)
      (cochainIsoDegree ((ComplexShape.down ℕ).prev p) ≪≫
        (X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).XIsoOfEq hnext)
      (by
        change ((cochainIsoDegree ((ComplexShape.down ℕ).next p)).hom ≫
            ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).XIsoOfEq hprev).hom) ≫
            (X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).d
              ((ComplexShape.up ℕ).prev p) p =
          F.map (ModuleCat.ofHom
              ((SingularChainComplex R X).d p ((ComplexShape.down ℕ).next p)).hom.dualMap) ≫
            (cochainIsoDegree p).hom
        rw [Category.assoc, HomologicalComplex.XIsoOfEq_hom_comp_d]
        exact (hcochainIsoDegree_d p ((ComplexShape.down ℕ).next p)).symm)
      (by
        change (cochainIsoDegree p).hom ≫
            (X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).d p
              ((ComplexShape.up ℕ).next p) =
          F.map (ModuleCat.ofHom
              ((SingularChainComplex R X).d ((ComplexShape.down ℕ).prev p) p).hom.dualMap) ≫
            (cochainIsoDegree ((ComplexShape.down ℕ).prev p)).hom ≫
            ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).XIsoOfEq hnext).hom
        rw [← Category.assoc, hcochainIsoDegree_d ((ComplexShape.down ℕ).prev p) p,
          Category.assoc, HomologicalComplex.d_comp_XIsoOfEq_hom])
  let Aiso :
      F.obj (CochainCohomology R X p) ≅
        X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R) p :=
    ((((SingularChainComplex R X).sc p).linearDual).mapHomologyIso F).symm ≪≫
      ShortComplex.homologyMapIso cochainScIso
  let A : Cohomology R X p ≃+
      X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R) p :=
    (cochainCohomologyEquiv R X p).symm.toAddEquiv.trans Aiso.toLinearEquiv.toAddEquiv
  refine ⟨A, B, cochainScIso, ?_, ?_, ?_, ?_⟩
  · intro g σ
    have hfac := ConcreteCategory.congr_hom (hcochainInv_fac p g σ) (1 : R)
    change (cochainInv p g).hom
        (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of R R) σ).hom 1) = _ at hfac
    rw [show cochainScIso.inv.τ₂.hom g = (cochainInv p g).hom from rfl]
    simpa using hfac
  · intro α
    rfl
  intro α z
  let β : CochainCohomology R X p := (cochainCohomologyEquiv R X p).symm α
  let T := ((SingularChainComplex R X).sc p).linearDual
  obtain ⟨φ, hφ⟩ := T.moduleCatHomologyClass_surjective β
  let φ_cyc : T.cycles := T.moduleCatCyclesIso.inv.hom φ
  have hφ_pi : T.homologyπ.hom φ_cyc = β := by
    have h1 := T.moduleCatLeftHomologyData.homologyπ_comp_homologyIso_hom
    have h2 : T.moduleCatCyclesIso.inv ≫ T.homologyπ =
        T.moduleCatLeftHomologyData.π ≫ T.moduleCatHomologyIso.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact h1
    have h3 := ConcreteCategory.congr_hom h2 φ
    change T.homologyπ.hom φ_cyc = T.moduleCatHomologyClass φ at h3
    exact h3.trans hφ
  have hφ_i : T.iCycles.hom φ_cyc = φ.1 := by
    have h1 := ConcreteCategory.congr_hom T.moduleCatLeftHomologyData.cyclesIso_inv_comp_iCycles φ
    exact h1
  let φ_cocycle := AlgebraicTopology.Simplicial.cohomologyCycleToCocycle R p φ
  let φ_tau : (X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).cycles p :=
    (ShortComplex.cyclesMap cochainScIso.hom).hom ((T.mapCyclesIso F).inv.hom φ_cyc)
  have hpi_map : (T.map F).homologyπ ≫ (T.mapHomologyIso F).hom =
      (T.mapCyclesIso F).hom ≫ F.map T.homologyπ := by
    let h := T.leftHomologyData
    exact (congrArg ((T.map F).homologyπ ≫ ·)
        (congrArg Iso.hom (ShortComplex.LeftHomologyData.mapHomologyIso_eq h F))).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ F.map h.homologyIso.inv) (h.map F).homologyπ_comp_homologyIso_hom).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg ((h.map F).cyclesIso.hom ≫ ·) ((F.map_comp _ _).symm.trans
        ((congrArg F.map h.π_comp_homologyIso_inv).trans (F.map_comp _ _)))).trans <|
      (Category.assoc _ _ _).symm.trans <|
      congrArg (· ≫ F.map T.homologyπ)
        (congrArg Iso.hom (ShortComplex.LeftHomologyData.mapCyclesIso_eq h F)).symm
  have hφ_tau_pi :
      ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).homologyπ p).hom
          φ_tau = A α := by
    have hcomp :
        (T.mapCyclesIso F).inv ≫ ShortComplex.cyclesMap cochainScIso.hom ≫
            ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).sc p).homologyπ =
          F.map T.homologyπ ≫ Aiso.hom := by
      rw [← ShortComplex.homologyπ_naturality cochainScIso.hom, ← Category.assoc]
      have h2 : (T.mapCyclesIso F).inv ≫ (T.map F).homologyπ =
          F.map T.homologyπ ≫ (T.mapHomologyIso F).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact hpi_map
      change ((T.mapCyclesIso F).inv ≫ (T.map F).homologyπ) ≫
          ShortComplex.homologyMap cochainScIso.hom = F.map T.homologyπ ≫ Aiso.hom
      rw [h2, Category.assoc]
      rfl
    have h3 := ConcreteCategory.congr_hom hcomp φ_cyc
    change ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).homologyπ p).hom
        φ_tau = Aiso.hom.hom (T.homologyπ.hom φ_cyc) at h3
    rw [h3, hφ_pi]
    rfl
  have hφ_tau_i :
      ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).iCycles p).hom
          φ_tau = (cochainIsoDegree p).hom.hom φ_cocycle.1 := by
    have hcomp :
        (T.mapCyclesIso F).inv ≫ ShortComplex.cyclesMap cochainScIso.hom ≫
            ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).sc p).iCycles =
          F.map T.iCycles ≫ (cochainIsoDegree p).hom := by
      rw [ShortComplex.cyclesMap_i, ← Category.assoc]
      have h2 : (T.mapCyclesIso F).inv ≫ (T.map F).iCycles = F.map T.iCycles := by
        rw [Iso.inv_comp_eq]
        exact (T.mapCyclesIso_hom_iCycles F).symm
      rw [h2]
      rfl
    have h3 := ConcreteCategory.congr_hom hcomp φ_cyc
    change ((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).iCycles p).hom
        φ_tau = (cochainIsoDegree p).hom.hom (T.iCycles.hom φ_cyc) at h3
    rw [h3, hφ_i]
    rfl
  let capSc : (SingularChainComplex R X).sc (p + q) ⟶ (SingularChainComplex R X).sc q :=
    AlgebraicTopology.Simplicial.capShortComplexHom R p q φ_cocycle.1 φ_cocycle.2
  have hcap_on_α :
      standardCapCohomologyLinear R X p q α = (ShortComplex.homologyMap capSc).hom := by
    change AlgebraicTopology.Simplicial.capCohomologyLinear R p q β = _
    rw [← hφ]
    exact AlgebraicTopology.Simplicial.capCohomologyLinear_on_cycle R p q φ
  let uLiftToZ :
      S.chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟶ S.chainComplex (ModuleCat.of ℤ ℤ) :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.hom).app S
  have hgen_coeff :
      ∀ y : Homology ℤ X (p + q),
        (generalChainCoefficientChange.1 ρ).2.2.2.1 X (p + q) y =
          (((SingularChainComplex R X).sc (p + q)).mapHomologyIso F).hom.hom
            ((HomologicalComplex.homologyMap cChange (p + q)).hom y) := by
    intro y
    have h1 := (generalChainCoefficientChange.2.1 ρ).2.2.2.2.2.2.2.2.2.2.1 X (p + q)
    simp only [Iso.symm_inv,
      CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app] at h1
    rw [h1]
    rfl
  have hlhs_eq :
      B (standardCapCohomologyLinear R X p q α
          ((generalChainCoefficientChange.1 ρ).2.2.2.1 X (p + q)
            ((TauCeti.uliftIntHomologyIso X (p + q)).hom z))) =
        (HomologicalComplex.homologyMap uLiftToZ (p + q) ≫
          HomologicalComplex.homologyMap cChange (p + q) ≫
          ShortComplex.homologyMap (F.mapShortComplex.map capSc) ≫
          HomologicalComplex.homologyMap chainIsoR.hom q).hom z := by
    have hz := hgen_coeff ((TauCeti.uliftIntHomologyIso X (p + q)).hom z)
    rw [hcap_on_α, hz, uliftIntHomologyIso_eq_mapIso]
    have hnat :
        (((SingularChainComplex R X).sc (p + q)).mapHomologyIso F).hom ≫
            F.map (ShortComplex.homologyMap capSc) ≫
            (((SingularChainComplex R X).sc q).mapHomologyIso F).inv =
          ShortComplex.homologyMap (F.mapShortComplex.map capSc) := by
      rw [← Category.assoc, ← ShortComplex.mapHomologyIso_hom_naturality capSc F, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have hfull :
        HomologicalComplex.homologyMap uLiftToZ (p + q) ≫
          HomologicalComplex.homologyMap cChange (p + q) ≫
          (((SingularChainComplex R X).sc (p + q)).mapHomologyIso F).hom ≫
          F.map (ShortComplex.homologyMap capSc) ≫
          (((SingularChainComplex R X).sc q).mapHomologyIso F).inv ≫
          HomologicalComplex.homologyMap chainIsoR.hom q =
        HomologicalComplex.homologyMap uLiftToZ (p + q) ≫
          HomologicalComplex.homologyMap cChange (p + q) ≫
          ShortComplex.homologyMap (F.mapShortComplex.map capSc) ≫
          HomologicalComplex.homologyMap chainIsoR.hom q := by
      congr 2
      rw [← Category.assoc (((SingularChainComplex R X).sc (p + q)).mapHomologyIso F).hom,
        ← Category.assoc _ _ (HomologicalComplex.homologyMap chainIsoR.hom q),
        Category.assoc (((SingularChainComplex R X).sc (p + q)).mapHomologyIso F).hom,
        hnat]
    exact ConcreteCategory.congr_hom hfull z
  rw [hlhs_eq]
  refine ConcreteCategory.congr_hom ?_ z
  rw [← hφ_tau_pi]
  suffices h :
      (S.chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ (p + q) ≫
        HomologicalComplex.homologyMap uLiftToZ (p + q) ≫
        HomologicalComplex.homologyMap cChange (p + q) ≫
        ShortComplex.homologyMap (F.mapShortComplex.map capSc) ≫
        HomologicalComplex.homologyMap chainIsoR.hom q =
      (S.chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ (p + q) ≫
        X.singularCap ℤ (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
          ((ModuleCat.of ℤ R ◁ (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.hom) ≫
            (ρ_ (ModuleCat.of ℤ R)).hom) p q (p + q) rfl
          (((X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R)).homologyπ p).hom
            φ_tau) from
    (cancel_epi ((S.chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ (p + q))).1 h
  rw [TopCat.singularCap_homologyπ]
  have hlhs_pi :
      (S.chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ (p + q) ≫
        HomologicalComplex.homologyMap uLiftToZ (p + q) ≫
        HomologicalComplex.homologyMap cChange (p + q) ≫
        ShortComplex.homologyMap (F.mapShortComplex.map capSc) ≫
        HomologicalComplex.homologyMap chainIsoR.hom q =
      (ShortComplex.cyclesMap
          ((HomologicalComplex.shortComplexFunctor _ _ (p + q)).map uLiftToZ) ≫
        ShortComplex.cyclesMap
          ((HomologicalComplex.shortComplexFunctor _ _ (p + q)).map cChange) ≫
        ShortComplex.cyclesMap (F.mapShortComplex.map capSc) ≫
        ShortComplex.cyclesMap
          ((HomologicalComplex.shortComplexFunctor _ _ q).map chainIsoR.hom)) ≫
        (S.chainComplex (ModuleCat.of ℤ R)).homologyπ q := by
    simp only [HomologicalComplex.homologyMap, HomologicalComplex.homologyπ,
      ShortComplex.homologyπ_naturality_assoc, ShortComplex.homologyπ_naturality, Category.assoc]
  rw [hlhs_pi]
  congr 1
  rw [← cancel_mono ((S.chainComplex (ModuleCat.of ℤ R)).iCycles q)]
  rw [TauCeti.ChainComplex.capCycles_i, hφ_tau_i]
  have hlhs_i :
      (ShortComplex.cyclesMap
          ((HomologicalComplex.shortComplexFunctor _ _ (p + q)).map uLiftToZ) ≫
        ShortComplex.cyclesMap
          ((HomologicalComplex.shortComplexFunctor _ _ (p + q)).map cChange) ≫
        ShortComplex.cyclesMap (F.mapShortComplex.map capSc) ≫
        ShortComplex.cyclesMap
          ((HomologicalComplex.shortComplexFunctor _ _ q).map chainIsoR.hom)) ≫
        (S.chainComplex (ModuleCat.of ℤ R)).iCycles q =
      (S.chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).iCycles (p + q) ≫
        (uLiftToZ.f (p + q) ≫ cChange.f (p + q) ≫
          F.map (AlgebraicTopology.Simplicial.capHom R p q φ_cocycle.1) ≫
          chainIsoR.hom.f q) := by
    simp only [HomologicalComplex.iCycles, Category.assoc, ShortComplex.cyclesMap_i_assoc,
      ShortComplex.cyclesMap_i]
    have hτ : (F.mapShortComplex.map capSc).τ₂ =
        F.map (AlgebraicTopology.Simplicial.capHom R p q φ_cocycle.1) :=
      congrArg F.map (AlgebraicTopology.Simplicial.capShortComplexHom_τ₂ R p q φ_cocycle.1
        φ_cocycle.2)
    rw [hτ]
    rfl
  rw [hlhs_i]
  congr 1
  refine (S.isColimitChainComplexXCofan (ModuleCat.of ℤ (ULift.{0} ℤ)) (p + q)).hom_ext
    fun ⟨σ⟩ => ?_
  have hfront :
      SimplexCategory.subinterval (n := p + q) 0 p (by omega) =
        AlgebraicTopology.Simplicial.frontInclusion p q := by
    ext i
    simp [SimplexCategory.subinterval, AlgebraicTopology.Simplicial.frontInclusion]
  have hback :
      SimplexCategory.subinterval (n := p + q) p q (by omega) =
        AlgebraicTopology.Simplicial.backInclusion p q := by
    ext i
    simp [SimplexCategory.subinterval, AlgebraicTopology.Simplicial.backInclusion, Nat.add_comm]
  have hrhs := TopCat.ιChainComplex_capChain_alexanderWhitneyDiagonal (k := ℤ) X
    (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
    ((ModuleCat.of ℤ R ◁ (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.hom) ≫
      (ρ_ (ModuleCat.of ℤ R)).hom)
    p q (p + q) rfl ((cochainIsoDegree p).hom.hom φ_cocycle.1) σ
  rw [hfront, hback] at hrhs
  refine Eq.trans ?_ hrhs.symm
  have hchainIsoR_ι :
      ∀ (τ : S.obj (Opposite.op (SimplexCategory.mk q))) (r : R),
        (chainIsoR.hom.f q).hom ((S.ιChainComplex (R := ModuleCat.of R R) τ).hom r) =
          (S.ιChainComplex (R := ModuleCat.of ℤ R) τ).hom r := by
    intro τ r
    have h1 : F.map (S.ιChainComplex (R := ModuleCat.of R R) τ) ≫ chainIsoR.hom.f q =
        eR.hom ≫ S.ιChainComplex (R := ModuleCat.of ℤ R) τ := by
      change F.map (S.ιChainComplex τ) ≫
          ((SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of R R)).hom.app S).f q ≫
          (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map eR.hom).app S).f q = _
      rw [← Category.assoc,
        SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f S F τ]
      simp [SSet.chainComplexFunctor, SSet.ιChainComplex]
    exact ConcreteCategory.congr_hom h1 r
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (chainIsoR.hom.f q).hom
      ((AlgebraicTopology.Simplicial.capHom R p q φ_cocycle.1).hom
        ((cChange.f (p + q)).hom
          ((uLiftToZ.f (p + q)).hom
            ((S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σ).hom a)))) = _
  have huLift :
      (uLiftToZ.f (p + q)).hom
          ((S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σ).hom a) =
        (S.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom a.down := by
    have h1 : S.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σ ≫ uLiftToZ.f (p + q) =
        (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.hom ≫
          S.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ := by
      simp [uLiftToZ, SSet.chainComplexFunctor, SSet.ιChainComplex]
    exact ConcreteCategory.congr_hom h1 a
  rw [huLift, hcChange_simplex (p + q) σ a.down]
  have hcap_val :
      (AlgebraicTopology.Simplicial.capHom R p q φ_cocycle.1).hom
          ((S.ιChainComplex (R := ModuleCat.of R R) σ).hom (ρ a.down)) =
        (S.ιChainComplex (R := ModuleCat.of R R)
            (AlgebraicTopology.Simplicial.backFace S σ)).hom
          (ρ a.down * φ_cocycle.1
            (AlgebraicTopology.Simplicial.chainOfSimplex R
              (AlgebraicTopology.Simplicial.frontFace S σ))) := by
    have h1 := ConcreteCategory.congr_hom
      (AlgebraicTopology.Simplicial.iota_capHom R p q φ_cocycle.1 σ) (ρ a.down)
    change (AlgebraicTopology.Simplicial.capHom R p q φ_cocycle.1).hom
        ((S.ιChainComplex (R := ModuleCat.of R R) σ).hom (ρ a.down)) =
      (ρ a.down) • (φ_cocycle.1
        (AlgebraicTopology.Simplicial.chainOfSimplex R
          (AlgebraicTopology.Simplicial.frontFace S σ)) •
        AlgebraicTopology.Simplicial.chainOfSimplex R
          (AlgebraicTopology.Simplicial.backFace S σ)) at h1
    rw [h1, smul_smul]
    dsimp only [AlgebraicTopology.Simplicial.chainOfSimplex]
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hcap_val, hchainIsoR_ι]
  change (S.ιChainComplex (R := ModuleCat.of ℤ R)
      (AlgebraicTopology.Simplicial.backFace S σ)).hom _ =
    (S.ιChainComplex (R := ModuleCat.of ℤ R)
      (AlgebraicTopology.Simplicial.backFace S σ)).hom _
  congr 1
  change (a.down : R) * φ_cocycle.1
      ((S.ιChainComplex (R := ModuleCat.of R R)
        (AlgebraicTopology.Simplicial.frontFace S σ)).hom 1) =
    a.down • φ_cocycle.1
      ((cChange.f p).hom
        ((S.ιChainComplex (R := 𝟙_ (ModuleCat.{0} ℤ))
          (AlgebraicTopology.Simplicial.frontFace S σ)).hom 1))
  rw [hcChange_simplex p _ 1, show ρ 1 = 1 from map_one ρ, zsmul_eq_mul]
  intro y
  change (Biso q).hom.hom ((generalChainCoefficientChange.1 ρ).2.2.2.1 X q y) = _
  let κ : ModuleCat.of ℤ ℤ ⟶ F.obj (ModuleCat.of R R) :=
    (generalChainCoefficientChange.1 ρ).1
  let coeff : ModuleCat.of ℤ (ULift.{0} ℤ) ⟶ F.obj (ModuleCat.of R R) :=
    ModuleCat.ofHom ULift.moduleEquiv.toLinearMap ≫ κ
  let c : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X :=
    (TauCeti.uliftIntHomologyIso X q).inv y
  have hc_hom : (TauCeti.uliftIntHomologyIso X q).hom c = y :=
    ConcreteCategory.congr_hom (TauCeti.uliftIntHomologyIso X q).inv_hom_id y
  have hκ : ∀ a : ℤ, κ.hom a = ρ a := (generalChainCoefficientChange.2.1 ρ).1
  have hcoeff : coeff = ModuleCat.uliftUnitToRestrictScalars ρ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [ModuleCat.uliftUnitToRestrictScalars_apply]
    change κ.hom (ULift.moduleEquiv x) = ρ x.down
    rw [show ULift.moduleEquiv x = x.down from rfl]
    exact hκ x.down
  have hmor : ModuleCat.uliftUnitToRestrictScalars ρ ≫ eR.hom =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ R (1 : R) ∘ₗ
        ULift.moduleEquiv.toLinearMap) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change eR.hom.hom ((ModuleCat.uliftUnitToRestrictScalars ρ).hom x) = _
    rw [show eR.hom.hom ((ModuleCat.uliftUnitToRestrictScalars ρ).hom x) =
        (ModuleCat.uliftUnitToRestrictScalars ρ).hom x from rfl,
      ModuleCat.uliftUnitToRestrictScalars_apply]
    change (ρ x.down : R) = x.down • (1 : R)
    rw [zsmul_eq_mul, mul_one]
    rfl
  have h1raw := uliftHomologyCoefficientMapComparison ρ X q c
  have h1 : ((F.singularHomologyFunctorObjCompIso (ModuleCat.of R R) q).inv.app X).hom
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map coeff).app X).hom c) =
      (generalChainCoefficientChange.1 ρ).2.2.2.1 X q y :=
    h1raw.trans (congrArg (⇑((generalChainCoefficientChange.1 ρ).2.2.2.1 X q)) hc_hom)
  have hObj : ((F.singularHomologyFunctorObjCompIso (ModuleCat.of R R) q).hom.app X).hom
        ((generalChainCoefficientChange.1 ρ).2.2.2.1 X q y) =
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map coeff).app X).hom c := by
    calc ((F.singularHomologyFunctorObjCompIso (ModuleCat.of R R) q).hom.app X).hom
          ((generalChainCoefficientChange.1 ρ).2.2.2.1 X q y)
        = ((F.singularHomologyFunctorObjCompIso (ModuleCat.of R R) q).hom.app X).hom
          (((F.singularHomologyFunctorObjCompIso (ModuleCat.of R R) q).inv.app X).hom
            ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map coeff).app X).hom c)) :=
        congrArg _ h1.symm
      _ = (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map coeff).app X).hom c :=
        ConcreteCategory.congr_hom
          ((F.singularHomologyFunctorObjCompIso (ModuleCat.of R R) q).inv_hom_id_app X) _
  have hhomX : (F.singularChainComplexFunctorObjCompMapIso (ModuleCat.of R R)).hom.app X =
      (SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of R R)).hom.app
        (TopCat.toSSet.obj X) := by
    have hinv : (F.singularChainComplexFunctorObjCompMapIso (ModuleCat.of R R)).inv =
        (CategoryTheory.Functor.isoWhiskerLeft TopCat.toSSet
          (SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of R R))).inv := by
      apply CategoryTheory.NatTrans.ext
      funext Y
      exact CategoryTheory.Functor.singularChainComplexFunctorObjCompMapIso_inv_app
        F (ModuleCat.of R R) Y
    have hhomNat : (F.singularChainComplexFunctorObjCompMapIso (ModuleCat.of R R)).hom =
        (CategoryTheory.Functor.isoWhiskerLeft TopCat.toSSet
          (SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of R R))).hom :=
      (cancel_epi (F.singularChainComplexFunctorObjCompMapIso
        (ModuleCat.of R R)).inv).1
        ((CategoryTheory.Iso.inv_hom_id _).trans
          ((congrArg (· ≫ (CategoryTheory.Functor.isoWhiskerLeft TopCat.toSSet
              (SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of R R))).hom) hinv).trans
            (CategoryTheory.Iso.inv_hom_id _)).symm)
    exact congrArg (fun φ => φ.app X) hhomNat
  have hchain : HomologicalComplex.homologyMap chainIsoR.hom q =
      HomologicalComplex.homologyMap
          ((F.singularChainComplexFunctorObjCompMapIso (ModuleCat.of R R)).hom.app X) q ≫
        HomologicalComplex.homologyMap
          (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map eR.hom).app
            (TopCat.toSSet.obj X)) q := by
    change HomologicalComplex.homologyMap
        (((SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of R R)).hom.app S) ≫
          (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map eR.hom).app S)) q = _
    rw [HomologicalComplex.homologyMap_comp, hhomX]
    rfl
  have hBisoHom : (Biso q).hom =
      (F.singularHomologyFunctorObjCompIso (ModuleCat.of R R) q).hom.app X ≫
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map eR.hom).app X) := by
    rw [CategoryTheory.Functor.singularHomologyFunctorObjCompIso_hom_app,
      TauCeti.singularHomologyFunctor_map_app]
    change (((SingularChainComplex R X).sc q).mapHomologyIso F).inv ≫
        (HomologicalComplex.homologyMapIso chainIsoR q).hom = _
    rw [HomologicalComplex.homologyMapIso_hom, hchain,
      ← CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_inv_app]
    exact (CategoryTheory.Category.assoc _ _ _).symm.trans (by congr 2)
  calc (Biso q).hom.hom ((generalChainCoefficientChange.1 ρ).2.2.2.1 X q y)
      = (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map eR.hom).app X).hom
          (((F.singularHomologyFunctorObjCompIso (ModuleCat.of R R) q).hom.app X).hom
            ((generalChainCoefficientChange.1 ρ).2.2.2.1 X q y)) :=
        ConcreteCategory.congr_hom hBisoHom _
    _ = (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map eR.hom).app X).hom
          ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map coeff).app X).hom c) :=
        congrArg _ hObj
    _ = (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ R (1 : R) ∘ₗ
            ULift.moduleEquiv.toLinearMap))).app X).hom c := by
        rw [hcoeff, ← hmor]
        have hmap : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map
              (ModuleCat.uliftUnitToRestrictScalars ρ ≫ eR.hom)).app X =
            ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map
              (ModuleCat.uliftUnitToRestrictScalars ρ)).app X ≫
            (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map eR.hom).app X) := by
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.NatTrans.comp_app]
        exact (ConcreteCategory.congr_hom hmap c).symm

/-- For a commutative ring `R`, a topological space `X` and degrees `p`, `q`, there are additive
isomorphisms from `H^p(X; R)` (cochains `Hom_R(C_*(X; R), R)`) to Tau Ceti's `H^p(X; R)` (cochains
`Hom_ℤ(C_*(X; ℤ), R)`) and from `H_q(X; R)` to Tau Ceti's `H_q(X; R)`, under which the standard cap
product of a class with the coefficient image of an integral class `z ∈ H_{p+q}(X; ℤ)` is Tau
Ceti's cap product with `z`. -/
@[blueprint "def.concept.poincare_dual.cap_coefficient_comparison"]
theorem capCoefficientComparison (R : Type) [CommRing R] (X : TopCat.{0}) (p q : ℕ) :
    ∃ (A : Cohomology R X p ≃+
        X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ R) p)
      (B : Homology R X q ≃+
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
          (ModuleCat.of ℤ R)).obj X),
      ∀ (α : Cohomology R X p)
        (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (p + q)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X),
        B (standardCapCohomologyLinear R X p q α
            ((generalChainCoefficientChange.1 (Int.castRingHom R)).2.2.2.1 X (p + q)
              ((TauCeti.uliftIntHomologyIso X (p + q)).hom z))) =
          (X.singularCap ℤ (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
            ((ModuleCat.of ℤ R ◁ (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.hom) ≫
              (ρ_ (ModuleCat.of ℤ R)).hom) p q (p + q) rfl (A α)).hom z := by
  obtain ⟨A, B, _cochainScIso, _hsc, _hA, hcap, _hB⟩ :=
    capCoefficientComparisonStrong R X p q
  exact ⟨A, B, hcap⟩

end HodgeAtoms

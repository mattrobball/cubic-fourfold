module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_base_change.compact_support_lift
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_base_change.compact_support_restrict
public import TauCeti.AlgebraicTopology.Cohomology.Cap.RestrictScalars
public import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.CategoryTheory.Linear.Int

public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace Topology

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

attribute [local instance 100000] ModuleCat.instLinear

namespace HodgeAtoms

/-- Complex-coefficient form of the compact-support lift for an open embedding into a compact
oriented manifold: every homology class of `U` is dual to a cohomology class of `M` whose cap
product with the complex fundamental class of `M` is the pushforward of the class, and which
restricts to zero away from a compact subset of `U`. -/
theorem exists_compactSupport_lift_duality_complex
    {M E : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    [CompactSpace M] {n : ℕ} (o : TauCeti.HomologicalOrientation M E n)
    (hn : Module.finrank ℝ E = n)
    {U : Type} [TopologicalSpace U] [T2Space U] [ChartedSpace E U]
    (j : C(U, M)) (hj : IsOpenEmbedding j)
    (q : ℕ) (hq : q ≤ n)
    (x : AlgebraicTopology.Singular.Homology ℂ (TopCat.of U) q) :
    let p : ℕ := n - q
    let h : p + q = n := Nat.sub_add_cancel hq
    ∃ (K : Compacts (TopCat.of U))
      (ξ : (TopCat.of M).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) p),
      ((TopCat.of M).singularCap ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
          (ρ_ (ModuleCat.of ℂ ℂ)).hom p q n h ξ).hom (o.fundamentalClassOver hn ℂ) =
        AlgebraicTopology.Singular.homologyMap ℂ q (TopCat.ofHom j) x ∧
      ∀ (V : Opens (TopCat.of M)),
        Disjoint (V : Set (TopCat.of M))
          (K.map (TopCat.ofHom j) (TopCat.ofHom j).hom.continuous : Set (TopCat.of M)) →
        TopCat.singularCohomologyMap (Opens.inclusion' V) p ξ = 0 := by
  intro p h
  let xL : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
      ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (ModuleCat.of ℂ ℂ))).obj
      (TopCat.of U) :=
    (ConcreteCategory.hom (asIso ((TopCat.of U).restrictScalarsHomologyMap
      (Int.castRingHom ℂ)
      (𝟙 ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (𝟙_ (ModuleCat.{0} ℂ)))) q)).inv) x
  have hKeyInst : ∃ (K : Compacts (TopCat.of U))
      (ξ : (TopCat.of M).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
            ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (ModuleCat.of ℂ ℂ)) p),
      ((TopCat.of M).singularCap ℤ (ρ_ _).inv
          (ρ_ ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (ModuleCat.of ℂ ℂ))).hom
          p q n h ξ).hom (o.fundamentalClass hn) =
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
            ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (ModuleCat.of ℂ ℂ))).map
          (TopCat.ofHom j) xL ∧
      ∀ (V : Opens (TopCat.of M)),
        Disjoint (V : Set (TopCat.of M))
          (K.map (TopCat.ofHom j) (TopCat.ofHom j).hom.continuous : Set (TopCat.of M)) →
        TopCat.singularCohomologyMap (Opens.inclusion' V) p ξ = 0 := by
    rw [show (ModuleCat.instLinear (S := ℤ) : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ)) =
      CategoryTheory.Linear.preadditiveIntLinear from Subsingleton.elim _ _]
    obtain ⟨K, α, ξL, _hdual, hcapL, hξlift⟩ :=
      exists_compactSupport_lift_duality (M := M) (E := E) (U := U) (n := n) o hn j hj q hq xL
    refine ⟨K, ξL, hcapL, ?_⟩
    intro V hV
    rw [hξlift]
    exact compactSupportExtend_restrict_eq_zero
      (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (ModuleCat.of ℂ ℂ))
      hj K α V hV
  obtain ⟨K, ξB, hcapB, hzeroB⟩ := hKeyInst
  let ξ : (TopCat.of M).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) p :=
    (ConcreteCategory.hom (asIso ((TopCat.of M).restrictScalarsCohomologyMap
      (Int.castRingHom ℂ) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) p)).inv) ξB
  have hξ : (ConcreteCategory.hom ((TopCat.of M).restrictScalarsCohomologyMap
      (Int.castRingHom ℂ) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) p)) ξ = ξB := by
    let m := (TopCat.of M).restrictScalarsCohomologyMap
      (Int.castRingHom ℂ) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) p
    change (ConcreteCategory.hom m) ((ConcreteCategory.hom (asIso m).inv) ξB) = ξB
    have hcomp := ConcreteCategory.congr_hom (Iso.inv_hom_id (asIso m)) ξB
    simpa [ConcreteCategory.comp_apply, asIso_hom] using hcomp
  have hxL : (ConcreteCategory.hom ((TopCat.of U).restrictScalarsHomologyMap
      (Int.castRingHom ℂ)
      (𝟙 ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (𝟙_ (ModuleCat.{0} ℂ)))) q)) xL = x := by
    let m := (TopCat.of U).restrictScalarsHomologyMap
      (Int.castRingHom ℂ)
      (𝟙 ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (𝟙_ (ModuleCat.{0} ℂ)))) q
    change (ConcreteCategory.hom (asIso m).hom) ((ConcreteCategory.hom (asIso m).inv) x) = x
    have hcomp := ConcreteCategory.congr_hom (Iso.inv_hom_id (asIso m)) x
    have h1 := ConcreteCategory.comp_apply (asIso m).inv (asIso m).hom x
    have h2 := ConcreteCategory.id_apply (X := ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℂ) q).obj
        (𝟙_ (ModuleCat ℂ))).obj (TopCat.of U)))) x
    rw [h1, h2] at hcomp
    exact hcomp
  refine ⟨K, ξ, ?_, ?_⟩
  · have hnat := ConcreteCategory.congr_hom
      (TopCat.restrictScalarsHomologyMap_comp_map_singularCap (X := TopCat.of M)
        (R := ℤ) (k := ℂ) (f := Int.castRingHom ℂ)
        (T := ModuleCat.of ℤ (ULift.{0} ℤ))
        (c := ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) p q n h ξ)
      (o.fundamentalClass hn)
    rw [hξ] at hnat
    have hR3 : (ConcreteCategory.hom ((TopCat.of M).restrictScalarsHomologyMap
        (Int.castRingHom ℂ)
        (𝟙 ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (𝟙_ (ModuleCat.{0} ℂ)))) q))
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
          ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (ModuleCat.of ℂ ℂ))).map
          (TopCat.ofHom j) xL) =
        AlgebraicTopology.Singular.homologyMap ℂ q (TopCat.ofHom j) x := by
      have hHnat := ConcreteCategory.congr_hom
        (TopCat.restrictScalarsHomologyMap_naturality (R := ℤ) (k := ℂ)
          (f := Int.castRingHom ℂ)
          (T := (ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (ModuleCat.of ℂ ℂ))
          (c := 𝟙 ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (𝟙_ (ModuleCat.{0} ℂ))))
          (X := TopCat.of U) (Y := TopCat.of M) (TopCat.ofHom j) q) xL
      have hh := ConcreteCategory.comp_apply
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
          ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (ModuleCat.of ℂ ℂ))).map
          (TopCat.ofHom j))
        ((TopCat.of M).restrictScalarsHomologyMap (Int.castRingHom ℂ)
          (𝟙 ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (𝟙_ (ModuleCat.{0} ℂ)))) q)
        xL
      have hh2 := ConcreteCategory.comp_apply
        ((TopCat.of U).restrictScalarsHomologyMap (Int.castRingHom ℂ)
          (𝟙 ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (𝟙_ (ModuleCat.{0} ℂ)))) q)
        ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).map
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) q).obj
            (𝟙_ (ModuleCat.{0} ℂ))).map (TopCat.ofHom j)))
        xL
      have hh' : (ConcreteCategory.hom ((TopCat.of M).restrictScalarsHomologyMap
          (Int.castRingHom ℂ)
          (𝟙 ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (𝟙_ (ModuleCat.{0} ℂ)))) q))
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
            ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (ModuleCat.of ℂ ℂ))).map
            (TopCat.ofHom j) xL) =
          (ConcreteCategory.hom ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).map
            (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) q).obj
              (𝟙_ (ModuleCat.{0} ℂ))).map (TopCat.ofHom j))))
            ((ConcreteCategory.hom ((TopCat.of U).restrictScalarsHomologyMap
              (Int.castRingHom ℂ)
              (𝟙 ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj
                (𝟙_ (ModuleCat.{0} ℂ)))) q)) xL) := by
        rw [hh, hh2] at hHnat
        exact hHnat
      rw [hxL] at hh'
      have hG : (ConcreteCategory.hom ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).map
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) q).obj
            (𝟙_ (ModuleCat.{0} ℂ))).map (TopCat.ofHom j)))) x =
          AlgebraicTopology.Singular.homologyMap ℂ q (TopCat.ofHom j) x := rfl
      rw [hG] at hh'
      exact hh'
    have hlam : (λ_ (ModuleCat.of ℂ ℂ)).inv = (λ_ (𝟙_ (ModuleCat ℂ))).inv := rfl
    have hrho : (ρ_ (ModuleCat.of ℂ ℂ)).hom = (λ_ (𝟙_ (ModuleCat ℂ))).hom := by
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro r s
      simp only [ModuleCat.MonoidalCategory.rightUnitor_def,
        ModuleCat.MonoidalCategory.leftUnitor_def, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom]
      change TensorProduct.rid (R := ℂ) (M := ℂ) (r ⊗ₜ s) =
        TensorProduct.lid (R := ℂ) (M := ℂ) (r ⊗ₜ s)
      rw [TensorProduct.rid_tmul, TensorProduct.lid_tmul, smul_eq_mul, smul_eq_mul, mul_comm]
    have hL : ((TopCat.of M).singularCap ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
        (ρ_ (ModuleCat.of ℂ ℂ)).hom p q n h ξ).hom (o.fundamentalClassOver hn ℂ) =
        (ConcreteCategory.hom ((TopCat.of M).restrictScalarsHomologyMap
          (Int.castRingHom ℂ) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) n ≫
          (ModuleCat.restrictScalars (Int.castRingHom ℂ)).map
            ((TopCat.of M).singularCap ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
              (ρ_ (ModuleCat.of ℂ ℂ)).hom p q n h ξ))) (o.fundamentalClass hn) := by
      have hc := ConcreteCategory.comp_apply
        ((TopCat.of M).restrictScalarsHomologyMap (Int.castRingHom ℂ)
          (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) n)
        ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).map
          ((TopCat.of M).singularCap ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
            (ρ_ (ModuleCat.of ℂ ℂ)).hom p q n h ξ))
        (o.fundamentalClass hn)
      rw [hc]
      rw [TauCeti.HomologicalOrientation.fundamentalClassOver_def]
      rfl
    rw [hL]
    rw [hlam, hrho]
    rw [hnat]
    have hRs := ConcreteCategory.comp_apply
      ((TopCat.of M).singularCap ℤ (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
        (ρ_ ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj
          (𝟙_ (ModuleCat.{0} ℂ)))).hom p q n h ξB)
      ((TopCat.of M).restrictScalarsHomologyMap (Int.castRingHom ℂ)
        (𝟙 ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj
          (𝟙_ (ModuleCat.{0} ℂ)))) q)
      (o.fundamentalClass hn)
    rw [hRs]
    have hcapB' : (ConcreteCategory.hom ((TopCat.of M).singularCap ℤ
        (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
        (ρ_ ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj
          (𝟙_ (ModuleCat.{0} ℂ)))).hom p q n h ξB))
          (o.fundamentalClass hn) =
        (ConcreteCategory.hom
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
            ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj
              (𝟙_ (ModuleCat.{0} ℂ)))).map (TopCat.ofHom j))) xL :=
      hcapB
    rw [hcapB']
    exact hR3
  · intro V hV
    let X : TopCat.{0} := (Opens.toTopCat (TopCat.of M)).obj V
    have hnatC := ConcreteCategory.congr_hom
      (TopCat.restrictScalarsCohomologyMap_naturality (R := ℤ) (k := ℂ)
        (f := Int.castRingHom ℂ) (T := ModuleCat.of ℤ (ULift.{0} ℤ))
        (c := ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ))
        (X := X) (Y := TopCat.of M) (Opens.inclusion' V) p) ξ
    have hnatC' : (ConcreteCategory.hom (X.restrictScalarsCohomologyMap
        (Int.castRingHom ℂ) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) p))
        ((TopCat.singularCohomologyMap (Opens.inclusion' V) p) ξ) = 0 := by
      have h := hnatC
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
      change (ConcreteCategory.hom (X.restrictScalarsCohomologyMap
          (Int.castRingHom ℂ) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) p))
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (Opens.inclusion' V) p) ξ) =
        (ConcreteCategory.hom (TopCat.singularCohomologyMap
          (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
          (M := (ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (ModuleCat.of ℂ ℂ))
          (Opens.inclusion' V) p))
          ((ConcreteCategory.hom ((TopCat.of M).restrictScalarsCohomologyMap
            (Int.castRingHom ℂ) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) p)) ξ)
        at h
      rw [hξ] at h
      have hz := hzeroB V hV
      rw [hz] at h
      exact h
    have hinj : Function.Injective (ConcreteCategory.hom (X.restrictScalarsCohomologyMap
        (Int.castRingHom ℂ) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) p)) :=
      (ConcreteCategory.bijective_of_isIso (asIso (X.restrictScalarsCohomologyMap
        (Int.castRingHom ℂ) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) p)).hom).1
    apply hinj
    rw [hnatC']
    exact (map_zero (ConcreteCategory.hom (X.restrictScalarsCohomologyMap
      (Int.castRingHom ℂ) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) p))).symm

end HodgeAtoms


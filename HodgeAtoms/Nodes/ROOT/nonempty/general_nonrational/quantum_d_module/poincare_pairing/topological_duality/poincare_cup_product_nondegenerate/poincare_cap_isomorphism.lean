module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.ModelTransport.Finrank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism.compact_support_cap_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism.finite_chart_duality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism.compact_cap_identification
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Euclidean.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass

/-!
# Poincaré duality for a compact oriented manifold (Tau Ceti form)

This is the topological Poincaré duality theorem in the form of the Tau Ceti roadmap item 6.4
(`poincareDuality_of_isFundamentalClass`), stated on Tau Ceti objects so that it is replaced by
the upstream theorem when it lands: the manifold is a compact Hausdorff space charted on a
finite-dimensional real normed space `E` of dimension `n`, the orientation is
`TauCeti.HomologicalOrientation M E n`, its integral fundamental class is
`TauCeti.HomologicalOrientation.fundamentalClass`, and the cap product is Tau Ceti's
`TopCat.singularCap` along the Alexander–Whitney diagonal.

All groups are Tau Ceti singular (co)homology in `ModuleCat ℤ`: cochains on integral chains with
values in the ring `R`, and homology with coefficients `R`. The cap product with `[M]` pairs a
cochain value in `R` with the integral coefficient of the fundamental class (`ULift ℤ ≃ ℤ`,
then the right unitor `R ⊗ ℤ ≅ R`).

Reference: (Hatcher, *Algebraic Topology*, Theorem 3.30).
-/

@[expose] public section

open CategoryTheory MonoidalCategory

-- Mathlib's `ModuleCat ℤ` is `ℤ`-linear in two ways (`Linear.preadditiveIntLinear` and
-- `ModuleCat.instLinear`); the monoidal-linear structure the cap product needs is stated for
-- the second one.
attribute [local instance high] ModuleCat.instLinear

namespace HodgeAtoms

/-- **Poincaré duality.** Let `M` be a compact Hausdorff topological manifold without boundary,
modelled on a finite-dimensional real normed space `E` of dimension `n`, with an orientation `o`
(`TauCeti.HomologicalOrientation M E n`) and integral fundamental class
`[M] = o.fundamentalClass hn ∈ Hₙ(M; ℤ)`. For every commutative ring `R` and natural numbers
`p`, `q` with `p + q = n`, the map `Hᵖ(M; R) → H_q(M; R)`, `α ↦ α ⌢ [M]`, given by Tau Ceti's
singular cap product, is bijective. This includes `n = 0` and empty or disconnected `M`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism"]
theorem poincareCapIsomorphism
    {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {n : ℕ} (o : TauCeti.HomologicalOrientation M E n) (hn : Module.finrank ℝ E = n)
    (R : Type) [CommRing R] (p q : ℕ) (hpq : p + q = n) :
    Function.Bijective fun α : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (ModuleCat.of ℤ R) p =>
      ((TopCat.of M).singularCap ℤ (λ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
        ((ModuleCat.of ℤ R ◁ (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.hom) ≫
          (ρ_ (ModuleCat.of ℤ R)).hom) p q n hpq α).hom (o.fundamentalClass hn) := by
  -- Step 1: Transport the `E`-charted space structure and orientation `o` to `Fin n → ℝ`.
  have hn' : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (Fin n → ℝ) := hn.trans hn'.symm
  let _ : ChartedSpace (Fin n → ℝ) M := ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := E) M hdim
  let eE : E ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq hdim
  let I := ModuleCat.of ℤ (ULift.{0} ℤ)
  have htrans : ∀ {x y : FundamentalGroupoid M} (f : x ⟶ y),
      TauCeti.localHomologyTransport I M (Fin n → ℝ) n f =
        TauCeti.localHomologyTransport I M E n f := by
    intro x y f
    symm
    refine TauCeti.eq_localHomologyTransport I (E := Fin n → ℝ) n
      (fun {a b} g => TauCeti.localHomologyTransport I M E n g)
      (fun g₁ g₂ => TauCeti.localHomologyTransport_comp I M E n g₁ g₂)
      (fun φ K hK hKc hKφ a b γ hγ => ?_) f
    let φ' : OpenPartialHomeomorph M E := φ.transHomeomorph eE.symm.toHomeomorph
    let K' : Set E := eE.symm '' K
    have hK' : Convex ℝ K' := hK.linear_image eE.symm.toLinearMap
    have hKc' : IsCompact K' := hKc.image eE.symm.continuous
    have hKφ' : K' ⊆ φ'.target := by
      rintro _ ⟨z, hz, rfl⟩
      show eE (eE.symm z) ∈ φ.target
      simpa using hKφ hz
    have hset : φ'.symm '' K' = φ.symm '' K := by
      ext z
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w, hw, by simp [φ']⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨eE.symm w, ⟨w, hw, rfl⟩, by simp [φ']⟩
    have hγ' : ∀ s, γ s ∈ φ'.symm '' K' := fun s => hset.symm ▸ hγ s
    have hres := TauCeti.localHomologyRestriction_comp_localHomologyTransport I φ' hK' hKc' hKφ'
      γ hγ' n
    have hres' : ∀ (S : Set M) (_ : S = φ'.symm '' K') (ha : a ∈ S) (hb : b ∈ S),
        TauCeti.localHomologyRestriction I (Set.singleton_subset_iff.2 ha) n ≫
          TauCeti.localHomologyTransport I M E n (Path.Homotopic.Quotient.mk γ) =
        TauCeti.localHomologyRestriction I (Set.singleton_subset_iff.2 hb) n := by
      rintro _ rfl _ _
      exact hres
    exact hres' (φ.symm '' K) hset.symm (γ.source ▸ hγ 0) (γ.target ▸ hγ 1)
  let o' : TauCeti.HomologicalOrientation M (Fin n → ℝ) n :=
    { toFun := o.toFun
      localOrientationTransport_toFun' := fun f => by
        apply Subtype.ext
        rw [TauCeti.coe_localOrientationTransport, htrans f, ← TauCeti.coe_localOrientationTransport]
        exact congrArg Subtype.val (o.localOrientationTransport_apply f) }
  have hfund : o'.fundamentalClass hn' = o.fundamentalClass hn := by
    refine o.eq_fundamentalClass hn fun x => ?_
    exact o'.singularHomologyToLocalHomology_fundamentalClass hn' x
  -- Step 2: Extract a finite chart cover of the compact manifold `M`.
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (chartAt (Fin n → ℝ) x).source)
    (fun x => (chartAt (Fin n → ℝ) x).open_source)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, mem_chart_source (Fin n → ℝ) x⟩)
  let m : ℕ := t.card
  let et : Fin m ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let U : Fin m → TopologicalSpace.Opens M := fun i =>
    ⟨(chartAt (Fin n → ℝ) (et i).1).source, (chartAt (Fin n → ℝ) (et i).1).open_source⟩
  have hcover : ⨆ i, U i = ⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    rw [TopologicalSpace.Opens.mem_iSup]
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
    refine ⟨et.symm ⟨x, hx⟩, ?_⟩
    show y ∈ (chartAt (Fin n → ℝ) (et (et.symm ⟨x, hx⟩)).1).source
    rw [Equiv.apply_symm_apply]
    exact hy
  have hchart : ∀ i, ∃ W : Set (Fin n → ℝ), IsOpen W ∧
      Nonempty ({x : M // x ∈ U i} ≃ₜ {x : Fin n → ℝ // x ∈ W}) := fun i =>
    ⟨(chartAt (Fin n → ℝ) (et i).1).target,
      (chartAt (Fin n → ℝ) (et i).1).open_target,
      ⟨(chartAt (Fin n → ℝ) (et i).1).toHomeomorphSourceTarget⟩⟩
  -- Step 3: Assemble `D` and deduce bijectivity of `β ↦ β ⌢ [M]` with `Linear.preadditiveIntLinear`,
  -- then transport to `ModuleCat.instLinear`.
  let X := TopCat.of M
  let L := ModuleCat.of ℤ R
  let e : I ≅ 𝟙_ (ModuleCat.{0} ℤ) := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
  let u' : I ⟶ I ⊗ I := TauCeti.integralCoeffComul
  let act : L ⊗ I ⟶ L := (L ◁ e.hom) ≫ (ρ_ L).hom
  have hcap_bij_preadd :
      Function.Bijective fun β : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _
          I ℤ _ Linear.preadditiveIntLinear L X p =>
        (@TopCat.singularCap (ModuleCat.{0} ℤ) _ _ _ _ _ _ _ _ _ _ _ X ℤ _
          Linear.preadditiveIntLinear
          (@MonoidalPreadditive.monoidalLinearInt (ModuleCat.{0} ℤ) _ _ _ _ Linear.preadditiveIntLinear)
          u' act p q n hpq β).hom (o'.fundamentalClass hn') := by
    obtain ⟨D, hD, _⟩ := existsUnique_compactSupportCap n M o' L p q hpq
    have hD_bij : Function.Bijective D :=
      (finiteChartDuality n M o' L m U hcover hchart).2.2.2.2 p q hpq D hD
    have hD_id := compactCapIdentification n M o' L p q hpq D hD
    let iso := @TopCat.compactSupportCohomologyIsoOfCompactSpace (ModuleCat.{0} ℤ) _ _ _
      X I ℤ _ Linear.preadditiveIntLinear L _ p
    have hiso_bij : Function.Bijective iso.inv := by
      refine Function.bijective_iff_has_inverse.mpr ⟨iso.hom, ?_, ?_⟩
      · intro β
        exact (ConcreteCategory.comp_apply iso.inv iso.hom β).symm.trans
          (by rw [iso.inv_hom_id]; rfl)
      · intro γ
        exact (ConcreteCategory.comp_apply iso.hom iso.inv γ).symm.trans
          (by rw [iso.hom_inv_id]; rfl)
    have hcomp : (fun β : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _
        I ℤ _ Linear.preadditiveIntLinear L X p =>
      (@TopCat.singularCap (ModuleCat.{0} ℤ) _ _ _ _ _ _ _ _ _ _ _ X ℤ _
        Linear.preadditiveIntLinear
        (@MonoidalPreadditive.monoidalLinearInt (ModuleCat.{0} ℤ) _ _ _ _ Linear.preadditiveIntLinear)
        u' act p q n hpq β).hom (o'.fundamentalClass hn')) = D ∘ iso.inv := by
      funext β
      exact (hD_id β).symm
    rw [hcomp]
    exact hD_bij.comp hiso_bij
  have hlin : (Linear.preadditiveIntLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ)) =
      ModuleCat.instLinear := by
    cases (Linear.preadditiveIntLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ))
    cases (ModuleCat.instLinear (S := ℤ) : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ))
    congr 1
    funext A B
    exact Subsingleton.elim _ _
  have hcap_bij : Function.Bijective fun β : X.singularCohomology I ℤ L p =>
      (X.singularCap ℤ u' act p q n hpq β).hom (o.fundamentalClass hn) := by
    rw [← hfund]
    have htransport : ∀ (inst₁ inst₂ : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ))
        (h : inst₁ = inst₂)
        (ml₁ : @CategoryTheory.MonoidalLinear ℤ _ (ModuleCat.{0} ℤ) _ _ inst₁ _ _)
        (ml₂ : @CategoryTheory.MonoidalLinear ℤ _ (ModuleCat.{0} ℤ) _ _ inst₂ _ _),
        (Function.Bijective fun β : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _
            I ℤ _ inst₁ L X p =>
          (@TopCat.singularCap (ModuleCat.{0} ℤ) _ _ _ _ _ _ _ _ _ _ _ X ℤ _ inst₁ ml₁
            u' act p q n hpq β).hom (o'.fundamentalClass hn')) →
        (Function.Bijective fun β : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _
            I ℤ _ inst₂ L X p =>
          (@TopCat.singularCap (ModuleCat.{0} ℤ) _ _ _ _ _ _ _ _ _ _ _ X ℤ _ inst₂ ml₂
            u' act p q n hpq β).hom (o'.fundamentalClass hn')) := by
      rintro inst _ rfl ml₁ ml₂ hbij
      exact hbij
    exact htransport Linear.preadditiveIntLinear ModuleCat.instLinear hlin
      (@MonoidalPreadditive.monoidalLinearInt (ModuleCat.{0} ℤ) _ _ _ _ Linear.preadditiveIntLinear)
      inferInstance hcap_bij_preadd
  -- Step 4: Identify `singularCap` on `H^p(X; 𝟙_, L)` with `singularCap` on `H^p(X; I, L)`
  -- via `TauCeti.ChainComplex.cap_naturality` along `e : I ≅ 𝟙_ (ModuleCat ℤ)`.
  have hu : u' ≫ (e.hom ⊗ₘ 𝟙 I) = (λ_ I).inv := by
    ext x
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, TauCeti.integralCoeffComul_apply,
      ModuleCat.MonoidalCategory.leftUnitor_inv_apply, map_smul,
      ModuleCat.MonoidalCategory.tensorHom_tmul]
    change x.down • ((1 : ℤ) ⊗ₜ[ℤ] (⟨1⟩ : ULift ℤ)) = (1 : ℤ) ⊗ₜ[ℤ] x
    rw [← TensorProduct.tmul_smul]
    congr 1
    ext
    simp
  let ech := ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso e).app
    (TopCat.toSSet.obj X)
  let f := ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map e.hom).app
    (TopCat.toSSet.obj X)
  let eqvIso : X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ L p ≅
      X.singularCohomology I ℤ L p :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) p).mapIso
      ((TauCeti.ChainComplex.linearYonedaFunctor ℤ L).mapIso ech.op)
  have heqv_bij : Function.Bijective eqvIso.hom := by
    refine Function.bijective_iff_has_inverse.mpr ⟨eqvIso.inv, ?_, ?_⟩
    · intro α
      exact (ConcreteCategory.comp_apply eqvIso.hom eqvIso.inv α).symm.trans
        (by rw [eqvIso.hom_inv_id]; rfl)
    · intro β
      exact (ConcreteCategory.comp_apply eqvIso.inv eqvIso.hom β).symm.trans
        (by rw [eqvIso.inv_hom_id]; rfl)
  have heqv : ∀ α : X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ L p,
      ((TopCat.of M).singularCap ℤ (λ_ I).inv act p q n hpq α).hom (o.fundamentalClass hn) =
        (X.singularCap ℤ u' act p q n hpq (eqvIso.hom α)).hom (o.fundamentalClass hn) := by
    intro α
    have hD : 𝟙 ((TopCat.toSSet.obj X).chainComplex I) ≫ X.alexanderWhitneyDiagonal (λ_ I).inv =
        X.alexanderWhitneyDiagonal u' ≫
          HomologicalComplex.tensorHom f (𝟙 ((TopCat.toSSet.obj X).chainComplex I)) := by
      rw [Category.id_comp, ← hu, TopCat.alexanderWhitneyDiagonal_comp_tensorHom,
        CategoryTheory.Functor.map_id, NatTrans.id_app]
      rfl
    have ha : (TopCat.toSSet.obj X).chainComplexPairing act ≫
          𝟙 ((TopCat.toSSet.obj X).chainComplex L) =
        ((tensorLeft L).mapHomologicalComplex _).map
          (𝟙 ((TopCat.toSSet.obj X).chainComplex I)) ≫
          (TopCat.toSSet.obj X).chainComplexPairing act := by
      simp
    have hnat := TauCeti.ChainComplex.cap_naturality
      (X.alexanderWhitneyDiagonal (λ_ I).inv)
      ((TopCat.toSSet.obj X).chainComplexPairing act)
      (X.alexanderWhitneyDiagonal u')
      ((TopCat.toSSet.obj X).chainComplexPairing act)
      (𝟙 _) f (𝟙 _) (𝟙 _) hD ha p q n hpq α
    simp only [HomologicalComplex.homologyMap_id, Category.comp_id, Category.id_comp] at hnat
    rw [TopCat.singularCap_def, TopCat.singularCap_def]
    exact (ConcreteCategory.congr_hom hnat (o.fundamentalClass hn)).symm
  have hfun : (fun α : X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ L p =>
      ((TopCat.of M).singularCap ℤ (λ_ I).inv act p q n hpq α).hom (o.fundamentalClass hn)) =
      (fun β : X.singularCohomology I ℤ L p =>
        (X.singularCap ℤ u' act p q n hpq β).hom (o.fundamentalClass hn)) ∘ eqvIso.hom := by
    funext α
    exact heqv α
  rw [hfun]
  exact hcap_bij.comp heqv_bij

end HodgeAtoms

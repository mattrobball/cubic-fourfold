module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.LinearAlgebra.Dual.Lemmas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism
import Mathlib.Analysis.CStarAlgebra.Classes
import TauCeti.Algebra.Category.ModuleCat.Algebra

/-!
# Nondegeneracy of the cup-product pairing on a compact oriented manifold (Tau Ceti form)

Stated on Tau Ceti objects, in the same form as the Poincaré duality node
`poincareCapIsomorphism`: the manifold is a compact Hausdorff space charted on a
finite-dimensional real normed space `E` of dimension `n`, the orientation is
`TauCeti.HomologicalOrientation M E n` with integral fundamental class `[M]`
(`TauCeti.HomologicalOrientation.fundamentalClass`). Cohomology with coefficients in a field `K`
is Tau Ceti singular cohomology of integral chains (`ULift ℤ`, as for `[M]`) with values in `K`;
the cup product is `TopCat.singularCup` along the diagonal `TauCeti.integralCoeffComul` of the
chain coefficients and the multiplication of `K`; evaluation on `[M]` is
`TauCeti.HomologicalOrientation.evalFundamentalClass` (the Kronecker pairing with `[M]`).

Reference: (Hatcher, *Algebraic Topology*, Proposition 3.38, from Poincaré duality).
-/

@[expose] public section

open CategoryTheory MonoidalCategory

-- Mathlib's `ModuleCat ℤ` is `ℤ`-linear in two ways; the monoidal-linear structure the cup
-- product needs is stated for `ModuleCat.instLinear` (as in `poincareCapIsomorphism`).
attribute [local instance high] ModuleCat.instLinear

namespace HodgeAtoms

/-- **Nondegeneracy of the cup-product pairing.** Let `M` be a compact Hausdorff topological
manifold without boundary, modelled on a finite-dimensional real normed space `E` of dimension
`n`, with an orientation `o` (`TauCeti.HomologicalOrientation M E n`) and fundamental class
`[M]`. For every field `K` and `p + q = n`, the pairing
`Hᵖ(M; K) × H^q(M; K) → K`, `(α, β) ↦ ⟨α ⌣ β, [M]⟩` (Tau Ceti cup product and evaluation on the
fundamental class) is nondegenerate in both variables: every nonzero `α` pairs nontrivially with
some `β`, and every nonzero `β` with some `α`. This includes `n = 0` and empty or disconnected
`M`, and assumes no smoothness, triangulability or restriction on the characteristic. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate"]
theorem poincare_cup_product_nondegenerate
    {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {n : ℕ} (o : TauCeti.HomologicalOrientation M E n) (hn : Module.finrank ℝ E = n)
    (K : Type) [Field K] (p q : ℕ) (hpq : p + q = n) :
    let B := ModuleCat.of ℤ (ULift.{0} ℤ)
    let V := ModuleCat.of ℤ K
    let cup := (TopCat.of M).singularCup ℤ (R := B) (S := B) (T := B) (M := V) (N := V) (P := V)
      TauCeti.integralCoeffComul (ModuleCat.ofHom (LinearMap.mul' ℤ K)) p q n hpq
    let ev := o.evalFundamentalClass hn V (ContinuousMap.id M)
    (∀ α : (TopCat.of M).singularCohomology B ℤ V p, α ≠ 0 →
      ∃ β : (TopCat.of M).singularCohomology B ℤ V q, ev (cup α β) ≠ 0) ∧
    (∀ β : (TopCat.of M).singularCohomology B ℤ V q, β ≠ 0 →
      ∃ α : (TopCat.of M).singularCohomology B ℤ V p, ev (cup α β) ≠ 0) := by
  let B := ModuleCat.of ℤ (ULift.{0} ℤ)
  let V := ModuleCat.of ℤ K
  let X := TopCat.of M
  let S := TopCat.toSSet.obj X
  let i : B ≅ 𝟙_ (ModuleCat.{0} ℤ) :=
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso
  let μ : V ⊗ B ⟶ V := (V ◁ i.hom) ≫ (ρ_ V).hom
  let ν : V ⊗ V ⟶ V := ModuleCat.ofHom (LinearMap.mul' ℤ K)
  let _ : IsIso μ := by dsimp [μ]; infer_instance
  -- Transport cap duality from the tensor unit to the lifted integral chains.
  have hcoeff : TauCeti.integralCoeffComul ≫ (i.hom ⊗ₘ 𝟙 B) = (λ_ B).inv := by
    apply ModuleCat.hom_ext
    ext x
    change ((i.hom ⊗ₘ 𝟙 B) (TauCeti.integralCoeffComul.hom x)) = (λ_ B).inv x
    rw [TauCeti.integralCoeffComul_apply, map_smul,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.leftUnitor_inv_apply]
    change x.down • ((1 : ℤ) ⊗ₜ[ℤ] (⟨1⟩ : ULift ℤ)) = (1 : ℤ) ⊗ₜ[ℤ] (x : ULift ℤ)
    rw [← TensorProduct.tmul_smul]
    apply congrArg (fun z : ULift ℤ => (1 : ℤ) ⊗ₜ[ℤ] z)
    apply ULift.ext
    change x.down * 1 = x.down
    exact mul_one _
  let f := ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map i.hom).app S
  have hD : X.alexanderWhitneyDiagonal (λ_ B).inv =
      X.alexanderWhitneyDiagonal TauCeti.integralCoeffComul ≫
        HomologicalComplex.tensorHom f (𝟙 (S.chainComplex B)) := by
    change _ = _ ≫ (f ⊗ₘ 𝟙 (S.chainComplex B))
    have h := X.alexanderWhitney_coefficient_naturality X i.hom (𝟙 B)
    rw [TauCeti.alexanderWhitneyDiagonal_def, TauCeti.alexanderWhitneyDiagonal_def]
    simp only [f, S, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.assoc] at h ⊢
    rw [← h]
    rw [((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map
      (i.hom ⊗ₘ 𝟙 B)).naturality_assoc]
    rw [← NatTrans.comp_app_assoc, ← CategoryTheory.Functor.map_comp, hcoeff]
  have hcap (a b : ℕ) (hab : a + b = n) :
      Function.Bijective fun α : X.singularCohomology B ℤ V a =>
        (X.singularCap ℤ TauCeti.integralCoeffComul μ a b n hab α).hom
          (o.fundamentalClass hn) := by
    let e := X.singularCohomologyChainCoefficientIso ℤ V i a
    have he (α : X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ V a) :
        (X.singularCap ℤ TauCeti.integralCoeffComul μ a b n hab (e.hom α)).hom
            (o.fundamentalClass hn) =
          (X.singularCap ℤ (λ_ B).inv μ a b n hab α).hom (o.fundamentalClass hn) := by
      have hm := TauCeti.ChainComplex.cap_naturality
        (D := X.alexanderWhitneyDiagonal (λ_ B).inv) (a := S.chainComplexPairing μ)
        (X.alexanderWhitneyDiagonal TauCeti.integralCoeffComul) (S.chainComplexPairing μ)
        (𝟙 (S.chainComplex B)) f (𝟙 (S.chainComplex B)) (𝟙 (S.chainComplex V))
        (by rw [Category.id_comp]; exact hD)
        (by rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]) a b n hab α
      have hIdB := HomologicalComplex.homologyMap_id (K := S.chainComplex B) (i := n)
      have hIdV := HomologicalComplex.homologyMap_id (K := S.chainComplex V) (i := b)
      simp only [hIdB, hIdV, Category.comp_id] at hm
      rw [Category.id_comp] at hm
      rw [TopCat.singularCap_def, TopCat.singularCap_def]
      rw [show e.hom = X.singularCohomologyChainCoefficientMap ℤ V i.hom a from
        TopCat.singularCohomologyChainCoefficientIso_hom X ℤ V i a]
      exact congrArg (fun m => m.hom (o.fundamentalClass hn)) hm
    refine (Function.Bijective.of_comp_iff _ (ConcreteCategory.bijective_of_isIso e.hom)).mp ?_
    have h := poincareCapIsomorphism o hn K a b hab
    convert h using 1
    funext α
    exact he α
  let extend := ChainComplex.linearYonedaObjWhiskerLeft ℤ V (S.chainComplex B) ν ≫
    (TauCeti.ChainComplex.linearYonedaFunctor ℤ V).map (inv (S.chainComplexPairing μ)).op
  have hdetect (b : ℕ) (z : (S.chainComplex V).homology b) (hz : z ≠ 0) :
      ∃ β : X.singularCohomology B ℤ V b,
        (X.singularKronecker ℤ b (HomologicalComplex.homologyMap extend b β)).hom z ≠ 0 := by
    -- Detect the homology class by a field-linear cocycle, then restrict scalars.
    let W := ModuleCat.of K K
    let F := ModuleCat.restrictScalars (Int.castRingHom K)
    let iW : F.obj W ≅ V := (AddEquiv.refl K).toIntLinearEquiv.toModuleIso
    let C := S.chainComplex W
    let D := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj C
    let A := S.chainComplex V
    let c : D ≅ A := (SSet.chainComplexFunctorObjCompMapIso F W).app S ≪≫
      ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).mapIso iW).app S
    let hK := (C.sc b).leftHomologyData
    let hd := hK.map F
    let e : A.homology b ≅ F.obj hK.H :=
      HomologicalComplex.homologyMapIso c.symm b ≪≫ hd.homologyIso
    have hz' : (show hK.H from e.hom z) ≠ 0 := by
      intro h
      apply hz
      apply (ConcreteCategory.bijective_of_isIso e.hom).injective
      exact h.trans e.hom.hom.map_zero.symm
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero K hz'
    let l' : hK.H ⟶ W := ModuleCat.ofHom l
    let _ : CategoryTheory.Injective W :=
      Module.injective_object_of_injective_module K K (inj := Module.injective_of_isSemisimpleRing K K)
    let ψ : C.X b ⟶ W := CategoryTheory.Injective.factorThru (hK.π ≫ l') hK.i
    have hψ : hK.i ≫ ψ = hK.π ≫ l' :=
      CategoryTheory.Injective.comp_factorThru _ _
    have hψzero : C.d (b + 1) b ≫ ψ = 0 := by
      rw [← ChainComplex.prev ℕ b]
      change (C.sc b).f ≫ ψ = 0
      rw [← hK.f'_i, Category.assoc, hψ, hK.f'_π_assoc, Limits.zero_comp]
    let φ : A.X b ⟶ V := c.inv.f b ≫ F.map ψ ≫ iW.hom
    have hφ : A.d ((ComplexShape.up ℕ).next b) b ≫ φ = 0 := by
      rw [CochainComplex.next]
      change A.d (b + 1) b ≫ c.inv.f b ≫ F.map ψ ≫ iW.hom = 0
      rw [← c.inv.comm_assoc]
      change c.inv.f (b + 1) ≫ F.map (C.d (b + 1) b) ≫ F.map ψ ≫ iW.hom = 0
      rw [← F.map_comp_assoc, hψzero, F.map_zero, Limits.zero_comp, Limits.comp_zero]
    let A' := A.linearYonedaObj ℤ V
    let φCycle := TauCeti.ChainComplex.cocycleOfComp ℤ V φ hφ (𝟙 V)
    let γ := A'.homologyπ b φCycle
    have hγ : X.singularKronecker ℤ b γ = e.hom ≫ F.map l' ≫ iW.hom := by
      apply (cancel_epi (A.homologyπ b)).1
      rw [TopCat.singularKronecker_def]
      change A.homologyπ b ≫ TauCeti.ChainComplex.kronecker ℤ A V b (A'.homologyπ b φCycle) = _
      rw [TauCeti.ChainComplex.kronecker_homologyπ b φCycle,
        TauCeti.ChainComplex.iCycles_cocycleOfComp, Category.comp_id]
      let cycles := HomologicalComplex.cyclesMap c.inv b
      have hi : A.iCycles b ≫ c.inv.f b = cycles ≫ (D.sc b).iCycles :=
        (HomologicalComplex.cyclesMap_i c.inv b).symm
      have hp : A.homologyπ b ≫ HomologicalComplex.homologyMap c.inv b =
          cycles ≫ (D.sc b).homologyπ := HomologicalComplex.homologyπ_naturality c.inv b
      have hdi : hd.cyclesIso.hom ≫ F.map hK.i = (D.sc b).iCycles :=
        hd.cyclesIso_hom_comp_i
      have hdp : (D.sc b).homologyπ ≫ hd.homologyIso.hom =
          hd.cyclesIso.hom ≫ F.map hK.π := hd.homologyπ_comp_homologyIso_hom
      have hF : F.map hK.i ≫ F.map ψ = F.map hK.π ≫ F.map l' := by
        rw [← F.map_comp, ← F.map_comp, hψ]
      have hcycles : (D.sc b).iCycles ≫ F.map ψ ≫ iW.hom =
          (D.sc b).homologyπ ≫ hd.homologyIso.hom ≫ F.map l' ≫ iW.hom := by
        calc
          _ = (hd.cyclesIso.hom ≫ F.map hK.i) ≫ F.map ψ ≫ iW.hom :=
            congrArg (· ≫ F.map ψ ≫ iW.hom) hdi.symm
          _ = hd.cyclesIso.hom ≫ F.map hK.i ≫ F.map ψ ≫ iW.hom :=
            Category.assoc _ _ _
          _ = hd.cyclesIso.hom ≫ (F.map hK.i ≫ F.map ψ) ≫ iW.hom :=
            congrArg (hd.cyclesIso.hom ≫ ·) (Category.assoc _ _ _).symm
          _ = hd.cyclesIso.hom ≫ (F.map hK.π ≫ F.map l') ≫ iW.hom :=
            congrArg (fun m : F.obj hK.K ⟶ F.obj W => hd.cyclesIso.hom ≫ m ≫ iW.hom) hF
          _ = hd.cyclesIso.hom ≫ F.map hK.π ≫ F.map l' ≫ iW.hom :=
            congrArg (hd.cyclesIso.hom ≫ ·) (Category.assoc _ _ _)
          _ = (hd.cyclesIso.hom ≫ F.map hK.π) ≫ F.map l' ≫ iW.hom :=
            (Category.assoc _ _ _).symm
          _ = ((D.sc b).homologyπ ≫ hd.homologyIso.hom) ≫ F.map l' ≫ iW.hom :=
            congrArg (· ≫ F.map l' ≫ iW.hom) hdp.symm
          _ = _ := Category.assoc _ _ _
      calc
        A.iCycles b ≫ φ =
            cycles ≫ ((D.sc b).iCycles ≫ F.map ψ ≫ iW.hom) := by
          change A.iCycles b ≫ c.inv.f b ≫ F.map ψ ≫ iW.hom = _
          exact (reassoc_of% hi) (F.map ψ ≫ iW.hom)
        _ = cycles ≫ ((D.sc b).homologyπ ≫ hd.homologyIso.hom ≫ F.map l' ≫ iW.hom) :=
          congrArg (cycles ≫ ·) hcycles
        _ = A.homologyπ b ≫ HomologicalComplex.homologyMap c.inv b ≫
            hd.homologyIso.hom ≫ F.map l' ≫ iW.hom :=
          ((reassoc_of% hp) (hd.homologyIso.hom ≫ F.map l' ≫ iW.hom)).symm
        _ = A.homologyπ b ≫ (HomologicalComplex.homologyMap c.inv b ≫ hd.homologyIso.hom) ≫
            F.map l' ≫ iW.hom :=
          congrArg (A.homologyπ b ≫ ·) (Category.assoc _ _ _).symm
        _ = A.homologyπ b ≫ e.hom ≫ F.map l' ≫ iW.hom := rfl
    let η : B ⟶ V := ModuleCat.ofHom
      ((LinearMap.toSpanSingleton ℤ K (1 : K)).comp ULift.moduleEquiv.toLinearMap)
    let g : S.chainComplex B ⟶ A :=
      ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map η).app S
    let pull := (TauCeti.ChainComplex.linearYonedaFunctor ℤ V).map g.op
    let β := HomologicalComplex.homologyMap pull b γ
    -- Pulling back along 1 in each simplex summand and extending by multiplication
    -- recovers the original field-linear cochain.
    have hextChain :
        (inv (S.chainComplexPairing μ)).f b ≫ (V ◁ (g.f b ≫ φ)) ≫ ν = φ := by
      let m := S.chainComplexPairing μ
      have hm : (inv m).f b ≫ m.f b = 𝟙 _ := by
        rw [← HomologicalComplex.comp_f, IsIso.inv_hom_id, HomologicalComplex.id_f]
      have hμ (x : V) : (inv μ) x = x ⊗ₜ[ℤ] (⟨1⟩ : B) := by
        apply (ConcreteCategory.bijective_of_isIso μ).injective
        rw [← ConcreteCategory.comp_apply, IsIso.inv_hom_id, ConcreteCategory.id_apply]
        simp only [μ, ConcreteCategory.comp_apply]
        change x = (1 : ℤ) • x
        exact (one_smul ℤ x).symm
      apply SSet.chainComplex_hom_ext
      intro σ
      have hface : S.ιChainComplex (R := V) σ ≫ (inv m).f b =
          inv μ ≫ (V ◁ S.ιChainComplex (R := B) σ) := by
        apply (cancel_mono (m.f b)).mp
        simp only [Category.assoc, hm, Category.comp_id, m,
          SSet.whiskerLeft_ιChainComplex_chainComplexPairing_f, IsIso.inv_hom_id_assoc]
      have hc : S.ιChainComplex (R := V) σ ≫ c.inv.f b =
          iW.inv ≫ F.map (S.ιChainComplex (R := W) σ) := by
        change S.ιChainComplex (R := V) σ ≫
          ((((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map iW.inv).app S) ≫
            (SSet.chainComplexFunctorObjCompMapIso F W).inv.app S).f b = _
        rw [HomologicalComplex.comp_f, SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc,
          SSet.ιChainComplex_chainComplexFunctorObjCompMapIso_inv_app_f]
      have hφeval (x : V) :
          φ (S.ιChainComplex (R := V) σ x) = ψ (S.ιChainComplex (R := W) σ x) := by
        have h := ConcreteCategory.congr_hom hc x
        change c.inv.f b (S.ιChainComplex (R := V) σ x) = _ at h
        change iW.hom (F.map ψ (c.inv.f b (S.ιChainComplex (R := V) σ x))) = _
        rw [h]
        rfl
      change S.ιChainComplex (R := V) σ ≫ (inv m).f b ≫ _ = _
      rw [reassoc_of% hface, ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← Category.assoc (S.ιChainComplex (R := B) σ),
        show S.ιChainComplex (R := B) σ ≫ g.f b = η ≫ S.ιChainComplex (R := V) σ from
          SSet.ιChainComplex_chainComplexFunctor_map_app_f η σ]
      apply ModuleCat.hom_ext
      ext x
      change ν ((V ◁ ((η ≫ S.ιChainComplex (R := V) σ) ≫ φ)) ((inv μ) x)) =
        φ (S.ιChainComplex (R := V) σ x)
      rw [hμ, ModuleCat.MonoidalCategory.whiskerLeft_apply]
      change (x : K) * (φ (S.ιChainComplex (R := V) σ (η (⟨1⟩ : B))) : K) =
        φ (S.ιChainComplex (R := V) σ x)
      have hη : (η (⟨1⟩ : B) : K) = 1 := by
        change (1 : ℤ) • (1 : K) = 1
        exact one_smul ℤ (1 : K)
      rw [hη, hφeval, hφeval]
      change (x : K) • ψ.hom ((S.ιChainComplex (R := W) σ).hom 1) =
        ψ.hom ((S.ιChainComplex (R := W) σ).hom x)
      rw [← ψ.hom.map_smul, ← LinearMap.map_smul, smul_eq_mul, mul_one]
    have hext : HomologicalComplex.homologyMap extend b β = γ := by
      let t := pull ≫ extend
      have hφCycle : A'.iCycles b φCycle = φ := by
        rw [TauCeti.ChainComplex.iCycles_cocycleOfComp, Category.comp_id]
      have hc : HomologicalComplex.cyclesMap t b φCycle = φCycle := by
        apply HomologicalComplex.moduleCat_iCycles_injective A' b
        have hi := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i t b) φCycle
        change A'.iCycles b (HomologicalComplex.cyclesMap t b φCycle) =
          t.f b (A'.iCycles b φCycle) at hi
        refine hi.trans ?_
        rw [hφCycle]
        change (inv (S.chainComplexPairing μ)).f b ≫
          (ChainComplex.linearYonedaObjWhiskerLeft ℤ V (S.chainComplex B) ν).f b
            (g.f b ≫ φ) = φ
        have hwhisker := ChainComplex.linearYonedaObjWhiskerLeft_f_hom_apply
          (k := ℤ) (S.chainComplex B) ν b (g.f b ≫ φ)
        exact (congrArg ((inv (S.chainComplexPairing μ)).f b ≫ ·) hwhisker).trans hextChain
      have hπ := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality t b) φCycle
      have ht : HomologicalComplex.homologyMap t b γ =
          A'.homologyπ b (HomologicalComplex.cyclesMap t b φCycle) := hπ
      have hcomp := ConcreteCategory.congr_hom
        (HomologicalComplex.homologyMap_comp pull extend b) γ
      exact hcomp.symm.trans (ht.trans (congrArg (A'.homologyπ b) hc))
    refine ⟨β, ?_⟩
    rw [hext, hγ]
    exact hl
  have hleft (a b : ℕ) (hab : a + b = n)
      (α : X.singularCohomology B ℤ V a) (hα : α ≠ 0) :
      ∃ β : X.singularCohomology B ℤ V b,
        o.evalFundamentalClass hn V (ContinuousMap.id M)
          (X.singularCup ℤ TauCeti.integralCoeffComul ν a b n hab α β) ≠ 0 := by
    let cap := X.singularCap ℤ TauCeti.integralCoeffComul μ a b n hab
    have hz : (cap α).hom (o.fundamentalClass hn) ≠ 0 := by
      intro hzero
      apply hα
      apply (hcap a b hab).injective
      change (cap α).hom (o.fundamentalClass hn) = (cap 0).hom (o.fundamentalClass hn)
      rw [map_zero]
      exact hzero
    obtain ⟨β, hβ⟩ := hdetect b _ hz
    refine ⟨β, ?_⟩
    have h := TopCat.singularCap_comp_singularKronecker_of_isIso X ℤ
      TauCeti.integralCoeffComul μ ν a b n hab α β
    let γ := X.singularCup ℤ TauCeti.integralCoeffComul ν a b n hab α β
    have he : o.evalFundamentalClass hn V (ContinuousMap.id M) γ =
        (X.singularKronecker ℤ n γ).hom (o.fundamentalClass hn) := by
      have hEval := o.evalFundamentalClass_apply hn V (ContinuousMap.id M) γ
      rw [o.mapFundamentalClass_id hn] at hEval
      let _ : Subsingleton (Linear ℤ (ModuleCat.{0} ℤ)) := ⟨by
        rintro ⟨_, _, _⟩ ⟨_, _, _⟩
        congr
        exact Subsingleton.elim _ _⟩
      convert hEval using 1
      have hKronecker (L₁ L₂ : Linear ℤ (ModuleCat.{0} ℤ))
          (γ₁ : @TopCat.singularCohomology _ _ _ _ B ℤ _ L₁ V X n)
          (γ₂ : @TopCat.singularCohomology _ _ _ _ B ℤ _ L₂ V X n) (hγ : HEq γ₁ γ₂) :
          (@TopCat.singularKronecker _ _ _ _ B V X ℤ _ L₁ n γ₁).hom (o.fundamentalClass hn) =
          (@TopCat.singularKronecker _ _ _ _ B V X ℤ _ L₂ n γ₂).hom (o.fundamentalClass hn) := by
        cases Subsingleton.elim L₁ L₂
        cases hγ
        rfl
      exact hKronecker ModuleCat.instLinear Linear.preadditiveIntLinear γ γ HEq.rfl
    have hk := congrArg (fun m => m.hom (o.fundamentalClass hn)) h
    intro hzero
    apply hβ
    have hcomp := ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp
      (ChainComplex.linearYonedaObjWhiskerLeft ℤ V (S.chainComplex B) ν)
      ((TauCeti.ChainComplex.linearYonedaFunctor ℤ V).map (inv (S.chainComplexPairing μ)).op) b) β
    exact (congrArg (fun ψ : X.singularCohomology V ℤ V b => (X.singularKronecker ℤ b ψ).hom
      ((cap α).hom (o.fundamentalClass hn))) hcomp).trans
      (hk.trans (he.symm.trans hzero))
  dsimp only
  refine ⟨hleft p q hpq, ?_⟩
  intro β hβ
  have hqp : q + p = n := (Nat.add_comm q p).trans hpq
  obtain ⟨α, hα⟩ := hleft q p hqp β hβ
  refine ⟨α, ?_⟩
  intro hzero
  have hcomm : (β_ V V).hom ≫ ν = ν := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    exact mul_comm (y : K) (x : K)
  apply hα
  rw [X.singularCup_gradedComm ℤ TauCeti.integralCoeffComul_comm hcomm hpq α β]
  let ev := o.evalFundamentalClass hn V (ContinuousMap.id M)
  let γ := X.singularCup ℤ TauCeti.integralCoeffComul ν p q n hpq α β
  exact (map_zsmul ev ((-1 : ℤ) ^ (p * q)) γ).trans (show
    ((-1 : ℤ) ^ (p * q)) • ev γ = 0 from congrArg
      (fun a : V => ((-1 : ℤ) ^ (p * q)) • a) hzero |>.trans (smul_zero _))

end HodgeAtoms

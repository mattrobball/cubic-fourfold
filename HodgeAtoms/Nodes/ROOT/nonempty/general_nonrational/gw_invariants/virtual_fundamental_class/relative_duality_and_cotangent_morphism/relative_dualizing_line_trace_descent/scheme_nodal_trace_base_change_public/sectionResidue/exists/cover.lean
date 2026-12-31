module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.residue

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.chartMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulSequenceIdeal_eq_functionalRange
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Modules.Differentials.Restriction
import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.RingTheory.Unramified.Section.Basic

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TauCeti.AlgebraicGeometry
  _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp derivedStructureSheaf
  derivedPushforwardCompIso)
open scoped MonoidalCategory Pointwise TensorProduct

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "ω[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
set_option quotPrecheck false in
/-- The quotient map of `A` by the ideal of the sequence `r`. -/
local notation "quot[" A ", " r "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
  (Ideal.span (Set.range (dotProductEquiv A (Fin _) r)))))
set_option quotPrecheck false in
/-- The closed subscheme of `Spec A` cut out by the sequence `r`. -/
local notation "V[" A ", " r "]" => Spec (CommRingCat.of
  (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin _) r))))


set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "U[" X "]" => SheafOfModules.unit (X).ringCatSheaf


private theorem exists_etale_section_data {A B₀ : Type u} [CommRing A] [CommRing B₀]
    [Algebra A B₀] [Algebra.IsStandardSmoothOfRelativeDimension 1 A B₀] (σ : B₀ →ₐ[A] A) :
    ∃ (η : MvPolynomial (Fin 1) A →ₐ[A] B₀) (a₀ : A) (r : B₀),
      η.toRingHom.Etale ∧
      η (MvPolynomial.X 0 - MvPolynomial.C a₀) ∈ RingHom.ker σ ∧
      IsSMulRegular B₀ (η (MvPolynomial.X 0 - MvPolynomial.C a₀)) ∧
      σ r = 1 ∧
      r • RingHom.ker σ ≤ Ideal.span {η (MvPolynomial.X 0 - MvPolynomial.C a₀)} := by
  have : Algebra.IsStandardSmooth A B₀ :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  obtain ⟨η, hη⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 A B₀
  let algP : Algebra (MvPolynomial (Fin 1) A) B₀ := η.toRingHom.toAlgebra
  have hη_alg : Algebra.Etale (MvPolynomial (Fin 1) A) B₀ := hη
  have hη_ring : η.toRingHom.Etale := RingHom.etale_algebraMap.mpr hη_alg
  have : IsScalarTower A (MvPolynomial (Fin 1) A) B₀ :=
    .of_algebraMap_eq' η.comp_algebraMap.symm
  let ePoly := MvPolynomial.uniqueAlgEquiv A (Fin 1)
  set a₀ : A := σ (η (MvPolynomial.X 0))
  set u₀ : MvPolynomial (Fin 1) A := MvPolynomial.X 0 - MvPolynomial.C a₀
  have heu₀ : ePoly u₀ = Polynomial.X - Polynomial.C a₀ := by simp [ePoly, u₀]
  have hu₀_reg : IsSMulRegular (MvPolynomial (Fin 1) A) u₀ := fun p q hpq =>
    ePoly.injective <| (Polynomial.monic_X_sub_C a₀).isRegular.left
      (by simpa [heu₀] using congrArg ePoly hpq)
  have hpt : σ.comp (IsScalarTower.toAlgHom A (MvPolynomial (Fin 1) A) B₀) =
      (Polynomial.aeval a₀).comp ePoly.toAlgHom :=
    MvPolynomial.algHom_ext fun i => by fin_cases i; simp [ePoly, a₀]; rfl
  have hkerP :
      RingHom.ker (σ.comp (IsScalarTower.toAlgHom A (MvPolynomial (Fin 1) A) B₀)) =
        Ideal.span {u₀} := by
    rw [hpt]
    ext p
    rw [RingHom.mem_ker, Ideal.mem_span_singleton']
    constructor
    · intro hp
      have hp' : ePoly p ∈ RingHom.ker (Polynomial.evalRingHom a₀) := by
        simpa [RingHom.mem_ker, ← Polynomial.coe_aeval_eq_evalRingHom] using hp
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (Polynomial.ker_evalRingHom a₀ ▸ hp')
      exact ⟨ePoly.symm q, ePoly.injective (by simp [heu₀, hq])⟩
    · rintro ⟨q, rfl⟩
      simp [heu₀]
  obtain ⟨r, hr, hle⟩ := Algebra.FormallyUnramified.exists_smul_ker_le_map_ker
    (P := MvPolynomial (Fin 1) A) σ
    (Algebra.FinitePresentation.ker_fG_of_surjective σ fun y => ⟨algebraMap A B₀ y, σ.commutes y⟩)
  rw [hkerP, Ideal.map_span, Set.image_singleton] at hle
  have ht₀_mem : η u₀ ∈ RingHom.ker σ := by
    have hmem : u₀ ∈ RingHom.ker (σ.comp (IsScalarTower.toAlgHom A (MvPolynomial (Fin 1) A) B₀)) :=
      hkerP ▸ Ideal.mem_span_singleton_self u₀
    exact hmem
  have ht₀_reg : IsSMulRegular B₀ (η u₀) := hu₀_reg.of_flat
  exact ⟨η, a₀, r, hη_ring, ht₀_mem, ht₀_reg, hr, hle⟩

private theorem exists_kaehlerEquiv_of_etale_coord {R A B₀ B : Type u}
    [CommRing R] [CommRing A] [CommRing B₀] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B₀] [Algebra B₀ B] [Algebra A B]
    [IsScalarTower R A B] [IsScalarTower A B₀ B]
    (η : MvPolynomial (Fin 1) A →ₐ[A] B₀) (hη : η.toRingHom.Etale)
    (r : B₀) [IsLocalization.Away r B] (a₀ : A)
    (hD_vanish : ∀ y : A, KaehlerDifferential.D R B (algebraMap A B y) = 0) :
    ∃ eΩ : Ω[B⁄R] ≃ₗ[B] B,
      eΩ (KaehlerDifferential.D R B
        (algebraMap B₀ B (η (MvPolynomial.X 0 - MvPolynomial.C a₀)))) = 1 := by
  let algPV : Algebra (MvPolynomial (Fin 1) A) B₀ := η.toRingHom.toAlgebra
  have hη_et : Algebra.Etale (MvPolynomial (Fin 1) A) B₀ := RingHom.etale_algebraMap.mp hη
  let algPB : Algebra (MvPolynomial (Fin 1) A) B :=
    ((algebraMap B₀ B).comp η.toRingHom).toAlgebra
  have : IsScalarTower A (MvPolynomial (Fin 1) A) B :=
    .of_algebraMap_eq' (by
      ext y
      change algebraMap A B y = algebraMap B₀ B (η (algebraMap A (MvPolynomial (Fin 1) A) y))
      rw [η.commutes, ← IsScalarTower.algebraMap_apply])
  have : IsScalarTower (MvPolynomial (Fin 1) A) B₀ B :=
    .of_algebraMap_eq' rfl
  let dW : Derivation A B Ω[B⁄R] :=
    { (KaehlerDifferential.D R B).toLinearMap.toAddMonoidHom with
      map_one_eq_zero' := (KaehlerDifferential.D R B).map_one_eq_zero
      leibniz' := (KaehlerDifferential.D R B).leibniz
      map_smul' := fun y b => by
        change KaehlerDifferential.D R B (y • b) = y • KaehlerDifferential.D R B b
        rw [Algebra.smul_def, ← IsScalarTower.algebraMap_smul B y, Derivation.leibniz,
          hD_vanish y, smul_zero, add_zero] }
  let eRA : Ω[B⁄R] ≃ₗ[B] Ω[B⁄A] :=
    LinearEquiv.ofLinearMap (KaehlerDifferential.map R A B B) dW.liftKaehlerDifferential
      (LinearMap.ext fun ω => by
        have hω : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D A B)) := by
          rw [KaehlerDifferential.span_range_derivation]; trivial
        induction hω using Submodule.span_induction with
        | mem _ h => obtain ⟨b, rfl⟩ := h; simp [dW]
        | zero => simp
        | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy]
        | smul _ _ _ hx => rw [map_smul, map_smul, hx])
      (LinearMap.ext fun ω => by
        have hω : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D R B)) := by
          rw [KaehlerDifferential.span_range_derivation]; trivial
        induction hω using Submodule.span_induction with
        | mem _ h => obtain ⟨b, rfl⟩ := h; simp [dW]
        | zero => simp
        | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy]
        | smul _ _ _ hx => rw [map_smul, map_smul, hx])
  have : Algebra.FormallyEtale B₀ B :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers r)
  have : Algebra.FormallyEtale (MvPolynomial (Fin 1) A) B :=
    Algebra.FormallyEtale.comp (MvPolynomial (Fin 1) A) B₀ B
  let eP : Ω[MvPolynomial (Fin 1) A⁄A] ≃ₗ[MvPolynomial (Fin 1) A] MvPolynomial (Fin 1) A :=
    (KaehlerDifferential.mvPolynomialEquiv A (Fin 1)).trans
      ((Finsupp.linearEquivFunOnFinite (MvPolynomial (Fin 1) A) (MvPolynomial (Fin 1) A) (Fin 1)).trans
        (LinearEquiv.funUnique (Fin 1) (MvPolynomial (Fin 1) A) (MvPolynomial (Fin 1) A)))
  let eAB : Ω[B⁄A] ≃ₗ[B] B :=
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A (MvPolynomial (Fin 1) A) B).symm.trans
      ((eP.baseChange (MvPolynomial (Fin 1) A) B _ _).trans
        (TensorProduct.AlgebraTensorModule.rid (MvPolynomial (Fin 1) A) B B))
  let eΩ : Ω[B⁄R] ≃ₗ[B] B := eRA.trans eAB
  refine ⟨eΩ, ?_⟩
  have ht_eq : algebraMap B₀ B (η (MvPolynomial.X 0 - MvPolynomial.C a₀)) =
      algebraMap (MvPolynomial (Fin 1) A) B (MvPolynomial.X 0) - algebraMap A B a₀ := by
    rw [map_sub, map_sub, ← MvPolynomial.algebraMap_eq, η.commutes, ← IsScalarTower.algebraMap_apply A B₀ B]
    rfl
  have hDt : KaehlerDifferential.D A B (algebraMap B₀ B (η (MvPolynomial.X 0 - MvPolynomial.C a₀))) =
      KaehlerDifferential.D A B (algebraMap (MvPolynomial (Fin 1) A) B (MvPolynomial.X 0)) := by
    rw [ht_eq, map_sub, Derivation.map_algebraMap, sub_zero]
  have heRA : eRA (KaehlerDifferential.D R B (algebraMap B₀ B (η (MvPolynomial.X 0 - MvPolynomial.C a₀)))) =
      KaehlerDifferential.D A B (algebraMap B₀ B (η (MvPolynomial.X 0 - MvPolynomial.C a₀))) :=
    KaehlerDifferential.map_D R A B B _
  rw [show eΩ _ = eAB (eRA _) from rfl, heRA, hDt]
  dsimp only [eAB]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearEquiv.baseChange_tmul]
  have heP : eP (KaehlerDifferential.D A (MvPolynomial (Fin 1) A) (MvPolynomial.X 0)) = 1 := by
    dsimp only [eP]
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
    change ((KaehlerDifferential.mvPolynomialBasis A (Fin 1)).repr
      (KaehlerDifferential.D A (MvPolynomial (Fin 1) A) (MvPolynomial.X 0))) 0 = 1
    rw [KaehlerDifferential.mvPolynomialBasis_repr_D_X, Finsupp.single_eq_same]
  rw [heP]
  exact (TensorProduct.AlgebraTensorModule.rid_tmul B (1 : MvPolynomial (Fin 1) A) (1 : B)).trans
    (one_smul _ _)

private theorem exists_nodalFrameOfDifferential_of_kaehlerEquiv {R : Type u} [CommRing R]
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    {B : CommRingCat.{u}} [Algebra R B]
    (j : Spec B ⟶ f.smoothLocus.toScheme) [IsOpenImmersion j]
    (hj : j ≫ f.smoothLocus.ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (t : B) (eΩ : Ω[B⁄R] ≃ₗ[B] B) (heΩ : eΩ (KaehlerDifferential.D R B t) = 1) :
    ∃ ℓ : (pullback (j ≫ f.smoothLocus.ι)).obj ω[f] ≅ tilde (ModuleCat.of B B),
      IsNodalFrameOfDifferential f j
        ((Scheme.Modules.pullbackCongr (rfl : j ≫ f.smoothLocus.ι = j ≫ f.smoothLocus.ι).symm).app
          ω[f] ≪≫ ℓ) t := by
  let _ : f.smoothLocus.toScheme.Over (Spec (CommRingCat.of R)) := ⟨f.smoothLocus.ι ≫ f⟩
  have _ : j.IsOver (Spec (CommRingCat.of R)) := ⟨by
    change j ≫ f.smoothLocus.ι ≫ f = Spec B ↘ Spec (CommRingCat.of R)
    rw [hj, specOverSpec_over]⟩
  let iso_sm := schemeNodalDualizingLine_smoothLocusIso (𝟙 _) f f (Category.comp_id f)
  obtain ⟨e_pair, he_pair⟩ :=
    HodgeAtoms.schemeDifferentialPair_overSpec_iso_relativeDifferentials
      f.smoothLocus.toScheme (f.smoothLocus.ι ≫ f) rfl
  let e_tilde : tilde (ModuleCat.of B Ω[B⁄R]) ≅ tilde (ModuleCat.of B B) :=
    { hom := tilde.map eΩ.toModuleIso.hom
      inv := tilde.map eΩ.toModuleIso.inv
      hom_inv_id := by rw [← tilde.map_comp, Iso.hom_inv_id, tilde.map_id]
      inv_hom_id := by rw [← tilde.map_comp, Iso.inv_hom_id, tilde.map_id] }
  let τ : (pullback j).obj (relativeDifferentialSheaf (f.smoothLocus.ι ≫ f)) ≅
      tilde (ModuleCat.of B B) :=
    (pullback j).mapIso e_pair ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback j).app
        (f.smoothLocus.toScheme.relativeDifferentials R)).symm ≪≫
      relativeDifferentialsRestrictIso R j ≪≫
      relativeDifferentialsSpecIso R B ≪≫
      e_tilde
  let ℓ : (pullback (j ≫ f.smoothLocus.ι)).obj ω[f] ≅ tilde (ModuleCat.of B B) :=
    ((pullbackComp j f.smoothLocus.ι).app ω[f]).symm ≪≫
      (pullback j).mapIso iso_sm ≪≫ τ
  refine ⟨ℓ, ?_⟩
  refine (isNodalFrameOfDifferential_iff f j _ t).mpr ((isFrameOfSection_iff j _ _).mpr ?_)
  have hcongr : (pullbackComp j f.smoothLocus.ι).app ω[f] ≪≫
      (Scheme.Modules.pullbackCongr (rfl : j ≫ f.smoothLocus.ι = j ≫ f.smoothLocus.ι).symm).app
        ω[f] ≪≫ ℓ =
      (pullback j).mapIso iso_sm ≪≫ τ := by
    ext1
    simp only [ℓ, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
      Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
      Category.id_comp]
    rw [← Category.assoc ((pullbackComp j f.smoothLocus.ι).hom.app ω[f]),
      Iso.hom_inv_id_app, Category.id_comp]
  refine (congrArg (fun e : (pullback j).obj ((pullback f.smoothLocus.ι).obj ω[f]) ≅ tilde (ModuleCat.of B B) =>
    e.hom.app ⊤ (j.pullbackSectionsLE ((pullback f.smoothLocus.ι).obj ω[f]) (j ''ᵁ ⊤) ⊤
      (j.preimage_image_eq ⊤).ge
      (iso_sm.inv.val.app (op (j ''ᵁ ⊤)) (affineChartDifferential (f.smoothLocus.ι ≫ f) j t))))
    hcongr).trans ?_
  have h1 : ((pullback j).map iso_sm.hom).app ⊤
      (j.pullbackSectionsLE ((pullback f.smoothLocus.ι).obj ω[f]) (j ''ᵁ ⊤) ⊤
        (j.preimage_image_eq ⊤).ge
        (iso_sm.inv.val.app (op (j ''ᵁ ⊤)) (affineChartDifferential (f.smoothLocus.ι ≫ f) j t))) =
      j.pullbackSectionsLE (relativeDifferentialSheaf (f.smoothLocus.ι ≫ f)) (j ''ᵁ ⊤) ⊤
        (j.preimage_image_eq ⊤).ge (affineChartDifferential (f.smoothLocus.ι ≫ f) j t) := by
    refine (Scheme.Hom.pullbackSectionsLE_naturality j ((pullback f.smoothLocus.ι).obj ω[f])
      (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge iso_sm.hom _).trans ?_
    exact congrArg (j.pullbackSectionsLE (relativeDifferentialSheaf (f.smoothLocus.ι ≫ f))
      (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge)
      (congr($(iso_sm.inv_hom_id).val.app (op (j ''ᵁ ⊤)) _))
  have h2 : ((pullback j).map e_pair.hom).app ⊤
      (j.pullbackSectionsLE (relativeDifferentialSheaf (f.smoothLocus.ι ≫ f)) (j ''ᵁ ⊤) ⊤
        (j.preimage_image_eq ⊤).ge (affineChartDifferential (f.smoothLocus.ι ≫ f) j t)) =
      j.pullbackSectionsLE (f.smoothLocus.toScheme.relativeDifferentials R) (j ''ᵁ ⊤) ⊤
        (j.preimage_image_eq ⊤).ge
        ((f.smoothLocus.toScheme.universalDerivation R).d (affineChartSection j t)) := by
    refine (Scheme.Hom.pullbackSectionsLE_naturality j
      (relativeDifferentialSheaf (f.smoothLocus.ι ≫ f))
      (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge e_pair.hom _).trans ?_
    exact congrArg (j.pullbackSectionsLE (f.smoothLocus.toScheme.relativeDifferentials R)
      (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge)
      (by rw [affineChartDifferential_eq]; exact he_pair (op (j ''ᵁ ⊤)) (affineChartSection j t))
  have h3 : (((Scheme.Modules.restrictFunctorIsoPullback j).inv.app
      (f.smoothLocus.toScheme.relativeDifferentials R)).app ⊤)
      (j.pullbackSectionsLE (f.smoothLocus.toScheme.relativeDifferentials R)
        (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge
        ((f.smoothLocus.toScheme.universalDerivation R).d (affineChartSection j t))) =
      ((f.smoothLocus.toScheme.universalDerivation R).d (affineChartSection j t)) := by
    have hfwd := Scheme.Modules.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv
      (f.smoothLocus.toScheme.relativeDifferentials R) j ⊤
      ((f.smoothLocus.toScheme.universalDerivation R).d (affineChartSection j t))
    exact (congrArg (((Scheme.Modules.restrictFunctorIsoPullback j).inv.app
      (f.smoothLocus.toScheme.relativeDifferentials R)).app ⊤) hfwd.symm).trans
      (congr($(((Scheme.Modules.restrictFunctorIsoPullback j).app
        (f.smoothLocus.toScheme.relativeDifferentials R)).hom_inv_id).app ⊤ _))
  have hsec_t : (j.appIso ⊤).hom (affineChartSection j t) = (Scheme.ΓSpecIso B).inv t := by
    rw [affineChartSection_eq]
    exact ConcreteCategory.congr_hom (j.appIso ⊤).inv_hom_id ((Scheme.ΓSpecIso B).inv t)
  have h4 : (relativeDifferentialsRestrictIso R j).hom.app ⊤
      ((f.smoothLocus.toScheme.universalDerivation R).d (affineChartSection j t)) =
      ((Spec B).universalDerivation R).d ((Scheme.ΓSpecIso B).inv t) :=
    (relativeDifferentialsRestrictIso_hom_app_d R j ⊤ (affineChartSection j t)).trans
      (congrArg ((Spec B).universalDerivation R).d hsec_t)
  have h5 : (relativeDifferentialsSpecIso R B).hom.app ⊤
      (((Spec B).universalDerivation R).d ((Scheme.ΓSpecIso B).inv t)) =
      tilde.toOpen (ModuleCat.of B Ω[B⁄R]) ⊤ (KaehlerDifferential.D R B t) := by
    have hd := relativeDifferentialsSpecIso_hom_app_d R B ⊤ t
    have htop_id : ((Spec B).presheaf.map (homOfLE (le_top : (⊤ : (Spec B).Opens) ≤ ⊤)).op).hom
        ((Scheme.ΓSpecIso B).inv.hom t) = (Scheme.ΓSpecIso B).inv.hom t := by
      rw [Subsingleton.elim (homOfLE (le_top : (⊤ : (Spec B).Opens) ≤ ⊤)) (𝟙 _), op_id,
        CategoryTheory.Functor.map_id]
      rfl
    rw [htop_id] at hd
    exact hd
  have h6 : e_tilde.hom.app ⊤
      (tilde.toOpen (ModuleCat.of B Ω[B⁄R]) ⊤ (KaehlerDifferential.D R B t)) =
      tilde.toOpen (ModuleCat.of B B) ⊤ (1 : B) :=
    (congr($(tilde.toOpen_map_app eΩ.toModuleIso.hom ⊤) (KaehlerDifferential.D R B t))).trans
      (congrArg (tilde.toOpen (ModuleCat.of B B) ⊤) heΩ)
  have hcomp : ((pullback j).mapIso iso_sm ≪≫ τ).hom.app ⊤
      (j.pullbackSectionsLE ((pullback f.smoothLocus.ι).obj ω[f]) (j ''ᵁ ⊤) ⊤
        (j.preimage_image_eq ⊤).ge
        (iso_sm.inv.val.app (op (j ''ᵁ ⊤)) (affineChartDifferential (f.smoothLocus.ι ≫ f) j t))) =
      e_tilde.hom.app ⊤ ((relativeDifferentialsSpecIso R B).hom.app ⊤
        ((relativeDifferentialsRestrictIso R j).hom.app ⊤
          (((Scheme.Modules.restrictFunctorIsoPullback j).inv.app
            (f.smoothLocus.toScheme.relativeDifferentials R)).app ⊤
            (((pullback j).map e_pair.hom).app ⊤
              (((pullback j).map iso_sm.hom).app ⊤
                (j.pullbackSectionsLE ((pullback f.smoothLocus.ι).obj ω[f]) (j ''ᵁ ⊤) ⊤
                  (j.preimage_image_eq ⊤).ge
                  (iso_sm.inv.val.app (op (j ''ᵁ ⊤))
                    (affineChartDifferential (f.smoothLocus.ι ≫ f) j t)))))))) := rfl
  refine hcomp.trans ?_
  refine (congrArg (fun u => e_tilde.hom.app ⊤ ((relativeDifferentialsSpecIso R B).hom.app ⊤
    ((relativeDifferentialsRestrictIso R j).hom.app ⊤
      (((Scheme.Modules.restrictFunctorIsoPullback j).inv.app _).app ⊤
        (((pullback j).map e_pair.hom).app ⊤ u))))) h1).trans ?_
  refine (congrArg (fun u => e_tilde.hom.app ⊤ ((relativeDifferentialsSpecIso R B).hom.app ⊤
    ((relativeDifferentialsRestrictIso R j).hom.app ⊤
      (((Scheme.Modules.restrictFunctorIsoPullback j).inv.app _).app ⊤ u)))) h2).trans ?_
  refine (congrArg (fun u => e_tilde.hom.app ⊤ ((relativeDifferentialsSpecIso R B).hom.app ⊤
    ((relativeDifferentialsRestrictIso R j).hom.app ⊤ u))) h3).trans ?_
  refine (congrArg (fun u => e_tilde.hom.app ⊤ ((relativeDifferentialsSpecIso R B).hom.app ⊤ u)) h4).trans ?_
  exact (congrArg (e_tilde.hom.app ⊤) h5).trans h6

/-- A section through the smooth locus has local equations with differential frames. -/
theorem sectionResidueChart_cover {R : Type u} [CommRing R] {C : Scheme.{u}}
    (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f] (s : Spec (CommRingCat.of R) ⟶ C)
    (hs : s ≫ f = 𝟙 _) (hsm : ∀ x, s x ∈ f.smoothLocus)
    (x : Spec (CommRingCat.of R)) :
    ∃ (B : CommRingCat.{u}) (a : Spec B ⟶ C) (_ : IsOpenImmersion a) (z : Spec B),
      a z = s x ∧ ∃ (j : Spec B ⟶ f.smoothLocus.toScheme) (_ : IsOpenImmersion j)
      (e : a = j ≫ f.smoothLocus.ι) (t : B)
      (k : V[B, fun _ : Fin 1 => t] ⟶ Spec (CommRingCat.of R))
      (sq : IsPullback k quot[B, fun _ : Fin 1 => t] s a)
      (ℓ : (pullback a).obj ω[f] ≅ tilde (ModuleCat.of B B)),
      t ∈ nonZeroDivisors B ∧
      IsNodalFrameOfDifferential f j ((Scheme.Modules.pullbackCongr e.symm).app ω[f] ≪≫ ℓ) t := by
  let S : Scheme.{u} := Spec (CommRingCat.of R)
  have : IsSeparated f := inferInstance
  have : IsClosedImmersion s := s.isClosedImmersion_of_comp_eq_id hs
  have : AtWorstNodalOfRelativeDimensionOne f :=
    (inferInstance : PrestableFamily f).atWorstNodalOfRelativeDimensionOne
  have : SmoothOfRelativeDimension 1 (f.smoothLocus.ι ≫ f) :=
    f.smoothOfRelativeDimension_smoothLocus_ι_comp
  have hsf : ∀ y : S, f (s y) = y := fun y => by
    simp [← Scheme.Hom.comp_apply, hs]
  obtain ⟨W₂, V₂, hV₂_sm, hxV₂, e₂, h₂⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension_of_comp_ι f
      f.smoothLocus 1 (hsm x)
  have hxW₂ : x ∈ W₂.val := by simpa [hsf] using e₂ hxV₂
  obtain ⟨c_top, hc_top_le, hxc_top⟩ :=
    (isAffineOpen_top S).exists_basicOpen_le (V := W₂.val ⊓ s ⁻¹ᵁ V₂.val)
      ⟨x, ⟨hxW₂, hxV₂⟩⟩ trivial
  have hW_top_le_W₂ : S.basicOpen c_top ≤ W₂.val := hc_top_le.trans inf_le_left
  have hW_top_le_sV₂ : S.basicOpen c_top ≤ s ⁻¹ᵁ V₂.val := hc_top_le.trans inf_le_right
  set c : Γ(S, W₂) := S.presheaf.map W₂.val.leTop.op c_top
  set W : S.Opens := S.basicOpen c
  have hW_eq_top : W = S.basicOpen c_top := by
    dsimp only [W, c]
    rw [Scheme.basicOpen_res]
    exact inf_eq_right.mpr hW_top_le_W₂
  have hxW : x ∈ W := hW_eq_top.symm ▸ hxc_top
  have hW_le_sV₂ : W ≤ s ⁻¹ᵁ V₂.val := hW_eq_top ▸ hW_top_le_sV₂
  set V : C.Opens := C.basicOpen (f.appLE W₂ V₂ e₂ c)
  have hVa : IsAffineOpen V := V₂.property.basicOpen _
  have hV_eq : V = V₂.val ⊓ f ⁻¹ᵁ W := Scheme.basicOpen_appLE f V₂ W₂ e₂ c
  have hV_le_V₂ : V ≤ V₂.val := hV_eq ▸ inf_le_left
  have eVW : V ≤ f ⁻¹ᵁ W := hV_eq ▸ inf_le_right
  have hsV : s ⁻¹ᵁ V = W := by
    ext y
    simp only [SetLike.mem_coe, Scheme.Hom.mem_preimage, hV_eq, Opens.mem_inf, hsf]
    exact ⟨And.right, fun hy => ⟨hW_le_sV₂ hy, hy⟩⟩
  have hstd : (f.appLE W V eVW).hom.IsStandardSmoothOfRelativeDimension 1 := by
    have := V₂.property.isLocalization_basicOpen (f.appLE W₂ V₂ e₂ c)
    have := W₂.property.isLocalization_basicOpen c
    rw [W₂.property.appLE_eq_away_map f V₂.property]
    exact (RingHom.isStandardSmoothOfRelativeDimension_localizationPreserves 1).away _ _ _ _ h₂
  have hσ_comp : f.appLE W V eVW ≫ s.appLE V W hsV.ge = 𝟙 _ := by
    rw [Scheme.Hom.appLE_comp_appLE]
    exact Scheme.Hom.appLE_eq_id_of_eq_id hs _ _
  let algWV : Algebra Γ(S, W) Γ(C, V) := (f.appLE W V eVW).hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 Γ(S, W) Γ(C, V) := hstd
  let σ : Γ(C, V) →ₐ[Γ(S, W)] Γ(S, W) :=
    { (s.appLE V W hsV.ge).hom with
      commutes' := fun y => congr($hσ_comp y) }
  have hσ_apply : ∀ b : Γ(C, V), σ b = s.appLE V W hsV.ge b := fun _ => rfl
  obtain ⟨η, a₀, r, hη, ht₀_mem, ht₀_reg, hr, hle⟩ := exists_etale_section_data σ
  set t₀ : Γ(C, V) := η (MvPolynomial.X 0 - MvPolynomial.C a₀)
  set U : C.Opens := C.basicOpen r
  have hUa : IsAffineOpen U := hVa.basicOpen r
  have hUV : U ≤ V := C.basicOpen_le r
  have hU_sm : U ≤ f.smoothLocus := hUV.trans (hV_le_V₂.trans hV₂_sm)
  have hsxU : s x ∈ U := by
    have hxr : x ∈ S.basicOpen (s.appLE V W hsV.ge r) := by
      rw [← hσ_apply, hr, Scheme.basicOpen_of_isUnit _ isUnit_one]
      exact hxW
    rw [Scheme.basicOpen_appLE] at hxr
    exact hxr.2
  let B : CommRingCat.{u} := Γ(C, U)
  let algVB : Algebra Γ(C, V) B := (C.presheaf.map (homOfLE hUV).op).hom.toAlgebra
  have hLocVB : IsLocalization.Away r B := hVa.isLocalization_basicOpen r
  have : Module.Flat Γ(C, V) B := IsLocalization.flat B (Submonoid.powers r)
  let t : B := algebraMap Γ(C, V) B t₀
  have ht_reg : IsSMulRegular B t := ht₀_reg.of_flat
  have ht_nzd : t ∈ nonZeroDivisors B :=
    mem_nonZeroDivisors_iff.mpr
      ⟨fun y hy => ht_reg (show t • y = t • 0 by rw [smul_eq_mul, smul_eq_mul, mul_zero]; exact hy),
       fun y hy => ht_reg (show t • y = t • 0 by rw [smul_eq_mul, smul_eq_mul, mul_zero, mul_comm]; exact hy)⟩
  have hkerV : s.ker.ideal ⟨V, hVa⟩ = RingHom.ker σ := by
    rw [Scheme.Hom.ker_apply]
    have hres : Function.Injective (S.presheaf.map (homOfLE hsV.ge).op) := by
      rw [Subsingleton.elim (homOfLE hsV.ge) (eqToHom hsV.symm)]
      exact (ConcreteCategory.bijective_of_isIso _).1
    exact (RingHom.ker_comp_of_injective (s.app V).hom hres).symm
  have hkerU : s.ker.ideal ⟨U, hUa⟩ = Ideal.span {t} := by
    change s.ker.ideal (C.affineBasicOpen (U := ⟨V, hVa⟩) r) = Ideal.span {t}
    rw [← s.ker.map_ideal_basicOpen, hkerV]
    exact Ideal.map_algebraMap_away_eq_span_singleton ht₀_mem hle
  have hrange_le : Set.range hUa.fromSpec ⊆ Set.range f.smoothLocus.ι := by
    rw [hUa.range_fromSpec, Scheme.Opens.range_ι]
    exact hU_sm
  let j : Spec B ⟶ f.smoothLocus.toScheme :=
    IsOpenImmersion.lift f.smoothLocus.ι hUa.fromSpec hrange_le
  have ha_eq : j ≫ f.smoothLocus.ι = hUa.fromSpec := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion hUa.fromSpec := hUa.isOpenImmersion_fromSpec
  have : IsOpenImmersion j := IsOpenImmersion.of_comp j f.smoothLocus.ι
  let a : Spec B ⟶ C := j ≫ f.smoothLocus.ι
  have : IsOpenImmersion a := inferInstance
  obtain ⟨z, hz⟩ : s x ∈ Set.range a := by
    rw [show a = hUa.fromSpec from ha_eq, hUa.range_fromSpec]
    exact hsxU
  let I_t : Ideal B := Ideal.span (Set.range (dotProductEquiv B (Fin 1) fun _ : Fin 1 => t))
  have hIt : I_t = Ideal.span {t} := by
    dsimp only [I_t]
    rw [koszulSequenceIdeal_eq_functionalRange]
    simp [Ideal.ofList]
  let quot_t : V[B, fun _ : Fin 1 => t] ⟶ Spec B := quot[B, fun _ : Fin 1 => t]
  have : IsClosedImmersion quot_t :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have htop_le : (⊤ : (Spec B).Opens) ≤ a ⁻¹ᵁ U := by
    intro p _
    show a p ∈ (U : Set C)
    rw [show a = hUa.fromSpec from ha_eq, ← hUa.range_fromSpec]
    exact ⟨p, rfl⟩
  have hker_eq : s.ker.comap a = quot_t.ker := by
    apply Scheme.IdealSheafData.ext_of_isAffine
    rw [Scheme.IdealSheafData.ideal_comap_of_le s.ker a ⟨U, hUa⟩ ⟨⊤, isAffineOpen_top (Spec B)⟩
      htop_le]
    have happ : a.appLE U ⊤ htop_le = (Scheme.ΓSpecIso B).inv := by
      have hsub : ∀ (g₁ g₂ : Spec B ⟶ C) (hg : g₁ = g₂) (h₁ : ⊤ ≤ g₁ ⁻¹ᵁ U) (h₂ : ⊤ ≤ g₂ ⁻¹ᵁ U),
          g₁.appLE U ⊤ h₁ = g₂.appLE U ⊤ h₂ := by
        rintro g₁ _ rfl h₁ h₂; rfl
      rw [hsub a hUa.fromSpec ha_eq htop_le (by rw [← ha_eq]; exact htop_le)]
      exact hUa.fromSpec_appLE_self _
    rw [happ, hkerU, Stacks.AlgebraicGeometry.Scheme.ker_SpecMap]
    simp only [Scheme.IdealSheafData.ofIdealTop_ideal, CommRingCat.hom_ofHom,
      Ideal.mk_ker]
    have hmap_id : ((Spec B).presheaf.map (homOfLE (le_top : (⊤ : (Spec B).Opens) ≤ ⊤)).op).hom =
        RingHom.id _ := by
      rw [Subsingleton.elim (homOfLE (le_top : (⊤ : (Spec B).Opens) ≤ ⊤)) (𝟙 _), op_id,
        CategoryTheory.Functor.map_id]
      rfl
    rw [hmap_id, Ideal.map_id, ← hIt]
  have hle_ker : s.ker ≤ (quot_t ≫ a).ker := by
    rw [← Scheme.IdealSheafData.map_ker, Scheme.IdealSheafData.le_map_iff_comap_le, hker_eq]
  let k : V[B, fun _ : Fin 1 => t] ⟶ S := IsClosedImmersion.lift s (quot_t ≫ a) hle_ker
  have sq : IsPullback k quot_t s a :=
    (AlgebraicGeometry.isPullback_of_isClosedImmersion quot_t s k a
      (IsClosedImmersion.lift_fac s (quot_t ≫ a) hle_ker).symm hker_eq).flip
  let _ : C.Over S := ⟨f⟩
  let algRB : Algebra R B := ((C.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  have hj_over : j ≫ f.smoothLocus.ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
    rw [← Category.assoc, ha_eq]
    refine (IsAffineOpen.fromSpec_comp_eq_SpecMap f hUa).trans ?_
    congr 1
    exact (Scheme.baseRingToStructurePresheaf_app_eq_appLE R C U).symm
  let algRW : Algebra R Γ(S, W) := ((S.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  let algWB : Algebra Γ(S, W) B :=
    (f.appLE W V eVW ≫ C.presheaf.map (homOfLE hUV).op).hom.toAlgebra
  have hSS : (S ↘ S) = 𝟙 S := by
    rw [specOverSpec_over]
    exact Spec.map_id _
  have hid_appLE : Scheme.Hom.appLE (𝟙 S) ⊤ W le_top = S.presheaf.map (homOfLE le_top).op := by
    simp [Scheme.Hom.appLE]
  have : IsScalarTower Γ(S, W) Γ(C, V) B := .of_algebraMap_eq' rfl
  have : IsScalarTower R Γ(S, W) B :=
    .of_algebraMap_eq' (by
      ext y
      change (C.baseRingToStructurePresheaf R).app (op U) y =
        (f.appLE W V eVW ≫ C.presheaf.map (homOfLE hUV).op)
          ((S.baseRingToStructurePresheaf R).app (op W) y)
      rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE,
        Scheme.baseRingToStructurePresheaf_app_eq_appLE]
      change ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U le_top) y =
        ((Scheme.ΓSpecIso (.of R)).inv ≫ (S ↘ S).appLE ⊤ W le_top ≫
          f.appLE W V eVW ≫ C.presheaf.map (homOfLE hUV).op) y
      congr 2
      rw [hSS, hid_appLE]
      congr 1
      rw [← Category.assoc, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map])
  have hD_vanish_W : ∀ y : Γ(S, W), KaehlerDifferential.D R B (algebraMap Γ(S, W) B y) = 0 := by
    let cR : R := (Scheme.ΓSpecIso (.of R)).hom c_top
    have hcR_eq : (Scheme.ΓSpecIso (.of R)).inv cR = c_top :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).hom_inv_id c_top
    have h1 : IsLocalization.Away c_top Γ(S, S.basicOpen c_top) :=
      (isAffineOpen_top S).isLocalization_basicOpen c_top
    have h_ring : (S.presheaf.map (homOfLE (S.basicOpen_le c_top)).op).hom.comp
        (Scheme.ΓSpecIso (.of R)).inv.hom =
        (S.presheaf.map (eqToHom hW_eq_top.symm).op).hom.comp (algebraMap R Γ(S, W)) := by
      ext r'
      change S.presheaf.map (homOfLE (S.basicOpen_le c_top)).op ((Scheme.ΓSpecIso (.of R)).inv r') =
        S.presheaf.map (eqToHom hW_eq_top.symm).op ((S.baseRingToStructurePresheaf R).app (op W) r')
      rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
      change S.presheaf.map (homOfLE (S.basicOpen_le c_top)).op ((Scheme.ΓSpecIso (.of R)).inv r') =
        S.presheaf.map (eqToHom hW_eq_top.symm).op
          ((S ↘ S).appLE ⊤ W le_top ((Scheme.ΓSpecIso (.of R)).inv r'))
      rw [hSS, hid_appLE]
      change S.presheaf.map (homOfLE (S.basicOpen_le c_top)).op ((Scheme.ΓSpecIso (.of R)).inv r') =
        (S.presheaf.map (homOfLE le_top).op ≫ S.presheaf.map (eqToHom hW_eq_top.symm).op)
          ((Scheme.ΓSpecIso (.of R)).inv r')
      rw [← CategoryTheory.Functor.map_comp, ← op_comp]
      rfl
    have hc_unit : IsUnit (algebraMap R Γ(S, W) cR) := by
      have hu : IsUnit (S.presheaf.map (homOfLE (S.basicOpen_le c_top)).op c_top) :=
        IsLocalization.Away.algebraMap_isUnit c_top
      have hcomp : S.presheaf.map (eqToHom hW_eq_top.symm).op (algebraMap R Γ(S, W) cR) =
          S.presheaf.map (homOfLE (S.basicOpen_le c_top)).op c_top := by
        have := RingHom.congr_fun h_ring cR
        simpa only [RingHom.comp_apply, hcR_eq] using this.symm
      have heq := congrArg (S.presheaf.map (eqToHom hW_eq_top).op) hcomp
      have hid : S.presheaf.map (eqToHom hW_eq_top).op
          (S.presheaf.map (eqToHom hW_eq_top.symm).op (algebraMap R Γ(S, W) cR)) =
          algebraMap R Γ(S, W) cR := by
        rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
          eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
        rfl
      rw [hid] at heq
      rw [heq]
      exact hu.map (S.presheaf.map (eqToHom hW_eq_top).op).hom
    intro y
    obtain ⟨⟨a', ⟨_, ⟨n, rfl⟩⟩⟩, hya⟩ :=
      IsLocalization.surj (Submonoid.powers c_top) (S.presheaf.map (eqToHom hW_eq_top.symm).op y)
    have hy : y * algebraMap R Γ(S, W) (cR ^ n) =
        algebraMap R Γ(S, W) ((Scheme.ΓSpecIso (.of R)).hom a') := by
      apply (ConcreteCategory.bijective_of_isIso (S.presheaf.map (eqToHom hW_eq_top.symm).op)).1
      rw [map_mul, map_pow, map_pow]
      have hc' : S.presheaf.map (eqToHom hW_eq_top.symm).op (algebraMap R Γ(S, W) cR) =
          S.presheaf.map (homOfLE (S.basicOpen_le c_top)).op c_top := by
        have := RingHom.congr_fun h_ring cR
        simpa only [RingHom.comp_apply, hcR_eq] using this.symm
      have ha' : S.presheaf.map (eqToHom hW_eq_top.symm).op
          (algebraMap R Γ(S, W) ((Scheme.ΓSpecIso (.of R)).hom a')) =
          S.presheaf.map (homOfLE (S.basicOpen_le c_top)).op a' := by
        have := RingHom.congr_fun h_ring ((Scheme.ΓSpecIso (.of R)).hom a')
        have hinv : (Scheme.ΓSpecIso (.of R)).inv ((Scheme.ΓSpecIso (.of R)).hom a') = a' :=
          ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).hom_inv_id a'
        simpa only [RingHom.comp_apply, hinv] using this.symm
      rw [hc', ha', ← map_pow]
      exact hya
    have hmul : algebraMap Γ(S, W) B y * algebraMap R B (cR ^ n) =
        algebraMap R B ((Scheme.ΓSpecIso (.of R)).hom a') := by
      have h1' := congrArg (algebraMap Γ(S, W) B) hy
      simpa only [map_mul, ← IsScalarTower.algebraMap_apply] using h1'
    have hD0 : KaehlerDifferential.D R B (algebraMap Γ(S, W) B y * algebraMap R B (cR ^ n)) = 0 := by
      rw [hmul, Derivation.map_algebraMap]
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, zero_add] at hD0
    have hunit : IsUnit (algebraMap R B (cR ^ n)) := by
      rw [IsScalarTower.algebraMap_apply R Γ(S, W) B, map_pow]
      exact (hc_unit.pow n).map (algebraMap Γ(S, W) B)
    obtain ⟨u, hu⟩ := hunit
    have h0 := congrArg (fun v : Ω[B⁄R] => ((u⁻¹ : Bˣ) : B) • v) hD0
    simpa only [smul_smul, ← hu, Units.inv_mul, one_smul, smul_zero] using h0
  obtain ⟨eΩ, heΩ⟩ :=
    exists_kaehlerEquiv_of_etale_coord (R := R) (A := Γ(S, W)) (B₀ := Γ(C, V)) (B := B)
      η hη r a₀ hD_vanish_W
  obtain ⟨ℓ, hframe⟩ :=
    exists_nodalFrameOfDifferential_of_kaehlerEquiv f j hj_over t eΩ heΩ
  exact ⟨B, a, inferInstance, z, hz, j, inferInstance, rfl, t, k, sq, ℓ, ht_nzd, hframe⟩

end HodgeAtoms

module

import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.api.derivedStructureSheafUnit_apply
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.degreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.unitOfIdentity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.strictCechStaircase
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import StacksFrontier.AlgebraicGeometry.SheafOfModulesEnoughInjectives
import StacksFrontier.Algebra.Homology.DerivedCategory.HomToInjectiveSingle
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.api.derivedPullbackStructureSheafIso_hom
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.api.derivedPullbackSquareStructureSheafIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.etaTranspose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.compIsoAssoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.unitOfIdentity.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule ι_mem_homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp derivedStructureSheaf
  derivedPushforwardCompIso derivedPullbackStructureSheafIso)
open scoped MonoidalCategory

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

attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor
local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))


open CategoryTheory.Limits TauCeti.CategoryTheory
open AlgebraicGeometry.Scheme.Modules (pushforward pullbackObjUnitIso pullbackPushforwardAdjunction)
local notation "K[" X ", " n "]" => CochainComplex.singleFunctor (Scheme.Modules X) n
local notation "O[" X "]" => SheafOfModules.unit (Scheme.ringCatSheaf X)
local notation "pc[" x "]" =>
  (@Ideal.primeCompl _ _ (HomogeneousIdeal.toIdeal (ProjectiveSpectrum.asHomogeneousIdeal x))
    (ProjectiveSpectrum.isPrime x))

/-- For a section of a scheme morphism and a map from the derived direct image of the unit to T in degree minus n, there is a bounded below injective resolution of the target on which the map after the single comparison is represented by a chain map. Precomposition with the ordinary unit represents the adjunct of the section induced by the original map. -/
theorem projectiveResidue_resolution {P S : Scheme.{u}} (p : P ⟶ S) (σ : S ⟶ P) (hσ : σ ≫ p = 𝟙 _)
    (T : P.Modules) (n : ℕ)
    (ρ : R[σ].obj (derivedStructureSheaf S) ⟶ (D[P, -(n : ℤ)]).obj T) :
    let ξ := structureSheafIdentityUnit S ≫ (derivedPushforwardCompIso (𝟙 _) σ p hσ).hom.app _ ≫ R[p].map ρ
    ∃ (I : CochainComplex P.Modules ℤ) (e : (K[P, -(n : ℤ)]).obj T ⟶ I)
      (φ : (K[P, 0]).obj ((pushforward σ).obj O[S]) ⟶ I),
      QuasiIso e ∧ (∀ i, Injective (I.X i)) ∧ (∀ i, i < -(n : ℤ) → IsZero (I.X i)) ∧
      DerivedCategory.Q.map φ = DerivedCategory.Q.map
        (((HomologicalComplex.singleMapHomologicalComplex (pushforward σ)
          (ComplexShape.up ℤ) 0).app O[S]).inv) ≫
        (Scheme.Modules.rightDerivedPushforwardUnit σ).app ((K[S, 0]).obj O[S]) ≫ ρ ≫ DerivedCategory.Q.map e ∧
      DerivedCategory.Q.map ((K[P, 0]).map ((pullbackPushforwardAdjunction σ).homEquiv _ _ (pullbackObjUnitIso σ).hom) ≫ φ) =
        (derivedPullbackStructureSheafIso p).inv ≫
        ((Scheme.Modules.derivedAdjunction p).homEquiv _ _).symm ξ ≫ DerivedCategory.Q.map e := by
  intro ξ
  let _ : EnoughInjectives P.Modules :=
    Stacks.Cohomology.enoughInjectives_sheafOfModules_ringCatSheaf P
  let R : InjectiveResolution T := InjectiveResolution.of T
  let I : CochainComplex P.Modules ℤ := R.cochainComplex⟦(n : ℤ)⟧
  let e : (K[P, -(n : ℤ)]).obj T ⟶ I :=
    (((CochainComplex.singleFunctors P.Modules).shiftIso (n : ℤ) (-(n : ℤ)) 0
      (add_neg_cancel (n : ℤ))).inv.app T) ≫ (R.ι')⟦(n : ℤ)⟧'
  have he : QuasiIso e := by
    have _ : QuasiIso ((R.ι')⟦(n : ℤ)⟧') :=
      (CochainComplex.quasiIso_shift_iff R.ι' (n : ℤ)).mpr inferInstance
    exact quasiIso_comp _ _
  have hInj : ∀ i, Injective (I.X i) := fun i => by
    change Injective (R.cochainComplex.X (i + (n : ℤ)))
    infer_instance
  have hZero : ∀ i, i < -(n : ℤ) → IsZero (I.X i) := fun i hi => by
    change IsZero (R.cochainComplex.X (i + (n : ℤ)))
    exact CochainComplex.isZero_of_isStrictlyGE R.cochainComplex 0 (i + (n : ℤ)) (by omega)
  have _ : R.cochainComplex.IsKInjective :=
    CochainComplex.isKInjective_of_injective R.cochainComplex 0
  have _ : I.IsKInjective := inferInstance
  obtain ⟨φ, hφ⟩ := Stacks.DerivedCategory.Q_map_surjective_of_isKInjective
    ((K[P, 0]).obj ((pushforward σ).obj O[S])) I
    (DerivedCategory.Q.map
        (((HomologicalComplex.singleMapHomologicalComplex (pushforward σ)
          (ComplexShape.up ℤ) 0).app O[S]).inv) ≫
      (Scheme.Modules.rightDerivedPushforwardUnit σ).app ((K[S, 0]).obj O[S]) ≫
      ρ ≫ DerivedCategory.Q.map e)
  refine ⟨I, e, φ, he, hInj, hZero, hφ, ?_⟩
  let η₀ : (𝟙_ P.Modules) ⟶ (pushforward σ).obj (𝟙_ S.Modules) :=
    (pullbackPushforwardAdjunction σ).homEquiv _ _ (pullbackObjUnitIso σ).hom
  let u : derivedStructureSheaf P ⟶ R[σ].obj (derivedStructureSheaf S) :=
    (D[P, 0]).map η₀ ≫
      DerivedCategory.Q.map
        (((HomologicalComplex.singleMapHomologicalComplex (pushforward σ)
          (ComplexShape.up ℤ) 0).app (𝟙_ S.Modules)).inv) ≫
      (Scheme.Modules.rightDerivedPushforwardUnit σ).app ((K[S, 0]).obj (𝟙_ S.Modules))
  have hlhs :
      DerivedCategory.Q.map ((K[P, 0]).map η₀ ≫ φ) =
        u ≫ ρ ≫ DerivedCategory.Q.map e := by
    rw [DerivedCategory.Q.map_comp, hφ]
    simp only [u, Category.assoc]
    rfl
  let v : derivedStructureSheaf S ⟶ R[p].obj (R[σ].obj (derivedStructureSheaf S)) :=
    structureSheafIdentityUnit S ≫ (derivedPushforwardCompIso (𝟙 _) σ p hσ).hom.app _
  have hrhs_nat :
      ((Scheme.Modules.derivedAdjunction p).homEquiv _ _).symm ξ =
        ((Scheme.Modules.derivedAdjunction p).homEquiv _ _).symm v ≫ ρ := by
    simp only [ξ, v, Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    have hnat := (Scheme.Modules.derivedAdjunction p).counit.naturality ρ
    dsimp only [Functor.comp_map, Functor.id_map] at hnat
    rw [hnat]
  have huv :
      u = (derivedPullbackStructureSheafIso p).inv ≫
        ((Scheme.Modules.derivedAdjunction p).homEquiv _ _).symm v := by
    rw [Iso.eq_inv_comp]
    apply ((Scheme.Modules.derivedAdjunction σ).homEquiv _ _).symm.injective
    simp only [v, Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    have hη₀ :
        (pullbackObjUnitIso σ).hom =
          (Scheme.Modules.pullback σ).map η₀ ≫
            (pullbackPushforwardAdjunction σ).counit.app (𝟙_ S.Modules) := by
      have h := (pullbackPushforwardAdjunction σ).homEquiv_counit _ _ η₀
      dsimp only [η₀] at h ⊢
      rw [Equiv.symm_apply_apply] at h
      exact h
    have hu_trans :
        L[σ].map u ≫ (Scheme.Modules.derivedAdjunction σ).counit.app (derivedStructureSheaf S) =
          (derivedPullbackStructureSheafIso σ).hom := by
      have h := singleToPushforward_transpose σ 0 η₀ (pullbackObjUnitIso σ) hη₀
      exact h.trans ((isSchemeAffinePullSingle_eq σ 0 (pullbackObjUnitIso σ)).trans
        (Scheme.Modules.derivedPullbackStructureSheafIso_hom σ).symm)
    have hLHS :
        L[σ].map (derivedPullbackStructureSheafIso p).hom ≫
          L[σ].map u ≫ (Scheme.Modules.derivedAdjunction σ).counit.app (derivedStructureSheaf S) =
        (Scheme.Modules.derivedPullbackComp σ p).hom.app (derivedStructureSheaf S) ≫
          (derivedPullbackStructureSheafIso (σ ≫ p)).hom := by
      rw [hu_trans, ← Scheme.Modules.derivedPullbackStructureSheafIso_comp σ p]
    have hcomp_hom : ∀ (f : S ⟶ S) (h : σ ≫ p = f) (N : DerivedCategory S.Modules),
        L[σ].map (L[p].map ((derivedPushforwardCompIso f σ p h).hom.app N)) ≫
          L[σ].map ((Scheme.Modules.derivedAdjunction p).counit.app (R[σ].obj N)) ≫
          (Scheme.Modules.derivedAdjunction σ).counit.app N =
        (Scheme.Modules.derivedPullbackComp σ p).hom.app (R[f].obj N) ≫
          eqToHom (congrArg (fun k : S ⟶ S => L[k].obj (R[f].obj N)) h) ≫
          (Scheme.Modules.derivedAdjunction f).counit.app N := by
      intro f h N
      subst h
      simpa only [eqToHom_refl, Category.id_comp] using
        rightAdjointComparison_hom_counit
          (Scheme.Modules.derivedAdjunction p).counit
          (Scheme.Modules.derivedAdjunction σ).counit
          (Scheme.Modules.derivedAdjunction (σ ≫ p)).counit
          (Scheme.Modules.derivedPullbackComp σ p)
          (derivedPushforwardCompIso (σ ≫ p) σ p rfl) N
          (Scheme.Modules.derivedPushforwardCompIso_inv_counit σ p N)
    have hnat_eqToHom : ∀ {f : S ⟶ S} (h : σ ≫ p = f) {X Y : DerivedCategory S.Modules}
        (g : X ⟶ Y),
        L[σ ≫ p].map g ≫ eqToHom (congrArg (fun k : S ⟶ S => L[k].obj Y) h) =
          eqToHom (congrArg (fun k : S ⟶ S => L[k].obj X) h) ≫ L[f].map g := by
      intro f h X Y g
      subst h
      simp
    have hiso_eqToHom : ∀ {f : S ⟶ S} (h : σ ≫ p = f),
        eqToHom (congrArg (fun k : S ⟶ S => L[k].obj (derivedStructureSheaf S)) h) ≫
          (derivedPullbackStructureSheafIso f).hom =
        (derivedPullbackStructureSheafIso (σ ≫ p)).hom := by
      intro f h
      subst h
      simp
    have hunit_counit :
        L[𝟙 S].map (structureSheafIdentityUnit S) ≫
          (Scheme.Modules.derivedAdjunction (𝟙 S)).counit.app (derivedStructureSheaf S) =
        (derivedPullbackStructureSheafIso (𝟙 S)).hom := by
      rw [structureSheafIdentityUnit_eq_derivedStructureSheafUnit, Scheme.Modules.derivedStructureSheafUnit_apply]
      have h := (Scheme.Modules.derivedAdjunction (𝟙 S)).homEquiv_counit _ _
        ((Scheme.Modules.derivedAdjunction (𝟙 S)).homEquiv _ _
          (derivedPullbackStructureSheafIso (𝟙 S)).hom)
      rw [Equiv.symm_apply_apply] at h
      exact h.symm
    have hRHS :
        L[σ].map (L[p].map (structureSheafIdentityUnit S)) ≫
          L[σ].map (L[p].map ((derivedPushforwardCompIso (𝟙 _) σ p hσ).hom.app (derivedStructureSheaf S))) ≫
          L[σ].map ((Scheme.Modules.derivedAdjunction p).counit.app (R[σ].obj (derivedStructureSheaf S))) ≫
          (Scheme.Modules.derivedAdjunction σ).counit.app (derivedStructureSheaf S) =
        (Scheme.Modules.derivedPullbackComp σ p).hom.app (derivedStructureSheaf S) ≫
          (derivedPullbackStructureSheafIso (σ ≫ p)).hom := by
      rw [hcomp_hom (𝟙 S) hσ (derivedStructureSheaf S)]
      have hnat := (Scheme.Modules.derivedPullbackComp σ p).hom.naturality
        (structureSheafIdentityUnit S)
      dsimp only [Functor.comp_map] at hnat
      rw [reassoc_of% hnat, reassoc_of% (hnat_eqToHom hσ (structureSheafIdentityUnit S)),
        hunit_counit, hiso_eqToHom hσ]
    exact hLHS.trans hRHS.symm
  rw [hlhs, hrhs_nat, huv]
  simp only [Category.assoc]

end HodgeAtoms

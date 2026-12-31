module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.Algebra.Homology.ModuleCat.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change.finite_affine_cover_ulift
import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.AffineLocalization
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.CechExplicitComparison
import StacksFrontier.AlgebraicGeometry.Flatness.Flattening.SectionsUniversalInjectivity
import StacksFrontier.AlgebraicGeometry.Flatness.FlatteningStratification.AffineFlatness
import StacksFrontier.AlgebraicGeometry.Limits.NoetherianApproximation.ProperFlatModule
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Composition
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.GivenSectionsSlice
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The degree-zero identification for the ordinary affine cohomology model: the zeroth
cohomology of the pulled-back module is linearly equivalent over `Γ(S, U)` to the sections
of the pushforward over `U`. No properness, finite presentation or flatness is needed. -/
private theorem properFlatAffineCohomologyModelOrdinary_h0 {C S : Scheme.{u}} (π : C ⟶ S)
    (E : C.Modules) (U : S.Opens) (hU : IsAffineOpen U) :
    let R := Γ(S, U)
    let X := pullback hU.fromSpec π
    letI : X.Over (Spec (.of R)) := ⟨pullback.fst hU.fromSpec π⟩
    let M := (Scheme.Modules.pullback (pullback.snd hU.fromSpec π)).obj E
    Nonempty (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M 0 ≃ₗ[R]
      Γ((Scheme.Modules.pushforward π).obj E, U)) := by
  intro R X M
  letI : X.Over (Spec (.of R)) := ⟨pullback.fst hU.fromSpec π⟩
  have hRange : (pullback.snd hU.fromSpec π).opensRange = π ⁻¹ᵁ U := by
    rw [Scheme.Hom.opensRange_pullbackSnd, hU.opensRange_fromSpec]
  have hPre : (pullback.snd hU.fromSpec π) ⁻¹ᵁ (π ⁻¹ᵁ U) = ⊤ := by
    have h1 : (pullback.snd hU.fromSpec π) ⁻¹ᵁ (π ⁻¹ᵁ U)
        = (pullback.snd hU.fromSpec π ≫ π) ⁻¹ᵁ U := rfl
    rw [h1, ← pullback.condition]
    show (pullback.fst hU.fromSpec π) ⁻¹ᵁ (hU.fromSpec ⁻¹ᵁ U) = ⊤
    rw [hU.fromSpec_preimage_self]
    exact Scheme.Hom.preimage_top _
  have hV : (⊤ : X.Opens) ≤ (pullback.snd hU.fromSpec π) ⁻¹ᵁ (π ⁻¹ᵁ U) :=
    le_of_eq hPre.symm
  have hPre2 : (pullback.snd hU.fromSpec π ≫ π) ⁻¹ᵁ U = ⊤ := by
    rw [← pullback.condition]
    show (pullback.fst hU.fromSpec π) ⁻¹ᵁ (hU.fromSpec ⁻¹ᵁ U) = ⊤
    rw [hU.fromSpec_preimage_self]
    exact Scheme.Hom.preimage_top _
  have hV2 : (⊤ : X.Opens) ≤ (pullback.snd hU.fromSpec π ≫ π) ⁻¹ᵁ U :=
    le_of_eq hPre2.symm
  have hPre3 : (pullback.fst hU.fromSpec π ≫ hU.fromSpec) ⁻¹ᵁ U = ⊤ := by
    rw [pullback.condition]; exact hPre2
  have hV3 : (⊤ : X.Opens) ≤ (pullback.fst hU.fromSpec π ≫ hU.fromSpec) ⁻¹ᵁ U :=
    le_of_eq hPre3.symm
  have key : π.app U
        ≫ (pullback.snd hU.fromSpec π).appLE (π ⁻¹ᵁ U) ⊤ hV
      = (Scheme.ΓSpecIso Γ(S, U)).inv
        ≫ (pullback.fst hU.fromSpec π).appTop := by
    calc π.app U ≫ (pullback.snd hU.fromSpec π).appLE (π ⁻¹ᵁ U) ⊤ hV
        = (pullback.snd hU.fromSpec π ≫ π).appLE U ⊤ hV2 :=
          (Scheme.Hom.comp_appLE (pullback.snd hU.fromSpec π) π U ⊤ hV2).symm
      _ = (pullback.fst hU.fromSpec π ≫ hU.fromSpec).appLE U ⊤ hV3 := by
          congr 1
          exact pullback.condition.symm
      _ = hU.fromSpec.appLE U ⊤ (le_of_eq hU.fromSpec_preimage_self.symm)
            ≫ (pullback.fst hU.fromSpec π).appTop :=
          (Stacks.ArtinSchreier.appLE_comp_appTop (pullback.fst hU.fromSpec π)
            hU.fromSpec U (le_of_eq hU.fromSpec_preimage_self.symm)).symm
      _ = (Scheme.ΓSpecIso Γ(S, U)).inv
            ≫ (pullback.fst hU.fromSpec π).appTop := by
          rw [show hU.fromSpec.appLE U ⊤ (le_of_eq hU.fromSpec_preimage_self.symm)
              = (Scheme.ΓSpecIso Γ(S, U)).inv from Stacks.AlgebraicGeometry.fromSpec_appLE_top hU]
  have hσ : ∀ r : Γ(S, U),
      ((pullback.snd hU.fromSpec π).appLE (π ⁻¹ᵁ U) ⊤ hV).hom ((π.app U).hom r)
        = Scheme.Modules.baseRingToGlobalSections R X r := by
    intro r
    rw [Scheme.Modules.baseRingToGlobalSections_apply]
    have h := congrArg (fun f : Γ(S, U) ⟶ Γ(X, ⊤) => f r) key
    simp only [ConcreteCategory.comp_apply] at h
    exact h
  let pb := Scheme.Hom.pullbackSectionsLE (pullback.snd hU.fromSpec π) E (π ⁻¹ᵁ U) ⊤ hV
  have hsmul : ∀ (r : Γ(S, U)) (x : Γ(E, π ⁻¹ᵁ U)),
      pb ((π.app U).hom r • x)
        = Scheme.Modules.baseRingToGlobalSections R X r • pb x := by
    intro r x
    rw [map_smulₛₗ, hσ r]
  have hbij : Function.Bijective pb := by
    have h1 := Scheme.Hom.bijective_pullbackSections_of_le_opensRange
      (pullback.snd hU.fromSpec π) E (π ⁻¹ᵁ U) (le_of_eq hRange.symm)
    haveI : IsIso (homOfLE hV) := by
      rw [show homOfLE hV = eqToHom hPre.symm from Subsingleton.elim _ _]
      infer_instance
    have h2 : Function.Bijective (M.presheaf.map (homOfLE hV).op) :=
      ConcreteCategory.bijective_of_isIso _
    have hcomp : ⇑pb = (M.presheaf.map (homOfLE hV).op)
        ∘ (Scheme.Hom.pullbackSections (pullback.snd hU.fromSpec π) E (π ⁻¹ᵁ U)) := by
      funext s
      exact Scheme.Hom.pullbackSectionsLE_apply _ _ _ _ _ s
    rw [hcomp]
    exact h2.comp h1
  letI : Module R Γ(E, π ⁻¹ᵁ U) := Module.compHom _ (π.app U).hom
  letI : Module R Γ(M, ⊤) := Scheme.Modules.globalSectionsBaseModule R X M
  let pbLin : Γ(E, π ⁻¹ᵁ U) →ₗ[R] Γ(M, ⊤) :=
    { toFun := pb
      map_add' := map_add pb
      map_smul' := fun r x => hsmul r x }
  let pbEq : Γ(E, π ⁻¹ᵁ U) ≃ₗ[R] Γ(M, ⊤) := LinearEquiv.ofBijective pbLin hbij
  have hid : Γ(E, π ⁻¹ᵁ U) ≃ₗ[R] Γ((Scheme.Modules.pushforward π).obj E, U) :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => rfl }
  exact ⟨(Scheme.Modules.cohomologyZeroBaseLinearEquiv R X M).trans
    (pbEq.symm.trans hid)⟩

/-- Stalkwise flatness over the base ring of a scheme over `Spec R` is the same as flatness
over `Spec R` in the sense of `Stacks.AlgebraicGeometry.IsFlatOver`. -/
private theorem properFlatAffineCohomologyModelOrdinary_stalkFlat_iff_isFlatOver
    {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] (M : X.Modules) :
    (∀ x, Module.Flat R (M.presheaf.stalk x)) ↔
      Stacks.AlgebraicGeometry.IsFlatOver (X ↘ Spec (.of R)).toLRSHom.toShHom M := by
  let eΓR : Γ(Spec (.of R), ⊤) ≃+* R :=
    { toFun := (Scheme.ΓSpecIso (CommRingCat.of R)).hom
      invFun := (Scheme.ΓSpecIso (CommRingCat.of R)).inv
      left_inv := fun γ ↦ ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id γ
      right_inv := fun r ↦ ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv_hom_id r
      map_mul' := fun a b ↦ map_mul _ a b
      map_add' := fun a b ↦ map_add _ a b }
  constructor
  · intro hM x
    rw [Stacks.AlgebraicGeometry.isFlatOverAt_iff_flat_sectionsStalk _ _
      (isAffineOpen_top (X := Spec (.of R))) x trivial]
    haveI : Module.Flat R (M.presheaf.stalk x) := hM x
    letI : Module ((Spec (.of R)).presheaf.stalk ((X ↘ Spec (.of R)) x))
        (M.presheaf.stalk x) :=
      Module.compHom (M.presheaf.stalk x) ((X ↘ Spec (.of R)).stalkMap x).hom
    letI : Module Γ(Spec (.of R), ⊤) (M.presheaf.stalk x) :=
      Module.compHom (M.presheaf.stalk x)
        ((Spec (.of R)).presheaf.germ ⊤ ((X ↘ Spec (.of R)) x) trivial).hom
    refine Stacks.Module.Flat.of_semilinearEquiv eΓR (AddEquiv.refl _) ?_
    intro γ m
    simp only [AddEquiv.refl_apply]
    show ((X ↘ Spec (.of R)).stalkMap x).hom
          ((Spec (.of R)).presheaf.germ ⊤ ((X ↘ Spec (.of R)) x) trivial γ) • m
        = (Scheme.baseRingToStalk R X x) ((Scheme.ΓSpecIso (CommRingCat.of R)).hom γ) • m
    rw [Scheme.baseRingToStalk_apply, Scheme.Modules.baseRingToGlobalSections_apply]
    rw [show (Scheme.ΓSpecIso (CommRingCat.of R)).inv
        ((Scheme.ΓSpecIso (CommRingCat.of R)).hom γ) = γ from
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id γ]
    exact congrArg (· • m) (Stacks.AlgebraicGeometry.germ_appTop_eq_stalkMap_germ
      (X ↘ Spec (.of R)) x γ).symm
  · intro h x
    have hx := h x
    rw [Stacks.AlgebraicGeometry.isFlatOverAt_iff_flat_sectionsStalk _ _
      (isAffineOpen_top (X := Spec (.of R))) x trivial] at hx
    letI : Module ((Spec (.of R)).presheaf.stalk ((X ↘ Spec (.of R)) x))
        (M.presheaf.stalk x) :=
      Module.compHom (M.presheaf.stalk x) ((X ↘ Spec (.of R)).stalkMap x).hom
    letI : Module Γ(Spec (.of R), ⊤) (M.presheaf.stalk x) :=
      Module.compHom (M.presheaf.stalk x)
        ((Spec (.of R)).presheaf.germ ⊤ ((X ↘ Spec (.of R)) x) trivial).hom
    haveI : Module.Flat Γ(Spec (.of R), ⊤) (M.presheaf.stalk x) := hx
    refine Stacks.Module.Flat.of_semilinearEquiv eΓR.symm (AddEquiv.refl _) ?_
    intro r m
    simp only [AddEquiv.refl_apply]
    show (Scheme.baseRingToStalk R X x) r • m
      = (Scheme.ΓSpecIso (CommRingCat.of R)).inv r • m
    rw [Scheme.baseRingToStalk_apply, Scheme.Modules.baseRingToGlobalSections_apply]
    exact congrArg (· • m)
      (((X ↘ Spec (.of R)).germ_stalkMap_apply ⊤ x trivial _).symm)

/-- The Noetherian case of the ordinary affine cohomology model: over a Noetherian base ring,
for a given finite ordered affine cover, a finite projective complex quasi-isomorphic to the
ordered Čech complex and computing the cohomology of every base change. -/
private theorem properFlatAffineCohomologyModelOrdinary_noetherianModel
    {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFinitePresentation]
    (hM : ∀ x, Module.Flat R (M.presheaf.stalk x))
    (n : ℕ) (V : ULift.{u} (Fin n) → X.Opens)
    (hV : ∀ s : Finset (ULift.{u} (Fin n)), s.Nonempty → IsAffineOpen (s.inf V))
    (hcover : ⨆ i, V i = ⊤) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℕ),
      P.IsStrictlyGE 0 ∧ P.IsStrictlyLE (b : ℤ) ∧
      (∀ j, Module.Finite R (P.X j) ∧ Module.Projective R (P.X j)) ∧
      (∀ i : ℕ, Nonempty (P.homology (i : ℤ) ≃ₗ[R]
        TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M i)) ∧
      ∃ ψ : P ⟶ TauCeti.AlgebraicGeometry.orderedCechComplex R V M,
        QuasiIso ψ ∧
        (∀ (R' : Type u) [CommRing R'] (f : R →+* R'),
          QuasiIso (((ModuleCat.extendScalars f).mapHomologicalComplex
            (ComplexShape.up ℤ)).map ψ)) ∧
        ∀ (R' : Type u) [CommRing R'] [Algebra R R'] (Y : Scheme.{u})
          [Y.Over (Spec (.of R'))] (g : Y ⟶ X),
          IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R R'))) → ∀ k : ℕ,
          Nonempty ((((ModuleCat.extendScalars (algebraMap R R')).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P).homology (k : ℤ) ≃ₗ[R']
            TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
              ((Scheme.Modules.pullback g).obj M) k) := by
  obtain ⟨P, ψ, h0, hle, hfin, hψ, hψext, hbase⟩ :=
    TauCeti.AlgebraicGeometry.exists_finite_projective_complex_cohomology_pullback V M hV
      hcover hM
      (fun k ↦ AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper R M k)
  refine ⟨P, Nat.card (ULift.{u} (Fin n)), h0, ?_, hfin, ?_, ψ, hψ, hψext, hbase⟩
  · rw [CochainComplex.isStrictlyLE_iff] at hle ⊢
    intro i hi
    exact hle i (by omega)
  · intro i
    haveI := hψ
    obtain ⟨e⟩ := TauCeti.AlgebraicGeometry.nonempty_linearEquiv_homology_orderedCechComplex (R := R)
      V M hV hcover i
    exact ⟨(asIso (HomologicalComplex.homologyMap ψ (i : ℤ))).toLinearEquiv ≪≫ₗ e⟩

/-- Ordered Čech base change: after extension of scalars along `A0 → R`, a quasi-isomorphism
to the ordered Čech complex over `A0` gives a quasi-isomorphism to the ordered Čech complex of
the pulled-back module over `R`, for the pulled-back cover. -/
private theorem properFlatAffineCohomologyModelOrdinary_orderedCechBaseChangeQuasi
    {A0 R : Type u} [CommRing A0] [CommRing R] [Algebra A0 R]
    {X0 : Scheme.{u}} [X0.Over (Spec (.of A0))] {Y : Scheme.{u}} [Y.Over (Spec (.of R))]
    {g : Y ⟶ X0}
    (H : IsPullback g (Y ↘ Spec (.of R)) (X0 ↘ Spec (.of A0))
      (Spec.map (CommRingCat.ofHom (algebraMap A0 R))))
    {ι : Type u} [LinearOrder ι] [Finite ι] (V0 : ι → X0.Opens) (E0 : X0.Modules)
    [E0.IsQuasicoherent]
    (hV0 : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf V0))
    (P0 : CochainComplex (ModuleCat.{u} A0) ℤ)
    (ψ0 : P0 ⟶ TauCeti.AlgebraicGeometry.orderedCechComplex A0 V0 E0)
    (hψ : QuasiIso (((ModuleCat.extendScalars (algebraMap A0 R)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map ψ0)) :
    ∃ ψ : (((ModuleCat.extendScalars (algebraMap A0 R)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P0) ⟶
      TauCeti.AlgebraicGeometry.orderedCechComplex R (fun i ↦ g ⁻¹ᵁ V0 i)
        ((Scheme.Modules.pullback g).obj E0), QuasiIso ψ := by
  haveI : QuasiIso (((ModuleCat.extendScalars (algebraMap A0 R)).mapHomologicalComplex
        (ComplexShape.up ℕ)).map
        ((TauCeti.CategoryTheory.fromStrictMonoCechComplex V0).app
          ((Scheme.Modules.sectionsBasePresheafFunctor A0).obj E0))) := by
    have h1 : QuasiIso
        ((ModuleCat.extendScalars (algebraMap A0 R)).mapHomotopyEquiv
          (TauCeti.CategoryTheory.strictMonoCechComplexHomotopyEquiv V0
            ((Scheme.Modules.sectionsBasePresheafFunctor A0).obj E0))).inv :=
      inferInstance
    rwa [CategoryTheory.Functor.mapHomotopyEquiv_inv,
      TauCeti.CategoryTheory.strictMonoCechComplexHomotopyEquiv_inv] at h1
  haveI : QuasiIso (((ModuleCat.extendScalars (algebraMap A0 R)).mapHomologicalComplex
        (ComplexShape.up ℕ)).map
        ((TauCeti.CategoryTheory.fromStrictMonoCechComplex V0).app
          ((Scheme.Modules.sectionsBasePresheafFunctor A0).obj E0)) ≫
      (TauCeti.AlgebraicGeometry.cechComplexBaseChangeIso H V0 E0 hV0).hom ≫
      ((TauCeti.CategoryTheory.toStrictMonoCechComplex (fun i ↦ g ⁻¹ᵁ V0 i)).app
        ((Scheme.Modules.sectionsBasePresheafFunctor R).obj
          ((Scheme.Modules.pullback g).obj E0)))) := inferInstance
  haveI := hψ
  refine ⟨((ModuleCat.extendScalars (algebraMap A0 R)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map ψ0 ≫
      (HomologicalComplex.mapExtendIso (ModuleCat.extendScalars (algebraMap A0 R))
        ((TauCeti.CategoryTheory.strictMonoCechComplexFunctor V0).obj
          ((Scheme.Modules.sectionsBasePresheafFunctor A0).obj E0))
        ComplexShape.embeddingUpNat).hom ≫
      HomologicalComplex.extendMap
        (((ModuleCat.extendScalars (algebraMap A0 R)).mapHomologicalComplex
          (ComplexShape.up ℕ)).map
          ((TauCeti.CategoryTheory.fromStrictMonoCechComplex V0).app
            ((Scheme.Modules.sectionsBasePresheafFunctor A0).obj E0)) ≫
        (TauCeti.AlgebraicGeometry.cechComplexBaseChangeIso H V0 E0 hV0).hom ≫
        ((TauCeti.CategoryTheory.toStrictMonoCechComplex (fun i ↦ g ⁻¹ᵁ V0 i)).app
          ((Scheme.Modules.sectionsBasePresheafFunctor R).obj
            ((Scheme.Modules.pullback g).obj E0))))
        ComplexShape.embeddingUpNat, ?_⟩
  infer_instance

/-- The general case of the ordinary affine cohomology model over an arbitrary base ring:
transport of the Noetherian model along a Noetherian approximation of the proper flat
 morphism, for a suitable finite ordered affine cover. -/
private theorem properFlatAffineCohomologyModelOrdinary_generalModel
    {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [IsProper (X ↘ Spec (.of R))] [LocallyOfFinitePresentation (X ↘ Spec (.of R))]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFinitePresentation]
    (hM : ∀ x, Module.Flat R (M.presheaf.stalk x)) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℕ) (n : ℕ)
        (V : ULift.{u} (Fin n) → X.Opens),
      P.IsStrictlyGE 0 ∧ P.IsStrictlyLE (b : ℤ) ∧
      (∀ j, Module.Finite R (P.X j) ∧ Module.Projective R (P.X j)) ∧
      (∀ s : Finset (ULift.{u} (Fin n)), s.Nonempty → IsAffineOpen (s.inf V)) ∧
      (⨆ i, V i) = ⊤ ∧
      (∃ ψ : P ⟶ TauCeti.AlgebraicGeometry.orderedCechComplex R V M, QuasiIso ψ) ∧
      (∀ i : ℕ, Nonempty (P.homology (i : ℤ) ≃ₗ[R]
        TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M i)) := by
  obtain ⟨A0, instA0, hNoeth, φ, X0, f0, g, E0, hprop0, hpb, hcoh0, hflat0, ⟨eM⟩⟩ :=
    Stacks.AlgebraicGeometry.exists_noetherian_model_of_isProper (X ↘ Spec (.of R)) M
      ((properFlatAffineCohomologyModelOrdinary_stalkFlat_iff_isFlatOver M).mp hM)
  letI := instA0
  letI := hNoeth
  haveI := hcoh0
  letI : X0.Over (Spec (.of A0)) := ⟨f0⟩
  haveI : IsProper f0 := hprop0
  haveI : CompactSpace X0 := Stacks.AlgebraicGeometry.compactSpace_of_isProper f0
  haveI : X0.IsSeparated := AlgebraicGeometry.Scheme.IsSeparated.of_isSeparated f0
  haveI : E0.IsFinitePresentation := Stacks.isFinitePresentation_of_isCoherent E0
  haveI : E0.IsQuasicoherent := Stacks.isQuasicoherent_of_isFinitePresentation E0
  haveI : IsProper (X0 ↘ Spec (.of A0)) := hprop0
  have hE0flat : ∀ x, Module.Flat A0 (E0.presheaf.stalk x) :=
    (properFlatAffineCohomologyModelOrdinary_stalkFlat_iff_isFlatOver E0).mpr hflat0
  obtain ⟨n, V0, hV0aff, hV0cover⟩ := HodgeAtoms.exists_finite_affine_cover_ulift (X := X0)
  obtain ⟨P0, b, h0, hb, hfinproj, _hh0m, ψ0, _hψ0, hψ0ext, hbase0⟩ :=
    properFlatAffineCohomologyModelOrdinary_noetherianModel E0 hE0flat n V0 hV0aff hV0cover
  letI : Algebra A0 R := φ.toAlgebra
  haveI : IsAffineHom g := MorphismProperty.of_isPullback hpb.flip inferInstance
  have hψext : QuasiIso (((ModuleCat.extendScalars (algebraMap A0 R)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map ψ0) := hψ0ext R φ
  have hpb' : IsPullback g (X ↘ Spec (.of R)) (X0 ↘ Spec (.of A0))
      (Spec.map (CommRingCat.ofHom (algebraMap A0 R))) := hpb
  obtain ⟨ψ1, hψ1⟩ := properFlatAffineCohomologyModelOrdinary_orderedCechBaseChangeQuasi
    (g := g) hpb' V0 E0 hV0aff P0 ψ0 hψext
  let ψ2 : TauCeti.AlgebraicGeometry.orderedCechComplex R (fun i ↦ g ⁻¹ᵁ V0 i)
        ((Scheme.Modules.pullback g).obj E0) ⟶
      TauCeti.AlgebraicGeometry.orderedCechComplex R (fun i ↦ g ⁻¹ᵁ V0 i) M :=
    HomologicalComplex.extendMap
      ((TauCeti.CategoryTheory.strictMonoCechComplexFunctor (fun i ↦ g ⁻¹ᵁ V0 i)).map
        ((Scheme.Modules.sectionsBasePresheafFunctor R).map eM.symm.hom))
      ComplexShape.embeddingUpNat
  haveI : QuasiIso ψ2 := by
    haveI : QuasiIso ((TauCeti.CategoryTheory.strictMonoCechComplexFunctor
          (fun i ↦ g ⁻¹ᵁ V0 i)).map
        ((Scheme.Modules.sectionsBasePresheafFunctor R).map eM.symm.hom)) := by
      rw [← Functor.mapIso_hom, ← Functor.mapIso_hom]
      infer_instance
    exact inferInstanceAs (QuasiIso (HomologicalComplex.extendMap
      ((TauCeti.CategoryTheory.strictMonoCechComplexFunctor (fun i ↦ g ⁻¹ᵁ V0 i)).map
        ((Scheme.Modules.sectionsBasePresheafFunctor R).map eM.symm.hom))
      ComplexShape.embeddingUpNat))
  haveI := hψ1
  have hhom : ∀ i : ℕ, Nonempty ((((ModuleCat.extendScalars
          (algebraMap A0 R)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P0).homology (i : ℤ) ≃ₗ[R]
      TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M i) := by
    intro i
    obtain ⟨e1⟩ := hbase0 R X g hpb' i
    exact ⟨e1.trans
      (AlgebraicGeometry.Scheme.Modules.cohomologyBaseLinearEquivOfIso R eM.symm i)⟩
  refine ⟨((ModuleCat.extendScalars φ).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P0, b, n, fun i ↦ g ⁻¹ᵁ V0 i, ?_, ?_, ?_,
    g.isAffineOpen_finset_inf_preimage hV0aff, ?_, ⟨ψ1 ≫ ψ2, inferInstance⟩, hhom⟩
  · haveI := h0
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact (ModuleCat.extendScalars φ).map_isZero
      (CochainComplex.isZero_of_isStrictlyGE (K := P0) 0 i hi)
  · haveI := hb
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact (ModuleCat.extendScalars φ).map_isZero
      (CochainComplex.isZero_of_isStrictlyLE (K := P0) (b : ℤ) i hi)
  · intro j
    haveI := (hfinproj j).1
    haveI := (hfinproj j).2
    exact ⟨ModuleCat.finite_extendScalars_obj φ (P0.X j),
      ModuleCat.projective_extendScalars_obj φ (P0.X j)⟩
  · rw [← Scheme.Hom.preimage_iSup, hV0cover, Scheme.Hom.preimage_top]

/-- Cohomology of the pullback of a module along the second projection from the base change
to an affine open is the cohomology of the module on the preimage of that open. -/
private theorem properFlatAffineCohomologyModelOrdinary_cohomologyPullbackSnd
    {C S : Scheme.{u}} (π : C ⟶ S) (E : C.Modules)
    (U : S.Opens) (hU : IsAffineOpen U) (i : ℕ) :
    Nonempty (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback (pullback.snd hU.fromSpec π)).obj E) i ≃+
      Scheme.Modules.cohomologyOn E i (π ⁻¹ᵁ U)) := by
  haveI : IsOpenImmersion (pullback.snd hU.fromSpec π) := inferInstance
  have hRange : (pullback.snd hU.fromSpec π).opensRange = π ⁻¹ᵁ U := by
    rw [Scheme.Hom.opensRange_pullbackSnd, hU.opensRange_fromSpec]
  have e1 := (AlgebraicGeometry.Scheme.Modules.cohomologyOnOpensRangeIso
    (pullback.snd hU.fromSpec π) E i).symm.addCommGroupIsoToAddEquiv
  rw [hRange] at e1
  exact ⟨(AlgebraicGeometry.Scheme.Modules.cohomologyAddEquivOfIso
    ((AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback
      (pullback.snd hU.fromSpec π)).app E).symm i).trans e1⟩

/-- The ordinary affine cohomology model, together with a Čech comparison witness, before the
universal scalar-extension statement is established. -/
@[blueprint "proper_flat_affine_cohomology_model_ordinary"]
theorem properFlatAffineCohomologyModelOrdinary {C S : Scheme.{u}} (π : C ⟶ S)
    [IsProper π] [LocallyOfFinitePresentation π]
    (E : C.Modules) (hE : E.IsFinitePresentation)
    (hEflat : ∀ (V : S.Opens) (hV : IsAffineOpen V),
      letI : (pullback (hV.fromSpec) π).Over (Spec (.of Γ(S, V))) :=
        ⟨pullback.fst (hV.fromSpec) π⟩
      ∀ (x : ↥(pullback (hV.fromSpec) π)),
        letI : Module (Γ(S, V))
          (((Scheme.Modules.pullback (pullback.snd (hV.fromSpec) π)).obj E).presheaf.stalk x) :=
            ((Scheme.Modules.pullback (pullback.snd (hV.fromSpec) π)).obj E).stalkBaseModule
              x (Γ(S, V))
        Module.Flat (Γ(S, V))
          (((Scheme.Modules.pullback (pullback.snd (hV.fromSpec) π)).obj E).presheaf.stalk x))
    (U : S.Opens) (hU : IsAffineOpen U) :
    let R := Γ(S, U)
    let X := pullback (hU.fromSpec) π
    letI : X.Over (Spec (.of R)) := ⟨pullback.fst (hU.fromSpec) π⟩
    let M := (Scheme.Modules.pullback (pullback.snd (hU.fromSpec) π)).obj E
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℕ),
      P.IsStrictlyGE 0 ∧ P.IsStrictlyLE (b : ℤ) ∧
      (∀ j, Module.Finite R (P.X j) ∧ Module.Projective R (P.X j)) ∧
      Nonempty (P.homology 0 ≃ₗ[R] Γ((Scheme.Modules.pushforward π).obj E, U)) ∧
      (∀ i : ℕ, Nonempty (P.homology (i : ℤ) ≃+ Scheme.Modules.cohomologyOn E i (π ⁻¹ᵁ U))) ∧
      ∃ (n : ℕ) (V : ULift (Fin n) → X.Opens),
        (∀ s : Finset (ULift (Fin n)), s.Nonempty → IsAffineOpen (s.inf V)) ∧
        (⨆ i, V i) = ⊤ ∧
        ∃ ψ : P ⟶ TauCeti.AlgebraicGeometry.orderedCechComplex R
            (ι := ULift (Fin n)) V M,
          QuasiIso ψ := by
  intro R X M
  letI : X.Over (Spec (.of R)) := ⟨pullback.fst hU.fromSpec π⟩
  haveI : IsProper (X ↘ Spec (.of R)) :=
    inferInstanceAs (IsProper (pullback.fst hU.fromSpec π))
  haveI : LocallyOfFinitePresentation (X ↘ Spec (.of R)) :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.fst hU.fromSpec π))
  haveI : M.IsQuasicoherent := by
    haveI := hE
    infer_instance
  haveI : M.IsFinitePresentation := by
    haveI := hE
    infer_instance
  have hMflat : ∀ x, Module.Flat R (M.presheaf.stalk x) := hEflat U hU
  obtain ⟨P, b, n, V, hGE, hLE, hfinproj, hVaff, hVcover, ⟨ψ, hψ⟩, hhom⟩ :=
    properFlatAffineCohomologyModelOrdinary_generalModel M hMflat
  refine ⟨P, b, hGE, hLE, hfinproj, ?_, ?_, n, V, hVaff, hVcover, ψ, hψ⟩
  · obtain ⟨e1⟩ := hhom 0
    obtain ⟨e0⟩ := properFlatAffineCohomologyModelOrdinary_h0 π E U hU
    exact ⟨e1.trans e0⟩
  · intro i
    obtain ⟨e1⟩ := hhom i
    obtain ⟨e2⟩ := properFlatAffineCohomologyModelOrdinary_cohomologyPullbackSnd π E U hU i
    exact ⟨e1.toAddEquiv.trans e2⟩

end HodgeAtoms

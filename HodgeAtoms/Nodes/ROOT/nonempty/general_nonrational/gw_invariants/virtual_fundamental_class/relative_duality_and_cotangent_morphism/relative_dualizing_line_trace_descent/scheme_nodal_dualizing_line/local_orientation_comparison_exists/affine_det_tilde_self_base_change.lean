module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf3
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public import Mathlib.Algebra.Homology.Double
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_surjective_det_iso_of_iso
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import StacksFrontier.AlgebraicGeometry.PolarizedAlgebraization.PullbackCoherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_tilde_pullback_term

public section

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory TensorProduct

namespace HodgeAtoms

universe u

/-- Cancel a middle isomorphism and its inverse in a fourfold composition. -/
theorem isoCancelMiddleAux {C : Type*} [CategoryTheory.Category C] {U V W X : C}
    (β : U ≅ V) (P : U ≅ W) (Ciso : V ≅ X) :
    β.symm ≪≫ P ≪≫ (P.symm ≪≫ (β ≪≫ Ciso)) = Ciso := by
  have h1 : P ≪≫ P.symm ≪≫ (β ≪≫ Ciso) = β ≪≫ Ciso := by
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  calc β.symm ≪≫ P ≪≫ (P.symm ≪≫ (β ≪≫ Ciso)) = β.symm ≪≫ (β ≪≫ Ciso) :=
        congrArg (fun t => β.symm ≪≫ t) h1
    _ = Ciso := by
        apply Iso.ext
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]

private theorem pullbackChartIso_congr {X W : Scheme.{u}} {E₀ E₁ L : W.Modules}
    {N₀ N₁ T : X.Modules}
    (chart : ∀ (g : X ⟶ W), Flat g →
      ((Scheme.Modules.pullback g).obj E₀ ≅ N₀) →
      ((Scheme.Modules.pullback g).obj E₁ ≅ N₁) →
      ((Scheme.Modules.pullback g).obj L ≅ T))
    {f g : X ⟶ W} (hf : Flat f) (hg : Flat g) (h : f = g)
    (a₀ : (Scheme.Modules.pullback f).obj E₀ ≅ N₀)
    (a₁ : (Scheme.Modules.pullback f).obj E₁ ≅ N₁) :
    chart g hg (((Scheme.Modules.pullbackCongr h).app E₀).symm ≪≫ a₀)
        (((Scheme.Modules.pullbackCongr h).app E₁).symm ≪≫ a₁) =
      ((Scheme.Modules.pullbackCongr h).app L).symm ≪≫ chart f hf a₀ a₁ := by
  subst g
  have hc (E : W.Modules) :
      (Scheme.Modules.pullbackCongr (rfl : f = f)).app E = Iso.refl _ := by
    apply Iso.ext
    rw [Iso.app_hom, Stacks.PolarizedAlgebraization.pullbackCongr_hom_app_eq_eqToHom,
      eqToHom_refl, Iso.refl_hom]
  simp only [hc, Iso.refl_symm, Iso.refl_trans]

/-- The affine determinant identification respects self base change. The
comparison is taken for a roof-compatible determinant assignment; on the
two terms the chain isomorphism inserts `1` in the self tensor products.
The base-changed chart identifications are the transported ones: inverse
iterated-pullback comparison for `Spec` of the identity ring map on `A`
composed with `f`, then pullback of the original identification along
that map, then the associated-sheaf base-change comparison, then the
associated sheaf of extended scalars identified with `A ⊗[A] M`. The
middle step between the direct and base-changed identifications is the
component at the local determinant line of the pullback congruence
induced by an equality `f = ρ ≫ f`; the conclusion is that this
composite is the associated-sheaf map of the determinant assigned to
the chain isomorphism. -/
@[blueprint "affine_det_tilde_self_base_change"]
theorem affineDetTilde_selfBaseChange
    {S W P : Scheme.{u}} (p : P ⟶ S) (i : W ⟶ P) (d : ℕ)
    (hi : HodgeAtoms.IsRegularClosedImmersion i)
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.SmoothOfRelativeDimension d p]
    (_hd : 1 ≤ d)
    (_hE : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧
      Nonempty (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (d - 1))) ≅
        ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hi.1)).obj).over U))
    {A : CommRingCat.{u}} (f : Spec A ⟶ W) [Flat f]
    (M₀ M₁ : ModuleCat.{u} A) (δ : M₁ →ₗ[A] M₀) :
    letI : IsClosedImmersion i := hi.1
    let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
        S.sheaf P.sheaf).symm ⟨p.c⟩
    let Ω : P.Modules :=
      (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
    let E₀ := (Scheme.Modules.pullback i).obj Ω
    let E₁ : Scheme.Modules _ := i.conormal.obj
    let D := (SheafOfModules.exteriorPower W.sheaf d).obj E₀
    let C := (SheafOfModules.exteriorPower W.sheaf (d - 1)).obj E₁
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let dC := ModuleCat.ofHom δ
    let dB := ModuleCat.ofHom (δ.baseChange A)
    let C := HomologicalComplex.double dC hRel
    let B := HomologicalComplex.double dB hRel
    ∀ (hC : HasTwoTermProjectiveRanks C d (d - 1))
      (hB : HasTwoTermProjectiveRanks B d (d - 1))
      [E₀.IsQuasicoherent] [E₁.IsQuasicoherent] [D.IsQuasicoherent]
      [((SheafOfModules.exteriorPower W.sheaf (d - 1)).obj E₁).IsFinitePresentation],
    letI := hC.finite₁
    letI := hC.projective₁
    letI := hB.finite₁
    letI := hB.projective₁
    letI := hC.finite₀
    letI := hC.projective₀
    letI := hB.finite₀
    letI := hB.projective₀
    letI := exteriorPower.invertible_of_rankAtStalk_eq hC.rank₁
    letI := exteriorPower.invertible_of_rankAtStalk_eq hB.rank₁
    letI : Module.FinitePresentation A ((C.X (-1)).exteriorPower (d - 1)) :=
      @Module.finitePresentation_of_projective A _ _ _ _
        (exteriorPower.instProjective (d - 1)) (exteriorPower.instFinite)
    letI : Module.FinitePresentation A ((B.X (-1)).exteriorPower (d - 1)) :=
      @Module.finitePresentation_of_projective A _ _ _ _
        (exteriorPower.instProjective (d - 1)) (exteriorPower.instFinite)
    ∀ (e₀ : (Scheme.Modules.pullback f).obj E₀ ≅ tilde M₀)
      (e₁ : (Scheme.Modules.pullback f).obj E₁ ≅ tilde M₁)
      (m : C ≅ B)
      (hm₁ : (HomologicalComplex.doubleXIso₀ dC hRel).inv ≫ m.hom.f (-1) ≫
          (HomologicalComplex.doubleXIso₀ dB hRel).hom =
        (TensorProduct.lid A M₁).symm.toModuleIso.hom)
      (hm₀ : (HomologicalComplex.doubleXIso₁ dC hRel (by decide)).inv ≫ m.hom.f 0 ≫
          (HomologicalComplex.doubleXIso₁ dB hRel (by decide)).hom =
        (TensorProduct.lid A M₀).symm.toModuleIso.hom),
    let CC := CochainComplex (ModuleCat.{u} A) ℤ
    let det (K : CC) (r₀ r₁ : ℕ) :=
      (⋀[A]^r₀ (K.X 0)) ⊗[A] Module.Dual A (⋀[A]^r₁ (K.X (-1)))
    let ranks := @HasTwoTermProjectiveRanks A _
    ∀ (Det : ∀ {K L : CC} {k₀ k₁ l₀ l₁ : ℕ},
      ranks K k₀ k₁ → ranks L l₀ l₁ → (g : K ⟶ L) → QuasiIso g →
      det K k₀ k₁ ≃ₗ[A] det L l₀ l₁),
      (∀ {K L T : CC} {k₀ k₁ l₀ l₁ t₀ t₁ : ℕ}
        (hK : ranks K k₀ k₁) (hL : ranks L l₀ l₁) (hT : ranks T t₀ t₁)
        (g : K ⟶ L) (hg : QuasiIso g)
        (b : T ⟶ K) (c : T ⟶ L) [QuasiIso b] [QuasiIso c]
        (hb₀ : Function.Surjective (b.f 0).hom) (hb₁ : Function.Surjective (b.f (-1)).hom)
        (hc₀ : Function.Surjective (c.f 0).hom) (hc₁ : Function.Surjective (c.f (-1)).hom),
        Homotopy (b ≫ g) c →
        Det hK hL g hg = affineTwoTermDetIso hK hL hT b c hb₀ hb₁ hc₀ hc₁) →
    let ρ := Spec.map (CommRingCat.ofHom (algebraMap A A))
    letI : Flat ρ := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    let F := tilde.functor A
    let pullTerm {E : W.Modules} {M : ModuleCat.{u} A}
        (e : (Scheme.Modules.pullback f).obj E ≅ tilde M) :=
      ((Scheme.Modules.pullbackComp ρ f).symm.app E) ≪≫
        (Scheme.Modules.pullback ρ).mapIso e ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap A A))).app M ≪≫
        F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := A) M)
    let β := affineLocalDeterminantTildeIso p i d hi _hd _hE f
      (C.X 0) (C.X (-1))
      (e₀ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₁ dC hRel (by decide)).symm)
      (e₁ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₀ dC hRel).symm)
    let α := affineLocalDeterminantTildeIso p i d hi _hd _hE (ρ ≫ f)
      (B.X 0) (B.X (-1))
      (pullTerm e₀ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₁ dB hRel (by decide)).symm)
      (pullTerm e₁ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₀ dB hRel).symm)
    ∀ (hId : f = ρ ≫ f),
      β.symm ≪≫ (Scheme.Modules.pullbackCongr hId).app
          (localDeterminantLine p i d inferInstance _hd hi _hE) ≪≫ α =
        F.mapIso (Det hC hB m.hom inferInstance).toModuleIso := by
  intro α Ω E₀ E₁ D Cext hRel dC dB Cplx B
  intro hC hB
  intro _ _ _ _
  intro e₀ e₁ m hm₁ hm₀
  intro _ _ _
  intro Det hRoof
  intro ρ F pullTerm β α'
  intro hId
  have hcomp₁ : HomologicalComplex.Hom.isoApp m (-1) =
      HomologicalComplex.doubleXIso₀ dC hRel ≪≫ (TensorProduct.lid A M₁).symm.toModuleIso ≪≫
        (HomologicalComplex.doubleXIso₀ dB hRel).symm := by
    apply Iso.ext
    have h := congrArg (fun t => (HomologicalComplex.doubleXIso₀ dC hRel).hom ≫ t ≫
      (HomologicalComplex.doubleXIso₀ dB hRel).inv) hm₁
    rw [HomologicalComplex.Hom.isoApp_hom]
    have h' : m.hom.f (-1) = (HomologicalComplex.doubleXIso₀ dC hRel).hom ≫
        (TensorProduct.lid A M₁).symm.toModuleIso.hom ≫
          (HomologicalComplex.doubleXIso₀ dB hRel).inv := by
      simpa using h
    rw [h']
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  have hcomp₀ : HomologicalComplex.Hom.isoApp m 0 =
      HomologicalComplex.doubleXIso₁ dC hRel (by decide) ≪≫
        (TensorProduct.lid A M₀).symm.toModuleIso ≪≫
        (HomologicalComplex.doubleXIso₁ dB hRel (by decide)).symm := by
    apply Iso.ext
    have h := congrArg (fun t => (HomologicalComplex.doubleXIso₁ dC hRel (by decide)).hom ≫ t ≫
      (HomologicalComplex.doubleXIso₁ dB hRel (by decide)).inv) hm₀
    rw [HomologicalComplex.Hom.isoApp_hom]
    have h' : m.hom.f 0 = (HomologicalComplex.doubleXIso₁ dC hRel (by decide)).hom ≫
        (TensorProduct.lid A M₀).symm.toModuleIso.hom ≫
          (HomologicalComplex.doubleXIso₁ dB hRel (by decide)).inv := by
      simpa using h
    rw [h']
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  have hsurjId : ∀ {K : CochainComplex (ModuleCat.{u} A) ℤ} (i : ℤ),
      Function.Surjective (((𝟙 K : K ⟶ K).f i).hom) := by
    intro K i y
    exact ⟨y, by simp⟩
  have hsurjm : ∀ i : ℤ, Function.Surjective (m.hom.f i).hom := by
    intro i y
    refine ⟨(m.inv.f i).hom y, ?_⟩
    have h := LinearMap.congr_fun (congrArg (fun φ : B ⟶ B => (φ.f i).hom) m.inv_hom_id) y
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_comp,
      ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply] at h
    exact h
  have hDet : Det hC hB m.hom inferInstance =
      TensorProduct.congr ((HomologicalComplex.Hom.isoApp m 0).toLinearEquiv.exteriorPower d)
        (((HomologicalComplex.Hom.isoApp m (-1)).toLinearEquiv.exteriorPower (d - 1)).symm.dualMap) := by
    have hroof := hRoof hC hB hC m.hom inferInstance (𝟙 Cplx) m.hom
      (hsurjId 0) (hsurjId (-1)) (hsurjm 0) (hsurjm (-1))
      (by simp only [Category.id_comp]; exact Homotopy.refl _)
    have hrefl (i : ℤ) (n : ℕ) :
        (HomologicalComplex.Hom.isoApp (Iso.refl Cplx) i).toLinearEquiv.exteriorPower n =
          LinearEquiv.refl A _ := by
      have he : (HomologicalComplex.Hom.isoApp (Iso.refl Cplx) i).toLinearEquiv =
          LinearEquiv.refl A (Cplx.X i) := by
        ext x
        simp [Iso.toLinearEquiv_apply]
      rw [he, LinearEquiv.exteriorPower_refl]
    have hIdDet : HodgeAtoms.affineSurjectiveTwoTermDetIso hC hC (𝟙 Cplx)
        (hsurjId 0) (hsurjId (-1)) =
        TensorProduct.congr ((HomologicalComplex.Hom.isoApp (Iso.refl Cplx) 0).toLinearEquiv.exteriorPower d)
          (((HomologicalComplex.Hom.isoApp (Iso.refl Cplx) (-1)).toLinearEquiv.exteriorPower (d - 1)).symm.dualMap) :=
      affineSurjectiveTwoTermDetIso_of_iso hC hC (Iso.refl Cplx) (hsurjId 0) (hsurjId (-1))
    rw [hroof, HodgeAtoms.affineTwoTermDetIso_eq,
      affineSurjectiveTwoTermDetIso_of_iso hC hB m (hsurjm 0) (hsurjm (-1)),
      hIdDet, hrefl 0 d, hrefl (-1) (d - 1)]
    simp
  haveI : Module.Finite A M₁ := by
    haveI := hC.finite₁
    exact Module.Finite.of_surjective (HomologicalComplex.doubleXIso₀ dC hRel).hom.hom
      (fun y => ⟨(HomologicalComplex.doubleXIso₀ dC hRel).inv.hom y, by
        have h := LinearMap.congr_fun (congrArg
          (fun φ : M₁ ⟶ M₁ => φ.hom)
          (HomologicalComplex.doubleXIso₀ dC hRel).inv_hom_id) y
        simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
          LinearMap.id_apply] at h
        exact h⟩)
  haveI := hB.finite₁
  haveI := hB.projective₁
  haveI : Module.Projective A (ModuleCat.of A (A ⊗[A] M₁)) :=
    Module.Projective.of_equiv' (HomologicalComplex.doubleXIso₀ dB hRel).toLinearEquiv
  haveI : Module.Finite A (ModuleCat.of A (A ⊗[A] M₁)) :=
    Module.Finite.equiv (HomologicalComplex.doubleXIso₀ dB hRel).toLinearEquiv
  haveI : Module.FinitePresentation A ((ModuleCat.of A (A ⊗[A] M₁)).exteriorPower (d - 1)) :=
    @Module.finitePresentation_of_projective A _ _ _ _
      (exteriorPower.instProjective (d - 1)) (exteriorPower.instFinite)
  haveI : Module.FinitePresentation A ((B.X (-1)).exteriorPower (d - 1)) :=
    @Module.finitePresentation_of_projective A _ _ _ _
      (exteriorPower.instProjective (d - 1)) (exteriorPower.instFinite)
  haveI := hC.finite₁
  haveI := hC.projective₁
  haveI : Module.FinitePresentation A ((Cplx.X (-1)).exteriorPower (d - 1)) :=
    @Module.finitePresentation_of_projective A _ _ _ _
      (exteriorPower.instProjective (d - 1)) (exteriorPower.instFinite)
  have hα : α' = ((Scheme.Modules.pullbackCongr hId).app
        (HodgeAtoms.localDeterminantLine p i d inferInstance _hd hi _hE)).symm ≪≫
      affineLocalDeterminantTildeIso p i d hi _hd _hE f (B.X 0) (B.X (-1))
        (e₀ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₁ dC hRel (by decide)).symm ≪≫
          F.mapIso (HomologicalComplex.Hom.isoApp m 0))
        (e₁ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₀ dC hRel).symm ≪≫
          F.mapIso (HomologicalComplex.Hom.isoApp m (-1))) := by
    have step1 : α' =
        affineLocalDeterminantTildeIso p i d hi _hd _hE (ρ ≫ f)
          (ModuleCat.of A (A ⊗[A] M₀)) (ModuleCat.of A (A ⊗[A] M₁))
          (pullTerm e₀) (pullTerm e₁) ≪≫
          F.mapIso (TensorProduct.congr
            ((HomologicalComplex.doubleXIso₁ dB hRel (by decide)).symm.toLinearEquiv.exteriorPower d)
            (((HomologicalComplex.doubleXIso₀ dB hRel).symm.toLinearEquiv.exteriorPower (d - 1)).symm.dualMap)).toModuleIso :=
      affineLocalDeterminantTildeIso_congr p i d hi _hd _hE (ρ ≫ f)
        (ModuleCat.of A (A ⊗[A] M₀)) (ModuleCat.of A (A ⊗[A] M₁)) (B.X 0) (B.X (-1))
        (pullTerm e₀) (pullTerm e₁)
        (HomologicalComplex.doubleXIso₁ dB hRel (by decide)).symm
        (HomologicalComplex.doubleXIso₀ dB hRel).symm
    have step2 : affineLocalDeterminantTildeIso p i d hi _hd _hE (ρ ≫ f)
          (ModuleCat.of A (A ⊗[A] M₀)) (ModuleCat.of A (A ⊗[A] M₁))
          (pullTerm e₀) (pullTerm e₁) =
        ((Scheme.Modules.pullbackCongr hId).app
            (HodgeAtoms.localDeterminantLine p i d inferInstance _hd hi _hE)).symm ≪≫
          affineLocalDeterminantTildeIso p i d hi _hd _hE f
            (ModuleCat.of A (A ⊗[A] M₀)) (ModuleCat.of A (A ⊗[A] M₁))
            (e₀ ≪≫ F.mapIso (TensorProduct.lid A M₀).symm.toModuleIso)
            (e₁ ≪≫ F.mapIso (TensorProduct.lid A M₁).symm.toModuleIso) := by
      have t₀ : pullTerm e₀ = _ := affineTildePullbackTerm f e₀ hId
      have t₁ : pullTerm e₁ = _ := affineTildePullbackTerm f e₁ hId
      rw [t₀, t₁]
      let chart (g : Spec A ⟶ W) (hg : Flat g)
          (a₀ : (Scheme.Modules.pullback g).obj E₀ ≅ tilde (ModuleCat.of A (A ⊗[A] M₀)))
          (a₁ : (Scheme.Modules.pullback g).obj E₁ ≅ tilde (ModuleCat.of A (A ⊗[A] M₁))) := by
        letI := hg
        exact affineLocalDeterminantTildeIso p i d hi _hd _hE g
          (ModuleCat.of A (A ⊗[A] M₀)) (ModuleCat.of A (A ⊗[A] M₁)) a₀ a₁
      exact pullbackChartIso_congr chart inferInstance inferInstance hId
        (e₀ ≪≫ F.mapIso (TensorProduct.lid A M₀).symm.toModuleIso)
        (e₁ ≪≫ F.mapIso (TensorProduct.lid A M₁).symm.toModuleIso)
    have step3 : affineLocalDeterminantTildeIso p i d hi _hd _hE f
          (ModuleCat.of A (A ⊗[A] M₀)) (ModuleCat.of A (A ⊗[A] M₁))
          (e₀ ≪≫ F.mapIso (TensorProduct.lid A M₀).symm.toModuleIso)
          (e₁ ≪≫ F.mapIso (TensorProduct.lid A M₁).symm.toModuleIso) ≪≫
        F.mapIso (TensorProduct.congr
          ((HomologicalComplex.doubleXIso₁ dB hRel (by decide)).symm.toLinearEquiv.exteriorPower d)
          (((HomologicalComplex.doubleXIso₀ dB hRel).symm.toLinearEquiv.exteriorPower (d - 1)).symm.dualMap)).toModuleIso =
      affineLocalDeterminantTildeIso p i d hi _hd _hE f (B.X 0) (B.X (-1))
        ((e₀ ≪≫ F.mapIso (TensorProduct.lid A M₀).symm.toModuleIso) ≪≫
          F.mapIso (HomologicalComplex.doubleXIso₁ dB hRel (by decide)).symm)
        ((e₁ ≪≫ F.mapIso (TensorProduct.lid A M₁).symm.toModuleIso) ≪≫
          F.mapIso (HomologicalComplex.doubleXIso₀ dB hRel).symm) :=
      (affineLocalDeterminantTildeIso_congr p i d hi _hd _hE f
        (ModuleCat.of A (A ⊗[A] M₀)) (ModuleCat.of A (A ⊗[A] M₁)) (B.X 0) (B.X (-1))
        (e₀ ≪≫ F.mapIso (TensorProduct.lid A M₀).symm.toModuleIso)
        (e₁ ≪≫ F.mapIso (TensorProduct.lid A M₁).symm.toModuleIso)
        (HomologicalComplex.doubleXIso₁ dB hRel (by decide)).symm
        (HomologicalComplex.doubleXIso₀ dB hRel).symm).symm
    have hterm₀ : (e₀ ≪≫ F.mapIso (TensorProduct.lid A M₀).symm.toModuleIso) ≪≫
          F.mapIso (HomologicalComplex.doubleXIso₁ dB hRel (by decide)).symm =
        e₀ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₁ dC hRel (by decide)).symm ≪≫
          F.mapIso (HomologicalComplex.Hom.isoApp m 0) := by
      have hinner : (TensorProduct.lid A M₀).symm.toModuleIso ≪≫
            (HomologicalComplex.doubleXIso₁ dB hRel (by decide)).symm =
          (HomologicalComplex.doubleXIso₁ dC hRel (by decide)).symm ≪≫
            HomologicalComplex.Hom.isoApp m 0 := by
        rw [hcomp₀]
        apply Iso.ext
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
          Iso.inv_hom_id_assoc, Category.id_comp]
      calc (e₀ ≪≫ F.mapIso (TensorProduct.lid A M₀).symm.toModuleIso) ≪≫
            F.mapIso (HomologicalComplex.doubleXIso₁ dB hRel (by decide)).symm
          = e₀ ≪≫ (F.mapIso (TensorProduct.lid A M₀).symm.toModuleIso ≪≫
              F.mapIso (HomologicalComplex.doubleXIso₁ dB hRel (by decide)).symm) :=
            Iso.trans_assoc _ _ _
        _ = e₀ ≪≫ F.mapIso ((TensorProduct.lid A M₀).symm.toModuleIso ≪≫
              (HomologicalComplex.doubleXIso₁ dB hRel (by decide)).symm) :=
            congrArg (fun t => e₀ ≪≫ t) (F.mapIso_trans _ _).symm
        _ = e₀ ≪≫ F.mapIso ((HomologicalComplex.doubleXIso₁ dC hRel (by decide)).symm ≪≫
              HomologicalComplex.Hom.isoApp m 0) :=
            congrArg (fun t => e₀ ≪≫ F.mapIso t) hinner
        _ = e₀ ≪≫ (F.mapIso (HomologicalComplex.doubleXIso₁ dC hRel (by decide)).symm ≪≫
              F.mapIso (HomologicalComplex.Hom.isoApp m 0)) :=
            congrArg (fun t => e₀ ≪≫ t) (F.mapIso_trans _ _)
        _ = e₀ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₁ dC hRel (by decide)).symm ≪≫
              F.mapIso (HomologicalComplex.Hom.isoApp m 0) := (Iso.trans_assoc _ _ _).symm
    have hterm₁ : (e₁ ≪≫ F.mapIso (TensorProduct.lid A M₁).symm.toModuleIso) ≪≫
          F.mapIso (HomologicalComplex.doubleXIso₀ dB hRel).symm =
        e₁ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₀ dC hRel).symm ≪≫
          F.mapIso (HomologicalComplex.Hom.isoApp m (-1)) := by
      have hinner : (TensorProduct.lid A M₁).symm.toModuleIso ≪≫
            (HomologicalComplex.doubleXIso₀ dB hRel).symm =
          (HomologicalComplex.doubleXIso₀ dC hRel).symm ≪≫
            HomologicalComplex.Hom.isoApp m (-1) := by
        rw [hcomp₁]
        apply Iso.ext
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
          Iso.inv_hom_id_assoc, Category.id_comp]
      calc (e₁ ≪≫ F.mapIso (TensorProduct.lid A M₁).symm.toModuleIso) ≪≫
            F.mapIso (HomologicalComplex.doubleXIso₀ dB hRel).symm
          = e₁ ≪≫ (F.mapIso (TensorProduct.lid A M₁).symm.toModuleIso ≪≫
              F.mapIso (HomologicalComplex.doubleXIso₀ dB hRel).symm) :=
            Iso.trans_assoc _ _ _
        _ = e₁ ≪≫ F.mapIso ((TensorProduct.lid A M₁).symm.toModuleIso ≪≫
              (HomologicalComplex.doubleXIso₀ dB hRel).symm) :=
            congrArg (fun t => e₁ ≪≫ t) (F.mapIso_trans _ _).symm
        _ = e₁ ≪≫ F.mapIso ((HomologicalComplex.doubleXIso₀ dC hRel).symm ≪≫
              HomologicalComplex.Hom.isoApp m (-1)) :=
            congrArg (fun t => e₁ ≪≫ F.mapIso t) hinner
        _ = e₁ ≪≫ (F.mapIso (HomologicalComplex.doubleXIso₀ dC hRel).symm ≪≫
              F.mapIso (HomologicalComplex.Hom.isoApp m (-1))) :=
            congrArg (fun t => e₁ ≪≫ t) (F.mapIso_trans _ _)
        _ = e₁ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₀ dC hRel).symm ≪≫
              F.mapIso (HomologicalComplex.Hom.isoApp m (-1)) := (Iso.trans_assoc _ _ _).symm
    erw [hterm₀, hterm₁] at step3
    rw [step1, step2]
    exact (Iso.trans_assoc _ _ _).trans (congrArg (fun t =>
      ((Scheme.Modules.pullbackCongr hId).app
        (HodgeAtoms.localDeterminantLine p i d inferInstance _hd hi _hE)).symm ≪≫ t) step3)
  have stepB : affineLocalDeterminantTildeIso p i d hi _hd _hE f (B.X 0) (B.X (-1))
        (e₀ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₁ dC hRel (by decide)).symm ≪≫
          F.mapIso (HomologicalComplex.Hom.isoApp m 0))
        (e₁ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₀ dC hRel).symm ≪≫
          F.mapIso (HomologicalComplex.Hom.isoApp m (-1))) =
      β ≪≫ F.mapIso (TensorProduct.congr ((HomologicalComplex.Hom.isoApp m 0).toLinearEquiv.exteriorPower d)
        (((HomologicalComplex.Hom.isoApp m (-1)).toLinearEquiv.exteriorPower (d - 1)).symm.dualMap)).toModuleIso :=
    affineLocalDeterminantTildeIso_congr p i d hi _hd _hE f (Cplx.X 0) (Cplx.X (-1))
      (B.X 0) (B.X (-1))
      (e₀ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₁ dC hRel (by decide)).symm)
      (e₁ ≪≫ F.mapIso (HomologicalComplex.doubleXIso₀ dC hRel).symm)
      (HomologicalComplex.Hom.isoApp m 0) (HomologicalComplex.Hom.isoApp m (-1))
  rw [hα, hDet, stepB]
  exact isoCancelMiddleAux β _ _


set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.affineDetTilde_selfBaseChange_direct"]
theorem affineDetTilde_selfBaseChange_direct
    {S W P : Scheme.{u}} (p : P ⟶ S) (i : W ⟶ P) (d : ℕ)
    (hi : IsRegularClosedImmersion i) [Smooth p] [SmoothOfRelativeDimension d p]
    (hd : 1 ≤ d)
    (hE : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧ Nonempty
      (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (d-1))) ≅
        ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hi.1)).obj).over U))
    {A : CommRingCat.{u}} (f : Spec A ⟶ W) [Flat f]
    (M₀ M₁ N₀ N₁ : ModuleCat.{u} A)
    [Module.FinitePresentation A (N₁.exteriorPower (d-1))] :
    letI : IsClosedImmersion i := hi.1
    let ap : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv S.sheaf P.sheaf).symm ⟨p.c⟩
    let Ω : P.Modules := (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' ap.hom)
    let E₀ := (Scheme.Modules.pullback i).obj Ω
    let E₁ := i.conormal.obj
    let D := (SheafOfModules.exteriorPower W.sheaf d).obj E₀
    let N := (SheafOfModules.exteriorPower W.sheaf (d-1)).obj E₁
    ∀ [E₀.IsQuasicoherent] [E₁.IsQuasicoherent] [D.IsQuasicoherent] [N.IsFinitePresentation]
      (e₀ : (Scheme.Modules.pullback f).obj E₀ ≅ tilde M₀)
      (e₁ : (Scheme.Modules.pullback f).obj E₁ ≅ tilde M₁)
      (v₀ : ModuleCat.of A (A ⊗[A] M₀) ≅ N₀)
      (v₁ : ModuleCat.of A (A ⊗[A] M₁) ≅ N₁),
    let ρ := Spec.map (CommRingCat.ofHom (algebraMap A A))
    letI : Flat ρ := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    let F := tilde.functor A
    let pullTerm {E : W.Modules} {M : ModuleCat.{u} A} (e : (Scheme.Modules.pullback f).obj E ≅ tilde M) :=
      ((Scheme.Modules.pullbackComp ρ f).symm.app E) ≪≫ (Scheme.Modules.pullback ρ).mapIso e ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso (CommRingCat.ofHom (algebraMap A A))).app M ≪≫
      F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := A) M)
    ∀ (hId : f = ρ ≫ f),
      affineLocalDeterminantTildeIso p i d hi hd hE (ρ ≫ f) N₀ N₁
          (pullTerm e₀ ≪≫ F.mapIso v₀) (pullTerm e₁ ≪≫ F.mapIso v₁) =
      ((Scheme.Modules.pullbackCongr hId).app (localDeterminantLine p i d inferInstance hd hi hE)).symm ≪≫
        affineLocalDeterminantTildeIso p i d hi hd hE f N₀ N₁
          ((e₀ ≪≫ F.mapIso (TensorProduct.lid A M₀).symm.toModuleIso) ≪≫ F.mapIso v₀)
          ((e₁ ≪≫ F.mapIso (TensorProduct.lid A M₁).symm.toModuleIso) ≪≫ F.mapIso v₁) := by
  intro ap Ω E₀ E₁ D N _ _ _ _ e₀ e₁ v₀ v₁ ρ F pullTerm hId
  have t₀ : pullTerm e₀ = ((Scheme.Modules.pullbackCongr hId).app E₀).symm ≪≫
      (e₀ ≪≫ F.mapIso (TensorProduct.lid A M₀).symm.toModuleIso) := affineTildePullbackTerm f e₀ hId
  have t₁ : pullTerm e₁ = ((Scheme.Modules.pullbackCongr hId).app E₁).symm ≪≫
      (e₁ ≪≫ F.mapIso (TensorProduct.lid A M₁).symm.toModuleIso) := affineTildePullbackTerm f e₁ hId
  let chart (g : Spec A ⟶ W) (hg : Flat g)
      (a₀ : (Scheme.Modules.pullback g).obj E₀ ≅ tilde N₀)
      (a₁ : (Scheme.Modules.pullback g).obj E₁ ≅ tilde N₁) := by
    letI := hg
    exact affineLocalDeterminantTildeIso p i d hi hd hE g N₀ N₁ a₀ a₁
  let a₀ : (Scheme.Modules.pullback f).obj E₀ ≅ tilde N₀ :=
    (e₀ ≪≫ F.mapIso (TensorProduct.lid A M₀).symm.toModuleIso) ≪≫ F.mapIso v₀
  let a₁ : (Scheme.Modules.pullback f).obj E₁ ≅ tilde N₁ :=
    (e₁ ≪≫ F.mapIso (TensorProduct.lid A M₁).symm.toModuleIso) ≪≫ F.mapIso v₁
  have ht₀ : pullTerm e₀ ≪≫ F.mapIso v₀ = ((Scheme.Modules.pullbackCongr hId).app E₀).symm ≪≫ a₀ := by
    rw [t₀]
    exact Iso.trans_assoc _ _ _
  have ht₁ : pullTerm e₁ ≪≫ F.mapIso v₁ = ((Scheme.Modules.pullbackCongr hId).app E₁).symm ≪≫ a₁ := by
    rw [t₁]
    exact Iso.trans_assoc _ _ _
  have hchart := pullbackChartIso_congr chart inferInstance inferInstance hId a₀ a₁
  change chart (ρ ≫ f) inferInstance (pullTerm e₀ ≪≫ F.mapIso v₀) (pullTerm e₁ ≪≫ F.mapIso v₁) =
    ((Scheme.Modules.pullbackCongr hId).app (localDeterminantLine p i d inferInstance hd hi hE)).symm ≪≫
      chart f inferInstance a₀ a₁
  rw [ht₀, ht₁]
  exact hchart

end HodgeAtoms

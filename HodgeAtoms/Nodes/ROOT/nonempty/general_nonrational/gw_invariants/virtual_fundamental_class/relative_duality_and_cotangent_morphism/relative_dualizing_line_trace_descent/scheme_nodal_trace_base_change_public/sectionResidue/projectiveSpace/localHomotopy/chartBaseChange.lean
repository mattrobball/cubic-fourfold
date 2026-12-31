module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.exists.restrict.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.degreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.localHomotopy.unshift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.singleToPushforwardRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.etaRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.unitNatural.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.api
import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le
import StacksFrontier.AlgebraicGeometry.QuasiCoherent.Extend.GraphKernel
import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.Valuative
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.TopDegreeExactPullback
import StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.AffineReflexivePowerTilde
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pushforward pullbackComp pushforwardComp
  pullbackCongr pushforwardCongr pullbackObjUnitIso pullbackPushforwardAdjunction
  derivedPushforwardBaseChange)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard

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
local notation "α[" f "]" =>
  @Functor.totalLeftDerivedCounit _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
set_option quotPrecheck false in
local notation "β[" f "]" => Scheme.Modules.rightDerivedPushforwardUnit f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
local notation "K[" X ", " n "]" => CochainComplex.singleFunctor (Scheme.Modules X) n
local notation "O[" X "]" => 𝟙_ (Scheme.Modules X)

/-- Compatibility of `pushforwardCongr` with the pullback-pushforward counit. -/
theorem pullback_pushforwardCongr_counit {X Y : Scheme.{u}} {u v : X ⟶ Y} (e : u = v)
    (N : X.Modules) :
    (pullback v).map ((pushforwardCongr e).hom.app N) ≫
        (pullbackPushforwardAdjunction v).counit.app N =
      (pullbackCongr e).inv.app ((pushforward u).obj N) ≫
        (pullbackPushforwardAdjunction u).counit.app N := by
  have h := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_symm_comp_pushforwardCongr_hom_app
    e (𝟙 ((pushforward u).obj N))
  simpa [Adjunction.homEquiv_counit] using h

/-- Compatibility of `pushforwardComp` with the pullback-pushforward counit. -/
theorem pullback_pushforwardComp_counit {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (N : X.Modules) :
    (pullback (f ≫ g)).map ((pushforwardComp f g).hom.app N) ≫
        (pullbackPushforwardAdjunction (f ≫ g)).counit.app N =
      (pullbackComp f g).inv.app ((pushforward g).obj ((pushforward f).obj N)) ≫
        (pullback f).map ((pullbackPushforwardAdjunction g).counit.app ((pushforward f).obj N)) ≫
        (pullbackPushforwardAdjunction f).counit.app N := by
  have h := CategoryTheory.conjugateEquiv_counit
    ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f))
    (pullbackPushforwardAdjunction (f ≫ g)) (pullbackComp f g).inv N
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h
  simpa [Adjunction.comp_counit_app, Category.assoc] using h

/-- If `k ≫ σ = i' ≫ a` with `k` an isomorphism, `i'` a closed immersion, and `a` an open
immersion, then the pullback-pushforward counit along `σ` is an isomorphism on quasi-coherent
modules. -/
theorem isIso_counit_app_of_factor_closed_open {S P X Y : Scheme.{u}}
    (σ : S ⟶ P) (k : Y ⟶ S) [IsIso k] (i' : Y ⟶ X) [IsClosedImmersion i']
    (a : X ⟶ P) [IsOpenImmersion a] (w : k ≫ σ = i' ≫ a)
    (N : S.Modules) [N.IsQuasicoherent] :
    IsIso ((pullbackPushforwardAdjunction σ).counit.app N) := by
  let f : S ⟶ X := inv k ≫ i'
  have hf : f ≫ a = σ := by simp [f, ← w]
  have : IsClosedImmersion (inv k) := inferInstance
  have : IsClosedImmersion f := IsClosedImmersion.comp (inv k) i'
  have : IsIso ((pullbackPushforwardAdjunction f).counit.app N) :=
    Stacks.AlgebraicGeometry.isIso_pullbackPushforwardAdjunction_counit_app_of_mono f N
  have : IsIso ((pullbackPushforwardAdjunction a).counit.app ((pushforward f).obj N)) :=
    NatIso.isIso_app_of_isIso (pullbackPushforwardAdjunction a).counit ((pushforward f).obj N)
  have hc := pullback_pushforwardComp_counit f a N
  have hfa : IsIso ((pullbackPushforwardAdjunction (f ≫ a)).counit.app N) := by
    have hRHS : IsIso ((pullbackComp f a).inv.app ((pushforward a).obj ((pushforward f).obj N)) ≫
        (pullback f).map ((pullbackPushforwardAdjunction a).counit.app ((pushforward f).obj N)) ≫
        (pullbackPushforwardAdjunction f).counit.app N) := inferInstance
    rw [← hc] at hRHS
    exact IsIso.of_isIso_comp_left ((pullback (f ≫ a)).map ((pushforwardComp f a).hom.app N)) _
  have hcg := pullback_pushforwardCongr_counit hf N
  have hRHS : IsIso ((pullbackCongr hf).inv.app ((pushforward (f ≫ a)).obj N) ≫
      (pullbackPushforwardAdjunction (f ≫ a)).counit.app N) := inferInstance
  rw [← hcg] at hRHS
  exact IsIso.of_isIso_comp_left ((pullback σ).map ((pushforwardCongr hf).hom.app N)) _

/-- The ordinary base-change morphism `a^* σ_* N ⟶ i'_* k^* N` for a commutative square
`k ≫ σ = i' ≫ a`. -/
noncomputable def openChartBaseChangeHom {S P X Y : Scheme.{u}}
    (σ : S ⟶ P) (k : Y ⟶ S) (i' : Y ⟶ X) (a : X ⟶ P) (w : k ≫ σ = i' ≫ a) (N : S.Modules) :
    (pullback a).obj ((pushforward σ).obj N) ⟶ (pushforward i').obj ((pullback k).obj N) :=
  (pullbackPushforwardAdjunction i').homEquiv _ _
    ((pullbackComp i' a).hom.app ((pushforward σ).obj N) ≫
      (pullbackCongr w.symm).hom.app ((pushforward σ).obj N) ≫
      (pullbackComp k σ).inv.app ((pushforward σ).obj N) ≫
      (pullback k).map ((pullbackPushforwardAdjunction σ).counit.app N))

/-- When `k` is an isomorphism and `a` is an open immersion, `openChartBaseChangeHom` is an
isomorphism. -/
theorem isIso_openChartBaseChangeHom {S P X Y : Scheme.{u}}
    (σ : S ⟶ P) (k : Y ⟶ S) [IsIso k] (i' : Y ⟶ X) (a : X ⟶ P) [IsOpenImmersion a]
    (w : k ≫ σ = i' ≫ a) (N : S.Modules) :
    IsIso (openChartBaseChangeHom σ k i' a w N) := by
  let f : S ⟶ X := inv k ≫ i'
  have hf : f ≫ a = σ := by simp [f, ← w]
  have hkf : k ≫ f = i' := by simp [f]
  have : IsIso (pullbackPushforwardAdjunction k).unit := by
    refine Adjunction.isIso_unit_of_iso (pullbackPushforwardAdjunction k) ?_
    exact Functor.isoWhiskerRight (k.pullbackIsoPushforwardInv) (pushforward k) ≪≫
      pushforwardComp (inv k) k ≪≫ pushforwardCongr (IsIso.inv_hom_id k) ≪≫
      Scheme.Modules.pushforwardId S
  let iso : (pullback a).obj ((pushforward σ).obj N) ≅ (pushforward i').obj ((pullback k).obj N) :=
    (pullback a).mapIso ((pushforwardCongr hf.symm).app N) ≪≫
    (pullback a).mapIso ((pushforwardComp f a).app N).symm ≪≫
    asIso ((pullbackPushforwardAdjunction a).counit.app ((pushforward f).obj N)) ≪≫
    (pushforward f).mapIso (asIso ((pullbackPushforwardAdjunction k).unit.app N)) ≪≫
    (pushforwardComp k f).app ((pullback k).obj N) ≪≫
    (pushforwardCongr hkf).app ((pullback k).obj N)
  suffices h : openChartBaseChangeHom σ k i' a w N = iso.hom by
    rw [h]; infer_instance
  apply ((pullbackPushforwardAdjunction i').homEquiv _ _).symm.injective
  dsimp only [openChartBaseChangeHom]
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  dsimp only [iso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    asIso_hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [pullback_pushforwardCongr_counit hkf ((pullback k).obj N)]
  have hnat_congr := (pullbackCongr hkf).inv.naturality
    ((pushforwardComp k f).hom.app ((pullback k).obj N))
  rw [reassoc_of% hnat_congr, pullback_pushforwardComp_counit k f ((pullback k).obj N)]
  have hnat_comp_kf := (pullbackComp k f).inv.naturality
    ((pushforward f).map ((pullbackPushforwardAdjunction k).unit.app N))
  dsimp only [Functor.comp_map] at hnat_comp_kf
  have hnat_counit_f := (pullbackPushforwardAdjunction f).counit.naturality
    ((pullbackPushforwardAdjunction k).unit.app N)
  dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj] at hnat_counit_f
  have htri_k := (pullbackPushforwardAdjunction k).left_triangle_components N
  have hunit_f : (pullback (k ≫ f)).map ((pushforward f).map ((pullbackPushforwardAdjunction k).unit.app N)) ≫
        (pullbackComp k f).inv.app ((pushforward f).obj ((pushforward k).obj ((pullback k).obj N))) ≫
        (pullback k).map ((pullbackPushforwardAdjunction f).counit.app ((pushforward k).obj ((pullback k).obj N))) ≫
        (pullbackPushforwardAdjunction k).counit.app ((pullback k).obj N) =
      (pullbackComp k f).inv.app ((pushforward f).obj N) ≫
        (pullback k).map ((pullbackPushforwardAdjunction f).counit.app N) := by
    rw [reassoc_of% hnat_comp_kf, ← Functor.map_comp_assoc, hnat_counit_f,
      Functor.map_comp, Category.assoc, htri_k]
    simp only [Functor.id_obj, Category.comp_id]
  have hnat_congr_unit := (pullbackCongr hkf).inv.naturality
    ((pushforward f).map ((pullbackPushforwardAdjunction k).unit.app N))
  rw [reassoc_of% hnat_congr_unit]
  have hstep2 : (pullback i').map ((pullback a).map ((pushforwardCongr hf.symm).hom.app N)) ≫
        (pullback i').map ((pullback a).map ((pushforwardComp f a).inv.app N)) ≫
        (pullback i').map ((pullbackPushforwardAdjunction a).counit.app ((pushforward f).obj N)) ≫
        (pullbackCongr hkf).inv.app ((pushforward f).obj N) ≫
        (pullbackComp k f).inv.app ((pushforward f).obj N) ≫
        (pullback k).map ((pullbackPushforwardAdjunction f).counit.app N) =
      (pullbackComp i' a).hom.app ((pushforward σ).obj N) ≫
        (pullbackCongr w.symm).hom.app ((pushforward σ).obj N) ≫
        (pullbackComp k σ).inv.app ((pushforward σ).obj N) ≫
        (pullback k).map ((pullbackPushforwardAdjunction σ).counit.app N) := by
    have hn1 := (pullbackCongr hkf).inv.naturality
      ((pullbackPushforwardAdjunction a).counit.app ((pushforward f).obj N))
    have hn2 := (pullbackComp k f).inv.naturality
      ((pullbackPushforwardAdjunction a).counit.app ((pushforward f).obj N))
    have hn3 := (pullbackCongr hkf).inv.naturality
      ((pullback a).map ((pushforwardComp f a).inv.app N))
    have hn4 := (pullbackComp k f).inv.naturality
      ((pullback a).map ((pushforwardComp f a).inv.app N))
    have hn5 := (pullbackCongr hkf).inv.naturality
      ((pullback a).map ((pushforwardCongr hf.symm).hom.app N))
    have hn6 := (pullbackComp k f).inv.naturality
      ((pullback a).map ((pushforwardCongr hf.symm).hom.app N))
    dsimp only [Functor.comp_map] at hn1 hn2 hn3 hn4 hn5 hn6
    rw [reassoc_of% hn1, reassoc_of% hn2, reassoc_of% hn3, reassoc_of% hn4,
      reassoc_of% hn5, reassoc_of% hn6]
    have hfa_counit : (pullback f).map ((pullback a).map ((pushforwardComp f a).inv.app N)) ≫
          (pullback f).map ((pullbackPushforwardAdjunction a).counit.app ((pushforward f).obj N)) ≫
          (pullbackPushforwardAdjunction f).counit.app N =
        (pullbackComp f a).hom.app ((pushforward (f ≫ a)).obj N) ≫
          (pullbackPushforwardAdjunction (f ≫ a)).counit.app N := by
      have hc := pullback_pushforwardComp_counit f a N
      have hc' : (pullback (f ≫ a)).map ((pushforwardComp f a).inv.app N) ≫
            (pullbackComp f a).inv.app ((pushforward a).obj ((pushforward f).obj N)) ≫
            (pullback f).map ((pullbackPushforwardAdjunction a).counit.app ((pushforward f).obj N)) ≫
            (pullbackPushforwardAdjunction f).counit.app N =
          (pullbackPushforwardAdjunction (f ≫ a)).counit.app N := by
        rw [← hc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
      have hnat := ((pullbackComp f a).inv.naturality ((pushforwardComp f a).inv.app N)).symm
      dsimp only [Functor.comp_map, Functor.comp_obj] at hnat
      rw [← cancel_epi ((pullbackComp f a).inv.app ((pushforward (f ≫ a)).obj N)),
        Iso.inv_hom_id_app_assoc, reassoc_of% hnat]
      exact hc'
    have hσ_counit : (pullback f).map ((pullback a).map ((pushforwardCongr hf.symm).hom.app N)) ≫
          (pullbackComp f a).hom.app ((pushforward (f ≫ a)).obj N) ≫
          (pullbackPushforwardAdjunction (f ≫ a)).counit.app N =
        (pullbackComp f a).hom.app ((pushforward σ).obj N) ≫
          (pullbackCongr hf).hom.app ((pushforward σ).obj N) ≫
          (pullbackPushforwardAdjunction σ).counit.app N := by
      have hnat := (pullbackComp f a).hom.naturality ((pushforwardCongr hf.symm).hom.app N)
      dsimp only [Functor.comp_map] at hnat
      rw [reassoc_of% hnat]
      have hcg := pullback_pushforwardCongr_counit hf.symm N
      have hcongr_eq : (pullbackCongr hf.symm).inv = (pullbackCongr hf).hom := by
        subst hf; simp [pullbackCongr]
      rw [hcongr_eq] at hcg
      rw [hcg]
    have hcomb : (pullback k).map ((pullback f).map ((pullback a).map ((pushforwardCongr hf.symm).hom.app N))) ≫
          (pullback k).map ((pullback f).map ((pullback a).map ((pushforwardComp f a).inv.app N))) ≫
          (pullback k).map ((pullback f).map ((pullbackPushforwardAdjunction a).counit.app ((pushforward f).obj N))) ≫
          (pullback k).map ((pullbackPushforwardAdjunction f).counit.app N) =
        (pullback k).map ((pullbackComp f a).hom.app ((pushforward σ).obj N)) ≫
          (pullback k).map ((pullbackCongr hf).hom.app ((pushforward σ).obj N)) ≫
          (pullback k).map ((pullbackPushforwardAdjunction σ).counit.app N) := by
      simp only [← Functor.map_comp]
      rw [hfa_counit, hσ_counit]
    rw [hcomb]
    have hcoh_gen : ∀ {g₁ : Y ⟶ S} {g₂ : S ⟶ X} {g₃ : X ⟶ P} {g₁₂ : Y ⟶ X} {g₂₃ : S ⟶ P}
        (h₁₂ : g₁ ≫ g₂ = g₁₂) (h₂₃ : g₂ ≫ g₃ = g₂₃) (hw : g₁ ≫ g₂₃ = g₁₂ ≫ g₃) (M : P.Modules),
        (pullbackCongr h₁₂).inv.app ((pullback g₃).obj M) ≫
          (pullbackComp g₁ g₂).inv.app ((pullback g₃).obj M) ≫
          (pullback g₁).map ((pullbackComp g₂ g₃).hom.app M) ≫
          (pullback g₁).map ((pullbackCongr h₂₃).hom.app M) =
        (pullbackComp g₁₂ g₃).hom.app M ≫ (pullbackCongr hw.symm).hom.app M ≫
          (pullbackComp g₁ g₂₃).inv.app M := by
      intro g₁ g₂ g₃ g₁₂ g₂₃ h₁₂ h₂₃ hw M
      subst h₁₂ h₂₃
      simp only [pullbackCongr, eqToIso.hom, eqToIso.inv, eqToHom_refl,
        NatTrans.id_app, Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id]
      simpa [pullbackCongr, eqToIso.hom] using
        Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app g₁ g₂ g₃ M
    exact (reassoc_of% (hcoh_gen hkf hf w ((pushforward σ).obj N))) _
  rw [← hstep2, hunit_f]

/-- The isomorphism `tilde B' ≅ a^* (σ_* O_S)` on an affine Koszul chart `a : Spec A ⟶ P`. -/
noncomputable def openChartQuotientIso {S P : Scheme.{u}} (σ : S ⟶ P)
    {A : CommRingCat.{u}} {c : ℕ} (r : Fin c → A)
    (a : Spec A ⟶ P) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ S)
    [IsIso k]
    (w : k ≫ σ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ≫ a) :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let B := A ⧸ I
    let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
    let L' := ModuleCat.of B (ULift.{u} B)
    let B' := (ModuleCat.restrictScalars q.hom).obj L'
    (tilde.functor A).obj B' ≅ (pullback a).obj ((pushforward σ).obj O[S]) := by
  intro I B q L' B'
  haveI := isIso_openChartBaseChangeHom σ k (Spec.map q) a w O[S]
  exact (asIso (openChartBaseChangeHom σ k (Spec.map q) a w O[S]) ≪≫
    (pushforward (Spec.map q)).mapIso (structureSheafFrame k) ≪≫
    (tildeRestrictScalarsIsoPushforward q L').symm).symm

set_option backward.isDefEq.respectTransparency true in
private theorem tilde_ulift_app_one (B : Type u) [CommRing B] :
    (((tilde.functor (CommRingCat.of B)).map
        (ULift.moduleEquiv.toModuleIso : ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).inv).app ⊤)
      (1 : Γ(Spec (CommRingCat.of B), ⊤)) =
    tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (ULift.{u} B)) ⊤ (ULift.up (1 : B)) := by
  let f : ModuleCat.of B B ⟶ ModuleCat.of B (ULift.{u} B) :=
    (ULift.moduleEquiv.toModuleIso : ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).inv
  have h1 : (1 : Γ(Spec (CommRingCat.of B), ⊤)) =
      tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B B) ⊤ (1 : B) :=
    (Stacks.AlgebraicGeometry.toOpen_one (R := CommRingCat.of B)).symm
  have h2 : ((tilde.functor (CommRingCat.of B)).map f).app ⊤
      (tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B B) ⊤ (1 : B)) =
    tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B (ULift.{u} B)) ⊤ (f (1 : B)) :=
    tilde_map_val_app_toOpen (R := CommRingCat.of B) f ⊤ (1 : B)
  exact (congrArg (((tilde.functor (CommRingCat.of B)).map f).app ⊤) h1).trans h2

/-- On global sections over `Spec A`, `openChartQuotientIso` sends `1 ∈ B'` to the pulled-back
image of `1 ∈ Γ(O_P, a ''ᵁ ⊤)` under the ordinary adjunction unit `O_P ⟶ σ_* O_S`. -/
theorem openChartQuotientIso_hom_toOpen_one {S P : Scheme.{u}} (σ : S ⟶ P)
    {A : CommRingCat.{u}} {c : ℕ} (r : Fin c → A)
    (a : Spec A ⟶ P) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ S)
    [IsIso k]
    (w : k ≫ σ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ≫ a) :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let B := A ⧸ I
    let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
    let L' := ModuleCat.of B (ULift.{u} B)
    let B' := (ModuleCat.restrictScalars q.hom).obj L'
    let u₀ : O[P] ⟶ (pushforward σ).obj O[S] :=
      (pullbackPushforwardAdjunction σ).homEquiv _ _ (pullbackObjUnitIso σ).hom
    let one : Γ(O[P], a ''ᵁ ⊤) := by change (P.presheaf.obj (op (a ''ᵁ ⊤)) : Type u); exact 1
    (openChartQuotientIso σ r a k w).hom.app ⊤ (tilde.toOpen B' ⊤ (ULift.up (1 : B))) =
      ((pullback a).map u₀).app ⊤ (a.pullbackSectionsLE O[P] (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge one) := by
  intro I B q L' B' u₀ one
  let i' := Spec.map q
  have := isIso_openChartBaseChangeHom σ k i' a w O[S]
  suffices hinv : ((openChartQuotientIso σ r a k w).inv.app ⊤)
      (((pullback a).map u₀).app ⊤ (a.pullbackSectionsLE O[P] (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge one)) =
      tilde.toOpen B' ⊤ (ULift.up (1 : B)) by
    rw [← hinv, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
      Iso.inv_hom_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  have hcomp : (pullback a).map u₀ ≫ openChartBaseChangeHom σ k i' a w O[S] ≫
        (pushforward i').map (structureSheafFrame k).hom =
      (pullbackObjUnitIso a).hom ≫
        (pullbackPushforwardAdjunction i').homEquiv _ _ (structureSheafFrame i').hom := by
    apply ((pullbackPushforwardAdjunction i').homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    simp only [Functor.map_comp, Category.assoc]
    have hnat_c := (pullbackPushforwardAdjunction i').counit.naturality (structureSheafFrame k).hom
    dsimp only [Functor.comp_map, Functor.id_map] at hnat_c
    rw [hnat_c]
    have hbc : (pullback i').map (openChartBaseChangeHom σ k i' a w O[S]) ≫
        (pullbackPushforwardAdjunction i').counit.app ((pullback k).obj O[S]) =
      (pullbackComp i' a).hom.app ((pushforward σ).obj O[S]) ≫
        (pullbackCongr w.symm).hom.app ((pushforward σ).obj O[S]) ≫
        (pullbackComp k σ).inv.app ((pushforward σ).obj O[S]) ≫
        (pullback k).map ((pullbackPushforwardAdjunction σ).counit.app O[S]) :=
      ((pullbackPushforwardAdjunction i').homEquiv_counit _ _ _).symm.trans
        (Equiv.symm_apply_apply ((pullbackPushforwardAdjunction i').homEquiv _ _) _)
    erw [reassoc_of% hbc]
    have hnat1 : (pullback i').map ((pullback a).map u₀) ≫
          (pullbackComp i' a).hom.app ((pushforward σ).obj O[S]) =
        (pullbackComp i' a).hom.app O[P] ≫ (pullback (i' ≫ a)).map u₀ :=
      (pullbackComp i' a).hom.naturality u₀
    have hnat2 : (pullback (i' ≫ a)).map u₀ ≫
          (pullbackCongr w.symm).hom.app ((pushforward σ).obj O[S]) =
        (pullbackCongr w.symm).hom.app O[P] ≫ (pullback (k ≫ σ)).map u₀ :=
      (pullbackCongr w.symm).hom.naturality u₀
    have hnat3 : (pullback (k ≫ σ)).map u₀ ≫
          (pullbackComp k σ).inv.app ((pushforward σ).obj O[S]) =
        (pullbackComp k σ).inv.app O[P] ≫ (pullback k).map ((pullback σ).map u₀) :=
      (pullbackComp k σ).inv.naturality u₀
    rw [reassoc_of% hnat1, reassoc_of% hnat2, reassoc_of% hnat3]
    have hu₀ : (pullback σ).map u₀ ≫ (pullbackPushforwardAdjunction σ).counit.app O[S] =
        (pullbackObjUnitIso σ).hom :=
      ((pullbackPushforwardAdjunction σ).homEquiv_counit _ _ _).symm.trans
        (Equiv.symm_apply_apply ((pullbackPushforwardAdjunction σ).homEquiv _ _) _)
    rw [← Functor.map_comp_assoc, hu₀]
    have hrhs : (pullback i').map ((pullbackPushforwardAdjunction i').homEquiv (𝟙_ (Spec A).Modules) _ (structureSheafFrame i').hom) ≫
        (pullbackPushforwardAdjunction i').counit.app _ = (structureSheafFrame i').hom :=
      ((pullbackPushforwardAdjunction i').homEquiv_counit _ _ _).symm.trans
        (Equiv.symm_apply_apply ((pullbackPushforwardAdjunction i').homEquiv _ _) _)
    rw [hrhs]
    have hframe : ∀ {Z : Scheme.{u}} (g : Spec (CommRingCat.of B) ⟶ Z),
        (structureSheafFrame g).hom = (pullbackObjUnitIso g).hom ≫
          (tildeSelf.symm ≪≫ (tilde.functor (CommRingCat.of B)).mapIso
            (ULift.moduleEquiv.toModuleIso : ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).symm).hom := by
      intro Z g
      rw [structureSheafFrame_eq]
      rfl
    rw [hframe k, hframe i']
    have hcoh : (pullbackComp i' a).hom.app O[P] ≫ (pullbackCongr w.symm).hom.app O[P] ≫
          (pullbackComp k σ).inv.app O[P] ≫ (pullback k).map (pullbackObjUnitIso σ).hom ≫
          (pullbackObjUnitIso k).hom =
        (pullback i').map (pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso i').hom := by
      rw [Scheme.Modules.pullbackObjUnitIso_comp k σ, Scheme.Modules.pullbackObjUnitIso_congr w.symm,
        ← Scheme.Modules.pullbackObjUnitIso_comp i' a, Iso.hom_inv_id_app_assoc]
    exact (reassoc_of% hcoh) _
  suffices heval : ((pullback a).map u₀ ≫ openChartBaseChangeHom σ k i' a w O[S] ≫
        (pushforward i').map (structureSheafFrame k).hom).app ⊤
        (a.pullbackSectionsLE O[P] (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge one) =
      (tildeRestrictScalarsIsoPushforward q L').hom.app ⊤ (tilde.toOpen B' ⊤ (ULift.up (1 : B))) by
    have hinv_eq : (openChartQuotientIso σ r a k w).inv =
        openChartBaseChangeHom σ k i' a w O[S] ≫
        (pushforward i').map (structureSheafFrame k).hom ≫
        (tildeRestrictScalarsIsoPushforward q L').inv := by
      simp only [openChartQuotientIso, Iso.symm_inv, Iso.trans_hom, asIso_hom, Iso.symm_hom]
      rfl
    have h1 : ((openChartQuotientIso σ r a k w).inv.app ⊤)
        (((pullback a).map u₀).app ⊤
          (a.pullbackSectionsLE O[P] (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge one)) =
      ((tildeRestrictScalarsIsoPushforward q L').inv.app ⊤)
        (((pullback a).map u₀ ≫ openChartBaseChangeHom σ k i' a w O[S] ≫
          (pushforward i').map (structureSheafFrame k).hom).app ⊤
            (a.pullbackSectionsLE O[P] (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge one)) := by
      rw [hinv_eq]; rfl
    have h2 : ∀ x : Γ(tilde B', ⊤),
        ((tildeRestrictScalarsIsoPushforward q L').inv.app ⊤)
          ((tildeRestrictScalarsIsoPushforward q L').hom.app ⊤ x) = x := fun x => by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
        Iso.hom_inv_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
    exact h1.trans ((congrArg ((tildeRestrictScalarsIsoPushforward q L').inv.app ⊤) heval).trans
      (h2 (tilde.toOpen B' ⊤ (ULift.up (1 : B)))))
  rw [hcomp]
  change (((pullbackPushforwardAdjunction i').homEquiv _ _ (structureSheafFrame i').hom).app ⊤)
      ((pullbackObjUnitIso a).hom.app ⊤
        (a.pullbackSectionsLE O[P] (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge one)) = _
  have h1 : (pullbackObjUnitIso a).hom.app ⊤
      (a.pullbackSectionsLE O[P] (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge one) =
      (1 : Γ(Spec A, ⊤)) :=
    (pullbackObjUnitIso_pullbackSectionsLE a (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge one).trans
      (map_one (a.appLE (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge).hom)
  rw [h1]
  have h2 := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply i'
    (structureSheafFrame i').hom ⊤ (1 : Γ(Spec A, ⊤))
  rw [h2]
  have h3 : (structureSheafFrame i').hom.app ⊤ (i'.pullbackSections O[Spec A] ⊤ (1 : Γ(Spec A, ⊤))) =
      tilde.toOpen (R := CommRingCat.of B) L' ⊤ (ULift.up (1 : B)) := by
    have htop : i'.pullbackSectionsLE (𝟙_ (Spec A).Modules) ⊤ ⊤ i'.preimage_top.ge (1 : Γ(Spec A, ⊤)) =
        i'.pullbackSections O[Spec A] ⊤ (1 : Γ(Spec A, ⊤)) :=
      i'.pullbackSectionsLE_top (𝟙_ (Spec A).Modules) (1 : Γ(Spec A, ⊤))
    have hunit1 : (pullbackObjUnitIso i').hom.app ⊤
        (i'.pullbackSections O[Spec A] ⊤ (1 : Γ(Spec A, ⊤))) = (1 : Γ(Spec (CommRingCat.of B), ⊤)) :=
      (congrArg ((pullbackObjUnitIso i').hom.app ⊤) htop.symm).trans
        ((pullbackObjUnitIso_pullbackSectionsLE i' ⊤ ⊤ i'.preimage_top.ge (1 : Γ(Spec A, ⊤))).trans
          (map_one (i'.appLE ⊤ ⊤ i'.preimage_top.ge).hom))
    have hframe_i' : (structureSheafFrame i').hom =
        (pullbackObjUnitIso i').hom ≫ tildeSelf.inv ≫
          ((tilde.functor (CommRingCat.of B)).map
            (ULift.moduleEquiv.toModuleIso : ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).inv) := by
      rw [structureSheafFrame_eq]
      rfl
    have happ : (((pullbackObjUnitIso i').hom ≫ tildeSelf.inv ≫
          ((tilde.functor (CommRingCat.of B)).map
            (ULift.moduleEquiv.toModuleIso : ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).inv)).app ⊤)
          (i'.pullbackSections O[Spec A] ⊤ (1 : Γ(Spec A, ⊤))) =
        (((tilde.functor (CommRingCat.of B)).map
            (ULift.moduleEquiv.toModuleIso : ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).inv).app ⊤)
          ((tildeSelf (R := CommRingCat.of B)).inv.app ⊤
            ((pullbackObjUnitIso i').hom.app ⊤ (i'.pullbackSections O[Spec A] ⊤ (1 : Γ(Spec A, ⊤))))) :=
      rfl
    erw [hframe_i', happ, hunit1]
    exact tilde_ulift_app_one B
  exact h3.trans (tildeRestrictScalarsIsoPushforward_hom_toOpen q L' (ULift.up (1 : B))).symm

theorem openChart_hsq_iso {S P : Scheme.{u}} (σ : S ⟶ P)
    {A : CommRingCat.{u}} {c : ℕ} (r : Fin c → A)
    (a : Spec A ⟶ P) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ S)
    [IsIso k]
    (w : k ≫ σ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ≫ a)
    (ε : (pullback σ).obj ((pushforward σ).obj O[S]) ≅ O[S])
    (hε : ε.hom = (pullbackPushforwardAdjunction σ).counit.app O[S])
    (ε' : (pullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))).obj
        ((tilde.functor A).obj ((ModuleCat.restrictScalars
          (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))).hom).obj
          (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
            (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))) ≅
        tilde (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
          (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
    (hε' : ε'.hom = (pullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))).map
          (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom (Ideal.Quotient.mk
            (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
            (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
              (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))).hom ≫
        (pullbackPushforwardAdjunction (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))).counit.app
          (tilde (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
            (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))) :
    let I_id := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let q_hom := CommRingCat.ofHom (Ideal.Quotient.mk I_id)
    let i' := Spec.map q_hom
    (pullbackCongr w.symm).app ((pushforward σ).obj O[S]) ≪≫
      ((pullbackComp k σ).app ((pushforward σ).obj O[S])).symm ≪≫
      (pullback k).mapIso ε ≪≫ structureSheafFrame k =
    ((pullbackComp i' a).app ((pushforward σ).obj O[S])).symm ≪≫
      (pullback i').mapIso (openChartQuotientIso σ r a k w).symm ≪≫ ε' := by
  intro I_id q_hom i'
  let B := A ⧸ I_id
  let L' := ModuleCat.of B (ULift.{u} B)
  let ψ := openChartQuotientIso σ r a k w
  ext1
  have hψ_inv : ψ.inv = openChartBaseChangeHom σ k i' a w O[S] ≫
      (pushforward i').map (structureSheafFrame k).hom ≫
      (tildeRestrictScalarsIsoPushforward q_hom L').inv := by
    simp only [ψ, openChartQuotientIso, Iso.symm_inv, Iso.trans_hom, asIso_hom, Iso.symm_hom]
    rfl
  change (pullbackCongr w.symm).hom.app ((pushforward σ).obj O[S]) ≫
      (pullbackComp k σ).inv.app ((pushforward σ).obj O[S]) ≫
      (pullback k).map ε.hom ≫ (structureSheafFrame k).hom =
    (pullbackComp i' a).inv.app ((pushforward σ).obj O[S]) ≫
      (pullback i').map ψ.inv ≫ ε'.hom
  rw [hε, hε', hψ_inv, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  have hcancel : (pullback i').map (tildeRestrictScalarsIsoPushforward q_hom L').inv ≫
      (pullback i').map (tildeRestrictScalarsIsoPushforward q_hom L').hom = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  rw [reassoc_of% hcancel]
  have hnat_c := (pullbackPushforwardAdjunction i').counit.naturality (structureSheafFrame k).hom
  dsimp only [Functor.comp_map, Functor.id_map] at hnat_c
  erw [hnat_c]
  have hbc : (pullback i').map (openChartBaseChangeHom σ k i' a w O[S]) ≫
      (pullbackPushforwardAdjunction i').counit.app ((pullback k).obj O[S]) =
    (pullbackComp i' a).hom.app ((pushforward σ).obj O[S]) ≫
      (pullbackCongr w.symm).hom.app ((pushforward σ).obj O[S]) ≫
      (pullbackComp k σ).inv.app ((pushforward σ).obj O[S]) ≫
      (pullback k).map ((pullbackPushforwardAdjunction σ).counit.app O[S]) :=
    ((pullbackPushforwardAdjunction i').homEquiv_counit _ _ _).symm.trans
      (Equiv.symm_apply_apply ((pullbackPushforwardAdjunction i').homEquiv _ _) _)
  erw [reassoc_of% hbc, Iso.inv_hom_id_app_assoc]

theorem Q_map_tilde_pullback_chain {P : Scheme.{u}} {A_ring : Type u} [CommRing A_ring]
    (a : Spec (CommRingCat.of A_ring) ⟶ P)
    {K : CochainComplex (ModuleCat.{u} A_ring) ℤ} {M : ModuleCat.{u} A_ring}
    {N : P.Modules} {I : CochainComplex P.Modules ℤ} (m : ℤ)
    (f_mod : K ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A_ring) m).obj M)
    (g : (tilde.functor (CommRingCat.of A_ring)).obj M ⟶ (pullback a).obj N)
    (h : (K[P, m]).obj N ⟶ I) :
    let F := tilde.functor (CommRingCat.of A_ring)
    haveI : F.Additive := ⟨fun {_ _} f g => tilde.map_add f g⟩
    haveI : Limits.PreservesFiniteLimits F := preservesFiniteLimits_tildeFunctor
    haveI : F.IsLeftAdjoint := (tilde.adjunction (R := CommRingCat.of A_ring)).isLeftAdjoint
    haveI : Limits.PreservesFiniteColimits F := inferInstance
    DerivedCategory.Q.map
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f_mod ≫
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) m).app M).hom ≫
          (K[Spec (CommRingCat.of A_ring), m]).map g ≫
          ((HomologicalComplex.singleMapHomologicalComplex (pullback a) (ComplexShape.up ℤ) m).app N).inv ≫
          ((pullback a).mapHomologicalComplex (ComplexShape.up ℤ)).map h) =
      F.mapDerivedCategoryFactors.inv.app K ≫
      F.mapDerivedCategory.map (DerivedCategory.Q.map f_mod) ≫
      (F.mapDerivedCategorySingleFunctor m).hom.app M ≫
      (D[Spec (CommRingCat.of A_ring), m]).map g ≫
      DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex (pullback a)
        (ComplexShape.up ℤ) m).app N).inv) ≫
      DerivedCategory.Q.map (((pullback a).mapHomologicalComplex (ComplexShape.up ℤ)).map h) := by
  intro F
  have : F.Additive := ⟨fun {X Y} f g => tilde.map_add f g⟩
  have : Limits.PreservesFiniteLimits F := preservesFiniteLimits_tildeFunctor
  have : F.IsLeftAdjoint := (tilde.adjunction (R := CommRingCat.of A_ring)).isLeftAdjoint
  have : Limits.PreservesFiniteColimits F := inferInstance
  simp only [Functor.map_comp]
  have hnatF := (F.mapDerivedCategoryFactors.inv.naturality f_mod).symm
  dsimp only [Functor.comp_map] at hnatF
  have hsingleF := Stacks.AlgebraicGeometry.TopDegreeBaseChange.mapDerivedCategorySingleFunctor_hom_app_of_degree
    F m M
  have hsingleF' : F.mapDerivedCategoryFactors.inv.app ((CochainComplex.singleFunctor (ModuleCat.{u} A_ring) m).obj M) ≫
      (F.mapDerivedCategorySingleFunctor m).hom.app M =
      DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) m).app M).hom) := by
    rw [hsingleF, Iso.inv_hom_id_app_assoc]; rfl
  rw [← reassoc_of% hsingleF', reassoc_of% hnatF]
  rfl

theorem openChart_hmid {S P : Scheme.{u}} (σ : S ⟶ P) (T : P.Modules) {c : ℕ}
    (ρ : R[σ].obj ((D[S, 0]).obj O[S]) ⟶ (D[P, -(c : ℤ)]).obj T)
    {A_ring : Type u} [CommRing A_ring]
    (a : Spec (CommRingCat.of A_ring) ⟶ P) [IsOpenImmersion a]
    {B' A' : ModuleCat.{u} A_ring}
    (ψ : (tilde.functor (CommRingCat.of A_ring)).obj B' ≅ (pullback a).obj ((pushforward σ).obj O[S]))
    (t : (pullback a).obj T ≅ (tilde.functor (CommRingCat.of A_ring)).obj A')
    (σ₀ : (DerivedCategory.singleFunctor (ModuleCat.{u} A_ring) 0).obj B' ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A_ring) (-(c : ℤ))).obj A')
    (I : CochainComplex P.Modules ℤ)
    (e : (K[P, -(c : ℤ)]).obj T ⟶ I)
    (φ : (K[P, 0]).obj ((pushforward σ).obj O[S]) ⟶ I)
    (hφ : DerivedCategory.Q.map φ = DerivedCategory.Q.map
        (((HomologicalComplex.singleMapHomologicalComplex (pushforward σ)
          (ComplexShape.up ℤ) 0).app O[S]).inv) ≫
        β[σ].app ((K[S, 0]).obj O[S]) ≫ ρ ≫ DerivedCategory.Q.map e)
    (hst_κ : L[a].map (DerivedCategory.Q.map
          (((HomologicalComplex.singleMapHomologicalComplex (pushforward σ) (ComplexShape.up ℤ) 0).app O[S]).inv) ≫
          β[σ].app ((K[S, 0]).obj O[S]) ≫ ρ) ≫
        isSchemeAffinePullSingle a (-(c : ℤ)) (N := (tilde.functor (CommRingCat.of A_ring)).obj A') t =
      isSchemeAffinePullSingle a 0 ψ.symm ≫ tildeDerivedMap σ₀) :
    (D[Spec (CommRingCat.of A_ring), 0]).map ψ.hom ≫
      DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex (pullback a)
        (ComplexShape.up ℤ) 0).app ((pushforward σ).obj O[S])).inv) ≫
      DerivedCategory.Q.map (((pullback a).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) =
    tildeDerivedMap σ₀ ≫
      (D[Spec (CommRingCat.of A_ring), -(c : ℤ)]).map t.inv ≫
      DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex (pullback a)
        (ComplexShape.up ℤ) (-(c : ℤ))).app T).inv) ≫
      DerivedCategory.Q.map (((pullback a).mapHomologicalComplex (ComplexShape.up ℤ)).map e) := by
  have hα_iso : IsIso α[a] := by
    apply Functor.isIso_of_isLeftDerivedFunctor_of_inverts
      (W := HomologicalComplex.quasiIso P.Modules (ComplexShape.up ℤ)) L[a] α[a]
    intro K N p hp
    have : QuasiIso p := hp
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _
      (((pullback a).mapHomologicalComplex (ComplexShape.up ℤ)).map p)).mpr inferInstance
  have hnat_αφ := α[a].naturality φ
  dsimp only [Functor.comp_map] at hnat_αφ
  have hnat_αe := α[a].naturality e
  dsimp only [Functor.comp_map] at hnat_αe
  have hps0_iso : IsIso (isSchemeAffinePullSingle a 0 ψ.symm) := by
    rw [isSchemeAffinePullSingle_eq]; infer_instance
  have h_inv_ps0 : (D[Spec (CommRingCat.of A_ring), 0]).map ψ.hom ≫
      DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex (pullback a)
        (ComplexShape.up ℤ) 0).app ((pushforward σ).obj O[S])).inv) ≫
      inv (α[a].app ((K[P, 0]).obj ((pushforward σ).obj O[S]))) =
    inv (isSchemeAffinePullSingle a 0 ψ.symm) := by
    apply IsIso.eq_inv_of_hom_inv_id
    rw [isSchemeAffinePullSingle_eq, Functor.map_comp]
    simp only [Category.assoc]
    have h1 : (D[Spec (CommRingCat.of A_ring), 0]).map ψ.inv ≫
        (D[Spec (CommRingCat.of A_ring), 0]).map ψ.hom = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    calc
      α[a].app _ ≫ DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex (pullback a)
          (ComplexShape.up ℤ) 0).app _).hom) ≫
        (D[Spec (CommRingCat.of A_ring), 0]).map ψ.inv ≫
        (D[Spec (CommRingCat.of A_ring), 0]).map ψ.hom ≫
        DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex (pullback a)
          (ComplexShape.up ℤ) 0).app _).inv) ≫
        inv (α[a].app _)
        = α[a].app _ ≫ DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex (pullback a)
            (ComplexShape.up ℤ) 0).app _).hom) ≫
          DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex (pullback a)
            (ComplexShape.up ℤ) 0).app _).inv) ≫
          inv (α[a].app _) := by rw [reassoc_of% h1]
      _ = α[a].app _ ≫ inv (α[a].app _) := by
          rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
      _ = 𝟙 _ := IsIso.hom_inv_id _
  have h_inv_pst : isSchemeAffinePullSingle a (-(c : ℤ)) (N := (tilde.functor (CommRingCat.of A_ring)).obj A') t ≫
      (D[Spec (CommRingCat.of A_ring), -(c : ℤ)]).map t.inv ≫
      DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex (pullback a)
        (ComplexShape.up ℤ) (-(c : ℤ))).app T).inv) =
    α[a].app ((K[P, -(c : ℤ)]).obj T) := by
    rw [isSchemeAffinePullSingle_eq, Functor.map_comp]
    simp only [Category.assoc]
    have h1 : (D[Spec (CommRingCat.of A_ring), -(c : ℤ)]).map t.hom ≫
        (D[Spec (CommRingCat.of A_ring), -(c : ℤ)]).map t.inv = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    calc
      α[a].app _ ≫ DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex (pullback a)
          (ComplexShape.up ℤ) (-(c : ℤ))).app T).hom) ≫
        (D[Spec (CommRingCat.of A_ring), -(c : ℤ)]).map t.hom ≫
        (D[Spec (CommRingCat.of A_ring), -(c : ℤ)]).map t.inv ≫
        DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex (pullback a)
          (ComplexShape.up ℤ) (-(c : ℤ))).app T).inv)
        = α[a].app _ ≫ DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex (pullback a)
            (ComplexShape.up ℤ) (-(c : ℤ))).app T).hom) ≫
          DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex (pullback a)
            (ComplexShape.up ℤ) (-(c : ℤ))).app T).inv) := by rw [reassoc_of% h1]
      _ = α[a].app _ := by
          rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
          erw [Category.comp_id]
  have hαφ' : DerivedCategory.Q.map (((pullback a).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) =
      inv (α[a].app ((K[P, 0]).obj ((pushforward σ).obj O[S]))) ≫
      L[a].map (DerivedCategory.Q.map φ) ≫ α[a].app I := by
    rw [hnat_αφ, IsIso.inv_hom_id_assoc]
  rw [hαφ', reassoc_of% h_inv_ps0, hφ]
  simp only [Functor.map_comp, Category.assoc]
  rw [hnat_αe, ← reassoc_of% h_inv_pst]
  have hst_κ' : inv (isSchemeAffinePullSingle a 0 ψ.symm) ≫
      L[a].map (DerivedCategory.Q.map (((HomologicalComplex.singleMapHomologicalComplex (pushforward σ)
        (ComplexShape.up ℤ) 0).app O[S]).inv)) ≫
      L[a].map (β[σ].app ((K[S, 0]).obj O[S])) ≫ L[a].map ρ ≫
      isSchemeAffinePullSingle a (-(c : ℤ)) (N := (tilde.functor (CommRingCat.of A_ring)).obj A') t =
    tildeDerivedMap σ₀ := by
    rw [IsIso.inv_comp_eq, ← hst_κ]
    simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hst_κ']

end HodgeAtoms

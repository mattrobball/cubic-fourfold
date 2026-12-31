module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_terminal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import Mathlib.RingTheory.Kaehler.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_relative_torsor.affine_chart_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_m_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.extract_tangent_action
import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf

public noncomputable section

open TopologicalSpace CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
  Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- An algebra equivalence between commutative rings induces an additive equivalence between
their modules of Kähler differentials, compatible with the action of the source algebra and with
the universal derivations. -/
theorem kaehlerDifferential_algEquiv
    {A B B' : Type u} [CommRing A] [CommRing B] [CommRing B']
    [Algebra A B] [Algebra A B'] (ρ : B ≃ₐ[A] B') :
    ∃ e : KaehlerDifferential A B' ≃+ KaehlerDifferential A B,
      (∀ (b : B) (ω : KaehlerDifferential A B'), e (ρ b • ω) = b • e ω) ∧
      (∀ b : B, e (KaehlerDifferential.D A B' (ρ b)) = KaehlerDifferential.D A B b) := by
  letI : Algebra B B' := ρ.toRingHom.toAlgebra
  letI : Algebra B' B := ρ.symm.toRingHom.toAlgebra
  have hst₁ : IsScalarTower A B B' :=
    IsScalarTower.of_algebraMap_eq (fun a => (ρ.commutes a).symm)
  have hst₂ : IsScalarTower A B' B :=
    IsScalarTower.of_algebraMap_eq (fun a => (ρ.symm.commutes a).symm)
  letI : IsScalarTower A B B' := hst₁
  letI : IsScalarTower A B' B := hst₂
  let f : KaehlerDifferential A B' →ₗ[B'] KaehlerDifferential A B :=
    KaehlerDifferential.map A A B' B
  let g : KaehlerDifferential A B →ₗ[B] KaehlerDifferential A B' :=
    KaehlerDifferential.map A A B B'
  have hfg : ∀ ω : KaehlerDifferential A B, f (g ω) = ω := by
    intro ω
    have hmem : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D A B)) := by
      rw [KaehlerDifferential.span_range_derivation]
      exact Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨b, rfl⟩
      dsimp only [f, g]
      rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D]
      change KaehlerDifferential.D A B (ρ.symm (ρ b)) = KaehlerDifferential.D A B b
      rw [ρ.symm_apply_apply]
    · rw [map_zero, map_zero]
    · intro x y _ _ hx hy
      rw [map_add, map_add, hx, hy]
    · intro b x _ hx
      have h1 : g (b • x) = b • g x := map_smul g b x
      have h2 : (b : B) • g x = (ρ b : B') • g x := by
        change (algebraMap B B' b) • g x = (ρ b : B') • g x
        rfl
      have h3 : f ((ρ b : B') • g x) = (ρ b : B') • f (g x) :=
        map_smul f (ρ b) (g x)
      have h4 : (ρ b : B') • f (g x) = b • f (g x) := by
        change (algebraMap B' B (ρ b)) • f (g x) = b • f (g x)
        rw [show algebraMap B' B (ρ b) = b from by
          change ρ.symm (ρ b) = b
          exact ρ.symm_apply_apply b]
      rw [h1, h2, h3, h4, hx]
  have hgf : ∀ ω : KaehlerDifferential A B', g (f ω) = ω := by
    intro ω
    have hmem : ω ∈ Submodule.span B' (Set.range (KaehlerDifferential.D A B')) := by
      rw [KaehlerDifferential.span_range_derivation]
      exact Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨b', rfl⟩
      dsimp only [f, g]
      rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D]
      change KaehlerDifferential.D A B' (ρ (ρ.symm b')) = KaehlerDifferential.D A B' b'
      rw [ρ.apply_symm_apply]
    · rw [map_zero, map_zero]
    · intro x y _ _ hx hy
      rw [map_add, map_add, hx, hy]
    · intro b x _ hx
      have h1 : f (b • x) = b • f x := map_smul f b x
      have h2 : (b : B') • f x = (ρ.symm b : B) • f x := by
        change (algebraMap B' B b) • f x = (ρ.symm b : B) • f x
        rfl
      have h3 : g ((ρ.symm b : B) • f x) = (ρ.symm b : B) • g (f x) :=
        map_smul g (ρ.symm b) (f x)
      have h4 : (ρ.symm b : B) • g (f x) = b • g (f x) := by
        change (algebraMap B B' (ρ.symm b)) • g (f x) = b • g (f x)
        rw [show algebraMap B B' (ρ.symm b) = b from by
          change ρ (ρ.symm b) = b
          exact ρ.apply_symm_apply b]
      rw [h1, h2, h3, h4, hx]
  let e : KaehlerDifferential A B' ≃+ KaehlerDifferential A B :=
    { toFun := f
      invFun := g
      left_inv := hgf
      right_inv := hfg
      map_add' := f.map_add }
  refine ⟨e, ?_, ?_⟩
  · intro b ω
    change f ((ρ b : B') • ω) = b • f ω
    rw [f.map_smul]
    change (algebraMap B' B (ρ b)) • f ω = b • f ω
    rw [show algebraMap B' B (ρ b) = b from by
      change ρ.symm (ρ b) = b
      exact ρ.symm_apply_apply b]
  · intro b
    change f (KaehlerDifferential.D A B' (ρ b)) = KaehlerDifferential.D A B b
    rw [KaehlerDifferential.map_D]
    change KaehlerDifferential.D A B (ρ.symm (ρ b)) = KaehlerDifferential.D A B b
    rw [ρ.symm_apply_apply]

namespace Stack

local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- On an affine étale chart of a smooth base change, the sections of `Ωq` over `Q` are
identified with the Kähler differentials of `Γ(P', Q)` over `Γ(P, V)`, compatibly with the
absolute derivation `tq`. -/
theorem smoothChart_tq_affineEquiv
    {P P' : Scheme.{0}} (q : P' ⟶ P) [Smooth q]
    (atlasP : SmoothAtlas (schemeStack P).toSchPseudofunctor)
    [locP' : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P')))]
    (Ωq : P'.Modules)
    (modelq :
      let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
      let hArtinP := algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)
      let AQ := RelativeDmCotangentPresentation.ofSmoothAtlas
        (X := schemeStack P') (S := schemeStack P) (f := schemeStackMap q) hP' hArtinP atlasP
      let Lq := @RelativeDmCotangentPresentation.cotangentObject
        (schemeStack P') (schemeStack P) (schemeStackMap q) hP' hArtinP AQ locP'
      uliftModulePresheaf.{1} P'.ringCatSheaf.obj Ωq.val ≅
        schemeEtaleZariskiModulePresheaf P' ((H₀).obj Lq))
    (tq : letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
      P'.relativeDifferentials (ULift.{0} ℤ) ⟶ Ωq)
    (htq :
      let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
      let hArtinP := algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)
      let Z := Spec (.of (ULift.{0} ℤ))
      let f_abs := schemeStackMap (specULiftZIsTerminal.from P')
      let hZ : IsDeligneMumford (schemeStack Z) := schemeStack_isDeligneMumford Z
      let hZalg := hZ.isAlgebraicStack
      let aZ := hZalg.nonempty_smoothAtlas.some
      let Aabs := @RelativeDmCotangentPresentation.ofSmoothAtlas
        (schemeStack P') (schemeStack Z) f_abs hP' hZalg aZ
      let Labs := @RelativeDmCotangentPresentation.cotangentObject
        (schemeStack P') (schemeStack Z) f_abs hP' hZalg Aabs locP'
      let A := RelativeDmCotangentPresentation.ofSmoothAtlas
        (X := schemeStack P') (S := schemeStack P) (f := schemeStackMap q) hP' hArtinP atlasP
      let hterm := (smoothChartAbsoluteDerivationTerminal (schemeStackMap q)).choose
      let ecell := (smoothChartAbsoluteDerivationTerminal (schemeStackMap q)).choose_spec.some
      let desc := (@RelativeDmCotangentDescent (schemeStack P') (schemeStack Z)
        (schemeStack P') (schemeStack P) hP' hP' hZalg hArtinP f_abs (schemeStackMap q)
        (𝟙 (schemeStack P').toSchPseudofunctor) hterm ecell Aabs A locP' locP').val
      let ι := dmDerivedPullbackIdentityIso (schemeStack P') hP'
      let presIso := @dmCotangentPresentationIso (schemeStack P') (schemeStack Z)
        hP' hZ f_abs Aabs locP'
      let μet := presIso.hom ≫ ι.inv.app Labs ≫ desc
      let babs := (@ordinarySchemeDegreeZeroModel (.of (ULift.{0} ℤ)) P' Z (Iso.refl _)
        (specULiftZIsTerminal.from P') locP').exists.choose
      let gabs := (schemeEtaleZariskiModulePresheafMap
        ((DerivedCategory.homologyFunctor _ 0).map μet)).choose
      letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
      ∀ (U : P'.Opens) (x : Γ(P', U)),
        modelq.hom.app (op U) (ULift.up (tq.app U
            ((P'.universalDerivation (ULift.{0} ℤ)).d x))) =
          gabs.app (op U) (babs.hom.app (op U)
            (ULift.up ((P'.universalDerivation (ULift.{0} ℤ)).d x))))
    (V : P.affineOpens) (Q : P'.affineOpens) (hVQ : Q.1 ≤ q ⁻¹ᵁ V.1) :
    letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
    letI : Algebra Γ(P, V.1) Γ(P', Q.1) := (q.appLE V.1 Q.1 hVQ).hom.toAlgebra
    ∃ ε : Γ(Ωq, Q.1) ≃ₗ[Γ(P', Q.1)] KaehlerDifferential Γ(P, V.1) Γ(P', Q.1),
      ∀ b : Γ(P', Q.1),
        ε (tq.app Q.1 ((P'.universalDerivation (ULift.{0} ℤ)).d b)) =
          KaehlerDifferential.D Γ(P, V.1) Γ(P', Q.1) b := by
  letI : P'.Over (Spec (.of (ULift.{0} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
  letI : Algebra Γ(P, V.1) Γ(P', Q.1) := (q.appLE V.1 Q.1 hVQ).hom.toAlgebra
  let hArtinP : IsAlgebraicStack (schemeStack P) :=
    algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)
  let hP' : IsDeligneMumford (schemeStack P') :=
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
  obtain ⟨chart, hchart, ⟨er⟩, ⟨es⟩⟩ :=
    HodgeAtoms.Stack.affineOpen_etaleChart q V Q hVQ
  haveI : IsAffine Q.1.toScheme := Q.2
  haveI : Smooth V.1.ι := inferInstance
  let hv : IsRepresentableWith (HoldsViaSome @Smooth) (schemeStackMap V.1.ι) :=
    HodgeAtoms.Stack.schemeStackMap_isRepresentableWith_smooth V.1.ι
  let s : Q.1.toScheme ⟶ V.1.toScheme := q.resLE V.1 Q.1 hVQ
  let R : CommRingCat.{0} := Γ(P, V.1)
  letI : Q.1.toScheme.Over (Spec R) := ⟨s ≫ V.2.isoSpec.hom⟩
  have hr : Flat Q.1.ι := inferInstance
  obtain ⟨e, he⟩ := HodgeAtoms.Stack.smoothChartAbsoluteDerivationMIso
    hArtinP (schemeStackMap q) hP' (hArtinP.diagonal P' (schemeStackMap q)) atlasP Ωq modelq
    R V.1.toScheme V.2.isoSpec (schemeStackMap V.1.ι) hv
    Q.1.toScheme chart hchart Q.1.ι s er es hr
  have hcompat := HodgeAtoms.Stack.smoothChartAbsoluteDerivationCompat
    hArtinP (schemeStackMap q) hP' (hArtinP.diagonal P' (schemeStackMap q)) atlasP Ωq
    modelq tq htq R V.1.toScheme V.2.isoSpec (schemeStackMap V.1.ι) hv
    Q.1.toScheme chart hchart Q.1.ι s er es hr
  -- The algebra structure on the global sections of `Q.1.toScheme`.
  letI : Algebra Γ(P, V.1) Γ(Q.1.toScheme, ⊤) :=
    ((Q.1.toScheme.baseRingToStructurePresheaf Γ(P, V.1)).app (op ⊤)).hom.toAlgebra
  -- The ring equivalence `Γ(P', Q.1) ≃ Γ(Q.1.toScheme, ⊤)` from the open immersion.
  let hρ : Γ(P', Q.1) ⟶ Γ(Q.1.toScheme, ⊤) :=
    Q.1.ι.appLE Q.1 ⊤ Q.1.ι_preimage_self.ge
  have hρ_isIso : IsIso hρ := by
    dsimp only [hρ]
    rw [AlgebraicGeometry.Scheme.Opens.ι_appLE]
    haveI : IsIso (homOfLE (le_of_eq Q.1.ι_image_top)) :=
      homOfLE_isIso_of_eq (le_of_eq Q.1.ι_image_top) Q.1.ι_image_top
    exact CategoryTheory.Functor.map_isIso P'.presheaf _
  let hρ_iso : Γ(P', Q.1) ≅ Γ(Q.1.toScheme, ⊤) := asIso hρ
  let hρ_ringEquiv : Γ(P', Q.1) ≃+* Γ(Q.1.toScheme, ⊤) :=
    hρ_iso.commRingCatIsoToRingEquiv
  have hρ_commutes : ∀ r : Γ(P, V.1),
      hρ_ringEquiv (algebraMap Γ(P, V.1) Γ(P', Q.1) r) =
        algebraMap Γ(P, V.1) Γ(Q.1.toScheme, ⊤) r := by
    intro r
    rw [AlgebraicGeometry.Scheme.Hom.algebraMap_baseRingToStructurePresheaf_eq_appLE
      (k := q) (hV := V.2) Q.1 hVQ ⊤ r]
    dsimp only [hρ_ringEquiv]
    change hρ_iso.hom.hom (algebraMap Γ(P, V.1) Γ(P', Q.1) r) =
      (Q.1.ι.appLE Q.1 ⊤ (by simp)).hom ((q.appLE V.1 Q.1 hVQ).hom r)
    dsimp only [hρ_iso, hρ]
    rw [RingHom.algebraMap_toAlgebra]
    rfl
  let ρ : Γ(P', Q.1) ≃ₐ[Γ(P, V.1)] Γ(Q.1.toScheme, ⊤) :=
    AlgEquiv.ofCommutes hρ_ringEquiv hρ_commutes
  have hρ_eq_appLE : ∀ r : Γ(P', Q.1),
      ρ r = (Q.1.ι.appLE Q.1 ⊤ Q.1.ι_preimage_self.ge).hom r := by
    intro r
    dsimp only [ρ]
    change hρ_ringEquiv r = _
    dsimp only [hρ_ringEquiv]
    change hρ_iso.hom.hom r = _
    dsimp only [hρ_iso, hρ]
    rfl
  have hρ_apply : ∀ r : Γ(P', Q.1),
      Q.1.toScheme.presheaf.map (eqToHom Q.1.ι_preimage_self.symm).op
        (Q.1.ι.app Q.1 r) = ρ r := by
    intro r
    have hcomp : Q.1.ι.app Q.1 ≫
        Q.1.toScheme.presheaf.map (eqToHom Q.1.ι_preimage_self.symm).op =
        Q.1.ι.appLE Q.1 ⊤ Q.1.ι_preimage_self.ge := by
      simp only [AlgebraicGeometry.Scheme.Hom.appLE]
      congr 1
    have h1 := congrArg
      (fun f : Γ(P', Q.1) ⟶ Γ(Q.1.toScheme, ⊤) => f.hom r) hcomp
    rw [CommRingCat.comp_apply] at h1
    rw [hρ_eq_appLE]
    exact h1
  obtain ⟨e₅, he₅_smul, he₅_D⟩ :=
    HodgeAtoms.kaehlerDifferential_algEquiv
      (A := Γ(P, V.1)) (B := Γ(P', Q.1)) (B' := Γ(Q.1.toScheme, ⊤)) ρ
  let U : Q.1.toScheme.Opens := Q.1.ι ⁻¹ᵁ Q.1
  let p₁L : Γ(Ωq, Q.1) →ₛₗ[(Q.1.ι.app Q.1).hom]
      Γ((Scheme.Modules.pullback Q.1.ι).obj Ωq, U) :=
    Q.1.ι.pullbackSections Ωq Q.1
  let p₂ : Γ((Scheme.Modules.pullback Q.1.ι).obj Ωq, U) ≃ₗ[Γ(Q.1.toScheme, U)]
      Γ(Q.1.toScheme.relativeDifferentials R, U) :=
    Scheme.Modules.sectionsLinearEquiv e U
  let p₃ : Γ(Q.1.toScheme.relativeDifferentials R, U) →
      Γ(Q.1.toScheme.relativeDifferentials R, ⊤) :=
    (Q.1.toScheme.relativeDifferentials R).presheaf.map
      (eqToHom Q.1.ι_preimage_self.symm).op
  let p₄ : KaehlerDifferential Γ(P, V.1) Γ(Q.1.toScheme, ⊤) ≃ₗ[Γ(Q.1.toScheme, ⊤)]
      Γ(Q.1.toScheme.relativeDifferentials R, ⊤) :=
    TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv
      (R := Γ(P, V.1)) (X := Q.1.toScheme)
      ⟨⊤, AlgebraicGeometry.isAffineOpen_top Q.1.toScheme⟩
  have hp₃_add : ∀ x y, p₃ (x + y) = p₃ x + p₃ y := by
    intro x y
    exact ((Q.1.toScheme.relativeDifferentials R).presheaf.map
      (eqToHom Q.1.ι_preimage_self.symm).op).hom.map_add x y
  let F : Γ(Ωq, Q.1) → KaehlerDifferential Γ(P, V.1) Γ(P', Q.1) :=
    fun m => e₅ (p₄.symm (p₃ (p₂ (p₁L m))))
  have hF_add : ∀ x y, F (x + y) = F x + F y := by
    intro x y
    change e₅ (p₄.symm (p₃ (p₂ (p₁L (x + y))))) =
      e₅ (p₄.symm (p₃ (p₂ (p₁L x)))) + e₅ (p₄.symm (p₃ (p₂ (p₁L y))))
    rw [p₁L.map_add, p₂.map_add, hp₃_add, p₄.symm.map_add, e₅.map_add]
  have hF_smul : ∀ (r : Γ(P', Q.1)) (x : Γ(Ωq, Q.1)), F (r • x) = r • F x := by
    intro r x
    change e₅ (p₄.symm (p₃ (p₂ (p₁L (r • x))))) =
      r • e₅ (p₄.symm (p₃ (p₂ (p₁L x))))
    have h1 : p₁L (r • x) = ((Q.1.ι.app Q.1).hom r) • p₁L x :=
      p₁L.map_smulₛₗ r x
    have h2 : p₂ (p₁L (r • x)) = ((Q.1.ι.app Q.1).hom r) • p₂ (p₁L x) := by
      rw [h1, p₂.map_smul]
    have h3 : p₃ (p₂ (p₁L (r • x))) =
        (ρ r) • p₃ (p₂ (p₁L x)) := by
      rw [h2]
      have hsm := Scheme.Modules.map_smul (X := Q.1.toScheme)
        (M := Q.1.toScheme.relativeDifferentials R)
        (i := eqToHom Q.1.ι_preimage_self.symm)
        ((Q.1.ι.app Q.1).hom r) (p₂ (p₁L x))
      dsimp only [p₃]
      rw [hsm, hρ_apply r]
    have h4 : p₄.symm (p₃ (p₂ (p₁L (r • x)))) =
        (ρ r) • p₄.symm (p₃ (p₂ (p₁L x))) := by
      rw [h3, p₄.symm.map_smul]
    have h5 : e₅ (p₄.symm (p₃ (p₂ (p₁L (r • x))))) =
        r • e₅ (p₄.symm (p₃ (p₂ (p₁L x)))) := by
      rw [h4]
      exact he₅_smul r (p₄.symm (p₃ (p₂ (p₁L x))))
    exact h5
  have hF_bij : Function.Bijective F := by
    have h₁ : Function.Bijective p₁L :=
      AlgebraicGeometry.Scheme.Hom.bijective_pullbackSections_of_le_opensRange
        Q.1.ι Ωq Q.1 (by simp [AlgebraicGeometry.Scheme.Opens.opensRange_ι])
    have h₂ : Function.Bijective p₂ := p₂.bijective
    have h₃ : Function.Bijective p₃ := by
      change Function.Bijective ((Q.1.toScheme.relativeDifferentials R).presheaf.map
        (eqToHom Q.1.ι_preimage_self.symm).op)
      exact CategoryTheory.ConcreteCategory.bijective_of_isIso _
    have h₄ : Function.Bijective p₄.symm := p₄.symm.bijective
    have h₅ : Function.Bijective e₅ := e₅.bijective
    change Function.Bijective fun x => e₅ (p₄.symm (p₃ (p₂ (p₁L x))))
    exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))
  let ε : Γ(Ωq, Q.1) ≃ₗ[Γ(P', Q.1)] KaehlerDifferential Γ(P, V.1) Γ(P', Q.1) :=
    LinearEquiv.ofBijective
      ({ toFun := F
         map_add' := hF_add
         map_smul' := hF_smul } : Γ(Ωq, Q.1) →ₗ[Γ(P', Q.1)]
           KaehlerDifferential Γ(P, V.1) Γ(P', Q.1)) hF_bij
  refine ⟨ε, fun b => ?_⟩
  let S₀ : Γ(Ωq, Q.1) := tq.app Q.1 ((P'.universalDerivation (ULift.{0} ℤ)).d b)
  have h₁ : p₁L S₀ = Q.1.ι.pullbackSections Ωq Q.1 S₀ := rfl
  have h₂ : p₂ (Q.1.ι.pullbackSections Ωq Q.1 S₀) =
      e.hom.app U (Q.1.ι.pullbackSections Ωq Q.1 S₀) :=
    Scheme.Modules.sectionsLinearEquiv_apply e U _
  have h₃ : e.hom.app U (Q.1.ι.pullbackSections Ωq Q.1 S₀) =
      (Q.1.toScheme.universalDerivation R).d (Q.1.ι.app Q.1 b) := by
    rw [he]
    exact hcompat Q.1 b
  have h₄ : p₃ ((Q.1.toScheme.universalDerivation R).d (Q.1.ι.app Q.1 b)) =
      (Q.1.toScheme.universalDerivation R).d (ρ b) := by
    have hd := ((Q.1.toScheme.universalDerivation R).d_map
      (X := op U) (Y := (op (⊤ : Q.1.toScheme.Opens) : (Q.1.toScheme.Opens)ᵒᵖ))
      (eqToHom Q.1.ι_preimage_self.symm).op (Q.1.ι.app Q.1 b)).symm
    have hdρ : (Q.1.toScheme.universalDerivation R).d
          ((Q.1.toScheme.presheaf.map (eqToHom Q.1.ι_preimage_self.symm).op)
            (Q.1.ι.app Q.1 b)) =
        (Q.1.toScheme.universalDerivation R).d (ρ b) :=
      congrArg (fun z : Γ(Q.1.toScheme, ⊤) =>
        (Q.1.toScheme.universalDerivation R).d z) (hρ_apply b)
    dsimp only [p₃]
    exact hd.trans hdρ
  have h₅ : p₄.symm ((Q.1.toScheme.universalDerivation R).d (ρ b)) =
      KaehlerDifferential.D Γ(P, V.1) Γ(Q.1.toScheme, ⊤) (ρ b) := by
    have hD := TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv_D
      (R := Γ(P, V.1)) (X := Q.1.toScheme)
      ⟨⊤, AlgebraicGeometry.isAffineOpen_top Q.1.toScheme⟩ (ρ b)
    rw [← hD]
    exact p₄.symm_apply_apply _
  have h₆ : e₅ (KaehlerDifferential.D Γ(P, V.1) Γ(Q.1.toScheme, ⊤) (ρ b)) =
      KaehlerDifferential.D Γ(P, V.1) Γ(P', Q.1) b :=
    he₅_D b
  change F S₀ = KaehlerDifferential.D Γ(P, V.1) Γ(P', Q.1) b
  change e₅ (p₄.symm (p₃ (p₂ (p₁L S₀)))) = KaehlerDifferential.D Γ(P, V.1) Γ(P', Q.1) b
  rw [h₁, h₂, h₃, h₄, h₅, h₆]

end Stack

end HodgeAtoms

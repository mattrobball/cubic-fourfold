module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison_inv_pullback_o1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_basis_o1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_twist_pt
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.OpenSections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback_universe
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.equivariant_projective_completion.projective_closure.diagProjActionMorphism
public import Hironaka.Scheme.ProjectiveBundle.Affine.Map
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
public import Hironaka.Algebra.Proj.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Over `Spec ℂ`, a free normal fiber of rank `m + 1` has its projective bundle identified
with standard projective `m`-space over `ℂ`, compatibly with the projection and with the
tautological `𝒪(1)`. -/
theorem exceptionalFiberFreeIso (m : ℕ) (Nz : (Spec (CommRingCat.of ℂ)).Modules)
    [SheafOfModules.IsQuasicoherent Nz]
    (hNz : Scheme.Modules.isFiniteLocallyFree _ Nz)
    (e : Nz ≅ SheafOfModules.free (Fin (m + 1))) :
    ∃ φ : ProjectiveSpace (Fin (m + 1)) (Spec (CommRingCat.of ℂ)) ≅
        @Scheme.Modules.projectiveBundle _ (SheafOfModules.dual Nz)
          (HodgeAtoms.Stack.dualQuasicoherent
            (⟨Nz, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
              (Spec (CommRingCat.of ℂ)))).property,
      φ.hom ≫ @Scheme.Modules.projectiveBundleπ _ (SheafOfModules.dual Nz)
          (HodgeAtoms.Stack.dualQuasicoherent
            (⟨Nz, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
              (Spec (CommRingCat.of ℂ)))).property =
        ProjectiveSpace.toBase (Fin (m + 1)) (Spec (CommRingCat.of ℂ)) ∧
      Nonempty ((Scheme.Modules.pullback φ.hom).obj
          (HodgeAtoms.Stack.schemeTautologicalO1
            (HodgeAtoms.Stack.dualQuasicoherent
              (⟨Nz, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
                (Spec (CommRingCat.of ℂ))))).obj ≅
        (Scheme.Modules.pullback
            (Limits.pullback.snd (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
              (Limits.terminal.from
                (Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) (ULift.{0, 0} ℤ)))))).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) (ULift.{0, 0} ℤ)) 1)) := by
  classical
  let D' := HodgeAtoms.Stack.dualQuasicoherent
    (⟨Nz, hNz⟩ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (Spec (CommRingCat.of ℂ)))
  haveI : SheafOfModules.IsQuasicoherent D'.obj := D'.property
  let Ffree : (Spec (CommRingCat.of ℂ)).Modules :=
    ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.free (Spec (CommRingCat.of ℂ))
      (Fin (m + 1))).obj)
  haveI : SheafOfModules.IsQuasicoherent Ffree := inferInstance
  have eF : D'.obj ≅ Ffree :=
    (SheafOfModules.dualIso e).trans
      (TauCeti.SheafOfModules.dualFreeIso (I := Fin (m + 1)))
  have hpid : ∀ {Y : (Spec (CommRingCat.of ℂ)).Modules} [Y.IsQuasicoherent],
      haveI : Epi ((Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).hom.app Y) :=
        IsIso.epi_of_iso _
      Scheme.Modules.projectiveBundleMap (𝟙 (Spec (CommRingCat.of ℂ))) Y Y
        ((Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).hom.app Y) =
        𝟙 Y.projectiveBundle := by
    intro Y _
    have : Epi ((Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).hom.app Y) :=
      IsIso.epi_of_iso _
    let D_Y := projectiveBundleGluingData Y
    apply D_Y.cover.hom_ext
    intro U'
    let U : (Spec (CommRingCat.of ℂ)).affineOpens := U'
    obtain ⟨mm, hm, hs, hchart⟩ :=
      Scheme.Modules.projectiveBundleMap_chart (𝟙 (Spec (CommRingCat.of ℂ))) Y Y
        ((Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).hom.app Y) U U (by simp)
    change Limits.colimit.ι D_Y.functor U ≫
        Scheme.Modules.projectiveBundleMap (𝟙 (Spec (CommRingCat.of ℂ))) Y Y
          ((Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).hom.app Y) =
      Limits.colimit.ι D_Y.functor U ≫ 𝟙 _
    rw [hchart, Category.comp_id]
    have hφ : CommRingCat.ofHom
        (((Spec (CommRingCat.of ℂ)).presheaf.map
            (homOfLE (by simp : U.1 ≤ (𝟙 (Spec (CommRingCat.of ℂ))) ⁻¹ᵁ U.1)).op).hom.comp
          (Scheme.Hom.app (𝟙 (Spec (CommRingCat.of ℂ))) U.1).hom) = 𝟙 Γ(Spec (CommRingCat.of ℂ), U.1) := by
      ext r
      simp only [CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
        Scheme.Hom.id_app]
      change ((Spec (CommRingCat.of ℂ)).presheaf.map (𝟙 U.1).op) r = r
      simp
    have hm_id : ∀ s : Γ(Y, U.1), mm s = s := by
      intro s
      rw [hm, Scheme.Hom.pullbackSectionsLE_apply]
      have hnat := Scheme.Modules.Hom.naturality_apply
        ((Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).hom.app Y)
        (homOfLE (by simp : U.1 ≤ (𝟙 (Spec (CommRingCat.of ℂ))) ⁻¹ᵁ U.1))
        (Scheme.Hom.pullbackSections (𝟙 (Spec (CommRingCat.of ℂ))) Y U.1 s)
      have hId0 : (((Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).hom.app Y).app
            ((𝟙 (Spec (CommRingCat.of ℂ))) ⁻¹ᵁ U.1))
          (Scheme.Hom.pullbackSections (𝟙 (Spec (CommRingCat.of ℂ))) Y U.1 s) = s :=
        Scheme.Hom.pullbackSections_id Y U.1 s
      rw [hnat, hId0]
      change (Y.presheaf.map (𝟙 U.1).op) s = s
      simp
    rw [affineProjectiveBundle.mapHom_eq_id hφ mm hm_id hs]
    exact Category.id_comp _
  have hcomp : ∀ {X Y : (Spec (CommRingCat.of ℂ)).Modules} [X.IsQuasicoherent]
      [Y.IsQuasicoherent] (α : X ≅ Y),
      let φ₁ : (Scheme.Modules.pullback (𝟙 (Spec (CommRingCat.of ℂ)))).obj X ⟶ Y :=
        (Scheme.Modules.pullbackId _).hom.app X ≫ α.hom
      let ψ₁ : (Scheme.Modules.pullback (𝟙 (Spec (CommRingCat.of ℂ)))).obj Y ⟶ X :=
        (Scheme.Modules.pullbackId _).hom.app Y ≫ α.inv
      haveI : Epi φ₁ := IsIso.epi_of_iso _
      haveI : Epi ψ₁ := IsIso.epi_of_iso _
      Scheme.Modules.projectiveBundleMap (𝟙 (Spec (CommRingCat.of ℂ))) Y X ψ₁ ≫
        Scheme.Modules.projectiveBundleMap (𝟙 (Spec (CommRingCat.of ℂ))) X Y φ₁ =
      𝟙 X.projectiveBundle := by
    intro X Y _ _ α φ₁ ψ₁
    have : Epi ((Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).hom.app X) :=
      IsIso.epi_of_iso _
    have h1 := projectiveBundleMap_comp_pullback_universe (𝟙 (Spec (CommRingCat.of ℂ)))
      (𝟙 (Spec (CommRingCat.of ℂ))) X Y X φ₁ ψ₁
    rw [h1]
    have h2 : (Scheme.Modules.pullbackComp (𝟙 (Spec (CommRingCat.of ℂ)))
          (𝟙 (Spec (CommRingCat.of ℂ)))).inv.app X ≫
          (Scheme.Modules.pullback (𝟙 (Spec (CommRingCat.of ℂ)))).map φ₁ ≫ ψ₁ =
        (Scheme.Modules.pullbackCongr (Category.id_comp (𝟙 (Spec (CommRingCat.of ℂ))))).hom.app X ≫
          (Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).hom.app X := by
      dsimp only [φ₁, ψ₁]
      rw [Functor.map_comp, Category.assoc]
      have hnat := (Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).hom.naturality α.hom
      rw [← Category.assoc ((Scheme.Modules.pullback (𝟙 (Spec (CommRingCat.of ℂ)))).map α.hom),
        hnat, Category.assoc]
      simp only [Functor.id_map, Iso.hom_inv_id, Category.comp_id]
      rw [← Category.assoc]
      exact congrArg (· ≫ (Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).hom.app X) (by
        have h := AlgebraicGeometry.Scheme.Modules.pseudofunctor_left_unitality_app
          (𝟙 (Spec (CommRingCat.of ℂ))) X
        exact h.trans (by
          change eqToHom _ = (Scheme.Modules.pullbackCongr
            (Category.id_comp (𝟙 (Spec (CommRingCat.of ℂ))))).hom.app X
          rfl))
    have : Epi ((Scheme.Modules.pullbackComp (𝟙 (Spec (CommRingCat.of ℂ)))
          (𝟙 (Spec (CommRingCat.of ℂ)))).inv.app X ≫
        (Scheme.Modules.pullback (𝟙 (Spec (CommRingCat.of ℂ)))).map φ₁ ≫ ψ₁) := by
      rw [h2]; infer_instance
    refine (projectiveBundleMap_congr_pullback_universe
      (Category.id_comp (𝟙 (Spec (CommRingCat.of ℂ)))).symm
      ((Scheme.Modules.pullbackComp (𝟙 (Spec (CommRingCat.of ℂ)))
          (𝟙 (Spec (CommRingCat.of ℂ)))).inv.app X ≫
        (Scheme.Modules.pullback (𝟙 (Spec (CommRingCat.of ℂ)))).map φ₁ ≫ ψ₁)
      ((Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).hom.app X)
      (by
        have hcc : (Scheme.Modules.pullbackCongr (Category.id_comp (𝟙 (Spec (CommRingCat.of ℂ))))).hom.app X ≫
            (Scheme.Modules.pullbackCongr (Category.id_comp (𝟙 (Spec (CommRingCat.of ℂ))))).hom.app X = 𝟙 _ :=
          (Scheme.Modules.pullbackCongr (Category.id_comp (𝟙 (Spec (CommRingCat.of ℂ))))).inv_hom_id_app X
        rw [h2, ← Category.assoc]
        exact (congrArg (· ≫ (Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).hom.app X) hcc).trans
          (Category.id_comp _))).trans
      (hpid)
  let φ0 : (Scheme.Modules.pullback (𝟙 (Spec (CommRingCat.of ℂ)))).obj D'.obj ⟶ Ffree :=
    (Scheme.Modules.pullbackId _).hom.app D'.obj ≫ eF.hom
  let ψ0 : (Scheme.Modules.pullback (𝟙 (Spec (CommRingCat.of ℂ)))).obj Ffree ⟶ D'.obj :=
    (Scheme.Modules.pullbackId _).hom.app Ffree ≫ eF.inv
  haveI : IsIso φ0 := inferInstanceAs (IsIso
    (((Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).app D'.obj ≪≫ eF).hom))
  haveI : Epi φ0 := IsIso.epi_of_iso _
  haveI : IsIso ψ0 := by
    show IsIso ((Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).hom.app Ffree ≫ eF.inv)
    refine ⟨⟨eF.hom ≫ (Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).inv.app Ffree,
      ?_, ?_⟩⟩
    · calc (((Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).hom.app Ffree ≫ eF.inv) ≫
          (eF.hom ≫ (Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).inv.app Ffree))
        = (Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).hom.app Ffree ≫
            (eF.inv ≫ (eF.hom ≫
              (Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).inv.app Ffree)) :=
          Category.assoc _ _ _
      _ = (Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).hom.app Ffree ≫
            ((eF.inv ≫ eF.hom) ≫
              (Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).inv.app Ffree) :=
          congrArg _ (Category.assoc _ _ _).symm
      _ = (Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).hom.app Ffree ≫
            (𝟙 _ ≫ (Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).inv.app Ffree) :=
          congrArg _ (congrArg (· ≫ (Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).inv.app Ffree)
            (Iso.inv_hom_id eF))
      _ = (Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).hom.app Ffree ≫
            (Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).inv.app Ffree :=
          congrArg _ (Category.id_comp _)
      _ = 𝟙 _ := Iso.hom_inv_id_app _ _
    · calc ((eF.hom ≫ (Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).inv.app Ffree) ≫
          ((Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).hom.app Ffree ≫ eF.inv))
        = eF.hom ≫ ((Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).inv.app Ffree ≫
            ((Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).hom.app Ffree ≫ eF.inv)) :=
          Category.assoc _ _ _
      _ = eF.hom ≫ (((Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).inv.app Ffree ≫
            (Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).hom.app Ffree) ≫ eF.inv) :=
          congrArg _ (Category.assoc _ _ _).symm
      _ = eF.hom ≫ (𝟙 _ ≫ eF.inv) :=
          congrArg _ (congrArg (· ≫ eF.inv) (Iso.inv_hom_id_app _ _))
      _ = eF.hom ≫ eF.inv := congrArg _ (Category.id_comp _)
      _ = 𝟙 _ := Iso.hom_inv_id _
  haveI : Epi ψ0 := IsIso.epi_of_iso _
  let θ1 : Ffree.projectiveBundle ≅ Scheme.Modules.projectiveBundle D'.obj :=
    { hom := Scheme.Modules.projectiveBundleMap (𝟙 (Spec (CommRingCat.of ℂ))) D'.obj Ffree φ0
      inv := Scheme.Modules.projectiveBundleMap (𝟙 (Spec (CommRingCat.of ℂ))) Ffree D'.obj ψ0
      hom_inv_id := hcomp eF.symm
      inv_hom_id := hcomp eF }
  have hθ1π : θ1.hom ≫ Scheme.Modules.projectiveBundleπ D'.obj = Ffree.projectiveBundleπ := by
    have h := (HodgeAtoms.Stack.projectiveBundleMap_ofIso_isPullback (𝟙 (Spec (CommRingCat.of ℂ)))
      D'.obj Ffree ((Scheme.Modules.pullbackId (Spec (CommRingCat.of ℂ))).app D'.obj ≪≫ eF)).w
    exact h
  have hO1θ1 : Nonempty ((Scheme.Modules.pullback θ1.hom).obj
        (HodgeAtoms.Stack.schemeTautologicalO1 D').obj ≅
      (HodgeAtoms.Stack.schemeTautologicalO1 ⟨Ffree, inferInstance⟩).obj) := by
    have iso1 := HodgeAtoms.Stack.schemeTautologicalO1_id_epi D' ⟨Ffree, inferInstance⟩ φ0
    exact ⟨(ObjectProperty.ι _).mapIso iso1⟩
  let b : Module.Basis (Fin (m + 1)) Γ(Spec (CommRingCat.of ℂ), ⊤) Γ(Ffree, ⊤) :=
    (Pi.basisFun Γ(Spec (CommRingCat.of ℂ), ⊤) (Fin (m + 1))).map
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeSectionsLinearEquiv
        (Fin (m + 1)) ⊤).symm
  let θ2Γ := HodgeAtoms.affineBundleBasisComparison (Spec (CommRingCat.of ℂ)) Ffree
    (Fin (m + 1)) b
  obtain ⟨iso2⟩ := HodgeAtoms.affineBundleBasisComparison_pullback_schemeTautologicalO1
    Ffree (Fin (m + 1)) b
  let γ : Γ(Spec (CommRingCat.of ℂ), ⊤) →+* ℂ :=
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
  let γinv : ℂ →+* Γ(Spec (CommRingCat.of ℂ), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  have hγγ : Function.LeftInverse γinv γ := by
    intro x
    have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom_inv_id x
    simpa [γ, γinv] using h
  have hγγ' : Function.RightInverse γinv γ := by
    intro x
    have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv_hom_id x
    simpa [γ, γinv] using h
  let 𝒜Γ := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) Γ(Spec (CommRingCat.of ℂ), ⊤)
  let 𝒜ℂ := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℂ
  let fγ : 𝒜Γ →+*ᵍ 𝒜ℂ :=
    { toRingHom := MvPolynomial.map γ
      map_mem := by
        intro n x hx
        rw [MvPolynomial.mem_homogeneousSubmodule] at hx ⊢
        exact hx.map γ }
  let gγ : 𝒜ℂ →+*ᵍ 𝒜Γ :=
    { toRingHom := MvPolynomial.map γinv
      map_mem := by
        intro n x hx
        rw [MvPolynomial.mem_homogeneousSubmodule] at hx ⊢
        exact hx.map γinv }
  have hfγinv : Function.RightInverse gγ fγ := by
    intro p
    show MvPolynomial.map γ (MvPolynomial.map γinv p) = p
    have hcomp_id : γ.comp γinv = RingHom.id _ := RingHom.ext hγγ'
    rw [MvPolynomial.map_map, hcomp_id, MvPolynomial.map_id]
  have hgγinv : Function.LeftInverse gγ fγ := by
    intro p
    show MvPolynomial.map γinv (MvPolynomial.map γ p) = p
    have hcomp_id : γinv.comp γ = RingHom.id _ := RingHom.ext hγγ
    rw [MvPolynomial.map_map, hcomp_id, MvPolynomial.map_id]
  have hfγ : HomogeneousIdeal.irrelevant 𝒜ℂ ≤ (HomogeneousIdeal.irrelevant 𝒜Γ).map fγ := by
    have hXmem : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) Γ(Spec (CommRingCat.of ℂ), ⊤)) ∈
        (HomogeneousIdeal.irrelevant 𝒜Γ).toIdeal := by
      intro i
      rw [HomogeneousIdeal.irrelevant_eq_span]
      apply Ideal.subset_span
      exact Set.mem_iUnion₂.mpr ⟨1, Nat.one_pos,
        (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X _ _)⟩
    have hle : (HomogeneousIdeal.irrelevant 𝒜ℂ).toIdeal ≤
        ((HomogeneousIdeal.irrelevant 𝒜Γ).map fγ).toIdeal := by
      rw [HomogeneousIdeal.toIdeal_map]
      refine le_trans (Proj.irrelevant_le_span_range_X (σ := Fin (m + 1)) (R := ℂ)) ?_
      rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.map_span]
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      rw [← MvPolynomial.map_X γ i]
      exact Ideal.subset_span ⟨MvPolynomial.X i,
        Set.mem_iUnion₂.mpr ⟨1, Nat.one_pos,
          (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X _ _)⟩,
        rfl⟩
    exact hle
  let θ2ℂ : Proj 𝒜ℂ ≅ Proj 𝒜Γ := Proj.mapIso fγ gγ hfγinv hgγinv
  have htwist : (Scheme.Modules.pullback θ2ℂ.hom).obj (Proj.twistingSheaf 𝒜Γ 1) ≅
      Proj.twistingSheaf 𝒜ℂ 1 := by
    rw [Proj.mapIso_hom]
    exact Proj.pullbackTwistingSheafIso fγ hfγ (fun i => MvPolynomial.X i)
      (fun i => (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X _ _))
      (Proj.iSup_basicOpen_eq_top 𝒜Γ (fun i => MvPolynomial.X i)
        (Proj.irrelevant_le_span_range_X (σ := Fin (m + 1))
          (R := Γ(Spec (CommRingCat.of ℂ), ⊤)))) 1
  let θ3 := standardProjectiveComparison m
  obtain ⟨iso4⟩ := standardProjectiveComparison_inv_pullback_o1 m
  refine ⟨θ3.symm ≪≫ θ2ℂ ≪≫ θ2Γ ≪≫ θ1, ?_, ?_⟩
  · have hθ3 : θ3.hom ≫ ProjectiveSpace.toBase (Fin (m + 1)) (Spec (CommRingCat.of ℂ)) =
        Proj.projToSpec (Fin (m + 1)) ℂ :=
      HodgeAtoms.standardProjectiveComparison_hom_toBase m
    have hmid : θ2ℂ.hom ≫ θ2Γ.hom ≫ Ffree.projectiveBundleπ =
        Proj.projToSpec (Fin (m + 1)) ℂ := by
      have hiso : (isAffineOpen_top (Spec (CommRingCat.of ℂ))).fromSpec =
          Spec.map (CommRingCat.ofHom γinv) := by
        rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]; rfl
      calc θ2ℂ.hom ≫ θ2Γ.hom ≫ Ffree.projectiveBundleπ
          = Proj.map fγ (HomogeneousIdeal.irrelevant_le_map_of_surjective fγ
              hfγinv.surjective) ≫
              (Proj.toSpecCoeff 𝒜Γ ≫ Spec.map (CommRingCat.ofHom γinv)) := by
            rw [show θ2ℂ.hom = Proj.map fγ
                (HomogeneousIdeal.irrelevant_le_map_of_surjective fγ hfγinv.surjective) from
              Proj.mapIso_hom fγ gγ hfγinv hgγinv,
              HodgeAtoms.affineBundleBasisComparison_hom_comp_projectiveBundleπ,
              IsAffineOpen.isoSpec_inv_ι, hiso]
        _ = (Proj.map fγ (HomogeneousIdeal.irrelevant_le_map_of_surjective fγ
              hfγinv.surjective) ≫ Proj.toSpecZero 𝒜Γ) ≫
              Spec.map (CommRingCat.ofHom
                (algebraMap Γ(Spec (CommRingCat.of ℂ), ⊤) (𝒜Γ 0))) ≫
              Spec.map (CommRingCat.ofHom γinv) := by
            simp only [Proj.toSpecCoeff_def, Category.assoc]
        _ = (Proj.toSpecZero 𝒜ℂ ≫ Spec.map (CommRingCat.ofHom fγ.gradedZeroRingHom)) ≫
              Spec.map (CommRingCat.ofHom
                (algebraMap Γ(Spec (CommRingCat.of ℂ), ⊤) (𝒜Γ 0))) ≫
              Spec.map (CommRingCat.ofHom γinv) := by
            rw [Proj.map_toSpecZero]
        _ = Proj.toSpecZero 𝒜ℂ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (𝒜ℂ 0))) := by
            simp only [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
            congr 2
            congr 1
            apply RingHom.ext
            intro r
            apply Subtype.ext
            simp only [SetLike.GradeZero.coe_algebraMap, RingHom.comp_apply]
            show MvPolynomial.map γ (MvPolynomial.C (γinv r)) = MvPolynomial.C r
            rw [MvPolynomial.map_C, hγγ']
        _ = Proj.projToSpec (Fin (m + 1)) ℂ := by
            simp only [Proj.projToSpec, 𝒜ℂ]
    show (θ3.symm ≪≫ θ2ℂ ≪≫ θ2Γ ≪≫ θ1).hom ≫ Scheme.Modules.projectiveBundleπ D'.obj =
      ProjectiveSpace.toBase (Fin (m + 1)) (Spec (CommRingCat.of ℂ))
    calc (θ3.symm ≪≫ θ2ℂ ≪≫ θ2Γ ≪≫ θ1).hom ≫ Scheme.Modules.projectiveBundleπ D'.obj
        = θ3.inv ≫ (θ2ℂ.hom ≫ θ2Γ.hom ≫ Ffree.projectiveBundleπ) := by
          show θ3.symm.hom ≫ θ2ℂ.hom ≫ θ2Γ.hom ≫ θ1.hom ≫
              Scheme.Modules.projectiveBundleπ D'.obj = _
          simp only [Iso.symm_hom, Category.assoc, hθ1π]
      _ = θ3.inv ≫ Proj.projToSpec (Fin (m + 1)) ℂ := congrArg (θ3.inv ≫ ·) hmid
      _ = ProjectiveSpace.toBase (Fin (m + 1)) (Spec (CommRingCat.of ℂ)) := by
          rw [← hθ3, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  · obtain ⟨iso1⟩ := hO1θ1
    have hcomp1 : ∀ {W X Y Z : Scheme.{0}} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
        (M : Z.Modules),
        (Scheme.Modules.pullback (f ≫ g ≫ h)).obj M ≅
          (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj
            ((Scheme.Modules.pullback h).obj M)) := by
      intro W X Y Z f g h M
      exact ((Scheme.Modules.pullbackComp f (g ≫ h)).app M).symm.trans
        ((Scheme.Modules.pullback f).mapIso ((Scheme.Modules.pullbackComp g h).app M).symm)
    have hφhom2 : θ3.inv ≫ θ2ℂ.hom ≫ θ2Γ.hom ≫ θ1.hom =
        θ3.inv ≫ θ2ℂ.hom ≫ (θ2Γ.hom ≫ θ1.hom) := rfl
    refine ⟨?_⟩
    show (Scheme.Modules.pullback (θ3.inv ≫ θ2ℂ.hom ≫ θ2Γ.hom ≫ θ1.hom)).obj
        (HodgeAtoms.Stack.schemeTautologicalO1 D').obj ≅ _
    rw [hφhom2]
    refine (hcomp1 θ3.inv θ2ℂ.hom (θ2Γ.hom ≫ θ1.hom) _).trans ?_
    exact ((Scheme.Modules.pullback θ3.inv).mapIso ((Scheme.Modules.pullback θ2ℂ.hom).mapIso
        ((Scheme.Modules.pullbackComp θ2Γ.hom θ1.hom).app _).symm)).trans
      ((((Scheme.Modules.pullback θ3.inv).mapIso ((Scheme.Modules.pullback θ2ℂ.hom).mapIso
          ((Scheme.Modules.pullback θ2Γ.hom).mapIso iso1))).trans
        ((Scheme.Modules.pullback θ3.inv).mapIso ((Scheme.Modules.pullback θ2ℂ.hom).mapIso iso2))).trans
        (((Scheme.Modules.pullback θ3.inv).mapIso htwist).trans iso4))

end HodgeAtoms

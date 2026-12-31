module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.extaff.module_ext_localization_map
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import TauCeti.Algebra.Module.LocalizedModule.Exact
import TauCeti.Algebra.Homology.Ext.Basic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.extaff.module_ext_localization_map.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.extaff.module_ext_localization_map.localized_functor_A_linearity

public section

universe u

open CategoryTheory Abelian
open scoped ModuleCat.Algebra

set_option backward.isDefEq.respectTransparency false in
/-- In degree zero, if `M` is finitely presented, the native comparison
`Ext⁰(M, N) → Ext⁰(M_S, N_S)` exhibits the target as the localization of the source
at the powers of `g`. -/
private theorem mapExtLinearMap_degreeZero_isLocalizedModule
    (A : Type u) [CommRing A] [Small.{u} A] (g : A)
    (M N : Type u) [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N]
    [Module.FinitePresentation A M]
    [Functor.Linear A (ModuleCat.localizedModuleFunctor.{u} (Submonoid.powers g))] :
    IsLocalizedModule (Submonoid.powers g)
      ((ModuleCat.localizedModuleFunctor.{u} (Submonoid.powers g)).mapExtLinearMap A
        (ModuleCat.of A M) (ModuleCat.of A N) 0) := by
  let S := Submonoid.powers g
  let F := ModuleCat.localizedModuleFunctor.{u} S
  let X : ModuleCat.{u} A := ModuleCat.of A M
  let Y : ModuleCat.{u} A := ModuleCat.of A N
  let : IsLocalizedModule S (X.localizedModuleMkLinearMap S) :=
    ModuleCat.localizedModule_isLocalizedModule X S
  let : IsLocalizedModule S (Y.localizedModuleMkLinearMap S) :=
    ModuleCat.localizedModule_isLocalizedModule Y S
  let Xₛ := X.localizedModule S
  let Yₛ := Y.localizedModule S
  -- `homLoc` stays on the Shrink `Module A` carried by `localizedModule`.
  let homLoc : (X →ₗ[A] Y) →ₗ[A] (Xₛ →ₗ[Localization S] Yₛ) :=
    IsLocalizedModule.mapExtendScalars S
      (X.localizedModuleMkLinearMap S)
      (Y.localizedModuleMkLinearMap S)
      (Localization S)
  let : IsLocalizedModule S homLoc :=
    Module.FinitePresentation.isLocalizedModule_mapExtendScalars S
      (X.localizedModuleMkLinearMap S) (Y.localizedModuleMkLinearMap S)
      (Localization S)
  let oldMod : Module A (Xₛ →ₗ[Localization S] Yₛ) := inferInstance
  -- Shrink carrier action, before the Algebra carrier instances are local.
  have hShrink (a : A) (y : ↑Yₛ) :
      algebraMap A (Localization S) a • y = a • y :=
    IsScalarTower.algebraMap_smul (A := Localization S) a y
  let : Module A ↑Xₛ :=
    ModuleCat.Algebra.instModuleCarrier (S₀ := A) (S := Localization S) (M := Xₛ)
  let : Module A ↑Yₛ :=
    ModuleCat.Algebra.instModuleCarrier (S₀ := A) (S := Localization S) (M := Yₛ)
  let : IsScalarTower A (Localization S) ↑Yₛ :=
    ModuleCat.Algebra.instIsScalarTowerCarrier (S₀ := A) (S := Localization S) (M := Yₛ)
  let : SMulCommClass (Localization S) A ↑Xₛ :=
    ModuleCat.Algebra.instSMulCommClassCarrier (S₀ := A) (S := Localization S) (M := Xₛ)
  let : SMulCommClass (Localization S) A ↑Yₛ :=
    ModuleCat.Algebra.instSMulCommClassCarrier (S₀ := A) (S := Localization S) (M := Yₛ)
  -- Algebra carrier action.
  have hAlg (a : A) (y : ↑Yₛ) :
      algebraMap A (Localization S) a • y = a • y :=
    IsScalarTower.algebraMap_smul (A := Localization S) a y
  -- Identity between the Shrink Hom-module and the Algebra Hom-module.
  -- Both scalar actions equal `algebraMap A (Localization S) a • _`.
  let eMod : @LinearEquiv A A _ _ (RingHom.id A) _ _ _
      (Xₛ →ₗ[Localization S] Yₛ) (Xₛ →ₗ[Localization S] Yₛ) _ _ oldMod _ := {
    toFun := id
    invFun := id
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun a φ => by
      ext x
      -- Both Hom actions agree with `algebraMap A (Localization S) a • _`.
      simp only [id_eq, LinearMap.smul_apply, RingHom.id_apply]
  }
  let homLocA : (X →ₗ[A] Y) →ₗ[A] (Xₛ →ₗ[Localization S] Yₛ) :=
    eMod.toLinearMap ∘ₗ homLoc
  let : IsLocalizedModule S homLocA :=
    IsLocalizedModule.of_linearEquiv (S := S) (f := homLoc) eMod
  let : Module A (X ⟶ Y) := Linear.homModule X Y
  let : Module A (Xₛ ⟶ Yₛ) := Linear.homModule Xₛ Yₛ
  let hX : (X ⟶ Y) ≃ₗ[A] (X →ₗ[A] Y) := ModuleCat.homLinearEquiv
  let hF : (Xₛ ⟶ Yₛ) ≃ₗ[A] (Xₛ →ₗ[Localization S] Yₛ) := {
    toFun := fun f => f.hom
    invFun := fun g => ModuleCat.ofHom g
    left_inv := fun f => by simp
    right_inv := fun g => by simp
    map_add' := fun f g => by simp
    map_smul' := fun a f => by
      ext x
      simp only [RingHom.id_apply, ModuleCat.hom_smul, LinearMap.smul_apply]
      exact (hAlg a (f.hom x)).symm.trans (hShrink a (f.hom x))
  }
  let ψ : (X ⟶ Y) →ₗ[A] (Xₛ ⟶ Yₛ) :=
    hF.symm.toLinearMap ∘ₗ homLocA ∘ₗ hX.toLinearMap
  let : IsLocalizedModule S (homLocA ∘ₗ hX.toLinearMap) :=
    IsLocalizedModule.of_linearEquiv_right (S := S) (f := homLocA) hX
  let : IsLocalizedModule S ψ :=
    IsLocalizedModule.of_linearEquiv (S := S) (f := homLocA ∘ₗ hX.toLinearMap) hF.symm
  let e₀ := Ext.linearEquiv₀ (R := A) (X := X) (Y := Y)
  let e₁ := Ext.linearEquiv₀ (R := A) (X := Xₛ) (Y := Yₛ)
  let : IsLocalizedModule S (ψ ∘ₗ e₀.toLinearMap) :=
    IsLocalizedModule.of_linearEquiv_right (S := S) (f := ψ) e₀
  let : IsLocalizedModule S (e₁.symm.toLinearMap ∘ₗ ψ ∘ₗ e₀.toLinearMap) :=
    IsLocalizedModule.of_linearEquiv (S := S) (f := ψ ∘ₗ e₀.toLinearMap) e₁.symm
  have hψ : ∀ f : X ⟶ Y, ψ f = F.map f := by
    intro f
    apply ModuleCat.hom_ext
    simp only [ψ, homLocA, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [show eMod (homLoc (hX f)) = homLoc (hX f) by rfl]
    rw [show (hF.symm (homLoc (hX f))).hom = homLoc (hX f) from ModuleCat.hom_ofHom _]
    dsimp only [hX]
    rw [ModuleCat.homLinearEquiv_apply]
    rw [show F.map f = ModuleCat.localizedModuleMap S f from ModuleCat.localizedModuleFunctor_map S f]
    ext x
    rw [show ModuleCat.homAddEquiv.toFun f = f.hom from ModuleCat.homAddEquiv_apply f]
    rw [ModuleCat.localizedModuleMap_hom_apply]
    rw [IsLocalizedModule.mapExtendScalars_apply_apply]
  have hEq : e₁.symm.toLinearMap ∘ₗ ψ ∘ₗ e₀.toLinearMap =
      F.mapExtLinearMap A X Y 0 := by
    ext e
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hψ]
    rw [show e₁.symm (F.map (e₀ e)) = Ext.linearEquiv₀.symm (F.map (e₀ e)) by rfl]
    rw [Ext.linearEquiv₀_symm_apply]
    rw [← Ext.mapExactFunctor_mk₀ (F := F) (X := X) (Y := Y) (f := e₀ e)]
    rw [← Ext.linearEquiv₀_symm_apply (R := A) (C := ModuleCat A) (X := X) (Y := Y) (e₀ e)]
    dsimp only [e₀]
    rw [LinearEquiv.symm_apply_apply]
    exact (Functor.mapExtLinearMap_apply F X Y 0 A e).symm
  simpa [hEq] using
    (inferInstance : IsLocalizedModule S (e₁.symm.toLinearMap ∘ₗ ψ ∘ₗ e₀.toLinearMap))

set_option backward.isDefEq.respectTransparency false in
/-- Degree zero of the comparison, from a termwise finite-rank free resolution. -/
private theorem module_ext_localization_comparison_of_resolution_zero
    (A : Type u) [CommRing A] (g : A)
    (M N : Type u) [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N]
    (P : CategoryTheory.ProjectiveResolution (ModuleCat.of A M))
    (hP : ∀ i : ℕ, ∃ n : ℕ,
      Nonempty (P.complex.X i ≅ ModuleCat.of A (Fin n → A))) :
    Function.Bijective (module_ext_localization_map A g M N 0) := by
  have hFP : Module.FinitePresentation A M := by
    obtain ⟨n0, ⟨e0⟩⟩ := hP 0
    obtain ⟨n1, ⟨e1⟩⟩ := hP 1
    have hEx : LinearMap.range (P.complex.d 1 0).hom =
        LinearMap.ker (P.π.f 0).hom :=
      P.exact₀.moduleCat_range_eq_ker
    have hSurj : Function.Surjective (P.π.f 0).hom :=
      (ModuleCat.epi_iff_surjective (P.π.f 0)).mp inferInstance
    have : Module.FinitePresentation A (P.complex.X 0) :=
      (LinearEquiv.finitePresentation_iff e0.toLinearEquiv).2 inferInstance
    have : Module.Finite A (P.complex.X 1) :=
      (Module.Finite.equiv_iff e1.toLinearEquiv).2 inferInstance
    have hKerFG : (LinearMap.ker (P.π.f 0).hom).FG := by
      rw [← hEx]
      exact Submodule.FG.of_finite (N := LinearMap.range (P.complex.d 1 0).hom)
    exact Module.finitePresentation_of_surjective (P.π.f 0).hom hSurj hKerFG
  have : Module.FinitePresentation A M := hFP
  have : Small.{u} A := small_self A
  let : Functor.Linear A (ModuleCat.localizedModuleFunctor.{u} (Submonoid.powers g)) :=
    localized_functor_A_linearity.{u, u} A g
  exact (module_ext_localization_map_bijective_iff A g M N 0).mpr
    (mapExtLinearMap_degreeZero_isLocalizedModule A g M N)

set_option backward.isDefEq.respectTransparency false in
/-- A termwise finite free projective resolution computes Ext compatibly with localization. -/
@[blueprint "module_ext_localization_comparison_of_resolution"]
theorem module_ext_localization_comparison_of_resolution
    (A : Type u) [CommRing A] (g : A)
    (M N : Type u) [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (r : ℕ)
    (P : CategoryTheory.ProjectiveResolution (ModuleCat.of A M))
    (hP : ∀ i : ℕ, ∃ n : ℕ,
      Nonempty (P.complex.X i ≅ ModuleCat.of A (Fin n → A))) :
    Function.Bijective (module_ext_localization_map A g M N r) := by
  have : Small.{u} A := small_self A
  let Sg := Submonoid.powers g
  let F := ModuleCat.localizedModuleFunctor.{u} Sg
  let : Functor.Linear A F := localized_functor_A_linearity.{u, u} A g
  let Y : ModuleCat.{u} A := ModuleCat.of A N
  -- Every term of `P` is finitely presented.
  have hFPQ : ∀ i : ℕ, Module.FinitePresentation A (P.complex.X i) := by
    intro i
    obtain ⟨n, ⟨e⟩⟩ := hP i
    exact (LinearEquiv.finitePresentation_iff e.toLinearEquiv).2 inferInstance
  -- The columns through a term of `P`.
  have hQloc : ∀ (i m : ℕ), IsLocalizedModule Sg
      (F.mapExtLinearMap A (ModuleCat.of A (P.complex.X i)) Y m) := by
    intro i m
    rcases m with _ | m
    · have := hFPQ i
      exact mapExtLinearMap_degreeZero_isLocalizedModule A g (P.complex.X i) N
    · have hQ : Projective (ModuleCat.of A (P.complex.X i)) := P.projective i
      have hFQ : Projective (F.obj (ModuleCat.of A (P.complex.X i))) :=
        F.projective_obj_of_projective hQ
      have : Subsingleton (Ext (ModuleCat.of A (P.complex.X i)) Y (m + 1)) :=
        ⟨fun a b => (Ext.eq_zero_of_projective a).trans (Ext.eq_zero_of_projective b).symm⟩
      have : Subsingleton (Ext (F.obj (ModuleCat.of A (P.complex.X i))) (F.obj Y) (m + 1)) :=
        ⟨fun a b => (Ext.eq_zero_of_projective a).trans (Ext.eq_zero_of_projective b).symm⟩
      exact IsLocalizedModule.of_subsingleton Sg _
  -- Induction on the degree, over all quotients of terms of `P` by the image of the next one.
  have key : ∀ (n i : ℕ) (X : Type u) [AddCommGroup X] [Module A X]
      (p : P.complex.X i →ₗ[A] X), Function.Surjective p →
      LinearMap.range (P.complex.d (i + 1) i).hom = LinearMap.ker p →
      IsLocalizedModule Sg (F.mapExtLinearMap A (ModuleCat.of A X) Y n) := by
    intro n
    induction n with
    | zero =>
      intro i X _ _ p hp hex
      have := hFPQ (i + 1)
      have hKerFG : (LinearMap.ker p).FG := by
        rw [← hex]
        exact Submodule.FG.of_finite (N := LinearMap.range (P.complex.d (i + 1) i).hom)
      have : Module.FinitePresentation A X := Module.finitePresentation_of_surjective p hp hKerFG
      exact mapExtLinearMap_degreeZero_isLocalizedModule A g X N
    | succ n ih =>
      intro i X _ _ p hp hex
      let T := p.shortComplexKer
      have hT : T.ShortExact := LinearMap.shortExact_shortComplexKer hp
      have hTF : (T.map F).ShortExact := hT.map_of_exact F
      -- The kernel is a quotient of the next term of `P`.
      have hmem : ∀ x, (P.complex.d (i + 1) i).hom x ∈ LinearMap.ker p := by
        intro x
        rw [← hex]
        exact ⟨x, rfl⟩
      let p' : P.complex.X (i + 1) →ₗ[A] LinearMap.ker p :=
        LinearMap.codRestrict (LinearMap.ker p) (P.complex.d (i + 1) i).hom hmem
      have hp' : Function.Surjective p' := by
        rintro ⟨y, hy⟩
        rw [← hex] at hy
        obtain ⟨x, rfl⟩ := hy
        exact ⟨x, rfl⟩
      have hex' : LinearMap.range (P.complex.d (i + 1 + 1) (i + 1)).hom = LinearMap.ker p' := by
        rw [LinearMap.ker_codRestrict]
        exact (P.exact_succ i).moduleCat_range_eq_ker
      have hK : IsLocalizedModule Sg
          (F.mapExtLinearMap A (ModuleCat.of A (LinearMap.ker p)) Y n) :=
        ih (i + 1) (LinearMap.ker p) p' hp' hex'
      have hQ : Projective T.X₂ := P.projective i
      have hFQ : Projective (F.obj T.X₂) := F.projective_obj_of_projective hQ
      have : Subsingleton (Ext T.X₂ Y (n + 1)) :=
        ⟨fun a b => (Ext.eq_zero_of_projective a).trans (Ext.eq_zero_of_projective b).symm⟩
      have : Subsingleton (Ext (F.obj T.X₂) (F.obj Y) (n + 1)) :=
        ⟨fun a b => (Ext.eq_zero_of_projective a).trans (Ext.eq_zero_of_projective b).symm⟩
      have : Subsingleton (Ext (T.map F).X₂ (F.obj Y) (n + 1)) :=
        inferInstanceAs (Subsingleton (Ext (F.obj T.X₂) (F.obj Y) (n + 1)))
      have h1 := hQloc i n
      have h4 : IsLocalizedModule Sg (F.mapExtLinearMap A T.X₂ Y (n + 1)) :=
        IsLocalizedModule.of_subsingleton Sg _
      refine IsLocalizedModule.of_exact Sg
        (f₁ := (Ext.mk₀ T.f).precompOfLinear A Y (zero_add n))
        (f₂ := hT.extClass.precompOfLinear A Y (add_comm 1 n))
        (f₃ := (Ext.mk₀ T.g).precompOfLinear A Y (zero_add (n + 1)))
        (f₄ := (0 : Ext T.X₂ Y (n + 1) →ₗ[A] Ext T.X₂ Y (n + 1)))
        (g₁ := (Ext.mk₀ (T.map F).f).precompOfLinear A (F.obj Y) (zero_add n))
        (g₂ := hTF.extClass.precompOfLinear A (F.obj Y) (add_comm 1 n))
        (g₃ := (Ext.mk₀ (T.map F).g).precompOfLinear A (F.obj Y) (zero_add (n + 1)))
        (g₄ := (0 : Ext (T.map F).X₂ (F.obj Y) (n + 1) →ₗ[A]
          Ext (T.map F).X₂ (F.obj Y) (n + 1)))
        (i₁ := F.mapExtLinearMap A T.X₂ Y n)
        (i₂ := F.mapExtLinearMap A T.X₁ Y n)
        (i₄ := F.mapExtLinearMap A T.X₂ Y (n + 1))
        (i₅ := F.mapExtLinearMap A T.X₂ Y (n + 1))
        ?_ ?_ ?_ ?_
        (TauCeti.exact_precompOfLinear₁ A hT Y n (n + 1) (add_comm 1 n))
        (TauCeti.exact_precompOfLinear₃ A hT Y n (n + 1) (add_comm 1 n))
        (fun y => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩)
        (TauCeti.exact_precompOfLinear₁ A hTF (F.obj Y) n (n + 1) (add_comm 1 n))
        (TauCeti.exact_precompOfLinear₃ A hTF (F.obj Y) n (n + 1) (add_comm 1 n))
        (fun y => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩)
      · ext e
        simp only [LinearMap.comp_apply]
        change (Ext.mk₀ (F.map T.f)).comp (e.mapExactFunctor F) (zero_add n) =
          ((Ext.mk₀ T.f).comp e (zero_add n)).mapExactFunctor F
        rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
      · ext e
        simp only [LinearMap.comp_apply]
        change hTF.extClass.comp (e.mapExactFunctor F) (add_comm 1 n) =
          (hT.extClass.comp e (add_comm 1 n)).mapExactFunctor F
        rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
      · ext e
        simp only [LinearMap.comp_apply]
        change (Ext.mk₀ (F.map T.g)).comp (e.mapExactFunctor F) (zero_add (n + 1)) =
          ((Ext.mk₀ T.g).comp e (zero_add (n + 1))).mapExactFunctor F
        rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
      · ext e
        exact Subsingleton.elim _ _
  have hsurj : Function.Surjective (P.π.f 0).hom :=
    (ModuleCat.epi_iff_surjective (P.π.f 0)).mp inferInstance
  have hloc := key r 0 M (P.π.f 0).hom hsurj P.exact₀.moduleCat_range_eq_ker
  exact (module_ext_localization_map_bijective_iff A g M N r).mpr hloc

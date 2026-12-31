module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.unitComp.affineUnitSheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.unitComp.affineUnitSheaf.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineSections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrameSections
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.Pushforward
public import StacksFrontier.AlgebraicGeometry.Topologies.FpqcQuasicoherentAffine
public import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.AffineComparisonCoherence

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pushforward)
open Stacks.AlgebraicGeometry.SectionsColimit

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- Transporting a pushforward along an equality of scheme morphisms does nothing to global
sections. -/
theorem moduleSpecΓFunctor_map_pushforwardCongr_hom_app
    {R : CommRingCat.{u}} {Y : Scheme.{u}} {f g : Y ⟶ Spec R} (hfg : f = g) (M : Y.Modules) :
    ∀ x : moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward f).obj M),
      (moduleSpecΓFunctor.map ((Scheme.Modules.pushforwardCongr hfg).hom.app M)).hom x = x := by
  intro x
  have hcomp : (moduleSpecΓFunctor.map
      ((Scheme.Modules.pushforwardCongr hfg).inv.app M)).hom
      ((moduleSpecΓFunctor.map ((Scheme.Modules.pushforwardCongr hfg).hom.app M)).hom x) = x := by
    rw [← specSections_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    rfl
  have hinv := Stacks.Descent.moduleSpecΓFunctor_map_pushforwardCongr_inv_app hfg M
    ((moduleSpecΓFunctor.map ((Scheme.Modules.pushforwardCongr hfg).hom.app M)).hom x)
  rw [hinv] at hcomp
  exact hcomp

/-- The comparison of an iterated pushforward with the pushforward along the composite acts as
the identity on global sections. -/
theorem moduleSpecΓFunctor_map_pushforwardCompMap_app {R : CommRingCat.{u}} {X Y : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Spec R) (M : X.Modules) :
    ∀ x : moduleSpecΓFunctor.obj
        ((Scheme.Modules.pushforward g).obj ((Scheme.Modules.pushforward f).obj M)),
      (moduleSpecΓFunctor.map (pushforwardCompMap f g M)).hom x = x := by
  intro x
  rw [pushforwardCompMap_apply]
  rfl

/-- Transport between pushforwards along equal morphisms acts as the identity on global
sections. -/
theorem moduleSpecΓFunctor_map_pushforwardCongrHom_app {R : CommRingCat.{u}} {Y : Scheme.{u}}
    (f g : Y ⟶ Spec R) (hfg : f = g) (M : Y.Modules) :
    ∀ x : moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward f).obj M),
      (moduleSpecΓFunctor.map (pushforwardCongrHom f g hfg M)).hom x = x := by
  intro x
  rw [pushforwardCongrHom_apply]
  exact moduleSpecΓFunctor_map_pushforwardCongr_hom_app hfg M x


/-- The affine structure-sheaf comparison along `χ` is the composite of the module map `β`, the
comparisons for `φ` and `ψ`, the affine unit comparison for `e`, and the pushforward comparison
identities. -/
theorem tildeRestrictScalars_comp_affineUnitSheaf {A B B₀ B' : Type u}
    [CommRing A] [CommRing B] [CommRing B₀] [CommRing B']
    (φ : A →+* B) (ψ : B →+* B₀) (χ : A →+* B') (e : B₀ ≃+* B')
    (he : (e : B₀ →+* B').comp (ψ.comp φ) = χ)
    (β : (ModuleCat.restrictScalars χ).obj (ModuleCat.of B' (ULift.{u} B')) ⟶
      (ModuleCat.restrictScalars φ).obj ((ModuleCat.restrictScalars ψ).obj
        (ModuleCat.of B₀ (ULift.{u} B₀))))
    (hβ : ∀ x : B', β.hom (ULift.up x : ULift.{u} B') = (ULift.up (e.symm x) : ULift.{u} B₀))
    (hw : Spec.map (CommRingCat.ofHom (e : B₀ →+* B')) ≫ Spec.map (CommRingCat.ofHom ψ) ≫
      Spec.map (CommRingCat.ofHom φ) = Spec.map (CommRingCat.ofHom χ)) :
    let M0 : ModuleCat.{u} B₀ := ModuleCat.of B₀ (ULift.{u} B₀)
    let MB : ModuleCat.{u} B := (ModuleCat.restrictScalars ψ).obj M0
    let M' : ModuleCat.{u} B' := ModuleCat.of B' (ULift.{u} B')
    let p : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) := Spec.map (CommRingCat.ofHom φ)
    let i : Spec (CommRingCat.of B₀) ⟶ Spec (CommRingCat.of B) := Spec.map (CommRingCat.ofHom ψ)
    let w : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B₀) :=
      Spec.map (CommRingCat.ofHom (e : B₀ →+* B'))
    let j : Spec (CommRingCat.of B₀) ⟶ Spec (CommRingCat.of A) := i ≫ p
    let j' : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of A) := Spec.map (CommRingCat.ofHom χ)
    let N' : (Spec (CommRingCat.of B')).Modules := tilde M'
    (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom χ) M').hom =
      tilde.map β ≫
        (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom φ) MB).hom ≫
        (Scheme.Modules.pushforward p).map
          (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom ψ) M0).hom ≫
        (Scheme.Modules.pushforward p).map
          ((Scheme.Modules.pushforward i).map (affineUnitSheaf e)) ≫
        pushforwardCompMap i p ((Scheme.Modules.pushforward w).obj N') ≫
        pushforwardCompMap w j N' ≫
        pushforwardCongrHom
          (Spec.map (CommRingCat.ofHom (e : B₀ →+* B')) ≫ Spec.map (CommRingCat.ofHom ψ) ≫
            Spec.map (CommRingCat.ofHom φ))
          (Spec.map (CommRingCat.ofHom χ)) hw N' := by
  intro M0 MB M' p i w j j' N'
  dsimp only [M0, MB, M', p, i, w, j, j', N']
  apply Stacks.AlgebraicGeometry.SectionsColimit.tilde_hom_ext
  intro m
  obtain ⟨x⟩ := m
  have hom_comp_apply {M N O : ModuleCat.{u} A} (f : M ⟶ N) (g : N ⟶ O) (z : M) :
      (f ≫ g).hom z = g.hom (f.hom z) := by
    rw [ModuleCat.hom_comp]
    rfl
  have map_comp_apply' {X Y Z : (Spec (CommRingCat.of A)).Modules}
      (f : X ⟶ Y) (g : Y ⟶ Z) (z : moduleSpecΓFunctor.obj X) :
      (moduleSpecΓFunctor.map (f ≫ g)).hom z =
        (moduleSpecΓFunctor.map g).hom ((moduleSpecΓFunctor.map f).hom z) := by
    rw [Functor.map_comp, ModuleCat.hom_comp]
    rfl
  have hL :
      (moduleSpecΓFunctor.map
        (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward
          (CommRingCat.ofHom χ) (ModuleCat.of B' (ULift.{u} B'))).hom).hom
        (((tilde.toTildeΓNatIso (R := CommRingCat.of A)).hom.app
          ((ModuleCat.restrictScalars χ).obj
            (ModuleCat.of B' (ULift.{u} B')))).hom (ULift.up x)) =
      ((tilde.toTildeΓNatIso (R := CommRingCat.of B')).hom.app
        (ModuleCat.of B' (ULift.{u} B'))).hom (ULift.up x) := by
    exact TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward_hom_toOpen
      (CommRingCat.ofHom χ) (ModuleCat.of B' (ULift.{u} B')) (ULift.up x)
  have h12 :
      (moduleSpecΓFunctor.map
        (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward
          (CommRingCat.ofHom φ)
          ((ModuleCat.restrictScalars ψ).obj
            (ModuleCat.of B₀ (ULift.{u} B₀)))).hom).hom
        ((moduleSpecΓFunctor.map (tilde.map β)).hom
          (((tilde.toTildeΓNatIso (R := CommRingCat.of A)).hom.app
            ((ModuleCat.restrictScalars χ).obj
              (ModuleCat.of B' (ULift.{u} B')))).hom (ULift.up x))) =
      ((tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.app
        ((ModuleCat.restrictScalars ψ).obj
          (ModuleCat.of B₀ (ULift.{u} B₀)))).hom (ULift.up (e.symm x)) := by
    have h := moduleSpecΓ_map_tilde_map_comp_tildeRestrictScalars
      (CommRingCat.ofHom φ) β (ULift.up x)
    have hβ' := congrArg (fun z => ((tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.app
      ((ModuleCat.restrictScalars ψ).obj
        (ModuleCat.of B₀ (ULift.{u} B₀)))).hom z) (hβ x)
    convert h.trans hβ' using 1
    simp only [AlgebraicGeometry.tilde.functor_map, Functor.map_comp, hom_comp_apply]
    rfl
  have h3 :
      (moduleSpecΓFunctor.map
        ((Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ))).map
          (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward
            (CommRingCat.ofHom ψ) (ModuleCat.of B₀ (ULift.{u} B₀))).hom)).hom
        (((tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.app
          ((ModuleCat.restrictScalars ψ).obj
            (ModuleCat.of B₀ (ULift.{u} B₀)))).hom (ULift.up (e.symm x))) =
      ((tilde.toTildeΓNatIso (R := CommRingCat.of B₀)).hom.app
        (ModuleCat.of B₀ (ULift.{u} B₀))).hom (ULift.up (e.symm x)) := by
    rw [Stacks.Sites.moduleSpecΓFunctor_map_pushforward_apply
      (CommRingCat.ofHom φ)
      (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward
        (CommRingCat.ofHom ψ) (ModuleCat.of B₀ (ULift.{u} B₀))).hom
      (((tilde.toTildeΓNatIso (R := CommRingCat.of B)).hom.app
        ((ModuleCat.restrictScalars ψ).obj
          (ModuleCat.of B₀ (ULift.{u} B₀)))).hom (ULift.up (e.symm x)))]
    exact TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward_hom_toOpen
      (CommRingCat.ofHom ψ) (ModuleCat.of B₀ (ULift.{u} B₀)) (ULift.up (e.symm x))
  have h4 :
      (moduleSpecΓFunctor.map
        ((Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ))).map
          ((Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom ψ))).map
            (affineUnitSheaf e)))).hom
        (((tilde.toTildeΓNatIso (R := CommRingCat.of B₀)).hom.app
          (ModuleCat.of B₀ (ULift.{u} B₀))).hom (ULift.up (e.symm x))) =
      ((tilde.toTildeΓNatIso (R := CommRingCat.of B')).hom.app
        (ModuleCat.of B' (ULift.{u} B'))).hom (ULift.up x) := by
    rw [Stacks.Sites.moduleSpecΓFunctor_map_pushforward_apply
      (CommRingCat.ofHom φ)
      ((Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom ψ))).map
        (affineUnitSheaf e))
      (((tilde.toTildeΓNatIso (R := CommRingCat.of B₀)).hom.app
        (ModuleCat.of B₀ (ULift.{u} B₀))).hom (ULift.up (e.symm x)))]
    rw [Stacks.Sites.moduleSpecΓFunctor_map_pushforward_apply
      (CommRingCat.ofHom ψ)
      (affineUnitSheaf e)
      (((tilde.toTildeΓNatIso (R := CommRingCat.of B₀)).hom.app
        (ModuleCat.of B₀ (ULift.{u} B₀))).hom (ULift.up (e.symm x)))]
    rw [moduleSpecΓ_map_affineUnitSheaf_apply e (ULift.up (e.symm x))]
    simp only [RingEquiv.apply_symm_apply]
  have hR :
      (moduleSpecΓFunctor.map
        (tilde.map β ≫
          (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom φ)
            ((ModuleCat.restrictScalars ψ).obj
              (ModuleCat.of B₀ (ULift.{u} B₀)))).hom ≫
          (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ))).map
            (tildeRestrictScalarsIsoPushforward (CommRingCat.ofHom ψ)
              (ModuleCat.of B₀ (ULift.{u} B₀))).hom ≫
          (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ))).map
            ((Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom ψ))).map
              (affineUnitSheaf e)) ≫
          pushforwardCompMap (Spec.map (CommRingCat.ofHom ψ))
            (Spec.map (CommRingCat.ofHom φ))
            ((Scheme.Modules.pushforward
              (Spec.map (CommRingCat.ofHom (e : B₀ →+* B')))).obj
              (tilde (ModuleCat.of B' (ULift.{u} B')))) ≫
          pushforwardCompMap (Spec.map (CommRingCat.ofHom (e : B₀ →+* B')))
            (Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom φ))
            (tilde (ModuleCat.of B' (ULift.{u} B'))) ≫
          pushforwardCongrHom
            (Spec.map (CommRingCat.ofHom (e : B₀ →+* B')) ≫ Spec.map (CommRingCat.ofHom ψ) ≫
              Spec.map (CommRingCat.ofHom φ))
            (Spec.map (CommRingCat.ofHom χ)) hw
            (tilde (ModuleCat.of B' (ULift.{u} B'))))).hom
        (((tilde.toTildeΓNatIso (R := CommRingCat.of A)).hom.app
          ((ModuleCat.restrictScalars χ).obj
            (ModuleCat.of B' (ULift.{u} B')))).hom (ULift.up x)) =
      ((tilde.toTildeΓNatIso (R := CommRingCat.of B')).hom.app
        (ModuleCat.of B' (ULift.{u} B'))).hom (ULift.up x) := by
    repeat rw [map_comp_apply']
    refine Eq.trans (moduleSpecΓFunctor_map_pushforwardCongrHom_app _ _ hw _ _) ?_
    refine Eq.trans (moduleSpecΓFunctor_map_pushforwardCompMap_app _ _ _ _) ?_
    refine Eq.trans (moduleSpecΓFunctor_map_pushforwardCompMap_app _ _ _ _) ?_
    have hstep12 := congrArg (fun w =>
      (moduleSpecΓFunctor.map
        ((Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ))).map
          ((Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom ψ))).map
            (affineUnitSheaf e)))).hom
        ((moduleSpecΓFunctor.map
          ((Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ))).map
            (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward
              (CommRingCat.ofHom ψ) (ModuleCat.of B₀ (ULift.{u} B₀))).hom)).hom w)) h12
    have hstep3 := congrArg (fun w =>
      (moduleSpecΓFunctor.map
        ((Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ))).map
          ((Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom ψ))).map
            (affineUnitSheaf e)))).hom w) h3
    exact hstep12.trans (hstep3.trans h4)
  exact hL.trans hR.symm

end HodgeAtoms

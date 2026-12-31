module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.koszulTraceBaseChange.pullbackSquareTransport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict.api
import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp pullbackObjUnitIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- Pulling a framed section across a commutative square of schemes with affine open charts gives a
frame of the base-changed section. -/
theorem isFrameOfSection_baseChange
    {P P' : Scheme.{u}} (h : P' ⟶ P)
    {A₀ A : CommRingCat.{u}} (u : Spec A ⟶ Spec A₀)
    (a₀ : Spec A₀ ⟶ P) [IsOpenImmersion a₀]
    (a : Spec A ⟶ P') [IsOpenImmersion a]
    (ew : a ≫ h = u ≫ a₀)
    {T : P.Modules} {T' : P'.Modules} (θ : (pullback h).obj T ≅ T')
    (t₀ : (pullback a₀).obj T ≅ tilde (ModuleCat.of A₀ A₀))
    (w₀ : Γ(T, a₀ ''ᵁ ⊤)) (w : Γ(T', a ''ᵁ ⊤))
    (hle : a ''ᵁ ⊤ ≤ h ⁻¹ᵁ (a₀ ''ᵁ ⊤))
    (hw : θ.hom.app (a ''ᵁ ⊤) (h.pullbackSectionsLE T (a₀ ''ᵁ ⊤) (a ''ᵁ ⊤) hle w₀) = w)
    (ht : IsFrameOfSection a₀ t₀ w₀) :
    IsFrameOfSection a (pullbackSquareTransport ew θ ≪≫ targetFrameRestrict u a₀ t₀) w := by
  rw [isFrameOfSection_iff] at ht ⊢
  rw [pullbackSquareTransport_eq, targetFrameRestrict_eq, affineSelfFrame_eq]
  have hθinv : θ.inv.app (a ''ᵁ ⊤) w = h.pullbackSectionsLE T (a₀ ''ᵁ ⊤) (a ''ᵁ ⊤) hle w₀ := by
    rw [← hw]
    exact congr($(θ.hom_inv_id).app (a ''ᵁ ⊤) _)
  have hstep0 : ((pullback a).map θ.inv).app ⊤
      (a.pullbackSectionsLE T' (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge w) =
      a.pullbackSectionsLE ((pullback h).obj T) (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge
        (h.pullbackSectionsLE T (a₀ ''ᵁ ⊤) (a ''ᵁ ⊤) hle w₀) := by
    rw [Scheme.Hom.pullbackSectionsLE_naturality, hθinv]
  have hstep1 : ((pullbackComp a h).hom.app T).app ⊤
      (a.pullbackSectionsLE ((pullback h).obj T) (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge
        (h.pullbackSectionsLE T (a₀ ''ᵁ ⊤) (a ''ᵁ ⊤) hle w₀)) =
      (a ≫ h).pullbackSectionsLE T (a₀ ''ᵁ ⊤) ⊤
        ((a.preimage_image_eq ⊤).ge.trans (Set.preimage_mono hle)) w₀ :=
    Scheme.Hom.pullbackSectionsLE_comp_hom h T (a₀ ''ᵁ ⊤) a (a ''ᵁ ⊤) hle
      (a.preimage_image_eq ⊤).ge w₀
  have hstep2 : ((Scheme.Modules.pullbackCongr ew).hom.app T).app ⊤
      ((a ≫ h).pullbackSectionsLE T (a₀ ''ᵁ ⊤) ⊤
        ((a.preimage_image_eq ⊤).ge.trans (Set.preimage_mono hle)) w₀) =
      (u ≫ a₀).pullbackSectionsLE T (a₀ ''ᵁ ⊤) ⊤
        (u.preimage_top.ge.trans (Set.preimage_mono (a₀.preimage_image_eq ⊤).ge)) w₀ :=
    Scheme.Hom.pullbackSectionsLE_congr (a ≫ h) T (a₀ ''ᵁ ⊤) ⊤ _ ew w₀
  have hstep3 : ((pullbackComp u a₀).inv.app T ≫ (pullback u).map t₀.hom).app ⊤
      ((u ≫ a₀).pullbackSectionsLE T (a₀ ''ᵁ ⊤) ⊤
        (u.preimage_top.ge.trans (Set.preimage_mono (a₀.preimage_image_eq ⊤).ge)) w₀) =
      u.pullbackSectionsLE (tilde (ModuleCat.of A₀ A₀)) ⊤ ⊤ u.preimage_top.ge
        (tilde.toOpen (ModuleCat.of A₀ A₀) ⊤ (1 : A₀)) := by
    rw [Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE a₀ T (a₀ ''ᵁ ⊤) u ⊤
      (a₀.preimage_image_eq ⊤).ge t₀.hom u.preimage_top.ge w₀, ht]
  have hstep4 : ((pullback u).map (tildeSelf (R := A₀)).hom).app ⊤
      (u.pullbackSectionsLE (tilde (ModuleCat.of A₀ A₀)) ⊤ ⊤ u.preimage_top.ge
        (tilde.toOpen (ModuleCat.of A₀ A₀) ⊤ (1 : A₀))) =
      u.pullbackSectionsLE (𝟙_ (Spec A₀).Modules) ⊤ ⊤ u.preimage_top.ge
        ((tildeSelf (R := A₀)).hom.app ⊤ (tilde.toOpen (ModuleCat.of A₀ A₀) ⊤ (1 : A₀))) :=
    Scheme.Hom.pullbackSectionsLE_naturality u (tilde (ModuleCat.of A₀ A₀)) ⊤ ⊤ u.preimage_top.ge
      (tildeSelf (R := A₀)).hom (tilde.toOpen (ModuleCat.of A₀ A₀) ⊤ (1 : A₀))
  let oneA₀ : Γ(Spec A₀, ⊤) := 1
  let oneA : Γ(Spec A, ⊤) := 1
  have h1 : ∀ (B : CommRingCat.{u}),
      (tildeSelf (R := B)).hom.app ⊤ (tilde.toOpen (ModuleCat.of B B) ⊤ (1 : B)) =
        (1 : Γ(Spec B, ⊤)) := fun B => by
    change (Scheme.ΓSpecIso B).inv (1 : B) = 1
    exact map_one (Scheme.ΓSpecIso B).inv.hom
  have h1_inv : (tildeSelf (R := A)).inv.app ⊤ oneA =
      tilde.toOpen (ModuleCat.of A A) ⊤ (1 : A) :=
    (congrArg ((tildeSelf (R := A)).inv.app ⊤) (h1 A).symm).trans
      (congr($(tildeSelf.hom_inv_id).app ⊤ _))
  have hstep5 : (pullbackObjUnitIso u).hom.app ⊤
      (u.pullbackSectionsLE (𝟙_ (Spec A₀).Modules) ⊤ ⊤ u.preimage_top.ge oneA₀) = oneA :=
    (pullbackObjUnitIso_pullbackSectionsLE u ⊤ ⊤ u.preimage_top.ge oneA₀).trans
      (map_one (u.appLE ⊤ ⊤ u.preimage_top.ge).hom)
  let x0 := a.pullbackSectionsLE T' (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge w
  let x1 := ((pullback a).map θ.inv).app ⊤ x0
  let x2 := ((pullbackComp a h).hom.app T).app ⊤ x1
  let x3 := ((Scheme.Modules.pullbackCongr ew).hom.app T).app ⊤ x2
  let x4 := ((pullbackComp u a₀).inv.app T ≫ (pullback u).map t₀.hom).app ⊤ x3
  let x5 := ((pullback u).map (tildeSelf (R := A₀)).hom).app ⊤ x4
  let x6 := (pullbackObjUnitIso u).hom.app ⊤ x5
  have e2 : x2 = (a ≫ h).pullbackSectionsLE T (a₀ ''ᵁ ⊤) ⊤
      ((a.preimage_image_eq ⊤).ge.trans (Set.preimage_mono hle)) w₀ :=
    (congrArg (((pullbackComp a h).hom.app T).app ⊤) hstep0).trans hstep1
  have e3 : x3 = (u ≫ a₀).pullbackSectionsLE T (a₀ ''ᵁ ⊤) ⊤
      (u.preimage_top.ge.trans (Set.preimage_mono (a₀.preimage_image_eq ⊤).ge)) w₀ :=
    (congrArg (((Scheme.Modules.pullbackCongr ew).hom.app T).app ⊤) e2).trans hstep2
  have e4 : x4 = u.pullbackSectionsLE (tilde (ModuleCat.of A₀ A₀)) ⊤ ⊤ u.preimage_top.ge
      (tilde.toOpen (ModuleCat.of A₀ A₀) ⊤ (1 : A₀)) :=
    (congrArg (((pullbackComp u a₀).inv.app T ≫ (pullback u).map t₀.hom).app ⊤) e3).trans hstep3
  have e5 : x5 = u.pullbackSectionsLE (𝟙_ (Spec A₀).Modules) ⊤ ⊤ u.preimage_top.ge oneA₀ :=
    (congrArg (((pullback u).map (tildeSelf (R := A₀)).hom).app ⊤) e4).trans
      (hstep4.trans (congrArg (u.pullbackSectionsLE (𝟙_ (Spec A₀).Modules) ⊤ ⊤ u.preimage_top.ge) (h1 A₀)))
  have e6 : x6 = oneA := (congrArg ((pullbackObjUnitIso u).hom.app ⊤) e5).trans hstep5
  have e7 : (tildeSelf (R := A)).inv.app ⊤ x6 = tilde.toOpen (ModuleCat.of A A) ⊤ (1 : A) :=
    (congrArg ((tildeSelf (R := A)).inv.app ⊤) e6).trans h1_inv
  exact e7

end HodgeAtoms

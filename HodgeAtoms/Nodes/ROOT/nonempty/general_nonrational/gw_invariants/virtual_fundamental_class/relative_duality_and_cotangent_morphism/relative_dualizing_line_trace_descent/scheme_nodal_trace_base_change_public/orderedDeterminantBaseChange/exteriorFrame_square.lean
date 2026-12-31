module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.orderedDeterminantBaseChange.exteriorFrame_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.pullback_wedge_sections
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Coherence
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.Tactic.CategoryTheory.Slice

public section

open CategoryTheory AlgebraicGeometry Opposite
open Scheme.Modules (pullback pullbackComp pullbackCongr pullbackObjUnitIso
  pullbackExteriorPowerComparison)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- On a commuting square of schemes, suppose a module isomorphism after pullback induces the given isomorphism of degree c exterior powers via the comparison map. If a frame on the first chart sends one under its inverse and comparison to the wedge of c sections, the transported frame on the second chart has the same property for the transported sections. -/
theorem exteriorFrame_square
    {C C' Y Y' : Scheme.{u}} (k : Y ⟶ C) (k' : Y' ⟶ C') (g : Y' ⟶ Y) (g' : C' ⟶ C)
    (ek : k' ≫ g' = g ≫ k) (c : ℕ) {E : C.Modules} {E' : C'.Modules}
    (N : (pullback g').obj E ≅ E')
    (ν : (pullback g').obj ((SheafOfModules.exteriorPower C.sheaf c).obj E) ≅
      (SheafOfModules.exteriorPower C'.sheaf c).obj E')
    (hν : ν.hom = (pullbackExteriorPowerComparison g' c).app E ≫
      (SheafOfModules.exteriorPower C'.sheaf c).map N.hom)
    (e : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj E) ≅ 𝟙_ _)
    (m : Fin c → (𝟙_ Y.Modules ⟶ (pullback k).obj E))
    (m' : Fin c → (𝟙_ Y'.Modules ⟶ (pullback k').obj E'))
    (hm : ∀ t, m' t = (pullbackObjUnitIso g).inv ≫ (pullback g).map (m t) ≫
      (pullbackComp g k).hom.app E ≫ (pullbackSquareTransport ek N).inv)
    (he : (e.inv ≫ (pullbackExteriorPowerComparison k c).app E).val.app (op ⊤) (1 : Γ(Y, ⊤)) =
      ((pullback k).obj E).exteriorPowerMk (R := Y.sheaf) (op ⊤)
        (fun t => (m t).val.app (op ⊤) (1 : Γ(Y, ⊤)))) :
    ((pullbackSquareTransport ek ν ≪≫ pullbackFrameRestrict g k e).inv ≫
        (pullbackExteriorPowerComparison k' c).app E').val.app (op ⊤) (1 : Γ(Y', ⊤)) =
      ((pullback k').obj E').exteriorPowerMk (R := Y'.sheaf) (op ⊤)
        (fun t => (m' t).val.app (op ⊤) (1 : Γ(Y', ⊤))) := by
  let L : C.Modules := (SheafOfModules.exteriorPower C.sheaf c).obj E
  let M : Y.Modules := (pullback k).obj E
  let M' : Y'.Modules := (pullback k').obj E'
  let extM : Y.Modules := (SheafOfModules.exteriorPower Y.sheaf c).obj M
  let W : Y'.Modules ⥤ Y'.Modules := SheafOfModules.exteriorPower Y'.sheaf c
  let α : (pullback g).obj M ≅ M' :=
    (pullbackComp g k).app E ≪≫ (pullbackSquareTransport ek N).symm
  let s : Fin c → M.val.obj (op ⊤) := fun t => (m t).val.app (op ⊤) (1 : Γ(Y, ⊤))
  let s' : Fin c → M'.val.obj (op ⊤) := fun t => (m' t).val.app (op ⊤) (1 : Γ(Y', ⊤))
  have hcongr_inv : ∀ {X Z : Scheme.{u}} {f₁ f₂ : X ⟶ Z} (h : f₁ = f₂) (Q : Z.Modules),
      (pullbackCongr h).inv.app Q = (pullbackCongr h.symm).hom.app Q := by
    intro X Z f₁ f₂ h Q
    cases h
    rfl
  have hα_hom : α.hom =
      (pullbackComp g k).hom.app E ≫ (pullbackSquareTransport ek N).inv := rfl
  have hcoh :
      (pullbackComp g k).hom.app L ≫
        (pullbackSquareTransport ek ν).inv ≫
          (pullbackExteriorPowerComparison k' c).app E' =
      (pullback g).map ((pullbackExteriorPowerComparison k c).app E) ≫
        (pullbackExteriorPowerComparison g c).app M ≫
          W.map α.hom := by
    have hcomm :=
      TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp_comm ek.symm c E
    have hcomm' := congrArg (fun φ => φ ≫ W.map ((pullback k').map N.hom)) hcomm
    have hnat :
        (pullbackExteriorPowerComparison k' c).app ((pullback g').obj E) ≫
          W.map ((pullback k').map N.hom) =
        (pullback k').map ((SheafOfModules.exteriorPower C'.sheaf c).map N.hom) ≫
          (pullbackExteriorPowerComparison k' c).app E' :=
      ((pullbackExteriorPowerComparison k' c).naturality N.hom).symm
    have hLhs :
        ((pullback g).map ((pullbackExteriorPowerComparison k c).app E) ≫
            (pullbackExteriorPowerComparison g c).app M ≫
            W.map ((pullbackComp g k).hom.app E) ≫
            W.map ((pullbackCongr ek.symm).hom.app E) ≫
            W.map ((pullbackComp k' g').inv.app E)) ≫
          W.map ((pullback k').map N.hom) =
        (pullback g).map ((pullbackExteriorPowerComparison k c).app E) ≫
          (pullbackExteriorPowerComparison g c).app M ≫ W.map α.hom := by
      simp only [Category.assoc]
      congr 2
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      rw [hα_hom, exteriorFrame_pullbackSquareTransport_inv ek N, hcongr_inv ek E]
    have hRhs :
        ((pullbackComp g k).hom.app L ≫
            (pullbackCongr ek.symm).hom.app L ≫
            (pullbackComp k' g').inv.app L ≫
            (pullback k').map ((pullbackExteriorPowerComparison g' c).app E) ≫
            (pullbackExteriorPowerComparison k' c).app ((pullback g').obj E)) ≫
          W.map ((pullback k').map N.hom) =
        (pullbackComp g k).hom.app L ≫
          (pullbackSquareTransport ek ν).inv ≫
            (pullbackExteriorPowerComparison k' c).app E' := by
      simp only [Category.assoc]
      rw [hnat]
      have hmap_k' :
          (pullback k').map ((pullbackExteriorPowerComparison g' c).app E) ≫
            (pullback k').map ((SheafOfModules.exteriorPower C'.sheaf c).map N.hom) =
          (pullback k').map ν.hom :=
        (Functor.map_comp (pullback k') ((pullbackExteriorPowerComparison g' c).app E)
          ((SheafOfModules.exteriorPower C'.sheaf c).map N.hom)).symm.trans
          (congrArg (pullback k').map hν.symm)
      slice_lhs 4 5 => rw [hmap_k']
      rw [← hcongr_inv ek L]
      rw [exteriorFrame_pullbackSquareTransport_inv ek ν]
      simp only [Category.assoc]
      rfl
    exact hRhs.symm.trans (hcomm'.symm.trans hLhs)
  have hmorph :
      (pullbackSquareTransport ek ν ≪≫ pullbackFrameRestrict g k e).inv ≫
        (pullbackExteriorPowerComparison k' c).app E' =
      (pullbackObjUnitIso g).inv ≫
        (pullback g).map (e.inv ≫ (pullbackExteriorPowerComparison k c).app E) ≫
          (pullbackExteriorPowerComparison g c).app M ≫ W.map α.hom := by
    rw [Iso.trans_inv, pullbackFrameRestrict_inv g k e]
    simp only [Category.assoc]
    slice_lhs 3 5 => rw [hcoh]
    slice_lhs 2 3 =>
      rw [← Functor.map_comp (pullback g) e.inv ((pullbackExteriorPowerComparison k c).app E)]
    simp only [Category.assoc]
  have happ : ∀ {P Q R : Y'.Modules} (φ : P ⟶ Q) (ψ : Q ⟶ R) (x : Γ(P, ⊤)),
      (ConcreteCategory.hom ((φ ≫ ψ).val.app (op ⊤))) x =
        (ConcreteCategory.hom (ψ.val.app (op ⊤)))
          ((ConcreteCategory.hom (φ.val.app (op ⊤))) x) := fun _ _ _ => rfl
  have hunit_val : ((pullbackObjUnitIso g).inv).val.app (op ⊤) (1 : Γ(Y', ⊤)) =
      g.pullbackSections (𝟙_ Y.Modules) ⊤ (1 : Γ(Y, ⊤)) := by
    rw [← Scheme.Modules.Hom.app_apply ((pullbackObjUnitIso g).inv) ⊤ (1 : Γ(Y', ⊤))]
    exact Scheme.Hom.pullbackObjUnitIso_inv_app_one (g := g)
  have hsec (t : Fin c) :
      s' t = (ConcreteCategory.hom (α.hom.val.app (op ⊤))) (g.pullbackSections M ⊤ (s t)) := by
    dsimp only [s']
    rw [hm t]
    change (ConcreteCategory.hom ((((pullbackObjUnitIso g).inv) ≫
      ((pullback g).map (m t) ≫ α.hom)).val.app (op ⊤))) (1 : Γ(Y', ⊤)) = _
    rw [happ (pullbackObjUnitIso g).inv ((pullback g).map (m t) ≫ α.hom) (1 : Γ(Y', ⊤)),
      hunit_val,
      happ ((pullback g).map (m t)) α.hom (g.pullbackSections (𝟙_ Y.Modules) ⊤ (1 : Γ(Y, ⊤)))]
    have hnat := Scheme.Hom.pullbackSections_naturality (g := g) (M := 𝟙_ Y.Modules)
      (U := ⊤) (f := m t) (s := (1 : Γ(Y, ⊤)))
    rw [Scheme.Modules.Hom.app_apply ((pullback g).map (m t)) (g ⁻¹ᵁ ⊤)
      (g.pullbackSections (𝟙_ Y.Modules) ⊤ (1 : Γ(Y, ⊤)))] at hnat
    rw [Scheme.Modules.Hom.app_apply (m t) ⊤ (1 : Γ(Y, ⊤))] at hnat
    exact congrArg (fun x => (ConcreteCategory.hom (α.hom.val.app (op ⊤))) x) hnat
  have hwedge :
      (ConcreteCategory.hom ((W.map α.hom).val.app (op ⊤)))
        ((ConcreteCategory.hom (((pullbackExteriorPowerComparison g c).app M).val.app (op ⊤)))
          (g.pullbackSections extM ⊤ (M.exteriorPowerMk (R := Y.sheaf) (op ⊤) s))) =
      M'.exteriorPowerMk (R := Y'.sheaf) (op ⊤) s' := by
    have h := HodgeAtoms.pullbackExteriorPowerComparison_app_pullbackSectionsLE_mk
      g M c ⊤ ⊤ g.preimage_top.ge s
    have htop1 :
        g.pullbackSectionsLE extM ⊤ ⊤ g.preimage_top.ge
          (M.exteriorPowerSections ⊤ c (ModuleCat.exteriorPower.mk s)) =
        g.pullbackSections extM ⊤
          (M.exteriorPowerMk (R := Y.sheaf) (op ⊤) s) :=
      (congrArg (g.pullbackSectionsLE extM ⊤ ⊤ g.preimage_top.ge)
        (Scheme.Modules.exteriorPowerSections_mk M ⊤ s)).trans
        (Scheme.Hom.pullbackSectionsLE_top g extM _)
    have htop2 :
        (fun j => g.pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge (s j)) =
        (fun j => g.pullbackSections M ⊤ (s j)) :=
      funext fun j => Scheme.Hom.pullbackSectionsLE_top g M (s j)
    have h1 :
        (ConcreteCategory.hom (((pullbackExteriorPowerComparison g c).app M).val.app (op ⊤)))
          (g.pullbackSections extM ⊤ (M.exteriorPowerMk (R := Y.sheaf) (op ⊤) s)) =
        ((pullback g).obj M).exteriorPowerMk (R := Y'.sheaf) (op ⊤)
          (fun j => g.pullbackSections M ⊤ (s j)) :=
      (congrArg (ConcreteCategory.hom (((pullbackExteriorPowerComparison g c).app M).val.app (op ⊤)))
        htop1.symm).trans
        (h.trans
          ((congrArg (fun f => ((pullback g).obj M).exteriorPowerSections ⊤ c
            (ModuleCat.exteriorPower.mk f)) htop2).trans
            (Scheme.Modules.exteriorPowerSections_mk ((pullback g).obj M) ⊤
              (fun j => g.pullbackSections M ⊤ (s j)))))
    have h' := congrArg
      (fun x : (((SheafOfModules.exteriorPower Y'.sheaf c).obj
        ((pullback g).obj M)).val.obj (op ⊤)) =>
        (ConcreteCategory.hom ((W.map α.hom).val.app (op ⊤))) x) h1
    have hm_mk := SheafOfModules.exteriorPower_map_val_app_mk (R := Y'.sheaf) c
      α.hom (op ⊤) (fun j => g.pullbackSections M ⊤ (s j))
    have hs_fun : (fun j => (ConcreteCategory.hom (α.hom.val.app (op ⊤)))
        (g.pullbackSections M ⊤ (s j))) = s' := funext (fun j => (hsec j).symm)
    rw [hs_fun] at hm_mk
    exact h'.trans hm_mk
  have hnat0 :
      (ConcreteCategory.hom (((pullback g).map
          (e.inv ≫ (pullbackExteriorPowerComparison k c).app E)).val.app (op ⊤)))
        (g.pullbackSections (𝟙_ Y.Modules) ⊤ (1 : Γ(Y, ⊤))) =
      g.pullbackSections extM ⊤ (M.exteriorPowerMk (R := Y.sheaf) (op ⊤) s) := by
    let g0 := e.inv ≫ (pullbackExteriorPowerComparison k c).app E
    have h := Scheme.Hom.pullbackSections_naturality (g := g) (M := 𝟙_ Y.Modules)
      (U := ⊤) (f := g0) (s := (1 : Γ(Y, ⊤)))
    rw [Scheme.Modules.Hom.app_apply ((pullback g).map g0) (g ⁻¹ᵁ ⊤)
      (g.pullbackSections (𝟙_ Y.Modules) ⊤ (1 : Γ(Y, ⊤)))] at h
    rw [Scheme.Modules.Hom.app_apply g0 ⊤ (1 : Γ(Y, ⊤))] at h
    rw [he] at h
    exact h
  rw [hmorph]
  rw [happ (pullbackObjUnitIso g).inv _ (1 : Γ(Y', ⊤)), hunit_val]
  rw [happ ((pullback g).map (e.inv ≫ (pullbackExteriorPowerComparison k c).app E)) _
    (g.pullbackSections (𝟙_ Y.Modules) ⊤ (1 : Γ(Y, ⊤))), hnat0]
  rw [happ ((pullbackExteriorPowerComparison g c).app M) (W.map α.hom)
    (g.pullbackSections extM ⊤ (M.exteriorPowerMk (R := Y.sheaf) (op ⊤) s))]
  exact hwedge

end HodgeAtoms

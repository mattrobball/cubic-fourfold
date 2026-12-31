module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.module_pullback_transport

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

open Scheme.Modules in
/-- Transporting a morphism of pullback modules along a chart square, followed by the
map on the ideal side, as a single morphism between pullbacks along the two chart maps
to the bases. -/
noncomputable def chartPullbackTransport {U₁ U₂ Y T₁ T₂ : Scheme.{u}}
    (s : U₁ ⟶ U₂) (y₂ : U₂ ⟶ Y) (y₁ : U₁ ⟶ Y)
    (t₂ : U₂ ⟶ T₂) (t₁ : U₁ ⟶ T₁) (a : T₁ ⟶ T₂)
    (ey : s ≫ y₂ = y₁) (et : s ≫ t₂ = t₁ ≫ a)
    {Ω : Y.Modules} {J₂ : T₂.Modules} {J₁ : T₁.Modules}
    (mm : (Scheme.Modules.pullback a).obj J₂ ⟶ J₁)
    (φ : (Scheme.Modules.pullback y₂).obj Ω ⟶ (Scheme.Modules.pullback t₂).obj J₂) :
    (Scheme.Modules.pullback y₁).obj Ω ⟶ (Scheme.Modules.pullback t₁).obj J₁ :=
  (pullbackCongr ey).inv.app Ω ≫ (pullbackComp s y₂).inv.app Ω ≫
    (Scheme.Modules.pullback s).map φ ≫ (pullbackComp s t₂).hom.app J₂ ≫
    (pullbackCongr et).hom.app J₂ ≫ (pullbackComp t₁ a).inv.app J₂ ≫
    (Scheme.Modules.pullback t₁).map mm

open Scheme.Modules in
/-- The defining equation of `chartPullbackTransport`. -/
theorem chartPullbackTransport_def {U₁ U₂ Y T₁ T₂ : Scheme.{u}}
    (s : U₁ ⟶ U₂) (y₂ : U₂ ⟶ Y) (y₁ : U₁ ⟶ Y)
    (t₂ : U₂ ⟶ T₂) (t₁ : U₁ ⟶ T₁) (a : T₁ ⟶ T₂)
    (ey : s ≫ y₂ = y₁) (et : s ≫ t₂ = t₁ ≫ a)
    {Ω : Y.Modules} {J₂ : T₂.Modules} {J₁ : T₁.Modules}
    (mm : (Scheme.Modules.pullback a).obj J₂ ⟶ J₁)
    (φ : (Scheme.Modules.pullback y₂).obj Ω ⟶ (Scheme.Modules.pullback t₂).obj J₂) :
    chartPullbackTransport s y₂ y₁ t₂ t₁ a ey et mm φ =
      (pullbackCongr ey).inv.app Ω ≫ (pullbackComp s y₂).inv.app Ω ≫
        (Scheme.Modules.pullback s).map φ ≫ (pullbackComp s t₂).hom.app J₂ ≫
        (pullbackCongr et).hom.app J₂ ≫ (pullbackComp t₁ a).inv.app J₂ ≫
        (Scheme.Modules.pullback t₁).map mm := by
  rfl

open Scheme.Modules in
/-- Restricting a transported morphism of pullback modules between two squares of schemes
equals transporting the restriction to the larger square along the left chart map. -/
theorem chartPullbackTransport_restrict {U₁ U₁' U₂ U₂' Y T₁ T₂ : Scheme.{u}}
    (s : U₁ ⟶ U₂) (s' : U₁' ⟶ U₂') (u₁ : U₁ ⟶ U₁') (u₂ : U₂ ⟶ U₂') (hu : u₁ ≫ s' = s ≫ u₂)
    (y₂ : U₂ ⟶ Y) (y₂' : U₂' ⟶ Y) (y₁' : U₁' ⟶ Y) (y₁ : U₁ ⟶ Y)
    (ey' : s' ≫ y₂' = y₁') (ey : s ≫ y₂ = y₁) (hu₁y : u₁ ≫ y₁' = y₁) (hu₂y : u₂ ≫ y₂' = y₂)
    (t₂ : U₂ ⟶ T₂) (t₂' : U₂' ⟶ T₂) (t₁' : U₁' ⟶ T₁) (t₁ : U₁ ⟶ T₁) (a : T₁ ⟶ T₂)
    (et' : s' ≫ t₂' = t₁' ≫ a) (et : s ≫ t₂ = t₁ ≫ a) (hu₁t : u₁ ≫ t₁' = t₁) (hu₂t : u₂ ≫ t₂' = t₂)
    {Ω : Y.Modules} {J₂ : T₂.Modules} {J₁ : T₁.Modules}
    (mm : (Scheme.Modules.pullback a).obj J₂ ⟶ J₁)
    (φ : (Scheme.Modules.pullback y₂').obj Ω ⟶ (Scheme.Modules.pullback t₂').obj J₂)
    (φ' : (Scheme.Modules.pullback y₂).obj Ω ⟶ (Scheme.Modules.pullback t₂).obj J₂)
    (hφ' : φ' = (pullbackCongr hu₂y).inv.app Ω ≫ (pullbackComp u₂ y₂').inv.app Ω ≫
      (Scheme.Modules.pullback u₂).map φ ≫ (pullbackComp u₂ t₂').hom.app J₂ ≫
      (pullbackCongr hu₂t).hom.app J₂) :
    chartPullbackTransport s y₂ y₁ t₂ t₁ a ey et mm φ' =
      (pullbackCongr hu₁y).inv.app Ω ≫ (pullbackComp u₁ y₁').inv.app Ω ≫
        (Scheme.Modules.pullback u₁).map
          (chartPullbackTransport s' y₂' y₁' t₂' t₁' a ey' et' mm φ) ≫
        (pullbackComp u₁ t₁').hom.app J₁ ≫ (pullbackCongr hu₁t).hom.app J₁ := by
  rw [hφ', chartPullbackTransport_def, chartPullbackTransport_def]
  exact (pullback_conj_comp_post
    (s := s) (s' := s') (u₁ := u₁) (u₂ := u₂) (hu := hu)
    (y₂ := y₂) (y₂' := y₂') (y₁' := y₁') (y₁ := y₁)
    (ey' := ey') (ey := ey) (hu₁y := hu₁y) (hu₂y := hu₂y)
    (t₂ := t₂) (t₂' := t₂') (t₁' := t₁') (t₁ := t₁) (a := a)
    (et' := et') (et := et) (hu₁t := hu₁t) (hu₂t := hu₂t)
    (Ω := Ω) (J₂ := J₂) (J₁ := J₁) (mm := mm) (φ := φ)).symm


open Scheme.Modules in
/-- Restricting the chart transport of a morphism already transported along `u₂` equals
transporting the chart transport of the morphism along `u₁`. -/
theorem chartPullbackTransport_transport {U₁ U₁' U₂ U₂' Y T₁ T₂ : Scheme.{u}}
    (s : U₁ ⟶ U₂) (s' : U₁' ⟶ U₂') (u₁ : U₁ ⟶ U₁') (u₂ : U₂ ⟶ U₂') (hu : u₁ ≫ s' = s ≫ u₂)
    (y₂ : U₂ ⟶ Y) (y₂' : U₂' ⟶ Y) (y₁' : U₁' ⟶ Y) (y₁ : U₁ ⟶ Y)
    (ey' : s' ≫ y₂' = y₁') (ey : s ≫ y₂ = y₁) (hu₁y : u₁ ≫ y₁' = y₁) (hu₂y : u₂ ≫ y₂' = y₂)
    (t₂ : U₂ ⟶ T₂) (t₂' : U₂' ⟶ T₂) (t₁' : U₁' ⟶ T₁) (t₁ : U₁ ⟶ T₁) (a : T₁ ⟶ T₂)
    (et' : s' ≫ t₂' = t₁' ≫ a) (et : s ≫ t₂ = t₁ ≫ a) (hu₁t : u₁ ≫ t₁' = t₁) (hu₂t : u₂ ≫ t₂' = t₂)
    {Ω : Y.Modules} {J₂ : T₂.Modules} {J₁ : T₁.Modules}
    (mm : (Scheme.Modules.pullback a).obj J₂ ⟶ J₁)
    (φ : (Scheme.Modules.pullback y₂').obj Ω ⟶ (Scheme.Modules.pullback t₂').obj J₂) :
    chartPullbackTransport s y₂ y₁ t₂ t₁ a ey et mm
      ((pullbackCongr hu₂y).inv.app Ω ≫ (pullbackComp u₂ y₂').inv.app Ω ≫
        (Scheme.Modules.pullback u₂).map φ ≫ (pullbackComp u₂ t₂').hom.app J₂ ≫
        (pullbackCongr hu₂t).hom.app J₂) =
      (pullbackCongr hu₁y).inv.app Ω ≫ (pullbackComp u₁ y₁').inv.app Ω ≫
        (Scheme.Modules.pullback u₁).map
          (chartPullbackTransport s' y₂' y₁' t₂' t₁' a ey' et' mm φ) ≫
        (pullbackComp u₁ t₁').hom.app J₁ ≫ (pullbackCongr hu₁t).hom.app J₁ := by
  rw [chartPullbackTransport_def, chartPullbackTransport_def]
  exact (pullback_conj_comp_post
    (s := s) (s' := s') (u₁ := u₁) (u₂ := u₂) (hu := hu)
    (y₂ := y₂) (y₂' := y₂') (y₁' := y₁') (y₁ := y₁)
    (ey' := ey') (ey := ey) (hu₁y := hu₁y) (hu₂y := hu₂y)
    (t₂ := t₂) (t₂' := t₂') (t₁' := t₁') (t₁ := t₁) (a := a)
    (et' := et') (et := et) (hu₁t := hu₁t) (hu₂t := hu₂t)
    (Ω := Ω) (J₂ := J₂) (J₁ := J₁) (mm := mm) (φ := φ)).symm

end HodgeAtoms.Stack

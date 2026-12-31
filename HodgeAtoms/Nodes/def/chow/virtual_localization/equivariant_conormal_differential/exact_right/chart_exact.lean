module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_maps
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.exact_right.base_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.exact_right.chart_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.exact_right.flat_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.exact_right.scheme_top
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.unique_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_scheme_map_etale
import StacksFrontier.AlgebraicGeometry.Spaces.SheafOfDifferentialsBaseChange
import StacksFrontier.AlgebraicGeometry.Crystalline.SheafComparison

public section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- Exactness and surjectivity move along bijective squares. -/
private theorem exact_of_bijective_squares {C M N C' M' N' : Type*} [Zero N] [Zero N']
    {d : C → M} {e : M → N} {d' : C' → M'} {e' : M' → N'} (α : C → C') (β : M → M') (γ : N → N')
    (hα : Function.Surjective α) (hβ : Function.Bijective β) (hγ : Function.Injective γ)
    (hγ0 : γ 0 = 0) (h1 : ∀ x, β (d x) = d' (α x)) (h2 : ∀ y, γ (e y) = e' (β y))
    (h : Function.Exact d' e' ∧ Function.Surjective e') :
    Function.Exact d e ∧ Function.Surjective e := by
  have hz (y : M) : e y = 0 ↔ e' (β y) = 0 := by
    rw [← h2, ← hγ0]
    exact hγ.eq_iff.symm
  refine ⟨fun y => ⟨fun hy => ?_, ?_⟩, fun z => ?_⟩
  · obtain ⟨x', hx'⟩ := (h.1 _).mp ((hz y).mp hy)
    obtain ⟨x, rfl⟩ := hα x'
    exact ⟨x, hβ.1 ((h1 x).trans hx')⟩
  · rintro ⟨x, rfl⟩
    exact (hz _).mpr (by rw [h1]; exact (h.1 _).mpr ⟨_, rfl⟩)
  · obtain ⟨y', hy'⟩ := h.2 (γ z)
    obtain ⟨y, rfl⟩ := hβ.2 y'
    exact ⟨y, hγ ((h2 y).trans hy')⟩

/-- Isomorphic objects of the étale site have the same right exact sequences of sections. -/
theorem sections_exact_of_iso {X : StackInGroupoids.{u}} {C M N : DifferentialStackModules X}
    (d : C ⟶ M) (e : M ⟶ N) {A B : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (k : A ≅ B)
    (h : Function.Exact (d.val.app (op B)) (e.val.app (op B)) ∧
      Function.Surjective (e.val.app (op B))) :
    Function.Exact (d.val.app (op A)) (e.val.app (op A)) ∧
      Function.Surjective (e.val.app (op A)) := by
  have hb (H : DifferentialStackModules X) : Function.Bijective (H.val.map k.inv.op) :=
    Stacks.PresheafOfModules.bijective_map_of_isIso H.val k.inv.op
  exact exact_of_bijective_squares (fun x => C.val.map k.inv.op x) (fun x => M.val.map k.inv.op x)
    (fun x => N.val.map k.inv.op x) (hb C).2 (hb M) (hb N).1 (map_zero _)
    (fun x => (ConcreteCategory.congr_hom (d.val.naturality k.inv.op) x).symm)
    (fun x => (ConcreteCategory.congr_hom (e.val.naturality k.inv.op) x).symm) h

set_option backward.isDefEq.respectTransparency false in
/-- Maps from a chart to the base that differ by a 2-cell are equal maps of schemes. -/
theorem schemeChartToBase_eq_of_cell {X : StackInGroupoids.{u}} {S : Scheme.{u}}
    (A : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    {p q : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor} (k : p ≅ q) :
    schemeChartToBase A p = schemeChartToBase A q := by
  exact scheme_hom_eq_of_stack_cell (eqToIso (schemeChartToX_vcomp_toBase A p).symm ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) A.toX k ≪≫
    eqToIso (schemeChartToX_vcomp_toBase A q))

set_option backward.isDefEq.respectTransparency false in
/-- Let `i : F ⟶ X` be a closed immersion of Deligne–Mumford stacks over `S`. On every affine
étale scheme over a Cartesian chart of `i` over an affine open of `S`, the sections of
`C_{F/X} ⟶ i^* Ω_{X/S} ⟶ Ω_{F/S}` form a right exact sequence. -/
theorem dmConormalDifferential_exact_chart {S : Scheme.{u}} (X F : StackOver S)
    (hX : IsDeligneMumford X.X) (hF : IsDeligneMumford F.X) (i : StackInGroupoids.Hom F.X X.X)
    (hi : Stack.IsClosedImmersion i)
    (cell : (i ≫ X.toBase : F.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      F.toBase)
    (d' : (dmModulePullback i hX hF).obj (dmBaseDifferentials hX X.toBase) ⟶
      dmBaseDifferentials hF F.toBase)
    (hd' : DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford S) hF X.toBase F.toBase i d')
    (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
    (hc : IsDmCartesianChart c) [IsClosedImmersion c.schemeMap] [IsAffine c.target.U]
    {R : Type u} [CommRing R] [c.target.U.Over (Spec (CommRingCat.of R))]
    (jS : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion jS]
    (hS : (c.target.U ↘ Spec (CommRingCat.of R)) ≫ jS = schemeChartToBase c.target X.toBase)
    (T : c.site) [IsAffine T.U] :
    Function.Exact
        ((dmConormalDifferential hF hX (schemeStack_isDeligneMumford S) i X.toBase).val.app
          (op (c.inStack T)))
        (d'.val.app (op (c.inStack T))) ∧
      Function.Surjective (d'.val.app (op (c.inStack T))) := by
  have : IsAffine c.source.U := isAffine_of_isAffineHom c.schemeMap
  let _ : c.source.U.Over (Spec (CommRingCat.of R)) :=
    ⟨c.schemeMap ≫ (c.target.U ↘ Spec (CommRingCat.of R))⟩
  have : c.schemeMap.IsOver (Spec (CommRingCat.of R)) := ⟨rfl⟩
  have hSF : (c.source.U ↘ Spec (CommRingCat.of R)) ≫ jS =
      schemeChartToBase c.source F.toBase := by
    change (c.schemeMap ≫ (c.target.U ↘ Spec (CommRingCat.of R))) ≫ jS = _
    rw [Category.assoc, hS]
    exact (chartSchemeMap_comp_toBase (toBaseX := X.toBase) rfl c).trans
      (schemeChartToBase_eq_of_cell c.source cell)
  obtain ⟨eC, heC, -⟩ := existsUnique_isDmConormalChartComparison hi c hc
  obtain ⟨eM, ⟨heM, hD⟩, -⟩ := dmConormalDifferential_chart X.toBase hi c hc jS hS eC heC
  have hN : (c.source.U.relativeDifferentials R).IsQuasicoherent := inferInstance
  obtain ⟨eN, heN⟩ := exists_dmBaseDifferentials_chartIso F.toBase hF c.source jS hSF hN
  let ΩX := sheafDifferentialPair
    (inducedEtaleRingedToposMorphism X.toBase (schemeStack_isDeligneMumford S) hX).structureMap
  let ΩF := sheafDifferentialPair
    (inducedEtaleRingedToposMorphism F.toBase (schemeStack_isDeligneMumford S) hF).structureMap
  have hd := dmModuleMap_chart_square d' c
    (fun T b => dmEvaluateDirectImage i hX hF _
      (dmSectionPairPoint i hX hF (dmChartRestrictedSquare c T))
      (((dmModulePullbackAdj i hX hF).unit.app ΩX.1).val.app (op c.target.object)
        (ΩX.2.d (dmChartFunction c.target b))))
    (fun T b => ΩF.2.d (X := op (c.inStack T))
      (dmChartFunction ⟨c.inStack T, T.U, T.chart⟩ b))
    (fun T b => (dmRelativeDifferential_app_pullback X.toBase F.toBase d' hd' _ _).trans
      (congrArg (ΩF.2.d (X := op (c.inStack T)))
        (cotangentPulledBackRingSections_chartFunction c T b)))
    eM heM hN eN heN
  let k := dmChartMap c T
  have hk : Etale k := schemeChartToBase_etale c.source.chart T
  have hqC := conormalSheaf_isQuasicoherent c.schemeMap
  have hqM := chartDifferentials_isQuasicoherent R c.schemeMap
  let d₀ := (existsOrdinaryConormalDifferential (R := R) c.schemeMap).exists.choose
  have htop := ordinaryConormal_exact_app_top (R := R) c.schemeMap
  have hflat := pullback_flat_exact_app_top k d₀ (cotangentMap R c.schemeMap) htop.1 htop.2
  have hb {A B : SheafOfModules.{u + 1} ⟨_, chartRealizationStructureRingPresheaf_isSheaf
      c.source.object.V⟩} (φ : A ≅ B) : Function.Bijective (φ.hom.val.app (op T)) :=
    Stacks.SheafOfModules.bijective_app_of_isIso φ.hom (op T)
  refine exact_of_bijective_squares
    (fun x => (eC.hom.val.app (op T) x).down) (fun x => (eM.hom.val.app (op T) x).down)
    (fun x => (eN.hom.val.app (op T) x).down)
    (Equiv.ulift.surjective.comp (hb eC).2) (Equiv.ulift.bijective.comp (hb eM))
    (Equiv.ulift.injective.comp (hb eN).1)
    (congrArg ULift.down (map_zero (eN.hom.val.app (op T)).hom))
    (fun x => congrArg ULift.down (hD T x)) (fun y => ?_) hflat
  have h := congrArg (fun φ => (φ.val.app (op T) y).down) hd
  exact h.trans (etaleModuleRealizationMap_app_down _ _ _ hqM hN (cotangentMap R c.schemeMap) T _)

end HodgeAtoms

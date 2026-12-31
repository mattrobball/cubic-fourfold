module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_regular_immersion
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.conormalSheaf_isQuasicoherent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.unique_iso
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.algebraic_space_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_chart_scheme_stack_transport
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.schemeMap
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids

/-!
# Regular charts for a regular closed immersion of stacks

For a regular closed immersion of stacks of constant codimension `d`, the Cartesian chart
chart-wise pullback along an étale atlas of the target is a regular immersion of schemes of
codimension `d`, and its conormal sheaf realizes the restriction of the conormal module of the
stack morphism to the chart.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- The strong transformation induced by an isomorphism of algebraic spaces is a fiberwise
equivalence of its discrete stack. -/
private theorem ofPresheafMap_iso_isFiberwiseEquiv {A B : AlgSpace.{u}} (e : A ≅ B) :
    (algebraicSpaceStackMap e.hom).IsFiberwiseEquiv := by
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  refine fun T : Scheme.{u} => ?_
  have h1 : e.hom.hom ≫ e.inv.hom = 𝟙 A.obj :=
    congrArg (fun f => f.hom) e.hom_inv_id
  have h2 : e.inv.hom ≫ e.hom.hom = 𝟙 B.obj :=
    congrArg (fun f => f.hom) e.inv_hom_id
  let eP : A.obj ≅ B.obj := ⟨e.hom.hom, e.inv.hom, h1, h2⟩
  have hBij : Function.Bijective (e.hom.hom.app (op T)) :=
    CategoryTheory.ConcreteCategory.bijective_of_isIso (eP.hom.app (op T))
  have hFull : ((Pseudofunctor.ofPresheafMap.{u + 1} e.hom.hom).app
      (.mk (op T) : LocallyDiscrete Scheme.{u}ᵒᵖ)).toFunctor.Full :=
    (Pseudofunctor.full_ofPresheafMap_app_iff e.hom.hom _).2 hBij.1
  have hEss : ((Pseudofunctor.ofPresheafMap.{u + 1} e.hom.hom).app
      (.mk (op T) : LocallyDiscrete Scheme.{u}ᵒᵖ)).toFunctor.EssSurj :=
    ⟨fun N => by
      obtain ⟨x, hx⟩ := hBij.2 N.down.as
      exact ⟨⟨⟨x⟩⟩, ⟨Pseudofunctor.ofPresheaf.isoMk hx⟩⟩⟩
  have hald : algebraicSpaceStackMap e.hom =
      Pseudofunctor.ofPresheafMap.{u + 1} e.hom.hom := rfl
  rw [hald]
  exact { full := hFull, essSurj := hEss }

/-- A regular closed immersion of stacks of constant codimension `d` has, over any étale atlas
of the target, a Cartesian chart for which the induced morphism of chart schemes is a regular
immersion of codimension `d`, and whose conormal sheaf realizes the restriction of the conormal
module. -/
theorem dmConormalModule_regularChart_exists
    {K : Type u} [Field K] {Y' Y : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (i : StackOver.Hom Y' Y) (d : ℕ)
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left) :
    ∃ (c : RelativeDifferentialChart (f := i.left) (hX := hY'.1) (hY := hY.1))
      (_ : AlgebraicGeometry.IsClosedImmersion c.schemeMap),
      IsRepresentableWith (HoldsViaSome @Surjective) c.source.object.v ∧
      c.schemeMap.IsRegularImmersion d ∧
      Nonempty ((relativeChartRestriction c.source.object).obj
          (dmConormalModule i.left hY.1 hY'.1) ≅
        etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
          c.schemeMap.conormal.obj (HodgeAtoms.conormalSheaf_isQuasicoherent c.schemeMap)) := by
  have hci : HodgeAtoms.Stack.IsClosedImmersion i.left :=
    (isStackRegularClosedImmersionOfCodimension_iff d i.left).mp hi |>.1
  obtain ⟨U₀, p₀, hEt₀, hSurj₀⟩ := hY.1.exists_etale_atlas
  let W₀ : SchemeChartEtaleObjectData Y.X.toSchPseudofunctor :=
    ⟨⟨AlgSpace.ofScheme.obj U₀, p₀, hEt₀⟩, U₀, Iso.refl _⟩
  obtain ⟨c, hc_tgt, hc_cart⟩ :=
    (isClosedImmersion_dmCartesianChart (hF := hY'.1) (hX := hY.1) hci).1 W₀
  have hc_ci : AlgebraicGeometry.IsClosedImmersion c.schemeMap :=
    (isClosedImmersion_dmCartesianChart (hF := hY'.1) (hX := hY.1) hci).2 c hc_cart
  obtain ⟨sq, hA, hfst, hsnd, -⟩ :=
    (IsDmCartesianChart.isTwoCartesianWithCell hc_cart).exists_square
  have hsq_V : IsTwoCartesian (A := ofAlgSpace c.source.object.V) (B := Y'.X)
      (C := ofAlgSpace c.target.object.V) (D := Y.X) c.source.object.v
      (ofPresheafHom c.square.1.hom) i.left c.target.object.v := ⟨sq, hA, hfst, hsnd⟩
  have hSurj_t : IsRepresentableWith (HoldsViaSome @Surjective) c.target.object.v := by
    rw [hc_tgt]; exact hSurj₀
  have hsj : IsRepresentableWith (HoldsViaSome @Surjective) c.source.object.v :=
    isRepresentableWith_fst_of_isTwoCartesian hsq_V hSurj_t
  -- The atlas of the target chart.
  have ht : IsRepresentableWith (HoldsViaSome @Etale)
      ((algebraicSpaceStackMap c.target.chart.inv).vcomp c.target.object.v) :=
    compositionRepresentableEtale _ c.target.object.v
      (isRepresentableWithEtale_ofPresheafMap_iso c.target.chart.symm)
      c.target.object.isEtale
  -- The square of chart schemes is 2-Cartesian.
  have ht_fib : (algebraicSpaceStackMap c.source.chart.inv).IsFiberwiseEquiv :=
    ofPresheafMap_iso_isFiberwiseEquiv c.source.chart.symm
  have hb_fib : (algebraicSpaceStackMap c.target.chart.inv).IsFiberwiseEquiv :=
    ofPresheafMap_iso_isFiberwiseEquiv c.target.chart.symm
  have h_eq : yoneda.map c.schemeMap ≫ c.target.chart.inv.hom =
      c.source.chart.inv.hom ≫ c.square.1.hom := by
    have hmap := relativeChartMap_yonedaMap i.left hY'.1 hY.1 c.source c.target c.square
    have hscheme : c.schemeMap =
        relativeChartMap i.left hY'.1 hY.1 c.source c.target c.square := rfl
    have hflip : (c.target.chart.hom.hom : _ ⟶ _) ≫ c.target.chart.inv.hom = 𝟙 _ :=
      congrArg (fun f => f.hom) c.target.chart.hom_inv_id
    have h3 : (c.source.chart.inv.hom ≫ c.square.1.hom ≫ c.target.chart.hom.hom) ≫
          c.target.chart.inv.hom =
        c.source.chart.inv.hom ≫ (c.square.1.hom ≫
          (c.target.chart.hom.hom ≫ c.target.chart.inv.hom)) :=
      (Category.assoc c.source.chart.inv.hom (c.square.1.hom ≫ c.target.chart.hom.hom)
        c.target.chart.inv.hom).trans
        (congrArg (c.source.chart.inv.hom ≫ ·)
          (Category.assoc c.square.1.hom c.target.chart.hom.hom c.target.chart.inv.hom))
    have h4 : (c.source.chart.inv.hom ≫ c.square.1.hom ≫ c.target.chart.hom.hom) ≫
          c.target.chart.inv.hom = c.source.chart.inv.hom ≫ c.square.1.hom :=
      h3.trans
        ((congrArg (c.source.chart.inv.hom ≫ ·)
            (congrArg (c.square.1.hom ≫ ·) hflip)).trans
          (congrArg (c.source.chart.inv.hom ≫ ·)
            (Category.comp_id c.square.1.hom)))
    exact (congrArg (fun f => yoneda.map f ≫ c.target.chart.inv.hom) hscheme).trans
      ((congrArg (fun f => f ≫ c.target.chart.inv.hom) hmap).trans h4)
  let e1 := Pseudofunctor.ofPresheafMapComp (yoneda.map c.schemeMap) c.target.chart.inv.hom
  let e2 := Pseudofunctor.ofPresheafMapComp c.source.chart.inv.hom c.square.1.hom
  let e3 : Pseudofunctor.ofPresheafMap (c.source.chart.inv.hom ≫ c.square.1.hom) =
      Pseudofunctor.ofPresheafMap (yoneda.map c.schemeMap ≫ c.target.chart.inv.hom) :=
    congrArg _ h_eq.symm
  let wIso := e2.symm ≪≫ eqToIso e3 ≪≫ e1
  have hw : ∀ U, IsIso (wIso.hom.as.app U) := fun U =>
    ⟨wIso.inv.as.app U,
      congrArg (fun m => m.as.app U) wIso.hom_inv_id,
      congrArg (fun m => m.as.app U) wIso.inv_hom_id⟩
  have hapex : IsTwoCartesian (A := ofAlgSpace (AlgSpace.ofScheme.obj c.source.U))
      (B := ofAlgSpace c.source.object.V) (C := schemeStack c.target.U)
      (D := ofAlgSpace c.target.object.V)
      (algebraicSpaceStackMap c.source.chart.inv)
      (schemeStackMap c.schemeMap) (ofPresheafHom c.square.1.hom)
      (algebraicSpaceStackMap c.target.chart.inv) :=
    isTwoCartesian_of_isFiberwiseEquiv ht_fib hb_fib wIso.hom.as hw
  have hsq' : IsTwoCartesian ((algebraicSpaceStackMap c.source.chart.inv).vcomp
      c.source.object.v) (schemeStackMap c.schemeMap) i.left
      ((algebraicSpaceStackMap c.target.chart.inv).vcomp c.target.object.v) :=
    isTwoCartesian_paste_left hsq_V hapex rfl rfl
  have hreg : c.schemeMap.IsRegularImmersion d :=
    isRegularImmersion_of_isStackRegularClosedImmersionOfCodimension_etale hi _ ht
      c.schemeMap _ hsq'
  obtain ⟨e, -⟩ :=
    (@existsUnique_isDmConormalChartComparison _ _ _ _ _ hci c hc_cart hc_ci).exists
  exact ⟨c, hc_ci, hsj, hreg, ⟨e⟩⟩

end HodgeAtoms.Stack

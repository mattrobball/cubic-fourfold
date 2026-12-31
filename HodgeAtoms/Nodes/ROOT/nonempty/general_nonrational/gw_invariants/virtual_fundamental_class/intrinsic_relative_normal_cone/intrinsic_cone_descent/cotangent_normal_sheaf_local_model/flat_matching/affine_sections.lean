module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.opens_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_section_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_module_indexed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.ring_values

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_module_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.module_section_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.direct_image_values
public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces TauCeti.SheafOfModules

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "SchemeCharts(" X ")" =>
  InducedCategory (AlgebraicSpaceEtaleObject X) (fun A : SchemeChartEtaleObjectData X => A.object)

variable {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
  {D : Type 1} [SmallCategory D] {K : GrothendieckTopology D} {T : Sheaf K CommRingCat.{1}}
  (v : Sheaf.RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor) T)
  (q : SchemeCharts(X.toSchPseudofunctor) ⥤ D)
  (d : v.geometric.R ⋙ sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type 1) ⋙
      (Functor.whiskeringLeft _ _ _).obj (inducedFunctor _ :
        SchemeCharts(X.toSchPseudofunctor) ⥤ AlgebraicSpaceEtaleObject X.toSchPseudofunctor).op ≅
    sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)

set_option backward.isDefEq.respectTransparency false in
theorem exists_chartSlice_affineSections
    (r : Sheaf.ringedDirectImage v.geometric ⋙
        sheafToPresheaf (etaleTopology X.toSchPseudofunctor) CommRingCat.{1} ⋙
        (Functor.whiskeringLeft _ _ _).obj (inducedFunctor _ :
          SchemeCharts(X.toSchPseudofunctor) ⥤ AlgebraicSpaceEtaleObject X.toSchPseudofunctor).op ≅
      sheafToPresheaf K CommRingCat.{1} ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
    (hr : ∀ (A : SchemeCharts(X.toSchPseudofunctor))
        (x : ((Sheaf.ringedDirectImage v.geometric).obj T).obj.obj (op A.object)),
        ((r.hom.app T).app (op A)).hom x =
          (d.hom.app ((sheafCompose K (forget CommRingCat.{1})).obj T)).app (op A) x)
    (hβ : IsIso ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
      v.geometric).homEquiv _ T v.structureMap))
    (W : SchemeCharts(X.toSchPseudofunctor))
    (dat : ChartSliceData (structureSheafCommRing X.toSchPseudofunctor) T v W.object (q.obj W)
      (geometricChartComparison (inducedFunctor _) q v.geometric d W))
    (M : SheafOfModules.{1} (ringCatSheaf (T.over (q.obj W)))) :
    let Z := W.object
    let U := (ofAlgSpace Z.V).toSchPseudofunctor
    let I := Σ Y : AlgebraicSpaceEtaleObject U, Σ A : Scheme.{0}, Y.V ≅ AlgSpace.ofScheme.obj A
    let P := sliceChartFunctor hX Z
    let A : I → SchemeCharts(X.toSchPseudofunctor) := fun i =>
      ⟨(P.obj i.1).left, i.2.1, i.2.2⟩
    let f : ∀ i, A i ⟶ W := fun i => InducedCategory.homMk (P.obj i.1).hom
    let B := fun i => Over.mk (q.map (f i))
    let O := (structureSheafCommRing U).obj
    let R := (T.over (q.obj W)).obj
    let E := (normalChartSliceModules hX Z).obj ((Sheaf.moduleDirectImage dat.vA).obj M)
    ∃ (t : ∀ i : I, O.obj (op i.1) ≃+* R.obj (op (B i)))
      (u : ∀ i : I, E.val.obj (op i.1) ≃+ M.val.obj (op (B i))),
      (∀ i a x, u i (a • x) = t i a • u i x) ∧
      ∀ (i j : I) (g : i.1 ⟶ j.1),
        ∃ k : B i ⟶ B j, (∀ a, t i (O.map g.op a) = R.map k.op (t j a)) ∧
          ∀ x, u i (E.val.map g.op x) = M.val.map k.op (u j x) := by
  intro Z U I P A f B O R E
  obtain ⟨σ, hσ, hσr⟩ := exists_sliceSectionIso (inducedFunctor _) q d W dat
  obtain ⟨e, _, he, hes⟩ := exists_normalChartSliceModules_sections hX Z
  let β := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
      v.geometric).homEquiv _ T v.structureMap
  let l := normalChartSliceStructureIso hX Z
  let t (i : I) : O.obj (op i.1) ≃+* R.obj (op (B i)) :=
    (Iso.commRingCatIsoToRingEquiv (((sheafToPresheaf _ _).mapIso l.symm).app (op i.1))).trans
      ((Iso.commRingCatIsoToRingEquiv (((sheafToPresheaf _ _).mapIso (asIso β)).app
        (op (A i).object))).trans (Iso.commRingCatIsoToRingEquiv ((r.app T).app (op (A i)))))
  let L := (Sheaf.moduleDirectImage dat.vA).obj M
  let b (i : I) : L.val.obj (op (P.obj i.1)) ≃ M.val.obj (op (B i)) :=
    ((σ (f i)).app _).toEquiv
  have hb : ∀ i x y, b i (x + y) = b i x + b i y := fun i x y =>
    moduleDirectImage_sectionIso_add dat.vA (σ (f i)) M (b i) (fun _ => rfl) x y
  refine ⟨t, fun i => (e L i.1).trans (AddEquiv.mk' (b i) (hb i)), ?_, ?_⟩
  · intro i a x
    refine (congrArg (b i) (hes L i.1 a x)).trans ?_
    refine moduleDirectImage_sectionIso_smul dat.vA (σ (f i)) M _ (t i a) ?_ (b i) (fun _ => rfl) _
    exact (hσr (f i) _).trans (hr (A i) _).symm
  · intro i j g
    let m : A i ⟶ A j := InducedCategory.homMk (P.map g).left
    have hm : m ≫ f j = f i := InducedCategory.hom_ext (Over.w (P.map g))
    let k : B i ⟶ B j := Over.homMk (q.map m)
      ((q.map_comp _ _).symm.trans (congrArg q.map hm))
    refine ⟨k, ?_, ?_⟩
    · intro a
      have h₁ := NatTrans.naturality_apply l.inv.hom g.op a
      have h₂ := NatTrans.naturality_apply β.hom (P.map g).left.op (l.inv.hom.app (op j.1) a)
      have h₃ := NatTrans.naturality_apply (r.hom.app T) m.op
        (β.hom.app (op (A j).object) (l.inv.hom.app (op j.1) a))
      exact (congrArg (fun z => (r.hom.app T).app (op (A i))
        (β.hom.app (op (A i).object) z)) h₁).trans
          ((congrArg ((r.hom.app T).app (op (A i))) h₂).trans h₃)
    · intro x
      refine (congrArg (b i) (he L g x)).trans ?_
      exact hσ m (f j) (f i) hm (P.map g) rfl k rfl _ _

end HodgeAtoms.Stack

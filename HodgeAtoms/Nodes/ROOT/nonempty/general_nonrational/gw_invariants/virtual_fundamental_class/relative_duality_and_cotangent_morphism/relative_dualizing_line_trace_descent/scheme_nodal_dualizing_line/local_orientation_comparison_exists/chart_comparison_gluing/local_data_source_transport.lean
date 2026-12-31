module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing.affine_local_data
public import StacksFrontier.AlgebraicGeometry.Topologies.PullbackCoverGlueing
public import StacksFrontier.AlgebraicGeometry.ModuleLimits.RestrictGlue
public import StacksFrontier.AlgebraicGeometry.ModuleLimits.CanonicalRestriction
public import StacksFrontier.AlgebraicGeometry.ModuleLimits.PullbackCanonical
import StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.PullbackChartRefine
import Hironaka.Scheme.Modules.AffineLocal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.normalized_lci_chart_comparison
public section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

/-- Transport of an over-sheaf along a general source factorisation to the pullback
on the source scheme. -/
noncomputable def chartComparisonSourceIsoOfSource
    {X Y : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g]
    {V' : Y.Opens} (σ' : {σ' : (↑V' : Scheme.{u}) ⟶ X // σ' ≫ g = V'.ι})
    (P : Y.Modules) :
    P.over V' ≅ (Scheme.Modules.overEquiv V').inverse.obj
      ((Scheme.Modules.pullback σ'.1).obj ((Scheme.Modules.pullback g).obj P)) :=
  (Scheme.Modules.overIso P V').symm ≪≫
    (Scheme.Modules.overEquiv V').inverse.mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback V'.ι).app P) ≪≫
    (Scheme.Modules.overEquiv V').inverse.mapIso
      ((Scheme.Modules.pullbackCongr σ'.2.symm).app P ≪≫
        ((Scheme.Modules.pullbackComp σ'.1 g).app P).symm)


/-- Action on sections of the conjugate of a morphism over `U` under the
over-functor comparison at `U`: it is the component of the original morphism
at the open `W ≤ U` regarded over `U`. -/
theorem overFunctorEquiv_restrictHomSection
    {X : Scheme.{u}} {M N : X.Modules} {U W : X.Opens} (hW : W ≤ U)
    (φ : M.over U ⟶ N.over U) (m : M.val.obj (op W)) :
    Stacks.AlgebraicGeometry.ModuleLimits.restrictHomSection
        (((Scheme.Modules.overFunctorEquiv U).app M).inv ≫
          (Scheme.Modules.overEquiv U).functor.map φ ≫
          ((Scheme.Modules.overFunctorEquiv U).app N).hom) hW m =
      φ.val.app (op (Over.mk (homOfLE hW))) m := by
  suffices hgen : ∀ {W' : X.Opens} (hW' : W' ≤ U) (B : U.toScheme.Opens)
      (hB : U.ι ''ᵁ B = W') (m : M.val.obj (op W')),
      Stacks.AlgebraicGeometry.ModuleLimits.restrictHomSection
          (((Scheme.Modules.overFunctorEquiv U).app M).inv ≫
            (Scheme.Modules.overEquiv U).functor.map φ ≫
            ((Scheme.Modules.overFunctorEquiv U).app N).hom) hW' m =
        φ.val.app (op (Over.mk (homOfLE hW'))) m by
    exact hgen hW (U.ι ⁻¹ᵁ W)
      (Stacks.AlgebraicGeometry.ModuleLimits.image_preimage_of_le hW) m
  intro W' hW' B hB m
  subst hB
  rw [Stacks.AlgebraicGeometry.ModuleLimits.restrictHomSection_eq_app _ B hW' rfl m]
  simp
  rfl

/-- The conjugate under the over-functor comparison at `V ≤ U` of the restriction
of a morphism over `U` along `V ≤ U` is the restriction, written through
`restrictHomLEComp`, of its conjugate at `U`. -/
theorem overFunctorEquiv_overMap_restrictHomLEComp
    {X : Scheme.{u}} {M N : X.Modules} {U V : X.Opens} (h : V ≤ U)
    (φ : M.over U ⟶ N.over U) :
    (((Scheme.Modules.overFunctorEquiv V).app M).inv ≫
      (Scheme.Modules.overEquiv V).functor.map
        ((SheafOfModules.overMap X.ringCatSheaf (homOfLE h)).map φ) ≫
      ((Scheme.Modules.overFunctorEquiv V).app N).hom) =
    Stacks.AlgebraicGeometry.ModuleLimits.restrictHomLEComp h
      (((Scheme.Modules.overFunctorEquiv U).app M).inv ≫
        (Scheme.Modules.overEquiv U).functor.map φ ≫
        ((Scheme.Modules.overFunctorEquiv U).app N).hom) := by
  rw [← Stacks.AlgebraicGeometry.ModuleLimits.restrictHomLE_eq_restrictHomLEComp]
  apply Stacks.AlgebraicGeometry.ModuleLimits.restrictFunctor_map_eq_of_restrictHomSection
  intro W hW m
  have e1 := overFunctorEquiv_restrictHomSection hW
    ((SheafOfModules.overMap X.ringCatSheaf (homOfLE h)).map φ) m
  have e3 := overFunctorEquiv_restrictHomSection (hW.trans h) φ m
  have e2 := Stacks.AlgebraicGeometry.ModuleLimits.restrictHomSection_restrictHomLE h
    (((Scheme.Modules.overFunctorEquiv U).app M).inv ≫
      (Scheme.Modules.overEquiv U).functor.map φ ≫
      ((Scheme.Modules.overFunctorEquiv U).app N).hom) hW m
  have e4 : ((SheafOfModules.overMap X.ringCatSheaf (homOfLE h)).map φ).val.app
        (op (Over.mk (homOfLE hW))) m =
      φ.val.app (op (Over.mk (homOfLE (hW.trans h)))) m := rfl
  exact e1.trans (e4.trans (e3.symm.trans e2.symm))


/-- Normalization of the source transport under the over-equivalence functor. -/
theorem chartComparisonSourceIsoOfSource_functor_map_hom
    {X Y : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g]
    {V' : Y.Opens} (σ' : {σ' : (↑V' : Scheme.{u}) ⟶ X // σ' ≫ g = V'.ι})
    (P : Y.Modules) :
    (Scheme.Modules.overEquiv V').functor.map
        (chartComparisonSourceIsoOfSource g σ' P).hom =
      ((Scheme.Modules.overFunctorEquiv V').app P).hom ≫
        ((Scheme.Modules.restrictFunctorIsoPullback V'.ι).app P).hom ≫
        ((Scheme.Modules.pullbackCongr σ'.2.symm).app P ≪≫
          ((Scheme.Modules.pullbackComp σ'.1 g).app P).symm ≪≫
          (Scheme.Modules.overEquiv V').counitIso.symm.app _).hom := by
  simp [chartComparisonSourceIsoOfSource, Scheme.Modules.overIso,
    CategoryTheory.Functor.fun_inv_map, CategoryTheory.Equivalence.counit,
    CategoryTheory.Functor.comp_obj]
  simp only [← Category.assoc]
  rw [show (Scheme.Modules.overEquiv V').functor.map
        ((Scheme.Modules.overEquiv V').unitIso.hom.app
          ((SheafOfModules.overFunctor Y.ringCatSheaf V').obj P)) ≫
      (Scheme.Modules.overEquiv V').counitIso.hom.app
        ((SheafOfModules.overFunctor Y.ringCatSheaf V' ⋙
          (Scheme.Modules.overEquiv V').functor).obj P) = 𝟙 _
    from (Scheme.Modules.overEquiv V').functor_unitIso_comp _]
  simp [CategoryTheory.Equivalence.counitInv]

/-- Normalization of the inverse source transport under the over-equivalence. -/
theorem chartComparisonSourceIsoOfSource_functor_map_inv
    {X Y : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g]
    {V' : Y.Opens} (σ' : {σ' : (↑V' : Scheme.{u}) ⟶ X // σ' ≫ g = V'.ι})
    (P : Y.Modules) :
    (Scheme.Modules.overEquiv V').functor.map
        (chartComparisonSourceIsoOfSource g σ' P).inv =
      ((Scheme.Modules.overFunctorEquiv V').app P ≪≫
        (Scheme.Modules.restrictFunctorIsoPullback V'.ι).app P ≪≫
        (Scheme.Modules.pullbackCongr σ'.2.symm).app P ≪≫
        ((Scheme.Modules.pullbackComp σ'.1 g).app P).symm ≪≫
        (Scheme.Modules.overEquiv V').counitIso.symm.app _).inv := by
  rw [← CategoryTheory.Functor.mapIso_inv]
  have hEq : (Scheme.Modules.overEquiv V').functor.mapIso
        (chartComparisonSourceIsoOfSource g σ' P) =
      ((Scheme.Modules.overFunctorEquiv V').app P ≪≫
        (Scheme.Modules.restrictFunctorIsoPullback V'.ι).app P ≪≫
        (Scheme.Modules.pullbackCongr σ'.2.symm).app P ≪≫
        ((Scheme.Modules.pullbackComp σ'.1 g).app P).symm ≪≫
        (Scheme.Modules.overEquiv V').counitIso.symm.app _) := by
    apply Iso.ext
    simp only [CategoryTheory.Functor.mapIso_hom, Iso.trans_hom]
    exact chartComparisonSourceIsoOfSource_functor_map_hom g σ' P
  rw [hEq]

/-- The image of a source transport under `overEquiv` is the chart description
of the comparison, with the over-equivalence and restriction isomorphisms cancelled. -/
theorem sourceTransport_functor_map
    {X Y : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g]
    {V' : Y.Opens} (σ : {σ : (↑V' : Scheme.{u}) ⟶ X // σ ≫ g = V'.ι})
    {M N : Y.Modules}
    (Θ : (Scheme.Modules.pullback g).obj M ≅ (Scheme.Modules.pullback g).obj N) :
    (Scheme.Modules.overEquiv V').functor.map
        ((chartComparisonSourceIsoOfSource g σ M).hom ≫
          (Scheme.Modules.overEquiv V').inverse.map
            ((Scheme.Modules.pullback σ.1).map Θ.hom) ≫
          (chartComparisonSourceIsoOfSource g σ N).inv) =
      ((Scheme.Modules.overFunctorEquiv V').app M).hom ≫
        ((Scheme.Modules.restrictFunctorIsoPullback V'.ι).app M).hom ≫
        ((Scheme.Modules.pullbackCongr σ.2.symm).app M).hom ≫
        ((Scheme.Modules.pullbackComp σ.1 g).inv.app M) ≫
        (Scheme.Modules.pullback σ.1).map Θ.hom ≫
        ((Scheme.Modules.pullbackComp σ.1 g).hom.app N) ≫
        ((Scheme.Modules.pullbackCongr σ.2.symm).app N).inv ≫
        ((Scheme.Modules.restrictFunctorIsoPullback V'.ι).app N).inv ≫
        ((Scheme.Modules.overFunctorEquiv V').app N).inv := by
  rw [Functor.map_comp, Functor.map_comp,
    chartComparisonSourceIsoOfSource_functor_map_hom,
    Equivalence.fun_inv_map,
    chartComparisonSourceIsoOfSource_functor_map_inv]
  dsimp only [Equivalence.counit, Equivalence.counitInv]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.app_hom,
    Iso.app_inv, Category.assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc,
    Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc, Category.comp_id, Category.id_comp]

/-- The five-morphism chart description of a pulled-back comparison is `canStep`. -/
theorem sourcePipe_mid_eq_canStep
    {X Y : Scheme.{u}} (g : X ⟶ Y) {V' : Y.Opens}
    (σ : (↑V' : Scheme.{u}) ⟶ X) (hσ : σ ≫ g = V'.ι) {M N : Y.Modules}
    (Θ : (Scheme.Modules.pullback g).obj M ⟶ (Scheme.Modules.pullback g).obj N) :
    ((Scheme.Modules.pullbackCongr hσ.symm).app M).hom ≫
        ((Scheme.Modules.pullbackComp σ g).inv.app M) ≫
        (Scheme.Modules.pullback σ).map Θ ≫
        ((Scheme.Modules.pullbackComp σ g).hom.app N) ≫
        ((Scheme.Modules.pullbackCongr hσ.symm).app N).inv =
      Stacks.AlgebraicGeometry.ModuleLimits.canStep σ g V'.ι hσ Θ := by
  simp only [Stacks.AlgebraicGeometry.ModuleLimits.canStep,
    Stacks.AlgebraicGeometry.ModuleLimits.canIso,
    CategoryTheory.Iso.trans_inv, CategoryTheory.Iso.trans_hom, Category.assoc,
    CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv,
    Stacks.AlgebraicGeometry.Scheme.Modules.pullbackCongr_symm_hom_app,
    Stacks.AlgebraicGeometry.Scheme.Modules.pullbackCongr_symm_inv_app]
  rfl

/-- Conjugating a general source transport by the over-functor comparison at
`V'` gives the restriction-to-pullback conjugate of `canStep` along `σ`. -/
theorem overFunctorEquiv_sourceTransport
    {X Y : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g]
    {V' : Y.Opens} (σ : (↑V' : Scheme.{u}) ⟶ X) (hσ : σ ≫ g = V'.ι)
    {M N : Y.Modules}
    (Θ : (Scheme.Modules.pullback g).obj M ≅ (Scheme.Modules.pullback g).obj N) :
    ((Scheme.Modules.overFunctorEquiv V').app M).inv ≫
        (Scheme.Modules.overEquiv V').functor.map
          ((chartComparisonSourceIsoOfSource g ⟨σ, hσ⟩ M).hom ≫
            (Scheme.Modules.overEquiv V').inverse.map
              ((Scheme.Modules.pullback σ).map Θ.hom) ≫
            (chartComparisonSourceIsoOfSource g ⟨σ, hσ⟩ N).inv) ≫
        ((Scheme.Modules.overFunctorEquiv V').app N).hom =
      (Stacks.AlgebraicGeometry.Scheme.Modules.restrictHomEquivPullbackHom V'.ι M N).symm
        (Stacks.AlgebraicGeometry.ModuleLimits.canStep σ g V'.ι hσ Θ.hom) := by
  rw [Stacks.AlgebraicGeometry.Scheme.Modules.restrictHomEquivPullbackHom_symm_apply,
    sourceTransport_functor_map g ⟨σ, hσ⟩ Θ,
    reassoc_of% (sourcePipe_mid_eq_canStep g σ hσ Θ.hom)]
  simp only [Category.assoc, CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv,
    CategoryTheory.Iso.inv_hom_id, CategoryTheory.Iso.inv_hom_id_assoc,
    CategoryTheory.Iso.inv_hom_id_app, CategoryTheory.Iso.inv_hom_id_app_assoc,
    CategoryTheory.Iso.hom_inv_id_app, CategoryTheory.Iso.hom_inv_id_app_assoc,
    Category.comp_id, Category.id_comp]

/-- Restricting the source transport from `g.opensRange` to `V' ≤ g.opensRange`
is the source transport on `V'` along any factorisation of `V'.ι` through `g`.
(Generic step planned by sam4, #45151; isolated here with fresh heartbeats.) -/
theorem overMap_homOfLE_sourceTransport
    {X Y : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g]
    {V' : Y.Opens} (hV'le : V' ≤ g.opensRange)
    (σ' : (↑V' : Scheme.{u}) ⟶ X) (hσ' : σ' ≫ g = V'.ι)
    {M N : Y.Modules}
    (Θ : (Scheme.Modules.pullback g).obj M ≅ (Scheme.Modules.pullback g).obj N) :
    (SheafOfModules.overMap Y.ringCatSheaf (homOfLE hV'le)).map
        ((chartComparisonSourceIsoOfSource g
            ⟨g.isoOpensRange.inv, Scheme.Hom.isoOpensRange_inv_comp g⟩ M).hom ≫
          (Scheme.Modules.overEquiv g.opensRange).inverse.map
            ((Scheme.Modules.pullback g.isoOpensRange.inv).map Θ.hom) ≫
          (chartComparisonSourceIsoOfSource g
            ⟨g.isoOpensRange.inv, Scheme.Hom.isoOpensRange_inv_comp g⟩ N).inv) =
      (chartComparisonSourceIsoOfSource g ⟨σ', hσ'⟩ M).hom ≫
        (Scheme.Modules.overEquiv V').inverse.map
          ((Scheme.Modules.pullback σ').map Θ.hom) ≫
        (chartComparisonSourceIsoOfSource g ⟨σ', hσ'⟩ N).inv := by
  have hσcomp : σ' = Y.homOfLE hV'le ≫ g.isoOpensRange.inv := by
    apply (CategoryTheory.cancel_mono g).mp
    rw [hσ', Category.assoc, Scheme.Hom.isoOpensRange_inv_comp, Y.homOfLE_ι hV'le]
  have hU := overFunctorEquiv_sourceTransport g g.isoOpensRange.inv
    (Scheme.Hom.isoOpensRange_inv_comp g) Θ
  have hV := overFunctorEquiv_sourceTransport g σ' hσ' Θ
  have hstep : Stacks.AlgebraicGeometry.ModuleLimits.canStep (Y.homOfLE hV'le)
        g.opensRange.ι V'.ι (Y.homOfLE_ι hV'le)
        (Stacks.AlgebraicGeometry.ModuleLimits.canStep g.isoOpensRange.inv g
          g.opensRange.ι (Scheme.Hom.isoOpensRange_inv_comp g) Θ.hom) =
      Stacks.AlgebraicGeometry.ModuleLimits.canStep σ' g V'.ι hσ' Θ.hom :=
    Stacks.AlgebraicGeometry.ModuleLimits.canStep_canStep (Y.homOfLE hV'le)
      g.isoOpensRange.inv g σ' g.opensRange.ι V'.ι hσcomp.symm
      (Scheme.Hom.isoOpensRange_inv_comp g) (Y.homOfLE_ι hV'le) hσ' Θ.hom
  have hrestrict : Stacks.AlgebraicGeometry.ModuleLimits.restrictHomLEComp hV'le
        ((Stacks.AlgebraicGeometry.Scheme.Modules.restrictHomEquivPullbackHom g.opensRange.ι M N).symm
          (Stacks.AlgebraicGeometry.ModuleLimits.canStep g.isoOpensRange.inv g
            g.opensRange.ι (Scheme.Hom.isoOpensRange_inv_comp g) Θ.hom)) =
      (Stacks.AlgebraicGeometry.Scheme.Modules.restrictHomEquivPullbackHom V'.ι M N).symm
        (Stacks.AlgebraicGeometry.ModuleLimits.canStep σ' g V'.ι hσ' Θ.hom) :=
    (Stacks.AlgebraicGeometry.ModuleLimits.restrictHomLEComp_restrictHomEquivPullbackHom_symm
      M N hV'le _).trans
      (congrArg ((Stacks.AlgebraicGeometry.Scheme.Modules.restrictHomEquivPullbackHom V'.ι M N).symm) hstep)
  have hover := overFunctorEquiv_overMap_restrictHomLEComp hV'le
    ((chartComparisonSourceIsoOfSource g
        ⟨g.isoOpensRange.inv, Scheme.Hom.isoOpensRange_inv_comp g⟩ M).hom ≫
      (Scheme.Modules.overEquiv g.opensRange).inverse.map
        ((Scheme.Modules.pullback g.isoOpensRange.inv).map Θ.hom) ≫
      (chartComparisonSourceIsoOfSource g
        ⟨g.isoOpensRange.inv, Scheme.Hom.isoOpensRange_inv_comp g⟩ N).inv)
  apply (Scheme.Modules.overEquiv V').functor.map_injective
  apply (CategoryTheory.cancel_epi ((Scheme.Modules.overFunctorEquiv V').app M).inv).mp
  apply (CategoryTheory.cancel_mono ((Scheme.Modules.overFunctorEquiv V').app N).hom).mp
  simp only [Category.assoc]
  exact hover.trans
    ((congrArg (Stacks.AlgebraicGeometry.ModuleLimits.restrictHomLEComp hV'le) hU).trans
      (hrestrict.trans hV.symm))

/-- Transport compatibility of the source isomorphisms under a factorisation
`φ ≫ g = g'`: if `Θ'` is the conjugate of `Θ` by pullback along `φ`, then the
over-transports of `Θ` and `Θ'` agree. -/
theorem sourceIsoOfSource_transport_eq
    {X X' Y : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g] (g' : X' ⟶ Y)
    [IsOpenImmersion g'] (φ : X' ⟶ X) (hφ : φ ≫ g = g')
    {V' : Y.Opens} (σ' : (↑V' : Scheme.{u}) ⟶ X') (hσ' : σ' ≫ g' = V'.ι)
    (M N : Y.Modules)
    (Θ : (Scheme.Modules.pullback g).obj M ≅ (Scheme.Modules.pullback g).obj N)
    (Θ' : (Scheme.Modules.pullback g').obj M ≅ (Scheme.Modules.pullback g').obj N)
    (hΘ : Θ' = (((Scheme.Modules.pullbackComp φ g).app M ≪≫
        (Scheme.Modules.pullbackCongr hφ).app M).symm) ≪≫
      (Scheme.Modules.pullback φ).mapIso Θ ≪≫
      ((Scheme.Modules.pullbackComp φ g).app N ≪≫
        (Scheme.Modules.pullbackCongr hφ).app N)) :
    (chartComparisonSourceIsoOfSource g
        ⟨σ' ≫ φ, by rw [Category.assoc, hφ]; exact hσ'⟩ M).hom ≫
        (Scheme.Modules.overEquiv V').inverse.map
          ((Scheme.Modules.pullback (σ' ≫ φ)).map Θ.hom) ≫
      (chartComparisonSourceIsoOfSource g
        ⟨σ' ≫ φ, by rw [Category.assoc, hφ]; exact hσ'⟩ N).inv =
    (chartComparisonSourceIsoOfSource g' ⟨σ', hσ'⟩ M).hom ≫
        (Scheme.Modules.overEquiv V').inverse.map
          ((Scheme.Modules.pullback σ').map Θ'.hom) ≫
      (chartComparisonSourceIsoOfSource g' ⟨σ', hσ'⟩ N).inv := by
  subst hφ
  have hassoc : ∀ P : Y.Modules,
      (Scheme.Modules.pullbackComp σ' (φ ≫ g)).inv.app P ≫
          (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackComp φ g).inv.app P) ≫
          (Scheme.Modules.pullbackComp σ' φ).hom.app ((Scheme.Modules.pullback g).obj P) ≫
          (Scheme.Modules.pullbackComp (σ' ≫ φ) g).hom.app P =
        CategoryTheory.eqToHom (show (Scheme.Modules.pullback (σ' ≫ (φ ≫ g))).obj P =
          (Scheme.Modules.pullback ((σ' ≫ φ) ≫ g)).obj P from by
          rw [Category.assoc]) := by
    intro P
    have h := congrArg (fun η => η.app P)
      (Scheme.Modules.pseudofunctor_associativity σ' φ g)
    simpa using h
  have hpre0 : ∀ P : Y.Modules,
      (Scheme.Modules.pullbackComp (σ' ≫ φ) g).inv.app P =
        CategoryTheory.eqToHom (show (Scheme.Modules.pullback ((σ' ≫ φ) ≫ g)).obj P =
          (Scheme.Modules.pullback (σ' ≫ (φ ≫ g))).obj P from by
          rw [Category.assoc]) ≫
        (Scheme.Modules.pullbackComp σ' (φ ≫ g)).inv.app P ≫
        (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackComp φ g).inv.app P) ≫
        (Scheme.Modules.pullbackComp σ' φ).hom.app ((Scheme.Modules.pullback g).obj P) := by
    intro P
    rw [← CategoryTheory.cancel_mono
      ((Scheme.Modules.pullbackComp (σ' ≫ φ) g).hom.app P)]
    simp only [Category.assoc, CategoryTheory.Iso.inv_hom_id_app,
      CategoryTheory.Category.comp_id]
    rw [hassoc P]
    simp only [CategoryTheory.eqToHom_trans]
    exact (CategoryTheory.eqToHom_refl _ _).symm
  have hsuf0 : ∀ P : Y.Modules,
      (Scheme.Modules.pullbackComp (σ' ≫ φ) g).hom.app P =
        (Scheme.Modules.pullbackComp σ' φ).inv.app ((Scheme.Modules.pullback g).obj P) ≫
        (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullbackComp φ g).hom.app P) ≫
        (Scheme.Modules.pullbackComp σ' (φ ≫ g)).hom.app P ≫
        CategoryTheory.eqToHom (show (Scheme.Modules.pullback (σ' ≫ (φ ≫ g))).obj P =
          (Scheme.Modules.pullback ((σ' ≫ φ) ≫ g)).obj P from by
          rw [Category.assoc]) := by
    intro P
    rw [← CategoryTheory.cancel_epi
      ((Scheme.Modules.pullbackComp (σ' ≫ φ) g).inv.app P), hpre0 P]
    simp only [Category.assoc, CategoryTheory.Iso.hom_inv_id_app_assoc,
      CategoryTheory.Iso.inv_hom_id_app_assoc, CategoryTheory.Iso.inv_hom_id_app,
      CategoryTheory.Category.id_comp,
      CategoryTheory.Category.comp_id, ← CategoryTheory.Functor.map_comp_assoc,
      CategoryTheory.Functor.map_id]
    rw [hassoc P]
  have hmid : (Scheme.Modules.pullback σ').map ((Scheme.Modules.pullback φ).map Θ.hom) =
      (Scheme.Modules.pullbackComp σ' φ).hom.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullback (σ' ≫ φ)).map Θ.hom ≫
      (Scheme.Modules.pullbackComp σ' φ).inv.app ((Scheme.Modules.pullback g).obj N) := by
    rw [← CategoryTheory.Functor.comp_map,
      ← CategoryTheory.cancel_mono
        ((Scheme.Modules.pullbackComp σ' φ).hom.app
          ((Scheme.Modules.pullback g).obj N))]
    simp only [Category.assoc, CategoryTheory.Iso.inv_hom_id_app,
      CategoryTheory.Category.comp_id]
    exact (Scheme.Modules.pullbackComp σ' φ).hom.naturality Θ.hom
  have congr_hom_eq : ∀ {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g) (P : B.Modules),
      (Scheme.Modules.pullbackCongr h).hom.app P =
        CategoryTheory.eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj P) h) :=
    fun h P => by subst h; rfl
  have congr_inv_eq : ∀ {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g) (P : B.Modules),
      (Scheme.Modules.pullbackCongr h).inv.app P =
        CategoryTheory.eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj P) h).symm :=
    fun h P => by subst h; rfl
  have eqToHom_congrArg_refl : ∀ {A B : Scheme.{u}} (f : A ⟶ B) (P : B.Modules),
      CategoryTheory.eqToHom
        (congrArg (fun k => (Scheme.Modules.pullback k).obj P) (rfl : f = f)) = 𝟙 _ :=
    fun f P => CategoryTheory.eqToHom_refl _ _
  have eqToHom_congrArg_refl_symm : ∀ {A B : Scheme.{u}} (f : A ⟶ B) (P : B.Modules),
      CategoryTheory.eqToHom
        (congrArg (fun k => (Scheme.Modules.pullback k).obj P) (rfl : f = f)).symm = 𝟙 _ :=
    fun f P => CategoryTheory.eqToHom_refl _ _
  rw [← CategoryTheory.Functor.map_injective_iff
    (Scheme.Modules.overEquiv V').functor]
  simp only [CategoryTheory.Functor.map_comp,
    chartComparisonSourceIsoOfSource_functor_map_hom,
    chartComparisonSourceIsoOfSource_functor_map_inv,
    CategoryTheory.Equivalence.fun_inv_map,
    CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv,
    CategoryTheory.Iso.inv_hom_id_app, CategoryTheory.Iso.hom_inv_id_app,
    CategoryTheory.Iso.inv_hom_id_app_assoc, CategoryTheory.Iso.hom_inv_id_app_assoc,
    CategoryTheory.Equivalence.counitIso_inv_hom_id_app_assoc,
    CategoryTheory.Equivalence.counitIso_hom_inv_id_app_assoc,
    CategoryTheory.Equivalence.counit, CategoryTheory.Equivalence.counitInv,
    CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id,
    CategoryTheory.Iso.hom_inv_id, CategoryTheory.Iso.inv_hom_id,
    CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.trans_inv,
    CategoryTheory.Iso.symm_hom, CategoryTheory.Iso.symm_inv]
  simp only [hΘ, hmid, hpre0, hsuf0, congr_hom_eq, congr_inv_eq,
    eqToHom_congrArg_refl, eqToHom_congrArg_refl_symm,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.mapIso_hom,
    CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.trans_inv,
    CategoryTheory.Iso.symm_hom, CategoryTheory.Iso.symm_inv,
    CategoryTheory.Iso.app_hom, CategoryTheory.Iso.app_inv,
    CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_trans_assoc,
    CategoryTheory.eqToHom_map,
    CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Category.assoc]
  aesop_cat

/-- Variant of `sourceIsoOfSource_transport_eq` with the factorisation subtype
given directly, for use when the subtype term is already in the goal. -/
theorem sourceIsoOfSource_transport_eq'
    {X X' Y : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g] (g' : X' ⟶ Y)
    [IsOpenImmersion g'] (φ : X' ⟶ X) (hφ : φ ≫ g = g')
    {V' : Y.Opens} (σ' : (↑V' : Scheme.{u}) ⟶ X') (hσ' : σ' ≫ g' = V'.ι)
    (σz : {σ : (↑V' : Scheme.{u}) ⟶ X // σ ≫ g = V'.ι}) (hσz : σz.1 = σ' ≫ φ)
    (M N : Y.Modules)
    (Θ : (Scheme.Modules.pullback g).obj M ≅ (Scheme.Modules.pullback g).obj N)
    (Θ' : (Scheme.Modules.pullback g').obj M ≅ (Scheme.Modules.pullback g').obj N)
    (hΘ : Θ' = (((Scheme.Modules.pullbackComp φ g).app M ≪≫
        (Scheme.Modules.pullbackCongr hφ).app M).symm) ≪≫
      (Scheme.Modules.pullback φ).mapIso Θ ≪≫
      ((Scheme.Modules.pullbackComp φ g).app N ≪≫
        (Scheme.Modules.pullbackCongr hφ).app N)) :
    (chartComparisonSourceIsoOfSource g σz M).hom ≫
        (Scheme.Modules.overEquiv V').inverse.map
          ((Scheme.Modules.pullback σz.1).map Θ.hom) ≫
      (chartComparisonSourceIsoOfSource g σz N).inv =
    (chartComparisonSourceIsoOfSource g' ⟨σ', hσ'⟩ M).hom ≫
        (Scheme.Modules.overEquiv V').inverse.map
          ((Scheme.Modules.pullback σ').map Θ'.hom) ≫
      (chartComparisonSourceIsoOfSource g' ⟨σ', hσ'⟩ N).inv := by
  obtain ⟨σz1, hσz1⟩ := σz
  subst hσz
  exact sourceIsoOfSource_transport_eq g g' φ hφ σ' hσ' M N Θ Θ' hΘ

/-- Front-wrapper coherence for `thetaPullback_eq_common`: given `φ : X' ⟶ X`,
`v : X ⟶ Y`, `v' : X' ⟶ Y`, `r : Y ⟶ Z`, and equalities `hσ : φ ≫ v = v'`,
`a : X' ⟶ Z`, `b : X ⟶ Z` with `hr' : a = v' ≫ r`, `hr : b = v ≫ r`, and
`hba : φ ≫ b = a`, the two ways of matching `(pullback v').obj ((pullback r).obj P)`
with `(pullback φ).obj ((pullback b).obj P)` agree. -/
theorem pullbackFrontCoh
    {X' X Y Z : Scheme.{u}} (φ : X' ⟶ X) (v : X ⟶ Y) (v' : X' ⟶ Y) (r : Y ⟶ Z)
    (a : X' ⟶ Z) (b : X ⟶ Z)
    (hσ : φ ≫ v = v') (hr' : a = v' ≫ r) (hr : b = v ≫ r) (hba : φ ≫ b = a)
    (P : Z.Modules) :
    ((Scheme.Modules.pullbackCongr hr').app P ≪≫
        ((Scheme.Modules.pullbackComp v' r).app P).symm).symm ≪≫
      ((Scheme.Modules.pullbackCongr hba.symm).app P ≪≫
        ((Scheme.Modules.pullbackComp φ b).app P).symm) =
    ((Scheme.Modules.pullbackComp φ v).app ((Scheme.Modules.pullback r).obj P) ≪≫
        (Scheme.Modules.pullbackCongr hσ).app ((Scheme.Modules.pullback r).obj P)).symm ≪≫
      (Scheme.Modules.pullback φ).mapIso
        ((Scheme.Modules.pullbackCongr hr).app P ≪≫
          ((Scheme.Modules.pullbackComp v r).app P).symm).symm := by
  subst hσ hr' hr
  apply Iso.ext
  have hassoc :
      (Scheme.Modules.pullbackComp φ (v ≫ r)).inv.app P ≫
          (Scheme.Modules.pullback φ).map ((Scheme.Modules.pullbackComp v r).inv.app P) ≫
          (Scheme.Modules.pullbackComp φ v).hom.app ((Scheme.Modules.pullback r).obj P) ≫
          (Scheme.Modules.pullbackComp (φ ≫ v) r).hom.app P =
        CategoryTheory.eqToHom (show (Scheme.Modules.pullback (φ ≫ (v ≫ r))).obj P =
          (Scheme.Modules.pullback ((φ ≫ v) ≫ r)).obj P from by rw [Category.assoc]) := by
    simpa using congrArg (fun η => η.app P)
      (Scheme.Modules.pseudofunctor_associativity φ v r)
  have congr_hom_eq : ∀ {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g) (Q : B.Modules),
      (Scheme.Modules.pullbackCongr h).hom.app Q =
        CategoryTheory.eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj Q) h) :=
    fun h Q => by subst h; rfl
  have congr_inv_eq : ∀ {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g) (Q : B.Modules),
      (Scheme.Modules.pullbackCongr h).inv.app Q =
        CategoryTheory.eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj Q) h).symm :=
    fun h Q => by subst h; rfl
  rw [← cancel_mono ((Scheme.Modules.pullbackComp φ (v ≫ r)).hom.app P)]
  rw [← cancel_epi ((Scheme.Modules.pullbackComp φ v).hom.app ((Scheme.Modules.pullback r).obj P))]
  rw [← cancel_epi ((Scheme.Modules.pullback φ).map ((Scheme.Modules.pullbackComp v r).inv.app P))]
  rw [← cancel_epi ((Scheme.Modules.pullbackComp φ (v ≫ r)).inv.app P)]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.mapIso_hom, Iso.app_hom, Iso.app_inv,
    congr_hom_eq, congr_inv_eq,
    Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app,
    Iso.inv_hom_id_app_assoc, Category.comp_id, Category.id_comp,
    ← Functor.map_comp_assoc, ← Functor.map_comp, Functor.map_id,
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl]
  have hL :
      (Scheme.Modules.pullbackComp φ (v ≫ r)).inv.app P ≫
          (Scheme.Modules.pullback φ).map ((Scheme.Modules.pullbackComp v r).inv.app P) ≫
          (Scheme.Modules.pullbackComp φ v).hom.app ((Scheme.Modules.pullback r).obj P) ≫
          (Scheme.Modules.pullbackComp (φ ≫ v) r).hom.app P ≫
          CategoryTheory.eqToHom (show (Scheme.Modules.pullback ((φ ≫ v) ≫ r)).obj P =
            (Scheme.Modules.pullback (φ ≫ (v ≫ r))).obj P from by rw [Category.assoc]) =
        𝟙 _ := by
    simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl] using
      congrArg (· ≫ CategoryTheory.eqToHom (show (Scheme.Modules.pullback ((φ ≫ v) ≫ r)).obj P =
        (Scheme.Modules.pullback (φ ≫ (v ≫ r))).obj P from by rw [Category.assoc])) hassoc
  exact hL.trans (by simp [← Functor.map_comp_assoc, Category.assoc])

/-- Back-wrapper coherence for `thetaPullback_eq_common`: given `φ : X' ⟶ X`,
`v : X ⟶ Y`, `v' : X' ⟶ Y`, `a : X' ⟶ Y`, `b : X ⟶ Y` with `hσ : φ ≫ v = v'`,
`ha : a = v'`, `hb : b = v`, and `hba : φ ≫ b = a`, the two ways of matching
`(pullback φ).obj ((pullback b).obj P)` with `(pullback v').obj P` agree. -/
theorem pullbackBackCoh
    {X' X Y : Scheme.{u}} (φ : X' ⟶ X) (v : X ⟶ Y) (v' : X' ⟶ Y)
    (a : X' ⟶ Y) (b : X ⟶ Y)
    (hσ : φ ≫ v = v') (ha : a = v') (hb : b = v) (hba : φ ≫ b = a)
    (P : Y.Modules) :
    ((Scheme.Modules.pullbackCongr hba.symm).app P ≪≫
        ((Scheme.Modules.pullbackComp φ b).app P).symm).symm ≪≫
      (Scheme.Modules.pullbackCongr ha).app P =
    (Scheme.Modules.pullback φ).mapIso ((Scheme.Modules.pullbackCongr hb).app P) ≪≫
      (Scheme.Modules.pullbackComp φ v).app P ≪≫
      (Scheme.Modules.pullbackCongr hσ).app P := by
  subst hσ ha hb
  apply Iso.ext
  simp [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]


end HodgeAtoms

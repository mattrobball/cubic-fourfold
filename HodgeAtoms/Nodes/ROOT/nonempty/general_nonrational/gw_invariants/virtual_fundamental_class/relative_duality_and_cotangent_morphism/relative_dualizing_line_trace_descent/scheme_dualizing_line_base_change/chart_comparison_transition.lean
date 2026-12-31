module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.chart_comparison.api

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (PrestableFamily)

namespace HodgeAtoms

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)
local notation "Transition[" f ", " A ", " D ", " r ", " hr "]" =>
  Exists.choose (ExistsUnique.exists (local_orientation_comparison_exists f A D r hr))

/-- For any isomorphism from the pullback of the dualizing line of one prestable family to the
dualizing line of another, the induced comparisons on pairs of étale lci charts commute with the
normalized transitions of both families along étale refinements of the charts. -/
@[blueprint "dualizing_line_chart_comparison_transition"]
theorem schemeNodalDualizingLine_chartComparison_transition
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {gC : C' ⟶ C}
    (hf : PrestableFamily f) (hf' : PrestableFamily f') :
    let ω {T D : Scheme.{u}} (q : D ⟶ T) (hq : PrestableFamily q) :=
      @schemeNodalDualizingLine T T D (𝟙 T) q q (Category.comp_id q) hq
    ∀ (b : (Scheme.Modules.pullback gC).obj (ω f hf) ≅ ω f' hf')
      (A D : LCICurveChart f) (A' D' : LCICurveChart f')
      (kA : A'.W ⟶ A.W) (kD : D'.W ⟶ D.W) (hkA : kA ≫ A.e = A'.e ≫ gC)
      (hkD : kD ≫ D.e = D'.e ≫ gC)
      (r : D.W ⟶ A.W) (r' : D'.W ⟶ A'.W) [Etale r] [Etale r']
      (hr : r ≫ A.e = D.e) (hr' : r' ≫ A'.e = D'.e) (hk : r' ≫ kA = kD ≫ r),
      letI := hf
      letI := hf'
      (Scheme.Modules.pullback r').mapIso
          (schemeNodalDualizingLine_chartComparison hf hf' b A A' kA hkA) ≪≫
          Transition[f', A', D', r', hr'] =
        (Scheme.Modules.pullbackComp r' kA).app Line[A] ≪≫
          (Scheme.Modules.pullbackCongr hk).app Line[A] ≪≫
          ((Scheme.Modules.pullbackComp kD r).app Line[A]).symm ≪≫
          (Scheme.Modules.pullback kD).mapIso Transition[f, A, D, r, hr] ≪≫
          schemeNodalDualizingLine_chartComparison hf hf' b D D' kD hkD := by
  intro ω b A D A' D' kA kD hkA hkD r r' _ _ hr hr' hk
  let L := @schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf
  let L' := @schemeNodalDualizingLine S' S' C' (𝟙 S') f' f' (Category.comp_id f') hf'
  let α := @schemeNodalDualizingLine_chartIso S S C (𝟙 S) f f (Category.comp_id f) hf A
  let δ := @schemeNodalDualizingLine_chartIso S S C (𝟙 S) f f (Category.comp_id f) hf D
  let α' := @schemeNodalDualizingLine_chartIso S' S' C' (𝟙 S') f' f'
    (Category.comp_id f') hf' A'
  let δ' := @schemeNodalDualizingLine_chartIso S' S' C' (𝟙 S') f' f'
    (Category.comp_id f') hf' D'
  have h := @schemeNodalDualizingLine_chartIso_natural S S C (𝟙 S) f f
    (Category.comp_id f) hf A D r ‹Etale r› hr
  have h' := @schemeNodalDualizingLine_chartIso_natural S' S' C' (𝟙 S') f' f'
    (Category.comp_id f') hf' A' D' r' ‹Etale r'› hr'
  change (Scheme.Modules.pullback r).mapIso α ≪≫ Transition[f, A, D, r, hr] =
    (Scheme.Modules.pullbackComp r A.e).app L ≪≫
      (Scheme.Modules.pullbackCongr hr).app L ≪≫ δ at h
  change (Scheme.Modules.pullback r').mapIso α' ≪≫ Transition[f', A', D', r', hr'] =
    (Scheme.Modules.pullbackComp r' A'.e).app L' ≪≫
      (Scheme.Modules.pullbackCongr hr').app L' ≪≫ δ' at h'
  have hTransition : Transition[f, A, D, r, hr] =
      (Scheme.Modules.pullback r).mapIso α.symm ≪≫
        (Scheme.Modules.pullbackComp r A.e).app L ≪≫
        (Scheme.Modules.pullbackCongr hr).app L ≪≫ δ := by
    rw [← h, ← Iso.trans_assoc, ← Functor.mapIso_trans]
    simp
  have hTransition' : Transition[f', A', D', r', hr'] =
      (Scheme.Modules.pullback r').mapIso α'.symm ≪≫
        (Scheme.Modules.pullbackComp r' A'.e).app L' ≪≫
        (Scheme.Modules.pullbackCongr hr').app L' ≪≫ δ' := by
    rw [← h', ← Iso.trans_assoc, ← Functor.mapIso_trans]
    simp
  rw [schemeNodalDualizingLine_chartComparison_def, schemeNodalDualizingLine_chartComparison_def]
  dsimp only
  simp only [hTransition, hTransition',
    Functor.mapIso_trans, Iso.trans_assoc, Functor.mapIso_symm, α, δ, α', δ', L, L',
    Iso.self_symm_id_assoc]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom, Functor.mapIso_inv]
  -- Move the chart isomorphisms and b past the pullback comparisons by naturality.
  have n₁ {Z : D'.W.Modules} (m : _ ⟶ Z) :=
    (Scheme.Modules.pullbackComp kD r).inv.naturality_assoc α.inv m
  have n₂ {Z : D'.W.Modules} (m : _ ⟶ Z) :=
    (Scheme.Modules.pullbackCongr hk).hom.naturality_assoc α.inv m
  have n₃ {Z : D'.W.Modules} (m : _ ⟶ Z) :=
    (Scheme.Modules.pullbackComp r' kA).hom.naturality_assoc α.inv m
  have n₄ {Z : D'.W.Modules} (m : _ ⟶ Z) :=
    (Scheme.Modules.pullbackComp r' A'.e).hom.naturality_assoc b.hom m
  have n₅ {Z : D'.W.Modules} (m : _ ⟶ Z) :=
    (Scheme.Modules.pullbackCongr hr').hom.naturality_assoc b.hom m
  simp only [Functor.comp_map] at n₁ n₃ n₄
  rw [← n₁, ← n₂, ← n₃, n₄, n₅]
  simp only [← Category.assoc, cancel_mono]
  simp only [Category.assoc]
  apply (cancel_epi ((Scheme.Modules.pullback r').map
    ((Scheme.Modules.pullback kA).map α.inv))).2
  apply (cancel_mono ((Scheme.Modules.pullbackComp D'.e gC).hom.app L)).1
  simp only [L, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  -- Reduce each path to the pullback along the composite into C.
  have collapseRight :
      (Scheme.Modules.pullbackComp kD r).inv.app ((Scheme.Modules.pullback A.e).obj L) ≫
          (Scheme.Modules.pullback kD).map ((Scheme.Modules.pullbackComp r A.e).hom.app L) ≫
          (Scheme.Modules.pullback kD).map ((Scheme.Modules.pullbackCongr hr).hom.app L) ≫
          (Scheme.Modules.pullbackComp kD D.e).hom.app L =
        (Scheme.Modules.pullbackComp (kD ≫ r) A.e).hom.app L ≫
          eqToHom (by simp only [Category.assoc, hr]) := by
    rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
      Iso.inv_hom_id_app, Category.comp_id, eqToHom_trans]
  have collapseLeft :
      (Scheme.Modules.pullback r').map ((Scheme.Modules.pullbackComp A'.e gC).inv.app L) ≫
          (Scheme.Modules.pullbackComp r' A'.e).hom.app ((Scheme.Modules.pullback gC).obj L) ≫
          (Scheme.Modules.pullbackComp (r' ≫ A'.e) gC).hom.app L =
        (Scheme.Modules.pullbackComp r' (A'.e ≫ gC)).hom.app L ≫
          eqToHom (by simp only [Category.assoc]) := by
    apply (cancel_epi ((Scheme.Modules.pullbackComp r' (A'.e ≫ gC)).inv.app L)).1
    simp only [Scheme.Modules.pseudofunctor_associativity_app,
      Iso.inv_hom_id_app_assoc]
  have congrSecond {X Y Z : Scheme.{u}} (a : X ⟶ Y) {v w : Y ⟶ Z} (hv : v = w)
      (M : Z.Modules) {N : X.Modules} (m : (Scheme.Modules.pullback (a ≫ w)).obj M ⟶ N) :
      (Scheme.Modules.pullback a).map ((Scheme.Modules.pullbackCongr hv).hom.app M) ≫
          (Scheme.Modules.pullbackComp a w).hom.app M ≫ m =
        (Scheme.Modules.pullbackComp a v).hom.app M ≫ eqToHom (by rw [hv]) ≫ m := by
    subst hv
    simp [Scheme.Modules.pullbackCongr]
  have collapseRightAssoc {N : D'.W.Modules}
      (m : (Scheme.Modules.pullback (kD ≫ D.e)).obj L ⟶ N) :=
    congrArg (· ≫ m) collapseRight
  have collapseLeftAssoc {N : D'.W.Modules}
      (m : (Scheme.Modules.pullback ((r' ≫ A'.e) ≫ gC)).obj L ⟶ N) :=
    congrArg (· ≫ m) collapseLeft
  simp only [Category.assoc, L] at collapseRightAssoc collapseLeftAssoc
  rw [Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app hr' gC,
    collapseLeftAssoc, congrSecond r' hkA,
    Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc,
    collapseRightAssoc, Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc hk]
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans]

end HodgeAtoms

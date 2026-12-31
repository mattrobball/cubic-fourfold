module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.realization_section
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "D[" X "]" => schemeStack_isDeligneMumford X
local notation "Z[" X "]" => normalChartEtaleModule X
local notation "P[" f "]" => Scheme.Modules.pullback f
local notation "C[" f "]" => bigJFixed_pullback_comparison f
local notation "U[" f "," X "," Y "]" => dmModulePullback (schemeStackMap f) D[Y] D[X]

open MonoidalCategory

theorem seidelRealizationSum {Y X F V : Scheme.{0}}
    (x : F ⟶ X) (i : Fin 2 → (X ⟶ Y)) (z : Fin 2 → (F ⟶ V)) (c : V ⟶ Y)
    (h : ∀ m, x ≫ i m = z m ≫ c)
    (Ω : Y.Modules) {A : DifferentialStackModules (schemeStack Y)} (ξ : A ≅ Z[Y].obj Ω)
    (hx : ∀ m, schemeStackMap (x ≫ i m) = (schemeStackMap x).vcomp (schemeStackMap (i m)))
    (hz : ∀ m, schemeStackMap (x ≫ i m) = (schemeStackMap (z m)).vcomp (schemeStackMap c))
    (K : X.Modules) (l : ∀ m, K ⟶ P[i m].obj Ω)
    (B : DifferentialStackModules (schemeStack X)) (d : ∀ m, U[i m,X,Y].obj A ⟶ B)
    (ψ : U[x,F,X].obj B ⟶ Z[F].obj (𝟙_ F.Modules))
    (y : P[c].obj Ω ⟶ 𝟙_ V.Modules) (φ : P[x].obj K ⟶ 𝟙_ F.Modules)
    (hy : (∑ m : Fin 2, P[x].map (l m) ≫
        (Scheme.Modules.pullbackComp x (i m)).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr (h m)).hom.app Ω ≫
        (Scheme.Modules.pullbackComp (z m) c).inv.app Ω ≫
        P[z m].map y ≫ (Scheme.Modules.pullbackObjUnitIso (z m)).hom) = φ) :
    let u := U[c,V,Y].map ξ.hom ≫ C[c].inv.app Ω ≫ Z[V].map y
    let b := fun m => U[z m,F,V].map u ≫ C[z m].inv.app (𝟙_ V.Modules) ≫
      Z[F].map (Scheme.Modules.pullbackObjUnitIso (z m)).hom
    (∀ m, (dmModulePullbackCongr D[Y] D[F] (hx m)).hom.app A ≫
        (dmModulePullbackComp (schemeStackMap x) (schemeStackMap (i m)) D[F] D[X] D[Y]).inv.app A ≫
        U[x,F,X].map (d m) ≫ ψ =
      (dmModulePullbackCongr D[Y] D[F] (hz m)).hom.app A ≫
        (dmModulePullbackComp (schemeStackMap (z m)) (schemeStackMap c) D[F] D[V] D[Y]).inv.app A ≫ b m) →
    U[x,F,X].map (∑ m : Fin 2, Z[X].map (l m) ≫
        (C[i m].hom.app Ω ≫ U[i m,X,Y].map ξ.inv) ≫ d m) ≫ ψ =
      C[x].inv.app K ≫ Z[F].map φ := by
  intro u b he
  haveI := dmModulePullback_additive (schemeStackMap x) D[X] D[F]
  have : Z[F].Additive := by
    have := (SchemeEtaleZariski.nativeZariskiModuleLift_exact F).1
    have := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
      (SchemeEtaleZariski.etaleZariskiRingedToposMorphism F)).choose
    unfold normalChartEtaleModule
    infer_instance
  apply (cancel_epi (C[x].hom.app K)).mp
  rw [← Category.assoc _ (C[x].inv.app K), Iso.hom_inv_id_app, Category.id_comp, ← hy,
    Functor.map_sum, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl ?_
  intro m _
  have hn : C[x].hom.app K ≫ U[x,F,X].map (Z[X].map (l m)) =
      Z[F].map (P[x].map (l m)) ≫ C[x].hom.app _ := (C[x].hom.naturality (l m)).symm
  have hq := seidelRealizationSquare x (i m) (z m) c (h m) Ω ξ (hx m) (hz m)
    (U[x,F,X].map (d m) ≫ ψ) (b m) (he m)
  have hu : (C[c].hom.app Ω ≫ U[c,V,Y].map ξ.inv) ≫ u = Z[V].map y := by
    dsimp only [u]
    rw [Category.assoc, ← Category.assoc (U[c,V,Y].map ξ.inv), ← Functor.map_comp,
      ξ.inv_hom_id, U[c,V,Y].map_id, Category.id_comp, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  have ht : U[z m,F,V].map (Z[V].map y) ≫ C[z m].inv.app _ =
      C[z m].inv.app _ ≫ Z[F].map (P[z m].map y) := C[z m].inv.naturality y
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    ← Category.assoc, hn, Category.assoc, hq]
  dsimp only [b]
  rw [← Category.assoc (U[z m,F,V].map _) (U[z m,F,V].map u), ← Functor.map_comp, hu,
    ← Category.assoc (U[z m,F,V].map _), ht, Category.assoc (C[z m].inv.app _),
    ← Category.assoc (C[z m].hom.app _), Iso.hom_inv_id_app, Category.id_comp]
  simp only [Functor.map_comp]
end HodgeAtoms

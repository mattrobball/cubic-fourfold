module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePresheaf
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjNativeComparison

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePresheaf.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_test_module_top_sections
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open TauCeti.AlgebraicGeometry.Spaces
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The scheme chart of the small étale site of `Y` attached to a representable étale
morphism `x : h_T ⟶ Y` from a scheme: the algebraic space `T` with the morphism `x`. -/
noncomputable def nativeTestSchemeChart {Y : StackInGroupoids.{u}} {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x) :
    AlgebraicSpaceEtaleObject Y.toSchPseudofunctor where
  V := AlgSpace.ofScheme.obj T
  v := x
  isEtale := hx

/-- The presieve on an étale chart `U` of `Y` of all morphisms from scheme charts of `Y`. -/
def nativeTestChartPresieve {Y : StackInGroupoids.{u}}
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
    Presieve U :=
  fun {_W} _ => ∃ (T : Scheme.{u}) (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x), _W = nativeTestSchemeChart x hx

/-- A morphism lies in the scheme-chart presieve exactly when its source is a scheme
chart. -/
theorem nativeTestChartPresieve_iff {Y : StackInGroupoids.{u}}
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    {W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (g : W ⟶ U) :
    nativeTestChartPresieve U g ↔ ∃ (T : Scheme.{u})
      (x : StackInGroupoids.Hom (schemeStack T) Y)
      (hx : IsRepresentableWith (HoldsViaSome @Etale) x),
      W = nativeTestSchemeChart x hx :=
  Iff.rfl

/-- On a scheme chart, evaluation of a compatible family at the identity point, compared
with the chart restriction of `L` by the native chart isomorphism, is additive,
scalar-linear along the structure sheafification map, bijective, and natural in the chart. -/
@[blueprint "native_test_module_chart_eval"]
theorem nativeTestModule_chartEval
    {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    {r : ℕ} (hL : EtaleModuleHasRank L r) :
    let obj := fun x : Y.toSchPseudofunctor.CoGrothendieck =>
      projectiveBundleTestModule hY L hL (projectiveBundlePoint x)
    let tr : ∀ {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x),
        (FiniteLocallyFreeSheaf.pullback a.base).obj (obj x) ≅ obj x' :=
      fun {_ _} a => stackProjNativeComparison Y hY L hL a
    ∀ (hi : ∀ x, tr (𝟙 x) = (FiniteLocallyFreeSheaf.pullbackId x.base).app (obj x))
      (hc : ∀ {x'' x' x : Y.toSchPseudofunctor.CoGrothendieck}
        (a : x'' ⟶ x') (b : x' ⟶ x), tr (a ≫ b) =
          ((FiniteLocallyFreeSheaf.pullbackComp a.base b.base).symm.app (obj x) ≪≫
            (FiniteLocallyFreeSheaf.pullback a.base).mapIso (tr b)) ≪≫ tr a),
    let E := stackFiniteLocallyFree_ofTrans (Z := Y) obj tr hi hc
    let J := etaleTopology Y.toSchPseudofunctor
    let R₀ := structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat.{u + 1}
    let R := structureSheaf Y.toSchPseudofunctor
    let α : R₀ ⟶ R.obj := CategoryTheory.toSheafify J R₀
    ∃ e : ∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y)
        (hx : IsRepresentableWith (HoldsViaSome @Etale) x),
        (stackFiniteLocallyFree_etalePresheaf E.carrier).obj (op (nativeTestSchemeChart x hx)) →
          L.val.obj (op (nativeTestSchemeChart x hx)),
      (∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y)
        (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
        (s t : (stackFiniteLocallyFree_etalePresheaf E.carrier).obj
          (op (nativeTestSchemeChart x hx))),
        e x hx (s + t) = e x hx s + e x hx t) ∧
      (∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y)
        (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
        (ρ : R₀.obj (op (nativeTestSchemeChart x hx)))
        (s : (stackFiniteLocallyFree_etalePresheaf E.carrier).obj
          (op (nativeTestSchemeChart x hx))),
        e x hx (ρ • s) = ((α.app (op (nativeTestSchemeChart x hx))).hom ρ) • e x hx s) ∧
      (∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y)
        (hx : IsRepresentableWith (HoldsViaSome @Etale) x),
        Function.Bijective (e x hx)) ∧
      (∀ {T' T : Scheme.{u}} (x' : StackInGroupoids.Hom (schemeStack T') Y)
        (hx' : IsRepresentableWith (HoldsViaSome @Etale) x')
        (x : StackInGroupoids.Hom (schemeStack T) Y)
        (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
        (f : nativeTestSchemeChart x' hx' ⟶ nativeTestSchemeChart x hx)
        (s : (stackFiniteLocallyFree_etalePresheaf E.carrier).obj
          (op (nativeTestSchemeChart x hx))),
        e x' hx' ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op s) =
          L.val.map f.op (e x hx s)) := by
  intro obj tr hi hc E J R₀ R α
  let P := stackFiniteLocallyFree_etalePresheaf E.carrier
  refine (stackFiniteLocallyFree_etalePresheaf_initial (Z := Y) obj tr hi hc).elim
    fun ev hev => ?_
  refine (nativeTestModule_topSections hY L hL).elim fun b hb => ?_
  refine (etaleTestPullback_initialSections hY L).elim fun e he => ?_
  let ψ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (j : U.V.obj.Elements) (i : IsInitial j) : P.obj (op U) ≃+ L.val.obj (op U) :=
    ((ev U j i).trans (b (etaleElemToCoGroth U j))).trans (e U j i).symm
  have hψ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (j : U.V.obj.Elements) (i : IsInitial j) (s : P.obj (op U)) :
      e U j i (ψ U j i s) = b (etaleElemToCoGroth U j) (ev U j i s) :=
    (e U j i).apply_symm_apply _
  have hsc (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (j : U.V.obj.Elements) (i : IsInitial j) (ρ : R₀.obj (op U)) (s : P.obj (op U)) :
      ψ U j i (ρ • s) = (α.app (op U)).hom ρ • ψ U j i s := by
    apply (e U j i).injective
    refine (hψ U j i _).trans (Eq.trans ?_ (he.1 U j i ρ (ψ U j i s)).symm)
    rw [hev.1 U j i ρ s, hψ U j i s]
    exact hb.1 (etaleElemToCoGroth U j) (etaleGlobalEval U j ρ) (ev U j i s)
  have hnat {W U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (f : W ⟶ U)
      (k : W.V.obj.Elements) (l : IsInitial k) (j : U.V.obj.Elements) (i : IsInitial j)
      (s : P.obj (op U)) :
      ψ W k l (P.map f.op s) = L.val.map f.op (ψ U j i s) := by
    let a := etaleSiteHomToCoGroth f k ≫
      etaleElemHomToCoGroth U (i.to ((NatTrans.mapElements f.φ.hom).obj k))
    have ha : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base
          (obj (etaleElemToCoGroth U j))).symm ≫ (tr a).hom.hom =
        (projectiveBundleNativeComparison hY L hL a).hom := by
      dsimp only [tr, obj]
      rw [stackProjNativeComparison_hom_hom, ← Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp]
    refine (hb.2 (etaleSiteHomToCoGroth f k ≫
      etaleElemHomToCoGroth U (i.to ((NatTrans.mapElements f.φ.hom).obj k)))).elim fun t ht => ?_
    apply (e W k l).injective
    refine (hψ W k l _).trans (Eq.trans ?_ (he.2 f k l j i (ψ U j i s) t).symm)
    have h := hev.2 f k l j i s
    dsimp only at h
    erw [h, ha, hψ U j i s]
    exact ht (ev U j i s)
  let φ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y)
      (hx : IsRepresentableWith (HoldsViaSome @Etale) x) :=
    ψ (nativeTestSchemeChart x hx) (CategoryTheory.Functor.Elements.initialYonedaObj T)
      (CategoryTheory.Functor.Elements.isInitialYonedaObj T)
  refine ⟨fun x hx => φ x hx, fun x hx s t => (φ x hx).map_add s t, ?_,
    fun x hx => (φ x hx).bijective, ?_⟩
  · intro T x hx ρ s
    exact hsc (nativeTestSchemeChart x hx) _ (CategoryTheory.Functor.Elements.isInitialYonedaObj T) ρ s
  intro T' T x' hx' x hx f s
  exact hnat f _ (CategoryTheory.Functor.Elements.isInitialYonedaObj T') _
    (CategoryTheory.Functor.Elements.isInitialYonedaObj T) s

end HodgeAtoms.Stack

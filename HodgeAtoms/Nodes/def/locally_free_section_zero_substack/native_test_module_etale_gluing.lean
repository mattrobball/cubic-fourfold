module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_test_module_chart_eval
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_test_module_chart_cover
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.CategoryTheory.Sites.SheafOfTypes

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open TauCeti.AlgebraicGeometry.Spaces
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Gluing along scheme charts: given additive, scalar-linear chart maps natural for
morphisms between scheme charts, every compatible section of the assembled Cartesian
module over an étale chart `U` comes from a unique section of `L` over `U` restricting to
the chart maps on every scheme chart over `U`. -/
@[blueprint "native_test_module_etale_gluing"]
theorem nativeTestModule_etaleGluing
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
    ∀ (e : ∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y)
        (hx : IsRepresentableWith (HoldsViaSome @Etale) x),
        (stackFiniteLocallyFree_etalePresheaf E.carrier).obj (op (nativeTestSchemeChart x hx)) →
          L.val.obj (op (nativeTestSchemeChart x hx)))
      (_he_add : ∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y)
        (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
        (s t : (stackFiniteLocallyFree_etalePresheaf E.carrier).obj
          (op (nativeTestSchemeChart x hx))),
        e x hx (s + t) = e x hx s + e x hx t)
      (_he_smul : ∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y)
        (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
        (ρ : R₀.obj (op (nativeTestSchemeChart x hx)))
        (s : (stackFiniteLocallyFree_etalePresheaf E.carrier).obj
          (op (nativeTestSchemeChart x hx))),
        e x hx (ρ • s) = ((α.app (op (nativeTestSchemeChart x hx))).hom ρ) • e x hx s)
      (_he_nat : ∀ {T' T : Scheme.{u}} (x' : StackInGroupoids.Hom (schemeStack T') Y)
        (hx' : IsRepresentableWith (HoldsViaSome @Etale) x')
        (x : StackInGroupoids.Hom (schemeStack T) Y)
        (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
        (f : nativeTestSchemeChart x' hx' ⟶ nativeTestSchemeChart x hx)
        (s : (stackFiniteLocallyFree_etalePresheaf E.carrier).obj
          (op (nativeTestSchemeChart x hx))),
        e x' hx' ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op s) =
          L.val.map f.op (e x hx s))
      (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (s : (stackFiniteLocallyFree_etalePresheaf E.carrier).obj (op U)),
    ∃! ℓ : L.val.obj (op U), ∀ {T : Scheme.{u}}
      (x : StackInGroupoids.Hom (schemeStack T) Y)
      (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
      (f : nativeTestSchemeChart x hx ⟶ U),
      L.val.map f.op ℓ =
        e x hx ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op s) := by
  intro obj tr hi hc E J R₀ R α e _he_add _he_smul he_nat U s
  -- The type-valued presheaf of sections of `L`.
  let Pt : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ ⥤ Type (u + 1) :=
    L.val.presheaf ⋙ forget AddCommGrpCat.{u + 1}
  have hsheafPt : Presheaf.IsSheaf J Pt :=
    Presheaf.isSheaf_comp_of_isSheaf J _ _ L.isSheaf
  have hsheafPtT : Presieve.IsSheaf J Pt :=
    (isSheaf_iff_isSheaf_of_type J Pt).mp hsheafPt
  -- Index type of all scheme-chart arrows into `U`.
  let I : Type (u + 1) := @Sigma Scheme.{u} (fun T =>
    @Sigma (StackInGroupoids.Hom (schemeStack T) Y) (fun x =>
    @PSigma (IsRepresentableWith (HoldsViaSome @Etale) x) (fun hx =>
      (nativeTestSchemeChart x hx ⟶ U))))
  let X : I → AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    fun i => nativeTestSchemeChart i.2.1 i.2.2.1
  let fAr : ∀ i, X i ⟶ U := fun i => i.2.2.2
  let sec : ∀ i, L.val.obj (op (X i)) := fun i =>
    e i.2.1 i.2.2.1
      ((stackFiniteLocallyFree_etalePresheaf E.carrier).map i.2.2.2.op s)
  let xfun : ∀ i, PUnit.{u + 2} ⟶ Pt.obj (op (X i)) :=
    fun i => ConcreteCategory.ofHom ⟨fun _ : PUnit.{u + 2} => sec i⟩
  -- Compatibility of the chart sections: check after restriction to any scheme chart
  -- of the common source, where naturality of `e` applies; then use separatedness.
  have hcompat : ∀ ⦃W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor⦄ ⦃i j : I⦄
      (a : W ⟶ X i) (b : W ⟶ X j), a ≫ fAr i = b ≫ fAr j →
      xfun i ≫ Pt.map a.op = xfun j ≫ Pt.map b.op := by
    intro W i j a b hab
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    show Pt.map a.op (sec i) = Pt.map b.op (sec j)
    have hsep := (hsheafPtT.isSheafFor (nativeTestChartPresieve W)
      (nativeTestModule_chartCover W)).isSeparatedFor
    apply hsep.ext
    intro Z w hw
    rw [nativeTestChartPresieve_iff] at hw
    obtain ⟨T', xW, hxW, rfl⟩ := hw
    change L.val.map w.op (L.val.map a.op (sec i)) =
      L.val.map w.op (L.val.map b.op (sec j))
    have step_i : L.val.map w.op (L.val.map a.op (sec i)) =
        e xW hxW ((stackFiniteLocallyFree_etalePresheaf E.carrier).map
          (w ≫ a ≫ fAr i).op s) := by
      have h1 : L.val.map w.op (L.val.map a.op (sec i)) =
          L.val.map (w ≫ a).op (sec i) := by
        rw [op_comp, PresheafOfModules.map_comp_apply]
      have h2 := he_nat xW hxW i.2.1 i.2.2.1 (w ≫ a)
        ((stackFiniteLocallyFree_etalePresheaf E.carrier).map (fAr i).op s)
      have h3 : (stackFiniteLocallyFree_etalePresheaf E.carrier).map (w ≫ a).op
            ((stackFiniteLocallyFree_etalePresheaf E.carrier).map (fAr i).op s) =
          (stackFiniteLocallyFree_etalePresheaf E.carrier).map
            (w ≫ a ≫ fAr i).op s := by
        simp only [op_comp, PresheafOfModules.map_comp_apply]
        exact PresheafOfModules.map_comp_apply _ _ _ _
      rw [h1]
      show L.val.map (w ≫ a).op
          (e i.2.1 i.2.2.1 ((stackFiniteLocallyFree_etalePresheaf E.carrier).map
            (fAr i).op s)) = _
      rw [← h2, h3]
    have step_j : L.val.map w.op (L.val.map b.op (sec j)) =
        e xW hxW ((stackFiniteLocallyFree_etalePresheaf E.carrier).map
          (w ≫ b ≫ fAr j).op s) := by
      have h1 : L.val.map w.op (L.val.map b.op (sec j)) =
          L.val.map (w ≫ b).op (sec j) := by
        rw [op_comp, PresheafOfModules.map_comp_apply]
      have h2 := he_nat xW hxW j.2.1 j.2.2.1 (w ≫ b)
        ((stackFiniteLocallyFree_etalePresheaf E.carrier).map (fAr j).op s)
      have h3 : (stackFiniteLocallyFree_etalePresheaf E.carrier).map (w ≫ b).op
            ((stackFiniteLocallyFree_etalePresheaf E.carrier).map (fAr j).op s) =
          (stackFiniteLocallyFree_etalePresheaf E.carrier).map
            (w ≫ b ≫ fAr j).op s := by
        simp only [op_comp, PresheafOfModules.map_comp_apply]
        exact PresheafOfModules.map_comp_apply _ _ _ _
      rw [h1]
      show L.val.map (w ≫ b).op
          (e j.2.1 j.2.2.1 ((stackFiniteLocallyFree_etalePresheaf E.carrier).map
            (fAr j).op s)) = _
      rw [← h2, h3]
    rw [step_i, step_j]
    have hcomp : w ≫ a ≫ fAr i = w ≫ b ≫ fAr j := by
      simp only [hab]
    rw [hcomp]
  -- The sieve of all chart arrows is covering, by the chart-cover lemma.
  have hcover : Sieve.ofArrows X fAr ∈ J U := by
    refine J.superset_covering ?_ (nativeTestModule_chartCover U)
    intro W g hg
    rw [Sieve.generate_apply] at hg
    obtain ⟨Z, h, g', hg', rfl⟩ := hg
    rw [nativeTestChartPresieve_iff] at hg'
    obtain ⟨T, x, hx, rfl⟩ := hg'
    rw [Sieve.generate_apply]
    exact ⟨nativeTestSchemeChart x hx, h, g',
      Presieve.ofArrows.mk (⟨T, x, hx, g'⟩ : I), rfl⟩
  obtain ⟨g, hg, hguniq⟩ :=
    hsheafPt.existsUnique_amalgamation_ofArrows fAr hcover xfun hcompat
  refine ⟨(ConcreteCategory.hom g) PUnit.unit, ?_, ?_⟩
  · intro T x hx f
    have hgi := ConcreteCategory.congr_hom (hg ⟨T, x, hx, f⟩) ⟨⟩
    exact hgi
  · intro ℓ' hℓ'
    have key : ∀ i, ConcreteCategory.ofHom ⟨fun _ : PUnit.{u + 2} => ℓ'⟩ ≫
        Pt.map (fAr i).op = xfun i := by
      intro i
      apply ConcreteCategory.hom_ext
      rintro ⟨⟩
      show Pt.map (fAr i).op ℓ' = sec i
      change L.val.map (fAr i).op ℓ' =
        e i.2.1 i.2.2.1 ((stackFiniteLocallyFree_etalePresheaf E.carrier).map
          i.2.2.2.op s)
      exact hℓ' i.2.1 i.2.2.1 i.2.2.2
    have huniq := hguniq (ConcreteCategory.ofHom ⟨fun _ : PUnit.{u + 2} => ℓ'⟩) key
    exact ConcreteCategory.congr_hom huniq ⟨⟩

end HodgeAtoms.Stack

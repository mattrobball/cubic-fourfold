module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePresheaf
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_test_module_chart_eval
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_test_module_chart_cover
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale.api
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.CategoryTheory.Sites.SheafOfTypes

public noncomputable section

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
theorem etaleGluing_of_chartEval
    {Y : StackInGroupoids.{u}}
    (E : StackFiniteLocallyFreeModule Y)
    (L : SheafOfModules.{u+1} (structureSheaf Y.toSchPseudofunctor)) :
    let J := etaleTopology Y.toSchPseudofunctor
    let R₀ := structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat.{u+1}
    let Rsh := structureSheaf Y.toSchPseudofunctor
    let α : R₀ ⟶ Rsh.obj := CategoryTheory.toSheafify J R₀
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
  intro J R₀ Rsh α e _he_add _he_smul he_nat U s
  let Pt : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ ⥤ Type (u+1) :=
    L.val.presheaf ⋙ forget AddCommGrpCat.{u+1}
  have hsheafPt : Presheaf.IsSheaf J Pt :=
    Presheaf.isSheaf_comp_of_isSheaf J _ _ L.isSheaf
  have hsheafPtT : Presieve.IsSheaf J Pt :=
    (isSheaf_iff_isSheaf_of_type J Pt).mp hsheafPt
  let I : Type (u+1) := @Sigma Scheme.{u} (fun T =>
    @Sigma (StackInGroupoids.Hom (schemeStack T) Y) (fun x =>
    @PSigma (IsRepresentableWith (HoldsViaSome @Etale) x) (fun hx =>
      (nativeTestSchemeChart x hx ⟶ U))))
  let X : I → AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    fun i => nativeTestSchemeChart i.2.1 i.2.2.1
  let fAr : ∀ i, X i ⟶ U := fun i => i.2.2.2
  let sec : ∀ i, L.val.obj (op (X i)) := fun i =>
    e i.2.1 i.2.2.1
      ((stackFiniteLocallyFree_etalePresheaf E.carrier).map i.2.2.2.op s)
  let xfun : ∀ i, PUnit.{u+2} ⟶ Pt.obj (op (X i)) :=
    fun i => ConcreteCategory.ofHom ⟨fun _ : PUnit.{u+2} => sec i⟩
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
    have key : ∀ i, ConcreteCategory.ofHom ⟨fun _ : PUnit.{u+2} => ℓ'⟩ ≫
        Pt.map (fAr i).op = xfun i := by
      intro i
      apply ConcreteCategory.hom_ext
      rintro ⟨⟩
      show Pt.map (fAr i).op ℓ' = sec i
      change L.val.map (fAr i).op ℓ' =
        e i.2.1 i.2.2.1 ((stackFiniteLocallyFree_etalePresheaf E.carrier).map
          i.2.2.2.op s)
      exact hℓ' i.2.1 i.2.2.1 i.2.2.2
    have huniq := hguniq (ConcreteCategory.ofHom ⟨fun _ : PUnit.{u+2} => ℓ'⟩) key
    exact ConcreteCategory.congr_hom huniq ⟨⟩

/-- The compatible sections of a Cartesian finite locally free module agree locally with a
small étale module with additive, scalar-linear, bijective and natural chart maps. -/
theorem etaleIso_of_chartEval
    {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (E : StackFiniteLocallyFreeModule Y)
    (L : SheafOfModules.{u+1} (structureSheaf Y.toSchPseudofunctor)) :
    let J := etaleTopology Y.toSchPseudofunctor
    let R₀ := structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat.{u+1}
    let Rsh := structureSheaf Y.toSchPseudofunctor
    let α : R₀ ⟶ Rsh.obj := CategoryTheory.toSheafify J R₀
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
      (_he_bij : ∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y)
        (hx : IsRepresentableWith (HoldsViaSome @Etale) x),
        Function.Bijective (e x hx))
      (_he_nat : ∀ {T' T : Scheme.{u}} (x' : StackInGroupoids.Hom (schemeStack T') Y)
        (hx' : IsRepresentableWith (HoldsViaSome @Etale) x')
        (x : StackInGroupoids.Hom (schemeStack T) Y)
        (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
        (f : nativeTestSchemeChart x' hx' ⟶ nativeTestSchemeChart x hx)
        (s : (stackFiniteLocallyFree_etalePresheaf E.carrier).obj
          (op (nativeTestSchemeChart x hx))),
        e x' hx' ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op s) =
          L.val.map f.op (e x hx s)),
    Nonempty (stackFiniteLocallyFree_toEtale E ≅ L) := by
  intro J R₀ Rsh α e he_add he_smul he_bij he_nat
  let P := stackFiniteLocallyFree_etalePresheaf E.carrier
  have hglue : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (s : P.obj (op U)),
      ∃! ℓ : L.val.obj (op U), ∀ {T : Scheme.{u}}
        (x : StackInGroupoids.Hom (schemeStack T) Y)
        (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
        (f : nativeTestSchemeChart x hx ⟶ U),
        L.val.map f.op ℓ =
          e x hx ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op s) :=
    fun U s => etaleGluing_of_chartEval E L e he_add he_smul he_nat U s
  let cApp : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor),
      P.obj (op U) → L.val.obj (op U) :=
    fun U s => Classical.choose (hglue U s)
  have cApp_spec : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (s : P.obj (op U)) {T : Scheme.{u}}
      (x : StackInGroupoids.Hom (schemeStack T) Y)
      (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
      (f : nativeTestSchemeChart x hx ⟶ U),
      L.val.map f.op (cApp U s) =
        e x hx ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op s) :=
    fun U s => (Classical.choose_spec (hglue U s)).1
  have cApp_unique : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (s : P.obj (op U))
      (ℓ : L.val.obj (op U)),
      (∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y)
        (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
        (f : nativeTestSchemeChart x hx ⟶ U),
        L.val.map f.op ℓ =
          e x hx ((stackFiniteLocallyFree_etalePresheaf E.carrier).map f.op s)) →
      ℓ = cApp U s :=
    fun U s ℓ hℓ => (Classical.choose_spec (hglue U s)).2 ℓ hℓ
  have cApp_nat : ∀ {W U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (g : W ⟶ U)
      (s : P.obj (op U)),
      cApp W (P.map g.op s) = L.val.map g.op (cApp U s) := by
    intro W U g s
    refine (cApp_unique W (P.map g.op s) (L.val.map g.op (cApp U s)) ?_).symm
    intro T x hx f
    have eL : L.val.map f.op (L.val.map g.op (cApp U s)) =
        L.val.map (f ≫ g).op (cApp U s) := by
      rw [op_comp, PresheafOfModules.map_comp_apply]
    have eP : P.map f.op (P.map g.op s) = P.map (f ≫ g).op s := by
      rw [op_comp, PresheafOfModules.map_comp_apply]
    rw [eL, cApp_spec, eP]
  have cApp_add : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (s t : P.obj (op U)),
      cApp U (s + t) = cApp U s + cApp U t := by
    intro U s t
    refine (cApp_unique U (s + t) (cApp U s + cApp U t) ?_).symm
    intro T x hx f
    have step1 : L.val.map f.op (cApp U s + cApp U t) =
        L.val.map f.op (cApp U s) + L.val.map f.op (cApp U t) :=
      map_add ((L.val.map f.op).hom) (cApp U s) (cApp U t)
    have step2 : L.val.map f.op (cApp U s) + L.val.map f.op (cApp U t) =
        e x hx (P.map f.op s) + e x hx (P.map f.op t) :=
      congrArg₂ (· + ·) (cApp_spec U s x hx f) (cApp_spec U t x hx f)
    have step3 : e x hx (P.map f.op s) + e x hx (P.map f.op t) =
        e x hx (P.map f.op s + P.map f.op t) :=
      (he_add x hx _ _).symm
    have step4 : e x hx (P.map f.op s + P.map f.op t) =
        e x hx (P.map f.op (s + t)) := by
      congr 1
      exact (map_add (P.map f.op).hom s t).symm
    exact step1.trans (step2.trans (step3.trans step4))
  have cApp_smul : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (ρ : R₀.obj (op U)) (s : P.obj (op U)),
      cApp U (ρ • s) = ((α.app (op U)).hom ρ) • cApp U s := by
    intro U ρ s
    refine (cApp_unique U (ρ • s) (((α.app (op U)).hom ρ) • cApp U s) ?_).symm
    intro T x hx f
    have hα : (α.app (op (nativeTestSchemeChart x hx))).hom ((R₀.map f.op).hom ρ)
        = ((Rsh.obj.map f.op).hom) ((α.app (op U)).hom ρ) := by
      have h := congrFun (congrArg (fun φ => φ.hom) (α.naturality f.op)) ρ
      simpa only [RingCat.hom_comp, RingHom.comp_apply] using h
    have step1 : L.val.map f.op (((α.app (op U)).hom ρ) • cApp U s) =
        ((α.app (op (nativeTestSchemeChart x hx))).hom ((R₀.map f.op).hom ρ)) •
          L.val.map f.op (cApp U s) := by
      rw [map_smul]
      show (((Rsh.obj.map f.op).hom ((α.app (op U)).hom ρ)) •
          (L.val.map f.op (cApp U s))) =
        ((α.app (op (nativeTestSchemeChart x hx))).hom ((R₀.map f.op).hom ρ)) •
          (L.val.map f.op (cApp U s))
      rw [← hα]
    have step2 : ((α.app (op (nativeTestSchemeChart x hx))).hom ((R₀.map f.op).hom ρ)) •
          L.val.map f.op (cApp U s) =
        ((α.app (op (nativeTestSchemeChart x hx))).hom ((R₀.map f.op).hom ρ)) •
          e x hx (P.map f.op s) :=
      congrArg (fun y => ((α.app (op (nativeTestSchemeChart x hx))).hom
        ((R₀.map f.op).hom ρ)) • y) (cApp_spec U s x hx f)
    have step3 : ((α.app (op (nativeTestSchemeChart x hx))).hom ((R₀.map f.op).hom ρ)) •
          e x hx (P.map f.op s) =
        e x hx (((R₀.map f.op).hom ρ) • P.map f.op s) :=
      (he_smul x hx _ _).symm
    have step4 : e x hx (((R₀.map f.op).hom ρ) • P.map f.op s) =
        e x hx (P.map f.op (ρ • s)) := by
      congr 1
      exact ((P.map f.op).hom.map_smul_of_tower (R := R₀.obj (op U)) ρ s).symm
    exact step1.trans (step2.trans (step3.trans step4))
  have cApp_chart : ∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y)
      (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
      (s : (stackFiniteLocallyFree_etalePresheaf E.carrier).obj
        (op (nativeTestSchemeChart x hx))),
      cApp (nativeTestSchemeChart x hx) s = e x hx s := by
    intro T x hx s
    refine (cApp_unique _ s (e x hx s) ?_).symm
    intro T' x' hx' f
    exact (he_nat x' hx' x hx f s).symm
  have he_zero : ∀ {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y)
      (hx : IsRepresentableWith (HoldsViaSome @Etale) x),
      e x hx 0 = 0 := by
    intro T x hx
    have h := he_add x hx (0 : P.obj (op (nativeTestSchemeChart x hx))) 0
    rw [add_zero] at h
    exact add_eq_left.mp h.symm
  have cApp_zero : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor), cApp U 0 = 0 := by
    intro U
    refine (cApp_unique U 0 0 ?_).symm
    intro T x hx f
    rw [map_zero, map_zero]
    exact (he_zero x hx).symm
  let c : stackFiniteLocallyFree_etalePresheaf E.carrier ⟶
      (PresheafOfModules.restrictScalars α).obj L.val :=
    PresheafOfModules.homMk
      { app := fun U => AddCommGrpCat.ofHom
          { toFun := cApp U.unop
            map_zero' := cApp_zero U.unop
            map_add' := fun s t => cApp_add U.unop s t }
        naturality := by
          intro U W f
          apply AddCommGrpCat.hom_ext
          ext s
          exact cApp_nat f.unop s }
      (fun U ρ s => cApp_smul U.unop ρ s)
  have hc : ∃ c' : stackFiniteLocallyFree_etalePresheaf E.carrier ⟶
      (PresheafOfModules.restrictScalars α).obj L.val,
      Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf R₀).map c') ∧
        Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R₀).map c') :=
    ⟨c, ?_, ?_⟩
  exact stackFiniteLocallyFree_toEtale_of_localIso E L hc
  · constructor
    intro U a b hab
    have hab' : cApp U.unop a = cApp U.unop b := by
      change (c.app U) a = (c.app U) b at hab
      exact hab
    refine J.superset_covering ?_ (nativeTestModule_chartCover U.unop)
    intro W f hf
    rw [Sieve.generate_apply] at hf
    obtain ⟨Z, h, g, hg, rfl⟩ := hf
    rw [nativeTestChartPresieve_iff] at hg
    obtain ⟨T, x, hx, rfl⟩ := hg
    rw [Presheaf.equalizerSieve_apply]
    have eP : ∀ y : P.obj (op U.unop),
        P.map (h ≫ g).op y = P.map h.op (P.map g.op y) := by
      intro y
      rw [op_comp, PresheafOfModules.map_comp_apply]
    have hg_eq : P.map g.op a = P.map g.op b := by
      apply (he_bij x hx).1
      exact (cApp_chart x hx _).symm.trans ((cApp_nat g a).trans
        ((congrArg (L.val.map g.op) hab').trans
          ((cApp_nat g b).symm.trans (cApp_chart x hx _))))
    show P.map (h ≫ g).op a = P.map (h ≫ g).op b
    rw [eP a, eP b, hg_eq]
  · constructor
    intro U ℓ
    refine J.superset_covering ?_ (nativeTestModule_chartCover U)
    intro W f hf
    rw [Sieve.generate_apply] at hf
    obtain ⟨Z, h, g, hg, rfl⟩ := hf
    rw [nativeTestChartPresieve_iff] at hg
    obtain ⟨T, x, hx, rfl⟩ := hg
    obtain ⟨t, ht⟩ := (he_bij x hx).2 (L.val.map g.op ℓ)
    refine ⟨P.map h.op t, ?_⟩
    show cApp W (P.map h.op t) = L.val.map (h ≫ g).op ℓ
    rw [cApp_nat, cApp_chart, ht, op_comp]
    exact (PresheafOfModules.map_comp_apply L.val g.op h.op ℓ).symm

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FaithfullyFlatSections
import StacksFrontier.AlgebraicGeometry.Artin.ContractionEtaleDescent

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open AlgebraicGeometry.Scheme

namespace HodgeAtoms

universe u

/-- The map on global sections `π'^* ker(j) ⟶ O_{W'}` induced by the inclusion of the ideal sheaf
of a closed immersion `j`, for `π' : W' ⟶ U` the restriction of a morphism `π : W ⟶ U`. -/
def schemeConormalBeta {U UF W : Scheme.{u}} (j : UF ⟶ U) [IsClosedImmersion j]
    (π : W ⟶ U) (W' : W.Opens) :
    Γ((Scheme.Modules.pullback (W'.ι ≫ π)).obj j.ker.sheaf, ⊤) → Γ(W'.toScheme, ⊤) :=
  fun s =>
    ((Scheme.Modules.pullback (W'.ι ≫ π)).map j.ker.sheafι ≫
      (Scheme.Modules.pullbackObjUnitIso (W'.ι ≫ π)).hom).app ⊤ s

/-- A global function on an open `W'` is in the image of `schemeConormalBeta` exactly when it lies
in the inverse-image ideal sheaf of `ker j` along `π' : W' ⟶ U`. -/
lemma schemeConormalBeta_range {U UF W : Scheme.{u}} (j : UF ⟶ U) [IsClosedImmersion j]
    (π : W ⟶ U) (W' : W.Opens) [Flat (W'.ι ≫ π)] (b : Γ(W'.toScheme, ⊤)) :
    (∃ s : Γ((Scheme.Modules.pullback (W'.ι ≫ π)).obj j.ker.sheaf, ⊤),
      schemeConormalBeta j π W' s = b) ↔
      b ∈ (j.ker.comap (W'.ι ≫ π)).sections ⊤ := by
  constructor
  · rintro ⟨s, rfl⟩
    let θ := j.ker.pullbackSheafHom (W'.ι ≫ π)
    have hbeta : schemeConormalBeta j π W' s =
        (j.ker.comap (W'.ι ≫ π)).sheafι.app ⊤ (θ.app ⊤ s) :=
      (congrArg (fun φ => φ.app ⊤ s)
        (IdealSheafData.pullbackSheafHom_sheafι (I := j.ker) (g := W'.ι ≫ π))).symm
    rw [hbeta]
    exact (j.ker.comap (W'.ι ≫ π)).sheafι_app_mem ⊤ (θ.app ⊤ s)
  · intro hb
    let θ := j.ker.pullbackSheafHom (W'.ι ≫ π)
    have hIso : IsIso θ := inferInstance
    have hIsoApp : IsIso (θ.app ⊤) :=
      (Scheme.Modules.Hom.isIso_iff_isIso_app.mp hIso) ⊤
    let t0 : Γ((j.ker.comap (W'.ι ≫ π)).sheaf, ⊤) :=
      (j.ker.comap (W'.ι ≫ π)).sectionMk b hb
    obtain ⟨s, hs⟩ := (ConcreteCategory.bijective_of_isIso (θ.app ⊤)).2 t0
    refine ⟨s, ?_⟩
    have hbeta : schemeConormalBeta j π W' s =
        (j.ker.comap (W'.ι ≫ π)).sheafι.app ⊤ (θ.app ⊤ s) :=
      (congrArg (fun φ => φ.app ⊤ s)
        (IdealSheafData.pullbackSheafHom_sheafι (I := j.ker) (g := W'.ι ≫ π))).symm
    rw [hbeta, hs]
    exact (j.ker.comap (W'.ι ≫ π)).sheafι_app_sectionMk b hb

/-- **P1.** Let `j : U_F ⟶ U` be a closed immersion, `π : W ⟶ U` étale, `t : T ⟶ W`, and
`q : T ⟶ U_F` étale with `t ≫ π = q ≫ j`. If a global function `b` on `W` pulls back to zero on
`T`, there is an open `W'` of `W` containing the image of `t` and a section `s` of `π'^* ker(j)` over
`W'` whose image under `beta` is the restriction of `b` to `W'`. -/
theorem schemeConormal_lift {U UF W T : Scheme.{u}}
    {j : UF ⟶ U} [IsClosedImmersion j]
    {π : W ⟶ U} [Etale π]
    {t : T ⟶ W} {q : T ⟶ UF} [Etale q]
    (h : t ≫ π = q ≫ j)
    (b : Γ(W, ⊤)) (hb : t.appTop.hom b = 0) :
    ∃ (W' : W.Opens), (∀ x : T, t x ∈ W') ∧
      ∃ s : Γ((Scheme.Modules.pullback (W'.ι ≫ π)).obj j.ker.sheaf, ⊤),
        schemeConormalBeta j π W' s = W'.ι.appTop.hom b := by
  let WF := pullback π j
  let fst : WF ⟶ W := pullback.fst π j
  let snd : WF ⟶ UF := pullback.snd π j
  let r : T ⟶ WF := pullback.lift t q h
  have hr_fst : r ≫ fst = t := pullback.lift_fst t q h
  have hr_snd : r ≫ snd = q := pullback.lift_snd t q h
  have hfst_r : ∀ x : T, fst (r x) = t x := fun x => by
    have := congrArg (fun φ : T ⟶ W => φ x) hr_fst
    simpa [Scheme.Hom.comp_apply] using this
  have hEt_snd : Etale snd := inferInstance
  have hEt_r : Etale r := by
    have hq' : Etale (r ≫ snd) := by rw [hr_snd]; infer_instance
    exact Etale.of_comp (f := r) (g := snd)
  have hOpen_r : IsOpen (Set.range (⇑r)) :=
    (Stacks.AlgebraicGeometry.isOpenMap_of_etale r hEt_r).isOpen_range
  have hClosedMap_fst : IsClosedMap (⇑fst) :=
    (IsClosedImmersion.isClosedEmbedding fst).isClosedMap
  have hInj_fst : Function.Injective (⇑fst) :=
    (IsClosedImmersion.isClosedEmbedding fst).injective
  have hbad_closed : IsClosed (Set.range fst \ Set.range t) := by
    have hEq : (Set.range fst \ Set.range t) =
        fst '' (Set.range r)ᶜ := by
      ext w
      constructor
      · rintro ⟨⟨z, rfl⟩, hw⟩
        refine ⟨z, ?_, rfl⟩
        intro hz
        obtain ⟨x, hx⟩ := hz
        apply hw
        refine ⟨x, ?_⟩
        rw [← hx, hfst_r x]
      · rintro ⟨z, hz, rfl⟩
        refine ⟨⟨z, rfl⟩, ?_⟩
        rintro ⟨x, hx⟩
        apply hz
        refine ⟨x, ?_⟩
        apply hInj_fst
        rw [hfst_r x, hx]
    rw [hEq]
    exact hClosedMap_fst _ hOpen_r.isClosed_compl
  let W' : W.Opens := ⟨(Set.range fst \ Set.range t)ᶜ, hbad_closed.isOpen_compl⟩
  have hW'_mem : ∀ x : T, t x ∈ W' := by
    intro x
    change t x ∉ Set.range fst \ Set.range t
    rintro ⟨-, hx⟩
    exact hx ⟨x, rfl⟩
  have hrange : Set.range t ⊆ Set.range W'.ι := by
    rw [Scheme.Opens.range_ι]
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    exact hW'_mem x
  let t' : T ⟶ W' := IsOpenImmersion.lift W'.ι t hrange
  have ht' : t' ≫ W'.ι = t := IsOpenImmersion.lift_fac W'.ι t hrange
  have ht'_apply : ∀ x : T, W'.ι (t' x) = t x := fun x => by
    have := congrArg (fun φ : T ⟶ W => φ x) ht'
    simpa [Scheme.Hom.comp_apply] using this
  let W'_F := pullback (W'.ι ≫ π) j
  let p1 : W'_F ⟶ W' := pullback.fst (W'.ι ≫ π) j
  let p2 : W'_F ⟶ UF := pullback.snd (W'.ι ≫ π) j
  have h' : t' ≫ (W'.ι ≫ π) = q ≫ j := by
    rw [← Category.assoc, ht']
    exact h
  let r' : T ⟶ W'_F := pullback.lift t' q h'
  have hr'_fst : r' ≫ p1 = t' := pullback.lift_fst t' q h'
  have hr'_snd : r' ≫ p2 = q := pullback.lift_snd t' q h'
  have hp1_apply : ∀ x : T, p1 (r' x) = t' x := fun x => by
    have := congrArg (fun φ : T ⟶ W' => φ x) hr'_fst
    simpa [Scheme.Hom.comp_apply] using this
  have hEt_π' : Etale (W'.ι ≫ π) := inferInstance
  have hFlat_π' : Flat (W'.ι ≫ π) :=
    (Etale.iff_flat_and_formallyUnramified.mp hEt_π').1
  haveI : Flat (W'.ι ≫ π) := hFlat_π'
  have hEt_p2 : Etale p2 := inferInstance
  have hEt_r' : Etale r' := by
    have hq' : Etale (r' ≫ p2) := by rw [hr'_snd]; infer_instance
    exact Etale.of_comp (f := r') (g := p2)
  have hFlat_r' : Flat r' :=
    (Etale.iff_flat_and_formallyUnramified.mp hEt_r').1
  have hInj_p1 : Function.Injective (⇑p1) :=
    (IsClosedImmersion.isClosedEmbedding p1).injective
  have hInj_W'ι : Function.Injective (⇑W'.ι) := by
    intro a b h
    apply Subtype.ext
    have ha : W'.ι a = a.1 := rfl
    have hb : W'.ι b = b.1 := rfl
    exact ha.symm.trans (h.trans hb)
  have hSurj_r' : Surjective r' := by
    rw [surjective_iff]
    intro y
    let φ : W'_F ⟶ WF := pullback.lift (p1 ≫ W'.ι) p2 (by
      rw [Category.assoc]
      exact pullback.condition)
    have hφfst : φ ≫ fst = p1 ≫ W'.ι := pullback.lift_fst _ _ _
    have hfst_φ : fst (φ y) = (p1 y).1 := by
      have h := congrArg (fun ψ : W'_F ⟶ W => ψ y) hφfst
      have h' : fst (φ y) = W'.ι (p1 y) := by
        simpa [Scheme.Hom.comp_apply] using h
      have hι : W'.ι (p1 y) = (p1 y).1 := rfl
      exact h'.trans hι
    have hp1_not : ((p1 y).1 : W) ∉ Set.range fst \ Set.range t := (p1 y).2
    have hmem_range : φ y ∈ Set.range r := by
      by_contra hnot
      apply hp1_not
      refine ⟨⟨φ y, ?_⟩, ?_⟩
      · exact hfst_φ
      · rintro ⟨x, hx⟩
        apply hnot
        refine ⟨x, ?_⟩
        apply hInj_fst
        rw [hfst_r x, hx]
        exact hfst_φ.symm
    obtain ⟨x, hx⟩ := hmem_range
    refine ⟨x, ?_⟩
    apply hInj_p1
    calc p1 (r' x) = t' x := hp1_apply x
      _ = p1 y := by
        apply hInj_W'ι
        calc W'.ι (t' x) = t x := ht'_apply x
          _ = fst (r x) := (hfst_r x).symm
          _ = fst (φ y) := by rw [hx]
          _ = W'.ι (p1 y) := hfst_φ
  haveI : Flat r' := hFlat_r'
  haveI : Surjective r' := hSurj_r'
  have hinj_r' : Function.Injective r'.appTop.hom :=
    Stacks.AlgebraicGeometry.Scheme.Hom.appTop_injective_of_flat_of_surjective r'
  have hmem_sections : W'.ι.appTop.hom b ∈ (j.ker.comap (W'.ι ≫ π)).sections ⊤ := by
    rw [← IdealSheafData.ker_eq_comap_of_isPullback j
      (IsPullback.of_hasPullback (W'.ι ≫ π) j)]
    rw [Scheme.Hom.mem_ker_sections_iff p1]
    have hcomp : r'.appTop.hom (p1.appTop.hom (W'.ι.appTop.hom b)) = 0 := by
      have h1 : r' ≫ p1 ≫ W'.ι = t := by
        rw [← Category.assoc, hr'_fst]
        exact ht'
      have h2 : r'.appTop.hom (p1.appTop.hom (W'.ι.appTop.hom b)) =
          t.appTop.hom b := by
        rw [← h1]
        simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
      exact h2.trans hb
    have hzero : p1.appTop.hom (W'.ι.appTop.hom b) = 0 :=
      hinj_r' (by rw [hcomp, map_zero])
    have hzero' : p1.app ⊤ (W'.ι.appTop.hom b) = 0 := hzero
    exact hzero'
  refine ⟨W', hW'_mem, ?_⟩
  obtain ⟨s, hs⟩ := (schemeConormalBeta_range j π W' (W'.ι.appTop.hom b)).mpr hmem_sections
  exact ⟨s, hs⟩

end HodgeAtoms

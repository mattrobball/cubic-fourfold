module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_site_pullback_underlying_presheaf_comparison
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The comparison from the image of an open pullback to the corresponding pullback of étale
charts is an isomorphism. -/
@[blueprint "openRestriction_pullback_comparison_iso"]
theorem openRestriction_pullback_comparison_iso (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (G : U.Opens ⥤ AlgebraicSpaceEtaleObject Y)
    (e : G ⋙ ({ obj := fun V => V.V
                map := fun f => EtaleSiteHom.φ f
                map_id := fun V => rfl
                map_comp := fun f g => rfl } :
        AlgebraicSpaceEtaleObject Y ⥤ AlgSpace.{u}) ≅
      U.restrictFunctor ⋙ Over.forget U ⋙ AlgSpace.ofScheme)
    {A B C : U.Opens} (f : A ⟶ C) (g : B ⟶ C)
    [HasPullback (G.map f) (G.map g)]
    (h : G.map (pullback.fst f g) ≫ G.map f =
      G.map (pullback.snd f g) ≫ G.map g) :
    IsIso (pullback.lift (G.map (pullback.fst f g)) (G.map (pullback.snd f g)) h) := by
  classical
  let S : U.Opens ⥤ Scheme := U.restrictFunctor ⋙ Over.forget U
  have hSchemeComm :
      S.map (pullback.fst f g) ≫ S.map f =
        S.map (pullback.snd f g) ≫ S.map g := by
    simpa only [← Functor.map_comp] using
      congrArg S.map (pullback.condition :
        pullback.fst f g ≫ f = pullback.snd f g ≫ g)
  haveI : IsOpenImmersion (S.map f) := by
    change IsOpenImmersion (U.homOfLE f.le)
    infer_instance
  haveI : IsOpenImmersion (S.map (pullback.snd f g)) := by
    change IsOpenImmersion (U.homOfLE (pullback.snd f g).le)
    infer_instance
  have hSchemeRange :
      (S.map g) ⁻¹ᵁ (S.map f).opensRange =
        (S.map (pullback.snd f g)).opensRange := by
    change (U.homOfLE g.le) ⁻¹ᵁ (U.homOfLE f.le).opensRange =
      (U.homOfLE (pullback.snd f g).le).opensRange
    rw [Scheme.opensRange_homOfLE, Scheme.opensRange_homOfLE]
    have hcomp : U.homOfLE g.le ≫ C.ι = B.ι := by
      simpa using U.homOfLE_homOfLE g.le C.le
    ext x
    have hx : C.ι ((U.homOfLE g.le) x) = B.ι x :=
      congrArg (fun k => k x) hcomp
    change C.ι ((U.homOfLE g.le) x) ∈ A ↔ B.ι x ∈ pullback f g
    rw [hx]
    constructor
    · intro hxA
      have hxB : B.ι x ∈ B := by
        simpa using (show B.ι x ∈ B.ι.opensRange from ⟨x, rfl⟩)
      simpa using And.intro hxA hxB
    · intro hxP
      have hxP' : B.ι x ∈ A ∧ B.ι x ∈ B := by simpa using hxP
      exact hxP'.1
  have hSchemePullback :
      IsPullback (S.map (pullback.fst f g)) (S.map (pullback.snd f g))
        (S.map f) (S.map g) :=
    AlgebraicGeometry.IsOpenImmersion.isPullback
      (S.map (pullback.fst f g)) (S.map (pullback.snd f g))
      (S.map f) (S.map g) hSchemeComm.symm hSchemeRange
  let H : U.Opens ⥤ AlgSpace := S ⋙ AlgSpace.ofScheme
  have hHcomm :
      H.map (pullback.fst f g) ≫ H.map f =
        H.map (pullback.snd f g) ≫ H.map g := by
    simpa only [← Functor.map_comp] using
      congrArg (fun k => H.map k) (pullback.condition :
        pullback.fst f g ≫ f = pullback.snd f g ≫ g)
  let sScheme : PullbackCone (S.map f) (S.map g) :=
    PullbackCone.mk (S.map (pullback.fst f g)) (S.map (pullback.snd f g)) hSchemeComm
  have hSchemeLimit : IsLimit sScheme := hSchemePullback.isLimit
  have hPresheafLimit : IsLimit (yoneda.mapCone sScheme) :=
    isLimitOfPreserves yoneda hSchemeLimit
  let s : PullbackCone (H.map f) (H.map g) :=
    PullbackCone.mk (H.map (pullback.fst f g)) (H.map (pullback.snd f g)) hHcomm
  have hHNat {V W : U.Opens} (k : V ⟶ W) :
      AlgSpace.toPresheaf.map (H.map k) ≫
          AlgSpace.ofSchemeCompToPresheafIso.hom.app (S.obj W) =
        AlgSpace.ofSchemeCompToPresheafIso.hom.app (S.obj V) ≫ yoneda.map (S.map k) := by
    dsimp [H]
    exact AlgSpace.ofSchemeCompToPresheafIso.hom.naturality (S.map k)
  let α : cospan (H.map f) (H.map g) ⋙ AlgSpace.toPresheaf ≅
      cospan (S.map f) (S.map g) ⋙ yoneda :=
    NatIso.ofComponents
      (fun j => by
        cases j with
        | none => exact AlgSpace.ofSchemeCompToPresheafIso.app (S.obj C)
        | some val =>
          cases val with
          | left => exact AlgSpace.ofSchemeCompToPresheafIso.app (S.obj A)
          | right => exact AlgSpace.ofSchemeCompToPresheafIso.app (S.obj B))
      (by
        intro i j k
        cases k with
        | id _ => simp [Functor.map_id, Category.id_comp, Category.comp_id]
        | term x =>
          cases x with
          | left => simpa [cospan, H, S] using hHNat f
          | right => simpa [cospan, H, S] using hHNat g)
  let cAlg := AlgSpace.toPresheaf.mapCone s
  let cYoneda := yoneda.mapCone sScheme
  have hMapCone : (Cone.postcompose α.hom).obj cAlg ≅ cYoneda := by
    refine Cone.ext (AlgSpace.ofSchemeCompToPresheafIso.app (S.obj (pullback f g))) ?_
    intro j
    cases j with
    | none =>
      simpa [cAlg, cYoneda, s, sScheme, α, Functor.map_comp] using
        hHNat (pullback.fst f g ≫ f)
    | some val =>
      cases val with
      | left =>
        simpa [cAlg, cYoneda, s, sScheme, α] using hHNat (pullback.fst f g)
      | right =>
        simpa [cAlg, cYoneda, s, sScheme, α] using hHNat (pullback.snd f g)
  have hMapLimit : IsLimit cAlg :=
    (IsLimit.equivOfNatIsoOfIso α cAlg cYoneda hMapCone).symm hPresheafLimit
  have hOpenLimit : IsLimit s := by
    apply isLimitOfReflects AlgSpace.toPresheaf
    exact hMapLimit
  have hOpenAlgSpace : IsPullback
      (H.map (pullback.fst f g)) (H.map (pullback.snd f g)) (H.map f) (H.map g) := by
    exact IsPullback.of_isLimit hOpenLimit
  let K : AlgebraicSpaceEtaleObject Y ⥤ AlgSpace :=
    { obj := fun V => V.V
      map := fun k => EtaleSiteHom.φ k
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let F : U.Opens ⥤ AlgSpace := G ⋙ K
  have hFcomm :
      F.map (pullback.fst f g) ≫ F.map f = F.map (pullback.snd f g) ≫ F.map g := by
    simpa only [← Functor.map_comp] using
      congrArg F.map (pullback.condition :
        pullback.fst f g ≫ f = pullback.snd f g ≫ g)
  let sF : PullbackCone (F.map f) (F.map g) :=
    PullbackCone.mk (F.map (pullback.fst f g)) (F.map (pullback.snd f g)) hFcomm
  have hE {V W : U.Opens} (k : V ⟶ W) :
      F.map k ≫ (e.app W).hom = (e.app V).hom ≫ H.map k := by
    simpa [F, K, H, S] using e.hom.naturality k
  have hE' {V W : U.Opens} (k : V ⟶ W) :
      AlgSpace.toPresheaf.map (F.map k) ≫
          AlgSpace.toPresheaf.map (e.app W).hom =
        AlgSpace.toPresheaf.map (e.app V).hom ≫
          AlgSpace.toPresheaf.map (H.map k) := by
    simpa only [Functor.map_comp] using
      congrArg (fun m => AlgSpace.toPresheaf.map m) (hE k)
  let δ : cospan (F.map f) (F.map g) ⋙ AlgSpace.toPresheaf ≅
      cospan (H.map f) (H.map g) ⋙ AlgSpace.toPresheaf :=
    NatIso.ofComponents
      (fun j => by
        cases j with
        | none => exact AlgSpace.toPresheaf.mapIso (e.app C)
        | some val =>
          cases val with
          | left => exact AlgSpace.toPresheaf.mapIso (e.app A)
          | right => exact AlgSpace.toPresheaf.mapIso (e.app B))
      (by
        intro i j k
        cases k with
        | id _ => simp [Functor.map_id, Category.id_comp, Category.comp_id]
        | term x =>
          cases x with
          | left => simpa [cospan] using hE' f
          | right => simpa [cospan] using hE' g)
  let cF := AlgSpace.toPresheaf.mapCone sF
  have wF : (Cone.postcompose δ.hom).obj cF ≅ cAlg := by
    refine Cone.ext (AlgSpace.toPresheaf.mapIso (e.app (pullback f g))) ?_
    intro j
    cases j with
    | none =>
      simpa [cF, cAlg, sF, s, δ, Functor.map_comp] using
        hE' (pullback.fst f g ≫ f)
    | some val =>
      cases val with
      | left => simpa [cF, cAlg, sF, s, δ] using hE' (pullback.fst f g)
      | right => simpa [cF, cAlg, sF, s, δ] using hE' (pullback.snd f g)
  have hFPresheafLimit : IsLimit cF :=
    (IsLimit.equivOfNatIsoOfIso δ cF cAlg wF).symm hMapLimit
  let P : AlgebraicSpaceEtaleObject Y := G.obj (pullback f g)
  let Q : AlgebraicSpaceEtaleObject Y := pullback (G.map f) (G.map g)
  let q : P ⟶ Q := pullback.lift
    (G.map (pullback.fst f g)) (G.map (pullback.snd f g)) h
  have hFPullbackPresheaf : IsPullback
      (EtaleSiteHom.φ (G.map (pullback.fst f g))).hom
      (EtaleSiteHom.φ (G.map (pullback.snd f g))).hom
      (EtaleSiteHom.φ (G.map f)).hom (EtaleSiteHom.φ (G.map g)).hom := by
    simpa [cF, sF, F, K] using IsPullback.of_isLimit_cone hFPresheafLimit
  have hQPullback : IsPullback
      (EtaleSiteHom.φ (pullback.fst (G.map f) (G.map g))).hom
      (EtaleSiteHom.φ (pullback.snd (G.map f) (G.map g))).hom
      (EtaleSiteHom.φ (G.map f)).hom (EtaleSiteHom.φ (G.map g)).hom :=
    etaleSitePullbackUnderlyingPresheafComparison Y (G.obj A) (G.obj B) (G.obj C)
      (G.map f) (G.map g) Q (pullback.fst (G.map f) (G.map g))
      (pullback.snd (G.map f) (G.map g))
      (pullback.condition) (pullbackIsPullback (G.map f) (G.map g))
  let i : P.V.obj ≅ Q.V.obj :=
    hFPullbackPresheaf.isoIsPullback _ _ hQPullback
  have hqfst :
      (EtaleSiteHom.φ q).hom ≫
          (EtaleSiteHom.φ (pullback.fst (G.map f) (G.map g))).hom =
        (EtaleSiteHom.φ (G.map (pullback.fst f g))).hom := by
    exact congrArg (fun k => (EtaleSiteHom.φ k).hom)
      (pullback.lift_fst (G.map (pullback.fst f g))
        (G.map (pullback.snd f g)) h)
  have hqsnd :
      (EtaleSiteHom.φ q).hom ≫
          (EtaleSiteHom.φ (pullback.snd (G.map f) (G.map g))).hom =
        (EtaleSiteHom.φ (G.map (pullback.snd f g))).hom := by
    exact congrArg (fun k => (EtaleSiteHom.φ k).hom)
      (pullback.lift_snd (G.map (pullback.fst f g))
        (G.map (pullback.snd f g)) h)
  have hqφ : (EtaleSiteHom.φ q).hom = i.hom := by
    apply hQPullback.hom_ext
    · exact hqfst.trans
        (hFPullbackPresheaf.isoIsPullback_hom_fst _ _ hQPullback).symm
    · exact hqsnd.trans
        (hFPullbackPresheaf.isoIsPullback_hom_snd _ _ hQPullback).symm
  haveI : IsIso (AlgSpace.toPresheaf.map (EtaleSiteHom.φ q)) := by
    change IsIso (EtaleSiteHom.φ q).hom
    rw [hqφ]
    infer_instance
  haveI : IsIso (EtaleSiteHom.φ q) :=
    isIso_of_reflects_iso (EtaleSiteHom.φ q) AlgSpace.toPresheaf
  have hIso :
      IsIso (pullback.lift (G.map (pullback.fst f g))
        (G.map (pullback.snd f g)) h) := by
    change IsIso q
    letI : IsIso q := etaleSiteHom_isIso_of_underlying_isIso q
    infer_instance
  exact hIso

end HodgeAtoms.Stack

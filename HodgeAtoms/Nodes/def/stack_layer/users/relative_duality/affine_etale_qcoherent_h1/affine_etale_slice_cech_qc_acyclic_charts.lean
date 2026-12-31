module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

local notation "Charts(" W ")" =>
  ObjectProperty.FullSubcategory (fun Z : Over W => IsAffineEtaleObject Z.left.left)

/-- Pullbacks of affine charts are computed both on the slice and on scheme models. -/
theorem affineChartPullbacks {X : SchPseudofunctor.{u}}
    {U : AlgebraicSpaceEtaleObject X} {W : Over U} {B : Scheme.{u}}
    (Φ : Charts(W) ⥤ Over B)
    (e : ∀ Z : Charts(W), Z.obj.left.left.V ≅ AlgSpace.ofScheme.obj (Φ.obj Z).left)
    (he : ∀ {Y Z : Charts(W)} (f : Y ⟶ Z),
      f.hom.left.left.φ ≫ (e Z).hom = (e Y).hom ≫ AlgSpace.ofScheme.map (Φ.map f).left)
    {Y Z T : Charts(W)} (f : Y ⟶ T) (g : Z ⟶ T) :
    HasPullback f g ∧ PreservesLimit (cospan f g) Φ ∧
      PreservesLimit (cospan f g)
        (ObjectProperty.ι (fun V : Over W => IsAffineEtaleObject V.left.left) ⋙ Over.forget W) := by
  let ι := ObjectProperty.ι (fun V : Over W => IsAffineEtaleObject V.left.left)
  let F := ι ⋙ Over.forget W
  obtain ⟨P, a, b, hP, h, hl, hp, hu⟩ :=
    affineSlice_overPullback_exists X f.hom.left g.hom.left Y.property Z.property T.property
  have hU : IsPullback a b f.hom.left g.hom.left :=
    IsPullback.mk' h (fun _ _ _ => hu _ _) (fun _ => hl)
  let Q : Charts(W) := ⟨Over.mk (a ≫ Y.obj.hom), hP⟩
  let r : Q ⟶ Y := InducedCategory.homMk (Over.homMk a rfl)
  let s : Q ⟶ Z := InducedCategory.homMk (Over.homMk b (by
    show b ≫ Z.obj.hom = a ≫ Y.obj.hom
    rw [← f.hom.w, ← g.hom.w, ← Category.assoc, ← Category.assoc, h]))
  have hC : IsPullback r s f g := by
    apply IsPullback.of_map_of_faithful ι
    apply IsPullback.of_map_of_faithful (Over.forget W)
    exact hU
  have hV : IsPullback a.left.φ b.left.φ f.hom.left.left.φ g.hom.left.left.φ :=
    IsPullback.of_map_of_faithful AlgSpace.toPresheaf hp
  have hB : IsPullback (Φ.map r) (Φ.map s) (Φ.map f) (Φ.map g) := by
    apply IsPullback.of_map_of_faithful (Over.forget B)
    apply IsPullback.of_map_of_faithful AlgSpace.ofScheme
    exact hV.of_iso (e Q) (e Y) (e Z) (e T) (he r) (he s) (he f) (he g)
  refine ⟨hC.hasPullback, ?_, ?_⟩
  · exact preservesLimit_of_preserves_limit_cone hC.isLimit
      ((isLimitMapConePullbackConeEquiv Φ hC.w).symm hB.isLimit)
  · exact preservesLimit_of_preserves_limit_cone hC.isLimit
      ((isLimitMapConePullbackConeEquiv F hC.w).symm hU.isLimit)

/-- Finite products of affine étale charts over an affine chart exist in the slice
category over the base point and are affine: the fan cone over the factors is a limit. -/
theorem exists_finFan_affine {X : SchPseudofunctor.{u}}
    {U : AlgebraicSpaceEtaleObject X} {W : Over U} (hW : IsAffineEtaleObject W.left) :
    ∀ (p : ℕ) (Z : Fin (p + 1) → Over U) (f : ∀ a, Z a ⟶ W),
      (∀ a, IsAffineEtaleObject (Z a).left) →
      ∃ (P : Over W) (proj : ∀ a, P ⟶ Over.mk (f a)),
        IsAffineEtaleObject P.left.left ∧ Nonempty (IsLimit (Fan.mk P proj)) := by
  intro p
  induction p with
  | zero =>
    intro Z f hZ
    refine ⟨Over.mk (f 0), fun a => eqToHom (congrArg (fun b => Over.mk (f b))
      (Subsingleton.elim (0 : Fin 1) a)), hZ 0, ⟨?_⟩⟩
    refine Fan.IsLimit.mk (Fan.mk (Over.mk (f 0)) (fun a => eqToHom
      (congrArg (fun b => Over.mk (f b)) (Subsingleton.elim (0 : Fin 1) a))))
      (fun s => s.proj 0) ?_ ?_
    · intro s a
      obtain rfl : a = 0 := Subsingleton.elim a 0
      exact Category.comp_id _
    · intro s m hm
      exact (Category.comp_id m).symm.trans (hm 0)
  | succ p ih =>
    intro Z f hZ
    obtain ⟨P', proj', hP', ⟨hlim'⟩⟩ := ih (fun b => Z (Fin.castSucc b))
      (fun b => f (Fin.castSucc b)) (fun b => hZ _)
    obtain ⟨P0, fst0, snd0, haff0, heq0, hl, _, hu⟩ :=
      affineSlice_overPullback_exists X P'.hom (f (Fin.last (p + 1))) hP'
        (hZ (Fin.last (p + 1))) hW
    have huniq0 : ∀ s : PullbackCone P'.hom (f (Fin.last (p + 1))),
        ∃! l : s.pt ⟶ P0, l ≫ fst0 = s.fst ∧ l ≫ snd0 = s.snd := by
      intro s
      obtain ⟨l, hl₁, hl₂⟩ := hl s.fst s.snd s.condition
      exact ⟨l, ⟨hl₁, hl₂⟩, fun m hm =>
        hu m l (hm.1.trans hl₁.symm) (hm.2.trans hl₂.symm)⟩
    set P : Over W := Over.mk (fst0 ≫ P'.hom) with hPdef
    set proj : ∀ a, P ⟶ Over.mk (f a) := Fin.lastCases
      (Over.homMk snd0 heq0.symm)
      (fun b => Over.homMk (fst0 ≫ (proj' b).left) (by
        have hw' : (proj' b).left ≫ f (Fin.castSucc b) = P'.hom := (proj' b).w
        calc (fst0 ≫ (proj' b).left) ≫ f (Fin.castSucc b)
            = fst0 ≫ ((proj' b).left ≫ f (Fin.castSucc b)) := Category.assoc _ _ _
          _ = fst0 ≫ P'.hom := congrArg (fst0 ≫ ·) hw')) with hprojdef
    have hlift : ∀ s : Fan (fun a => Over.mk (f a)), ∃ l : s.pt ⟶ P,
        (∀ b, l ≫ proj (Fin.castSucc b) = s.proj (Fin.castSucc b)) ∧
        l ≫ proj (Fin.last (p + 1)) = s.proj (Fin.last (p + 1)) := by
      intro s
      let scone : Fan (fun b => Over.mk (f (Fin.castSucc b))) :=
        Fan.mk s.pt (fun b => s.proj (Fin.castSucc b))
      set desc' : s.pt ⟶ P' := hlim'.lift scone with hdesc'def
      have hcond : desc'.left ≫ P'.hom = (s.proj (Fin.last (p + 1))).left ≫
          f (Fin.last (p + 1)) :=
        desc'.w.trans (s.proj (Fin.last (p + 1))).w.symm
      obtain ⟨l, hl1, hl2⟩ :=
        (huniq0 (PullbackCone.mk desc'.left (s.proj (Fin.last (p + 1))).left hcond)).exists
      refine ⟨Over.homMk l (by
        show l ≫ fst0 ≫ P'.hom = s.pt.hom
        rw [← Category.assoc, hl1]
        exact desc'.w), fun b => ?_, ?_⟩
      · refine Comma.hom_ext _ _ ?_ (Subsingleton.elim _ _)
        simp only [hprojdef, Fin.lastCases_castSucc, Over.comp_left, Over.homMk_left]
        rw [← Category.assoc, hl1]
        exact congrArg Over.Hom.left (hlim'.fac scone (Discrete.mk b))
      · refine Comma.hom_ext _ _ ?_ (Subsingleton.elim _ _)
        simp only [hprojdef, Fin.lastCases_last, Over.comp_left, Over.homMk_left]
        exact hl2
    choose lift hlift1 hlift2 using hlift
    refine ⟨P, proj, haff0, ⟨Fan.IsLimit.mk (Fan.mk P proj) lift (fun s a => ?_)
      (fun s m hm => ?_)⟩⟩
    · obtain ⟨b, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last a
      · exact hlift1 s b
      · exact hlift2 s
    · have hfac : ∀ (m : s.pt ⟶ P), (∀ a, m ≫ proj a = s.proj a) →
          m.left ≫ fst0 =
            (hlim'.lift (Fan.mk s.pt (fun b => s.proj (Fin.castSucc b)))).left ∧
          m.left ≫ snd0 = (s.proj (Fin.last (p + 1))).left := by
        intro m hm
        constructor
        · have hext : Over.homMk (m.left ≫ fst0) (by
              rw [Category.assoc]
              exact m.w) =
              hlim'.lift (Fan.mk s.pt (fun b => s.proj (Fin.castSucc b))) := by
            apply Fan.IsLimit.hom_ext hlim'
            intro b
            refine Comma.hom_ext _ _ ?_ (Subsingleton.elim _ _)
            show (m.left ≫ fst0) ≫ (proj' b).left =
              ((hlim'.lift (Fan.mk s.pt (fun b => s.proj (Fin.castSucc b)))).left ≫
                (proj' b).left)
            rw [Category.assoc]
            have hm' := congrArg Over.Hom.left (hm (Fin.castSucc b))
            simp only [hprojdef, Fin.lastCases_castSucc, Over.comp_left,
              Over.homMk_left] at hm'
            rw [hm']
            exact (congrArg Over.Hom.left (hlim'.fac
              (Fan.mk s.pt (fun b => s.proj (Fin.castSucc b))) (Discrete.mk b))).symm
          exact congrArg Over.Hom.left hext
        · have hm' := congrArg Over.Hom.left (hm (Fin.last (p + 1)))
          simp only [hprojdef, Fin.lastCases_last, Over.comp_left,
            Over.homMk_left] at hm'
          exact hm'
      refine Comma.hom_ext _ _ ?_ (Subsingleton.elim _ _)
      show m.left = (lift s).left
      exact (huniq0 (PullbackCone.mk
        ((hlim'.lift (Fan.mk s.pt (fun b => s.proj (Fin.castSucc b)))).left)
        (s.proj (Fin.last (p + 1))).left
        ((hlim'.lift (Fan.mk s.pt (fun b => s.proj (Fin.castSucc b)))).w.trans
          (s.proj (Fin.last (p + 1))).w.symm))).unique (hfac m hm) (hfac (lift s) (fun a => by
        obtain ⟨b, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last a
        · exact hlift1 s b
        · exact hlift2 s))


/-- Scheme models of the affine charts, with the same model at the identity chart. -/
theorem exists_affineChartFunctor {X : SchPseudofunctor.{u}}
    {U : AlgebraicSpaceEtaleObject X} {W : Over U} (hW : IsAffineEtaleObject W.left) :
    ∃ (B : Scheme.{u}) (Φ : Charts(W) ⥤ Over B)
      (e : ∀ Z : Charts(W), Z.obj.left.left.V ≅ AlgSpace.ofScheme.obj (Φ.obj Z).left)
      (eW : W.left.V ≅ AlgSpace.ofScheme.obj B),
      IsAffine B ∧ (∀ Z, IsAffine (Φ.obj Z).left) ∧
      Φ.obj ⟨Over.mk (𝟙 W), hW⟩ = Over.mk (𝟙 B) ∧
      (∀ Z, Z.obj.hom.left.φ ≫ eW.hom = (e Z).hom ≫ AlgSpace.ofScheme.map (Φ.obj Z).hom) ∧
      ∀ {Y Z : Charts(W)} (f : Y ⟶ Z),
        f.hom.left.left.φ ≫ (e Z).hom = (e Y).hom ≫ AlgSpace.ofScheme.map (Φ.map f).left := by
  have models : ∀ (V : Over U) (_ : IsAffineEtaleObject V.left),
      ∃ A : Scheme.{u}, IsAffine A ∧ Nonempty (V.left.V ≅ AlgSpace.ofScheme.obj A) :=
    fun V h => (isAffineEtaleObject_iff _).mp h
  choose A hA hIso using models
  let e (V : Over U) (h : IsAffineEtaleObject V.left) := Classical.choice (hIso V h)
  let B := A W hW
  let Y (Z : Charts(W)) := A Z.obj.left Z.property
  let θ (Z : Charts(W)) : Z.obj.left.left.V ≅ AlgSpace.ofScheme.obj (Y Z) :=
    e Z.obj.left Z.property
  let a (Z : Charts(W)) : Y Z ⟶ B :=
    AlgSpace.ofScheme.preimage ((θ Z).inv ≫ Z.obj.hom.left.φ ≫ (e W hW).hom)
  let b {Z Z' : Charts(W)} (f : Z ⟶ Z') : Y Z ⟶ Y Z' :=
    AlgSpace.ofScheme.preimage ((θ Z).inv ≫ f.hom.left.left.φ ≫ (θ Z').hom)
  have ha (Z : Charts(W)) : Z.obj.hom.left.φ ≫ (e W hW).hom =
      (θ Z).hom ≫ AlgSpace.ofScheme.map (a Z) := by
    rw [show AlgSpace.ofScheme.map (a Z) = _ from AlgSpace.ofScheme.map_preimage _,
      Iso.hom_inv_id_assoc]
  have hb {Z Z' : Charts(W)} (f : Z ⟶ Z') : f.hom.left.left.φ ≫ (θ Z').hom =
      (θ Z).hom ≫ AlgSpace.ofScheme.map (b f) := by
    rw [show AlgSpace.ofScheme.map (b f) = _ from AlgSpace.ofScheme.map_preimage _,
      Iso.hom_inv_id_assoc]
  have fac {Z Z' : Charts(W)} (f : Z ⟶ Z') : b f ≫ a Z' = a Z := by
    apply AlgSpace.ofScheme.map_injective
    apply (cancel_epi (θ Z).hom).mp
    rw [Functor.map_comp, ← Category.assoc, ← hb, Category.assoc, ← ha, ← ha,
      ← Category.assoc, ← EtaleSiteHom.comp_φ]
    exact congrArg (fun t => t.φ ≫ (e W hW).hom) (congrArg Over.Hom.left f.hom.w)
  let Φ : Charts(W) ⥤ Over B :=
    { obj := fun Z => Over.mk (a Z)
      map := fun f => Over.homMk (b f) (fac f)
      map_id := by
        intro Z
        apply Over.OverMorphism.ext
        show b (𝟙 Z) = 𝟙 (Y Z)
        apply AlgSpace.ofScheme.map_injective
        apply (cancel_epi (θ Z).hom).mp
        rw [← hb, AlgSpace.ofScheme.map_id, Category.comp_id]
        exact Category.id_comp (θ Z).hom
      map_comp := by
        intro Z₁ Z₂ Z₃ f g
        apply Over.OverMorphism.ext
        show b (f ≫ g) = b f ≫ b g
        apply AlgSpace.ofScheme.map_injective
        apply (cancel_epi (θ Z₁).hom).mp
        rw [Functor.map_comp, ← Category.assoc, ← hb f, Category.assoc, ← hb g, ← hb (f ≫ g)]
        exact Category.assoc _ _ _ }
  refine ⟨B, Φ, θ, e W hW, hA W hW, fun Z => hA _ Z.property, ?_, ha, fun f => hb f⟩
  let T : Charts(W) := ⟨Over.mk (𝟙 W), hW⟩
  have h : a T = 𝟙 B := by
    apply AlgSpace.ofScheme.map_injective
    apply (cancel_epi (θ T).hom).mp
    exact (ha T).symm.trans ((Category.id_comp (e W hW).hom).trans
      ((Category.comp_id (e W hW).hom).symm.trans
        (congrArg ((e W hW).hom ≫ ·) (AlgSpace.ofScheme.map_id B).symm)))
  exact congrArg Over.mk h

/-- Recover the arrow between scheme models from its commuting chart square. -/
theorem affineChartMap_eq {X : SchPseudofunctor.{u}}
    {V U : AlgebraicSpaceEtaleObject X} {A B : Scheme.{u}}
    (e : V.V ≅ AlgSpace.ofScheme.obj A) (d : U.V ≅ AlgSpace.ofScheme.obj B)
    (f : V ⟶ U) (g : A ⟶ B)
    (h : f.φ ≫ d.hom = e.hom ≫ AlgSpace.ofScheme.map g) :
    yoneda.preimage (e.inv.hom ≫ f.φ.hom ≫ d.hom.hom) = g := by
  apply yoneda.map_injective
  rw [yoneda.map_preimage]
  have h' : e.inv ≫ f.φ ≫ d.hom = AlgSpace.ofScheme.map g := by
    rw [h, Iso.inv_hom_id_assoc]
  exact (congrArg InducedCategory.Hom.hom h').trans (AlgSpace.ofScheme_map_hom g)

end HodgeAtoms.Stack

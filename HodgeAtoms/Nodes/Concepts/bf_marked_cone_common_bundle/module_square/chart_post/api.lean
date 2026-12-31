module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_chart_equivalence
public section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
private theorem markedChartArrowLift (V S : AlgSpace.{u}) (p q : S ⟶ V)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) (ofPresheafHom p.hom))
    (hq : IsRepresentableWith (HoldsViaSome @Etale) (ofPresheafHom q.hom))
    (h : p = q) :
    ∃ a : (⟨S, ofPresheafHom p.hom, hp⟩ :
        AlgebraicSpaceEtaleObject (ofAlgSpace V).toSchPseudofunctor) ≅
        ⟨S, ofPresheafHom q.hom, hq⟩, a.hom.φ = 𝟙 S := by
  subst q
  exact ⟨Iso.refl _, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem markedDiscreteHomExt {V : AlgSpace.{u}} {P R : AlgebraicSpaceEtaleObject (ofAlgSpace V).toSchPseudofunctor}
        (u v : P ⟶ R) (h : u.φ = v.φ) : u = v := by
      apply EtaleSiteHom.ext_α h
      intro T x
      have hh : ∀ (p q : P.V ⟶ R.V), p = q →
          ∀ (m : (P.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ⟶
            (R.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (p.hom.app T x))))
            (n : (P.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ⟶
            (R.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (q.hom.app T x)))), HEq m n := by
        rintro p _ rfl m n
        exact heq_of_eq (Subsingleton.elim _ _)
      exact hh _ _ h _ _

set_option backward.isDefEq.respectTransparency false in
private theorem markedChartArrowFamily {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (r : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) r)
    (V : AlgSpace.{u}) (l : (ofAlgSpace V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (l' : (ofAlgSpace V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (e : IsRepresentableWith (HoldsViaSome @Etale) l)
    (e' : IsRepresentableWith (HoldsViaSome @Etale) l') :
    let Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨V,l,e⟩
    let W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨V,l',e'⟩
    let F := etalePostcompFunctor (X := X) (Y := Y) r hg
    ∀ (j : F.obj W ≅ Z), HEq j.hom.φ (𝟙 V) →
      ∃ a : sliceChartFunctor hY W ⋙ (Over.post (X := W) F ⋙ Over.map j.hom) ≅
        sliceChartFunctor hX Z, ∀ Q, HEq (a.hom.app Q).left.φ (𝟙 Q.V) := by
  intro Z W F j hj
  have hj : j.hom.φ = 𝟙 V := eq_of_heq hj
  let A := sliceChartFunctor hY W ⋙ (Over.post (X := W) F ⋙ Over.map j.hom)
  let B := sliceChartFunctor hX Z
  let G := sliceForgetFunctor hX Z
  have : G.IsEquivalence := by
    unfold G
    rw [← sliceChartEquivalence_functor]
    infer_instance
  have ha : ∀ Q, ∃ a : A.obj Q ≅ B.obj Q, a.hom.left.φ = 𝟙 Q.V := by
    intro Q
    have hp : (A.obj Q).hom.φ = (B.obj Q).hom.φ := by
      change sliceMap Q ≫ j.hom.φ = sliceMap Q
      rw [hj, Category.comp_id]
    obtain ⟨a, h⟩ := markedChartArrowLift V Q.V (A.obj Q).hom.φ (B.obj Q).hom.φ
      (G.obj (A.obj Q)).isEtale (G.obj (B.obj Q)).isEtale hp
    let b : G.obj (A.obj Q) ≅ G.obj (B.obj Q) := a
    refine ⟨G.preimageIso b, ?_⟩
    exact (congrArg EtaleSiteHom.φ (G.map_preimage b.hom)).trans h
  choose a ha using ha
  have nat : ∀ {Q Q'} (k : Q ⟶ Q'), A.map k ≫ (a Q').hom = (a Q).hom ≫ B.map k := by
    intro Q Q' k
    apply G.map_injective
    apply markedDiscreteHomExt
    · change k.φ ≫ (a Q').hom.left.φ = (a Q).hom.left.φ ≫ k.φ
      erw [ha, ha, Category.id_comp, Category.comp_id]
  exact ⟨NatIso.ofComponents a nat, fun Q => heq_of_eq (ha Q)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem markedChartArrowAlpha {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (Q : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor)
    {S : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (a : S ⟶ sliceChartObj U Q)
    (T : Scheme.{u}ᵒᵖ) (x : S.V.obj.obj T) :
    (a ≫ sliceChartArrow hX U Q).α T x = a.α T x := by
  rw [etaleSiteHom_α_comp]
  apply Iso.ext
  have ht := etaleSiteHom_α_ofComponents (U := sliceChartObj U Q) (V := U) (sliceMap Q)
    (fun _ _ => Iso.refl _) (fun {_ _} f y => sliceChartArrowNaturality hX U Q f y) T
    (a.φ.hom.app T x)
  exact (congrArg ((a.α T x).hom ≫ ·) (congrArg Iso.hom ht)).trans (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
private theorem markedChartPostAlpha {X Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (r : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) r)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (Q : AlgebraicSpaceEtaleObject (ofAlgSpace W.V).toSchPseudofunctor)
    {Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (j : (etalePostcompFunctor (X := X) (Y := Y) r hg).obj W ⟶ Z)
    (T : Scheme.{u}ᵒᵖ) (x : Q.V.obj.obj T) :
    (etalePostcompMap r hg (sliceChartArrow hY W Q) ≫ j).α T x =
      j.α T ((sliceMap Q).hom.app T x) := by
  rw [etaleSiteHom_α_comp, etalePostcompMap_α]
  apply Iso.ext
  have ht := etaleSiteHom_α_ofComponents (U := sliceChartObj W Q) (V := W) (sliceMap Q)
    (fun _ _ => Iso.refl _) (fun {_ _} f y => sliceChartArrowNaturality hY W Q f y) T x
  have hh := (congrArg ((r.app ⟨T⟩).toFunctor.map) (congrArg Iso.hom ht)).trans
    ((r.app ⟨T⟩).toFunctor.map_id _)
  exact (congrArg (· ≫ (j.α T ((sliceMap Q).hom.app T x)).hom) hh).trans (Category.id_comp _)

set_option backward.isDefEq.respectTransparency false in
@[blueprint "HodgeAtoms.Stack.markedSliceChartIso"]
theorem markedSliceChartIso {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (r : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) r)
    (V : AlgSpace.{u}) (l : (ofAlgSpace V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (l' : (ofAlgSpace V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (e : IsRepresentableWith (HoldsViaSome @Etale) l)
    (e' : IsRepresentableWith (HoldsViaSome @Etale) l') :
    let Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨V,l,e⟩
    let W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨V,l',e'⟩
    let F := etalePostcompFunctor (X := X) (Y := Y) r hg
    ∀ (j : F.obj W ≅ Z), HEq j.hom.φ (𝟙 V) →
      ∃ a : sliceChartFunctor hY W ⋙ (Over.post (X := W) F ⋙ Over.map j.hom) ≅
        sliceChartFunctor hX Z, ∀ Q, HEq (a.hom.app Q).left.φ (𝟙 Q.V) ∧
          ∀ T x (x' : Q.V.obj.obj T) y, HEq x x' → HEq y ((sliceMap Q).hom.app T x') →
            HEq ((a.hom.app Q).left.α T x) (j.hom.α T y) := by
  intro Z W F j hj
  obtain ⟨a,ha⟩ := markedChartArrowFamily hX hY r hg V l l' e e' j hj
  refine ⟨a, fun Q => ⟨ha Q, ?_⟩⟩
  intro T x x' y hx hy
  have hx : x = x' := eq_of_heq hx
  subst x'
  have hy : y = (sliceMap Q).hom.app T x := eq_of_heq hy
  subst y
  let A := (sliceChartFunctor hY W ⋙ (Over.post (X := W) F ⋙ Over.map j.hom)).obj Q
  have hc : ∀ (u v : A.left ⟶ Z), u = v → HEq (u.α T x) (v.α T x) := by
    rintro u _ rfl
    rfl
  exact HEq.trans (heq_of_eq (markedChartArrowAlpha hX Z Q (a.hom.app Q).left T x).symm)
    (HEq.trans (hc _ _ (Over.w (a.hom.app Q)))
      (heq_of_eq (markedChartPostAlpha hY r hg W Q j.hom T x)))
end HodgeAtoms.Stack

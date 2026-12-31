module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_chart_equivalence
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.chart_post.api
public section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- The chart isomorphism on each étale test has the whiskered comparison as its pointwise cell. -/
theorem markedSliceChartArrow {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (r : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) r)
    (V : AlgSpace.{u}) (l : (ofAlgSpace V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (l' : (ofAlgSpace V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (e : IsRepresentableWith (HoldsViaSome @Etale) l)
    (e' : IsRepresentableWith (HoldsViaSome @Etale) l') (α : l' ≫ r ≅ l) :
    let Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨V,l,e⟩
    let W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨V,l',e'⟩
    let F := etalePostcompFunctor (X := X) (Y := Y) r hg
    ∀ (j : F.obj W ≅ Z), HEq j.hom.φ (𝟙 V) →
      (∀ T x (y : V.obj.obj T), HEq x y →
        HEq (j.hom.α T x).hom ((α.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y)))) →
      ∃ a : sliceChartFunctor hY W ⋙ (Over.post (X := W) F ⋙ Over.map j.hom) ≅
        sliceChartFunctor hX Z, ∀ Q, HEq (a.hom.app Q).left.φ (𝟙 Q.V) ∧
          let ψ := (Bicategory.associator (B := SchPseudofunctor.{u}) Q.v l' r) ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) Q.v α
          ∀ T x (z : Q.V.obj.obj T), HEq x z → HEq ((a.hom.app Q).left.α T x).hom
            ((ψ.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk z))) := by
  intro Z W F j hj hα
  obtain ⟨a,ha⟩ := markedSliceChartIso hX hY r hg V l l' e e' j hj
  refine ⟨a, fun Q => ⟨(ha Q).1, ?_⟩⟩
  intro ψ T x z hz
  have hz : x = z := eq_of_heq hz
  subst z
  let y := (sliceMap Q).hom.app T x
  have hi := (ha Q).2 T x x y HEq.rfl HEq.rfl
  have hh {C : Type (u+1)} [Category.{u} C] {A B A' B' : C} (i : A ≅ B) (i' : A' ≅ B')
      (hA : A = A') (hB : B = B') (h : HEq i i') : HEq i.hom i'.hom := by
    subst A' B'
    cases eq_of_heq h
    rfl
  have hj₀ : j.hom.φ = 𝟙 V := eq_of_heq hj
  have ha₀ : (a.hom.app Q).left.φ = 𝟙 Q.V := eq_of_heq (ha Q).1
  have hb : (sliceMap Q).hom.app T ((a.hom.app Q).left.φ.hom.app T x) =
      j.hom.φ.hom.app T y := by rw [ha₀,hj₀]; rfl
  have hx := hh ((a.hom.app Q).left.α T x) (j.hom.α T y) rfl
    (congrArg (fun w => (l.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk w))) hb) hi
  refine HEq.trans hx (HEq.trans (hα T y y HEq.rfl) ?_)
  exact heq_of_eq (Category.id_comp _).symm
end HodgeAtoms.Stack

module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.geometric_morphism.api
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the étale direct image of an equivalence at the chart obtained
by postcomposition. Its value is the section at the identity pair. -/
theorem markedEtaleDirect {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (e : Bicategory.Equivalence Y.toSchPseudofunctor X.toSchPseudofunctor)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) e.hom) :
    let F := etalePostcompFunctor (X := X) (Y := Y) e.hom hg
    let K := sectionPairFunctor e.hom hX hY
    let r := inducedEtaleGeometricMorphism e.hom hX hY
    ∃ (d : r.R ⋙ sheafToPresheaf _ (Type (u+1)) ⋙
        (Functor.whiskeringLeft _ _ _).obj F.op ≅ sheafToPresheaf _ (Type (u+1)))
      (p : ∀ A, (K.obj (F.obj A)).obj.obj (op A)),
      (∀ A, etalePostcompSectionPairToHom hX hY e.hom hg (p A) = 𝟙 (F.obj A)) ∧
      ∀ M A (t : K.obj (F.obj A) ⟶ M), (d.hom.app M).app (op A) t = t.hom.app (op A) (p A) := by
  intro F K r
  have : F.IsEquivalence := markedEtaleEquivalence (X := X) (Y := Y) e hg
  let Y₀ := AlgebraicSpaceEtaleObject Y.toSchPseudofunctor
  let J := etaleTopology Y.toSchPseudofunctor
  let U := sheafToPresheaf J (Type (u+1))
  obtain ⟨j,hj⟩ := markedEtalePairs hX hY e.hom hg
  let l : yoneda ≅ F ⋙ yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj F.op :=
    NatIso.ofComponents (fun A => NatIso.ofComponents
      (fun B => ((Functor.FullyFaithful.ofFullyFaithful F).homEquiv (X := B.unop) (Y := A)).toIso)
      (by
        intro B C g
        ext t
        exact F.map_comp g.unop t)) (by
          intro A B f
          ext V t
          exact F.map_comp t f)
  let z : yoneda ≅ F ⋙ K ⋙ U := l ≪≫ Functor.isoWhiskerLeft F j.symm
  let p (A : Y₀) := (z.hom.app A).app (op A) (𝟙 A)
  have hp (A : Y₀) : etalePostcompSectionPairToHom hX hY e.hom hg (p A) = 𝟙 (F.obj A) := by
    rw [← hj]
    change (j.hom.app (F.obj A)).app (op A)
      ((j.inv.app (F.obj A)).app (op A) (F.map (𝟙 A))) = _
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (j.inv_hom_id_app _) _) _).trans
      (F.map_id _)
  let d (M : Sheaf J (Type (u+1))) (A : Y₀ᵒᵖ) :
      (K.obj (F.obj A.unop) ⟶ M) ≃ M.obj.obj A :=
    ((fullyFaithfulSheafToPresheaf J (Type (u+1))).homEquiv.trans
      (Iso.homCongr (z.app A.unop).symm (Iso.refl M.obj))).trans yonedaEquiv
  have hd (M : Sheaf J (Type (u+1))) (A : Y₀ᵒᵖ) (t : K.obj (F.obj A.unop) ⟶ M) :
      d M A t = yonedaEquiv (z.hom.app A.unop ≫ t.hom) := by
    change yonedaEquiv (_ ≫ t.hom ≫ 𝟙 _) = _
    rw [Category.comp_id]
    rfl
  refine ⟨NatIso.ofComponents (fun M => NatIso.ofComponents (fun A => (d M A).toIso) ?_) ?_,
    p,hp,?_⟩
  · intro A B f
    ext t
    change d M B (K.map (F.map f.unop) ≫ t) = M.obj.map f (d M A t)
    rw [hd,hd]
    refine Eq.trans ?_ (yonedaEquiv_naturality (z.hom.app A.unop ≫ t.hom) f.unop).symm
    exact congrArg yonedaEquiv ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ t.hom) (z.hom.naturality f.unop).symm).trans (Category.assoc _ _ _)))
  · intro M N f
    ext A t
    change d N A (t ≫ f) = f.hom.app A (d M A t)
    rw [hd,hd]
    rfl
  · intro M A t
    exact hd M (op A) t

end HodgeAtoms.Stack

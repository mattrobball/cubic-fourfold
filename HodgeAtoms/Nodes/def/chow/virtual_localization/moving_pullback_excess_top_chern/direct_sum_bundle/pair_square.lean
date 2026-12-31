module

public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_excess_top_chern.direct_sum_bundle.pair_equivalence
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v₀ u₀

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
theorem totalStackPresheafMap_pair_square
    {C : Type u₀} [Category.{v₀} C]
    {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{u, u + 1}}
    {S F G : X.CoGrothendieckᵒᵖ ⥤ Type u} (p : S ⟶ F) (q : S ⟶ G)
    (hext : ∀ y (a d : S.obj y), p.app y a = p.app y d → q.app y a = q.app y d → a = d)
    (hpair : ∀ y (a : F.obj y) (d : G.obj y), ∃ t, p.app y t = a ∧ q.app y t = d)
    (hx : IsGroupoidValued X)
    (hf : IsGroupoidValued (totalStack (Pseudofunctor.ofPresheaf.{u + 1} F)))
    (hg : IsGroupoidValued (totalStack (Pseudofunctor.ofPresheaf.{u + 1} G))) :
    ∃ sq : TwoCartesianSquare (totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} F))
        (totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} G)),
      sq.apex = totalStack (Pseudofunctor.ofPresheaf.{u + 1} S) ∧
      HEq sq.fst (totalStackPresheafMap p) ∧ HEq sq.snd (totalStackPresheafMap q) := by
  let π := totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} F)
  let ρ := totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} G)
  have hcomm : ∃ e : totalStackPresheafMap p ≫ π ≅ totalStackPresheafMap q ≫ ρ,
      ∀ b x, (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)).hom.app x =
        𝟙 x.base := by
    refine ⟨Pseudofunctor.StrongTrans.isoMk (fun b => Cat.Hom.isoMk
      (NatIso.ofComponents (fun x => Iso.refl x.base) ?_)) ?_, ?_⟩
    · intro x y f
      exact (Category.comp_id f.base).trans (Category.id_comp f.base).symm
    · intro a b f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      simp only [Cat.Hom₂.comp_app, Pseudofunctor.StrongTrans.comp_naturality_hom_app]
      change 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) = (𝟙 _ ≫ 𝟙 _) ≫ (X.map f).toFunctor.map (𝟙 x.base)
      simp only [Category.comp_id]
      exact ((Category.id_comp _).trans ((X.map f).toFunctor.map_id x.base)).symm
    · intro b x
      simp only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
        @Pseudofunctor.StrongTrans.isoMk_hom_as_app, Cat.Hom.isoMk_hom,
        NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app, Iso.refl_hom]
  obtain ⟨e, he⟩ := hcomm
  refine ⟨⟨hf, hx, hg, _, totalStackPresheafMap p, totalStackPresheafMap q, e, ?_⟩,
    rfl, HEq.rfl, HEq.rfl⟩
  intro b
  exact totalStackPresheafMap_pair_isEquivalence p q hext hpair ⟨b⟩
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨b⟩)) (he ⟨b⟩)

end HodgeAtoms.Stack

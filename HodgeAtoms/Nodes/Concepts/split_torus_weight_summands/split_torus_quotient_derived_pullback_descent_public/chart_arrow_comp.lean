module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_module_restriction_public.smoothStackEtaleChartComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smoothRestrictionAutomorphismAux
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api.alpha_components
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Small" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Etale
local notation "Lisse" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Smooth

set_option backward.isDefEq.respectTransparency false in
/-- The chart arrow of a pasted section pair factors through the associator and
the two constituent chart arrows. -/
theorem smoothRestrictionChartArrow_comp {W P X Z : StackInGroupoids.{u}}
    (g : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
    (f : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
    (hfq : IsRepresentableWith (HoldsViaSome @Smooth) (f ≫ q))
    (hgfq : IsRepresentableWith (HoldsViaSome @Smooth) (g ≫ (f ≫ q)))
    (hgf_q : IsRepresentableWith (HoldsViaSome @Smooth) ((g ≫ f) ≫ q))
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) (hW : IsDeligneMumford W)
    (U : Small X) (V : Small P) (W₀ : Small W)
    (s : (sectionPairPresheaf f U hX hP).obj (op V))
    (t : (sectionPairPresheaf g V hP hW).obj (op W₀)) :
    let a := etaleCompositeSectionPair f g hX hP hW U V W₀ s t
    let U' : Lisse Z := ⟨U.V, U.v.vcomp q, smoothStackEtaleChartComp q hq U⟩
    let V' : Lisse Z := ⟨V.V, V.v.vcomp (f ≫ q), smoothStackEtaleChartComp (f ≫ q) hfq V⟩
    let W₁ : Lisse Z := ⟨W₀.V, W₀.v.vcomp ((g ≫ f) ≫ q),
      smoothStackEtaleChartComp ((g ≫ f) ≫ q) hgf_q W₀⟩
    let W₂ : Lisse Z := ⟨W₀.V, W₀.v.vcomp (g ≫ (f ≫ q)),
      smoothStackEtaleChartComp (g ≫ (f ≫ q)) hgfq W₀⟩
    let α : W₁ ⟶ U' :=
      ⟨a.1, (Bicategory.associator W₀.v (g ≫ f) q).symm ≪≫
        Bicategory.whiskerRightIso a.2.symm q ≪≫
          Bicategory.associator (ofPresheafHom a.1.hom) U.v q⟩
    let β : W₁ ⟶ W₂ :=
      ⟨𝟙 W₀.V, Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W₀.v
        (Bicategory.associator g f q) ≪≫ (show EtaleSiteHom W₂ W₂ from 𝟙 W₂).iso⟩
    let αg : W₂ ⟶ V' :=
      ⟨t.1, (Bicategory.associator W₀.v g (f ≫ q)).symm ≪≫
        Bicategory.whiskerRightIso t.2.symm (f ≫ q) ≪≫
          Bicategory.associator (ofPresheafHom t.1.hom) V.v (f ≫ q)⟩
    let αf : V' ⟶ U' :=
      ⟨s.1, (Bicategory.associator V.v f q).symm ≪≫
        Bicategory.whiskerRightIso s.2.symm q ≪≫
          Bicategory.associator (ofPresheafHom s.1.hom) U.v q⟩
    α = β ≫ αg ≫ αf := by
  intro a U' V' W₁ W₂ α β αg αf
  apply EtaleSiteHom.ext_α
  · rw [EtaleSiteHom.comp_φ, EtaleSiteHom.comp_φ]
    exact (etaleCompositeSectionPair_fst f g hX hP hW U V W₀ s t).trans
      (Category.id_comp (t.1 ≫ s.1)).symm
  · intro T x
    apply heq_of_eq
    rw [etaleSiteHom_comp_α_hom_gen, etaleSiteHom_comp_α_hom_gen]
    let y := t.1.hom.app T x
    let A := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp a.2 ⟨T⟩)).app
      (ULift.up (Discrete.mk x))
    let S := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp s.2 ⟨T⟩)).app
      (ULift.up (Discrete.mk y))
    let B := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp t.2 ⟨T⟩)).app
      (ULift.up (Discrete.mk x))
    let F := (f.app ⟨T⟩).toFunctor
    let Q := (q.app ⟨T⟩).toFunctor
    have ha : A = S ≪≫ F.mapIso B := by
      apply Iso.ext
      simp only [A, S, B, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
        Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      exact etaleCompositeSectionPair_snd_app f g hX hP hW U V W₀ s t ⟨T⟩
        (ULift.up (Discrete.mk x))
    have hinv : A.inv = F.map B.inv ≫ S.inv := by
      rw [ha]
      rfl
    simp only [A, S, B, Iso.app_inv, Cat.Hom.toNatIso_inv,
      Pseudofunctor.StrongTrans.isoApp_inv] at hinv
    have hb : (β.α T x).hom = 𝟙 _ := by
      rw [EtaleSiteHom.alpha_hom_app]
      have hi := etaleSiteHom_id_α_gen W₂ T x
      rw [EtaleSiteHom.alpha_hom_app] at hi
      exact (Category.id_comp _).trans hi
    rw [hb]
    erw [Category.id_comp]
    rw [EtaleSiteHom.alpha_hom_app, EtaleSiteHom.alpha_hom_app, EtaleSiteHom.alpha_hom_app]
    change 𝟙 _ ≫ Q.map ((a.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) ≫ 𝟙 _ =
      (𝟙 _ ≫ Q.map (F.map ((t.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))) ≫ 𝟙 _) ≫
      (𝟙 _ ≫ Q.map ((s.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk y))) ≫ 𝟙 _)
    simp only [Category.id_comp, Category.comp_id, hinv, Functor.map_comp]

end HodgeAtoms.Stack

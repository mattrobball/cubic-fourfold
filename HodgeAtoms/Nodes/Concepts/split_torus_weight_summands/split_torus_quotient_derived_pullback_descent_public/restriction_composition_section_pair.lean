module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.smooth_derived_restriction_two_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.chart_arrow_comp

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Small" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Etale
local notation "Lisse" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Smooth


set_option backward.isDefEq.respectTransparency false in
/-- The two restriction comparisons agree on pasted section pairs after transport
by the associator. -/
theorem smoothRestrictionComposition_sectionPair {W P X Z : StackInGroupoids.{u}}
    (g : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
    (f : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
    (hfq : IsRepresentableWith (HoldsViaSome @Smooth) (f ≫ q))
    (hgfq : IsRepresentableWith (HoldsViaSome @Smooth) (g ≫ (f ≫ q)))
    (hgf_q : IsRepresentableWith (HoldsViaSome @Smooth) ((g ≫ f) ≫ q))
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) (hW : IsDeligneMumford W)
    (M : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth))
    (U : Small X) (x : ((smoothAtlasModuleRestriction q hq hX).choose.obj M).val.obj (op U))
    (V : Small P) (W₀ : Small W) (s : (sectionPairPresheaf f U hX hP).obj (op V))
    (t : (sectionPairPresheaf g V hP hW).obj (op W₀)) :
    let Y : (sectionPairFunctor (g.vcomp f) hX hW).obj U ⟶
        (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
          ((smoothAtlasModuleRestriction ((g ≫ f) ≫ q) hgf_q hW).choose.obj M) :=
      ((smoothRestrictionComposition_exists (g ≫ f) q hq hgf_q hX hW).choose.app M).val.app (op U) x
    let z : (sectionPairFunctor f hX hP).obj U ⟶
        (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
          ((smoothAtlasModuleRestriction (f ≫ q) hfq hP).choose.obj M) :=
      ((smoothRestrictionComposition_exists f q hq hfq hX hP).choose.app M).val.app (op U) x
    let w : (sectionPairFunctor g hP hW).obj V ⟶
        (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
          ((smoothAtlasModuleRestriction (g ≫ (f ≫ q)) hgfq hW).choose.obj M) :=
      ((smoothRestrictionComposition_exists g (f ≫ q) hfq hgfq hP hW).choose.app M).val.app
        (op V) (z.hom.app (op V) s)
    Y.hom.app (op W₀) (etaleCompositeSectionPair f g hX hP hW U V W₀ s t) =
      ((smoothRestrictionTwoIso hgf_q hgfq hW (Bicategory.associator g f q)).hom.app M).val.app
        (op W₀) (w.hom.app (op W₀) t) := by
  have chase {U V A B : Lisse Z} (α : A ⟶ U) (β : A ⟶ B) (r : B ⟶ V) (l : V ⟶ U)
      (x : M.val.obj (op U)) (y : M.val.obj (op V)) (z : M.val.obj (op B))
      (p q : M.val.obj (op A)) (ha : α = β ≫ r ≫ l)
      (hx : y = M.val.map l.op x) (hy : z = M.val.map r.op y)
      (hp : p = M.val.map α.op x) (hq : q = M.val.map β.op z) : p = q := by
    rw [hp, hq, ha, hy, hx]
    refine (ConcreteCategory.congr_hom (M.val.presheaf.map_comp (r ≫ l).op β.op) x).trans ?_
    exact congrArg (fun b => M.val.map β.op b)
      (ConcreteCategory.congr_hom (M.val.presheaf.map_comp l.op r.op) x)
  intro Y z w
  let v := z.hom.app (op V) s
  apply (smoothRestrictionSectionEquiv ((g ≫ f) ≫ q) hgf_q hW M W₀).injective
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
  have hchart : α = β ≫ αg ≫ αf :=
    smoothRestrictionChartArrow_comp g f q hq hfq hgfq hgf_q hX hP hW U V W₀ s t
  exact chase α β αg αf (smoothRestrictionSectionEquiv q hq hX M U x)
    (smoothRestrictionSectionEquiv (f ≫ q) hfq hP M V v)
    (smoothRestrictionSectionEquiv (g ≫ (f ≫ q)) hgfq hW M W₀ (w.hom.app (op W₀) t))
    _ _ hchart
    ((smoothRestrictionComposition_exists f q hq hfq hX hP).choose_spec M U V x s)
    ((smoothRestrictionComposition_exists g (f ≫ q) hfq hgfq hP hW).choose_spec M V W₀ v t)
    ((smoothRestrictionComposition_exists (g ≫ f) q hq hgf_q hX hW).choose_spec M U W₀ x a)
    (smoothRestrictionTwoIso_hom_section hgf_q hgfq hW (Bicategory.associator g f q)
      M W₀ (w.hom.app (op W₀) t))

end HodgeAtoms.Stack

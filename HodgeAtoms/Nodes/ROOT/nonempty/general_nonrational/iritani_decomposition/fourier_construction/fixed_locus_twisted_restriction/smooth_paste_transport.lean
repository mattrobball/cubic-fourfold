module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_paste_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_relation
public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open SimplicialSpaceEtaleSite
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
local notation "R" a:arg => SimplicialSpaceEtaleSite.structureSheaf a

/-- Composition after identifying the three base diagrams and their
smooth coefficients along the given equalities. -/
theorem bigJFixed_smooth_paste_transport
    {X Y Z : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (g : StackInGroupoids.Hom Y X) (g' : StackInGroupoids.Hom Z Y)
    {I J K A B C : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{0}}
    (a : RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor) (R I))
    (b : RingedToposMorphism (structureSheafCommRing Y.toSchPseudofunctor) (R J))
    (c : RingedToposMorphism (structureSheafCommRing Z.toSchPseudofunctor) (R K))
    (p : RingedToposMorphism (R I) (R J)) (q : RingedToposMorphism (R J) (R K))
    (n : RingedToposMorphism (R I) (R K))
    (e : RingedToposMorphism.Iso (a.comp p) ((inducedEtaleRingedToposMorphism g hX hY).comp b))
    (e' : RingedToposMorphism.Iso (b.comp q) ((inducedEtaleRingedToposMorphism g' hY hZ).comp c))
    (e'' : RingedToposMorphism.Iso (a.comp n) ((inducedEtaleRingedToposMorphism (g'.vcomp g) hX hZ).comp c))
    (F : RingedToposMorphism (R A) (R I)) (G : RingedToposMorphism (R B) (R J))
    (D : RingedToposMorphism (R C) (R K))
    (x : B ⟶ A) (y : C ⟶ B) (w₀ : C ⟶ A)
    (d : RingedToposMorphism.Iso (F.comp p) ((Ringed x).comp G))
    (d' : RingedToposMorphism.Iso (G.comp q) ((Ringed y).comp D))
    (d'' : RingedToposMorphism.Iso (F.comp n) ((Ringed w₀).comp D))
    (δ : RingedToposMorphism.Iso n (p.comp q))
    (hw₀ : w₀ = y ≫ x)
    (hp : RingedToposChartCellPastes d'' d d' δ (ringedToposMorphism_comp_iso x y w₀ hw₀).choose)
    (ha : B = A) (hb : C = B) (hx : HEq x (𝟙 A)) (hy : HEq y (𝟙 B)) (hz : HEq w₀ (𝟙 A))
    (L : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (R A))))
    (M : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (R B))))
    (N : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (R C))))
    (hm : HEq M L) (hn : HEq N M) :
    let u := ringedToposDerivedPullbackSquareIso a b (inducedEtaleRingedToposMorphism g hX hY) p e
    let v := ringedToposDerivedPullbackSquareIso b c (inducedEtaleRingedToposMorphism g' hY hZ) q e'
    let w := ringedToposDerivedPullbackSquareIso a c (inducedEtaleRingedToposMorphism (g'.vcomp g) hX hZ) n e''
    let j := dmDerivedPullbackCompIso g g' hX hY hZ
    let m := ringedToposPastedPullbackComp p q n δ
    (∀ M, w.hom.app M = (ringedToposTotalLeftPullback _ _ c).map (j.hom.app M) ≫
      v.hom.app ((dmStackDerivedPullback g hX hY).obj M) ≫
      (ringedToposTotalLeftPullback _ _ q).map (u.hom.app M) ≫ m.hom.app _) →
    bigJFixed_smooth_map hX hZ (g'.vcomp g) a c n e'' F D w₀ d'' (hb.trans ha) hz L N (hn.trans hm) =
      j.hom.app _ ≫ (dmStackDerivedPullback g' hY hZ).map
        (bigJFixed_smooth_map hX hY g a b p e F G x d ha hx L M hm) ≫
      bigJFixed_smooth_map hY hZ g' b c q e' G D y d' hb hy M N hn := by
  subst C B
  have ex := eq_of_heq hx
  have ey := eq_of_heq hy
  have ez := eq_of_heq hz
  have em := eq_of_heq hm
  have en := eq_of_heq hn
  subst x y w₀ N M
  intro u v w j m hw
  exact bigJFixed_smooth_paste hX hY hZ g g' a b c p q n e e' e'' F G D d d' d'' δ L
    (bigJFixed_site_relation (bigJFixed_site_unit A).choose
      ((bigJFixed_site_unit A).choose_spec.2 (𝟙 A)) hp) hw
end HodgeAtoms.Stack

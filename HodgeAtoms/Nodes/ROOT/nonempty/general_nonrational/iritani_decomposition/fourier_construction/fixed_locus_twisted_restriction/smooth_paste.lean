module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mate_comp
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

/-- Composition of descent mates at a single fixed base diagram. -/
theorem bigJFixed_smooth_paste
    {X Y Z : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (g : StackInGroupoids.Hom Y X) (g' : StackInGroupoids.Hom Z Y)
    {I J K A : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{0}}
    (a : RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor) (R I))
    (b : RingedToposMorphism (structureSheafCommRing Y.toSchPseudofunctor) (R J))
    (c : RingedToposMorphism (structureSheafCommRing Z.toSchPseudofunctor) (R K))
    (p : RingedToposMorphism (R I) (R J)) (q : RingedToposMorphism (R J) (R K))
    (n : RingedToposMorphism (R I) (R K))
    (e : RingedToposMorphism.Iso (a.comp p) ((inducedEtaleRingedToposMorphism g hX hY).comp b))
    (e' : RingedToposMorphism.Iso (b.comp q) ((inducedEtaleRingedToposMorphism g' hY hZ).comp c))
    (e'' : RingedToposMorphism.Iso (a.comp n) ((inducedEtaleRingedToposMorphism (g'.vcomp g) hX hZ).comp c))
    (F : RingedToposMorphism (R A) (R I)) (G : RingedToposMorphism (R A) (R J))
    (D : RingedToposMorphism (R A) (R K))
    (d : RingedToposMorphism.Iso (F.comp p) ((Ringed (𝟙 A)).comp G))
    (d' : RingedToposMorphism.Iso (G.comp q) ((Ringed (𝟙 A)).comp D))
    (d'' : RingedToposMorphism.Iso (F.comp n) ((Ringed (𝟙 A)).comp D))
    (δ : RingedToposMorphism.Iso n (p.comp q))
    (L : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (R A)))) :
    let z := (bigJFixed_site_unit A).choose
    let s := ringedToposIsoSymm (d.trans ((ringedToposCompWhiskerFirstIso z G).trans (RingedToposMorphism.leftUnitor G)))
    let t := ringedToposIsoSymm (d'.trans ((ringedToposCompWhiskerFirstIso z D).trans (RingedToposMorphism.leftUnitor D)))
    let r := ringedToposIsoSymm (d''.trans ((ringedToposCompWhiskerFirstIso z D).trans (RingedToposMorphism.leftUnitor D)))
    let u := ringedToposDerivedPullbackSquareIso a b (inducedEtaleRingedToposMorphism g hX hY) p e
    let v := ringedToposDerivedPullbackSquareIso b c (inducedEtaleRingedToposMorphism g' hY hZ) q e'
    let w := ringedToposDerivedPullbackSquareIso a c (inducedEtaleRingedToposMorphism (g'.vcomp g) hX hZ) n e''
    let j := dmDerivedPullbackCompIso g g' hX hY hZ
    let m := ringedToposPastedPullbackComp p q n δ
    t.trans ((ringedToposCompWhiskerFirstIso s q).trans
      (RingedToposMorphism.associator F p q)) = r.trans (ringedToposCompWhiskerSecondIso F δ) →
    (∀ M, w.hom.app M = (ringedToposTotalLeftPullback _ _ c).map (j.hom.app M) ≫
      v.hom.app ((dmStackDerivedPullback g hX hY).obj M) ≫
      (ringedToposTotalLeftPullback _ _ q).map (u.hom.app M) ≫ m.hom.app _) →
    bigJFixed_smooth_map hX hZ (g'.vcomp g) a c n e'' F D (𝟙 A) d'' rfl HEq.rfl L L HEq.rfl =
      j.hom.app _ ≫ (dmStackDerivedPullback g' hY hZ).map
        (bigJFixed_smooth_map hX hY g a b p e F G (𝟙 A) d rfl HEq.rfl L L HEq.rfl) ≫
      bigJFixed_smooth_map hY hZ g' b c q e' G D (𝟙 A) d' rfl HEq.rfl L L HEq.rfl := by
  intro z s t r u v w j m hr hw
  exact bigJFixed_mate_comp
    (derivedPullbackDirectImageAdjunction _ _ a).derivedAdj
    (derivedPullbackDirectImageAdjunction _ _ b).derivedAdj
    (derivedPullbackDirectImageAdjunction _ _ c).derivedAdj u v w j m
    ((ringedToposPastedPullbackComp F p G s).hom.app L)
    ((ringedToposPastedPullbackComp G q D t).hom.app L)
    ((ringedToposPastedPullbackComp F n D r).hom.app L)
    (bigJFixed_site_paste F p q G D n s t r δ hr L) (hw _)
end HodgeAtoms.Stack

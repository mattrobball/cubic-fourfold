module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_global_section_order
import all HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_global_section_order
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback.section_api.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullbackUnit.api

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- On each étale chart, pulling back the representative of a composite global
section acts by the pulled-back module map on the pulled-back representative. -/
theorem pullback_global_representative_comp
    {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (F G : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) fPts)
    (hfPtsEq : ∀ (T : AlgebraicGeometry.Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (fPts ⁻¹' A))
    (σ : SheafOfModules.unit (structureSheaf Y.toSchPseudofunctor) ⟶ F)
    (θ : F ⟶ G) (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let r := rationalSectionRepresentative.pullback φ hX hY F fPts hfPts hfPtsEq hPullDense
      (rationalSectionRepresentativeOfHom F σ)
    let t := rationalSectionRepresentative.pullback φ hX hY G fPts hfPts hfPtsEq hPullDense
      (rationalSectionRepresentativeOfHom G (σ ≫ θ))
    let P := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom ⋙
      Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism φ hY hX) ⋙
      SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv
    ∀ hr ht, t.sectionData.val (op ⟨W, ht⟩) =
      (P.map θ).val.app (op W) (r.sectionData.val (op ⟨W, hr⟩)) := by
  intro r t P hr ht
  let a := rationalSectionRepresentativeOfHom F σ
  let b := rationalSectionRepresentativeOfHom G (σ ≫ θ)
  let J := etaleTopology Y.toSchPseudofunctor
  let m := (sheafCompose J (CategoryTheory.forget AddCommGrpCat.{u + 1})).map
    ((SheafOfModules.toSheaf _).map
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).map θ))
  have hm : rationalSectionRepresentative.toSheafHom hY G b =
      rationalSectionRepresentative.toSheafHom hY F a ≫ m := by
    rw [rationalSectionRepresentative.toSheafHom.eq_def,
      rationalSectionRepresentative.toSheafHom.eq_def,
      ← Adjunction.homEquiv_naturality_right_symm]
    congr 1
  have ha := rationalSectionRepresentative.pullback_section_apply φ hX hY F fPts hfPts
    hfPtsEq hPullDense a W (fun _ _ _ => Set.mem_univ _) hr
  have hb := rationalSectionRepresentative.pullback_section_apply φ hX hY G fPts hfPts
    hfPtsEq hPullDense b W (fun _ _ _ => Set.mem_univ _) ht
  have hc := (inducedEtaleRingedToposMorphism φ hY hX).geometric.L.map_comp
    (rationalSectionRepresentative.toSheafHom hY F a) m
  have he := (congrArg (inducedEtaleRingedToposMorphism φ hY hX).geometric.L.map hm).trans hc
  let z := (Classical.choice (inverseImage_denseOpenSubterminal_unique φ hX hY fPts hfPtsEq
    a.1.1 a.1.2.1 W (fun _ _ _ => Set.mem_univ _))).default
  let x := ((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.map
    (rationalSectionRepresentative.toSheafHom hY F a)).hom.app (op W) z
  have hv := congrArg (fun f => (rationalSectionPullbackUnit φ hX hY G).app (op W)
    (f.hom.app (op W) z)) he
  have hn := congrArg (fun f => f.app (op W) x)
    (rationalSectionPullbackUnit_natural φ hX hY θ)
  exact hb.trans (hv.trans (hn.trans
    (congrArg (fun v => (P.map θ).val.app (op W) v) ha.symm)))

end HodgeAtoms.Stack

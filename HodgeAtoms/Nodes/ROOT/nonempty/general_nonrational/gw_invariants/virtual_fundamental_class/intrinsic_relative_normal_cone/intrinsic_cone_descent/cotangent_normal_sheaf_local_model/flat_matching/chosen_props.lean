module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chosen_flf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.qc_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma
public section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- The étale direct image of the chosen realization on a chart is finite
locally free for every finite locally free module on the base scheme. -/
theorem chartChosenDirectImageFlf
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (structureSheafCommRing (sliceExtension F))
      site.structureSheafAsSmall.{0, 1, 1})
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hX v) :
    let X := sliceExtension F
    let R := structureSheafCommRing.{0} X
    let T := site.structureSheafAsSmall.{0, 1, 1}
    let Charts := InducedCategory (AlgebraicSpaceEtaleObject X)
      (fun Z : SchemeChartEtaleObjectData X => Z.object)
    let q : Charts ⥤ AsSmall.{1} F.CoGrothendieck := schemeChartToBigFlat F ⋙ AsSmall.up
    let p : Charts ⥤ AlgebraicSpaceEtaleObject X := inducedFunctor _
    let b := q ⋙ (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    ∀
      (d : v.geometric.R ⋙ sheafToPresheaf (etaleTopology X) (Type 1) ⋙
          (Functor.whiskeringLeft _ _ _).obj p.op ≅
        sheafToPresheaf _ (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
      (Z : Charts)
      (dat : ∀ Z : Charts, ChartSliceData R T v (p.obj Z) (q.obj Z)
        (geometricChartComparison p q v.geometric d Z))
      (M : QuasicoherentSheaf (b.obj Z).left),
      Scheme.Modules.isFiniteLocallyFree (b.obj Z).left M.obj →
      let G := (flatSlice_vectorModuleRealization F site (q.obj Z)).choose_spec.choose.obj M
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (R.over (p.obj Z)))
        ((Sheaf.moduleDirectImage (dat Z).vA).obj G) := by
  intro X R T Charts q p b d Z dat M hM G
  let N : FiniteLocallyFreeSheaf (b.obj Z).left := ⟨M.obj, hM⟩
  let V := Sheaf.moduleDirectImage (dat Z).vA
  obtain ⟨e⟩ := flatSlice_chosen_iso F site (q.obj Z) M
  exact (SheafOfModules.isFiniteLocallyFree.{1,1,1} (ringCatSheaf (R.over (p.obj Z)))).prop_of_iso
    (V.mapIso e.symm) (chartEtaleRealizationFlf_of_canonical F hF hStk site hX v hv d Z dat N)

set_option backward.isDefEq.respectTransparency false in
/-- Both counits for transported chart coefficients are invertible. The target
is finite locally free and its direct image is finite locally free. -/
theorem chartChosenCoefficientProperties
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (structureSheafCommRing (sliceExtension F))
      site.structureSheafAsSmall.{0, 1, 1})
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hX v) :
    let X := sliceExtension F
    let R := structureSheafCommRing.{0} X
    let T := site.structureSheafAsSmall.{0, 1, 1}
    let Charts := InducedCategory (AlgebraicSpaceEtaleObject X)
      (fun Z : SchemeChartEtaleObjectData X => Z.object)
    let q : Charts ⥤ AsSmall.{1} F.CoGrothendieck := schemeChartToBigFlat F ⋙ AsSmall.up
    let p : Charts ⥤ AlgebraicSpaceEtaleObject X := inducedFunctor _
    let b := q ⋙ (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    ∀
      (d : v.geometric.R ⋙ sheafToPresheaf (etaleTopology X) (Type 1) ⋙
          (Functor.whiskeringLeft _ _ _).obj p.op ≅
        sheafToPresheaf _ (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
      (Z : Charts)
      (dat : ∀ Z : Charts, ChartSliceData R T v (p.obj Z) (q.obj Z)
        (geometricChartComparison p q v.geometric d Z))
      {Y : Scheme.{0}} (same : (b.obj Z).left = Y)
      (M G : QuasicoherentSheaf Y),
      Scheme.Modules.isFiniteLocallyFree Y G.obj →
    let toFlat : QuasicoherentSheaf Y ⥤ SheafOfModules.{1} (ringCatSheaf (T.over (q.obj Z))) :=
      same ▸ (flatSlice_vectorModuleRealization F site (q.obj Z)).choose_spec.choose
    let ε := Sheaf.modulePullbackDirectImageCounit (R.over (p.obj Z)) (T.over (q.obj Z)) (dat Z).vA
    IsIso (ε.app (toFlat.obj M)) ∧ IsIso (ε.app (toFlat.obj G)) ∧
      let H := toFlat.obj G
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (T.over (q.obj Z))) H ∧
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf (R.over (p.obj Z)))
          ((Sheaf.moduleDirectImage (dat Z).vA).obj H) := by
  refine fun d Z dat {Y} same => ?_
  subst Y
  refine fun M G hg => ?_
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact chartCounit_isIso_of_quasicoherent F hF hStk site hX v hv d Z (dat Z) M
  · exact chartCounit_isIso_of_quasicoherent F hF hStk site hX v hv d Z (dat Z) G
  · exact (chartChosenRealizationFlf F hF hStk site hX v hv d Z dat G hg).1
  · exact chartChosenDirectImageFlf F hF hStk site hX v hv d Z dat G hg

end HodgeAtoms.Stack.CotangentLocal

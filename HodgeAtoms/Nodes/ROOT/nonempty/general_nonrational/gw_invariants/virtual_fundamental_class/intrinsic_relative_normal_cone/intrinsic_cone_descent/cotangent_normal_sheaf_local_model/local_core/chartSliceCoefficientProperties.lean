module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chosen_props
public section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
theorem chartSliceCoefficientProperties
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
      site.structureSheafAsSmall.{0, 1, 1})
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hX v) :
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let R := structureSheafCommRing.{0} X
    let T := site.structureSheafAsSmall.{0, 1, 1}
    let Charts := InducedCategory (AlgebraicSpaceEtaleObject X)
      (fun Z : SchemeChartEtaleObjectData X => Z.object)
    let q := schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)
    let p : Charts ⥤ AlgebraicSpaceEtaleObject X := inducedFunctor _
    ∀
      (d : v.geometric.R ⋙ sheafToPresheaf (etaleTopology X) (Type 1) ⋙
          (Functor.whiskeringLeft _ _ _).obj p.op ≅
        sheafToPresheaf _ (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
      (Z : Charts)
      (dat : ∀ Z : Charts, ChartSliceData R T v Z.object (q.obj Z)
        (geometricChartComparison p q v.geometric d Z))
      {Y : Scheme.{0}} (same : (AsSmall.down.obj (q.obj Z)).base.left = Y)
      (M G : QuasicoherentSheaf Y),
      Scheme.Modules.isFiniteLocallyFree Y G.obj →
    let toFlat : QuasicoherentSheaf Y ⥤ SheafOfModules.{1} (ringCatSheaf (T.over (q.obj Z))) :=
      same ▸ (flatSlice_vectorModuleRealization F site (q.obj Z)).choose_spec.choose
    let ε := Sheaf.modulePullbackDirectImageCounit (R.over Z.object) (T.over (q.obj Z)) (dat Z).vA
    IsIso (ε.app (toFlat.obj M)) ∧ IsIso (ε.app (toFlat.obj G)) ∧
      let H := toFlat.obj G
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (T.over (q.obj Z))) H ∧
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf (R.over Z.object))
          ((Sheaf.moduleDirectImage (dat Z).vA).obj H) := by
  revert v hv
  dsimp only [StackOver.ofSlice, inducedFunctor]
  intro v hv
  have h := chartChosenCoefficientProperties F hF hStk site hX v hv
  dsimp only [StackOver.ofSlice, inducedFunctor] at h
  refine fun d Z dat {Y} same => ?_
  subst Y
  exact h d Z dat rfl

end HodgeAtoms.Stack.CotangentLocal

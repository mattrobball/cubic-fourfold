module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
universe w

set_option backward.isDefEq.respectTransparency false in
/-- Transport an augmented complex across a factorisation and change the
presentation of its degree-zero quotient before the second pullback. -/
theorem traceKernel_pasted_augmentation
    {C D B : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : Sheaf.RingedToposMorphism R S) (g : Sheaf.RingedToposMorphism S T)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    (p : RingedToposMorphism R T) (σ : RingedToposMorphism.Iso p (f.comp g))
    {M : SheafOfModules.{w} (ringCatSheaf R)}
    {N : SheafOfModules.{w} (ringCatSheaf S)}
    {X : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))}
    {Y : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))}
    (a : X ⟶ (DerivedCategory.singleFunctor _ 0).obj M)
    (c : (ringedToposTotalLeftPullback R S f).obj X ⟶ Y)
    (d : Y ⟶ (DerivedCategory.singleFunctor _ 0).obj N)
    (r : (modulePullback R S f).obj M ≅ N)
    (h : (ringedToposTotalLeftPullback R S f).map a ≫
      ringedToposSinglePullbackComparison f 0 M ≫
        (DerivedCategory.singleFunctor _ 0).map r.hom = c ≫ d) :
    let e := (modulePullbackTwoIso σ).app M ≪≫ (modulePullbackCompIso f g).app M
    let W := modulePullback S T g
    let P := ringedToposTotalLeftPullback S T g
    (ringedToposPastedPullbackComp f g p σ).inv.app X ≫ P.map c ≫
      P.map d ≫ ringedToposSinglePullbackComparison g 0 N ≫
      (DerivedCategory.singleFunctor _ 0).map ((W.mapIso r).symm ≪≫ e.symm).hom =
    (ringedToposTotalLeftPullback R T p).map a ≫ ringedToposSinglePullbackComparison p 0 M := by
  intro e W P
  have hnat := (ringedToposPastedPullbackComp f g p σ).inv.naturality a
  dsimp only [CategoryTheory.Functor.comp_map] at hnat
  have hsingle := traceKernel_single_paste f g p σ 0 M
  dsimp only [W, P, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_inv]
  rw [← Category.assoc _ _ (ringedToposSinglePullbackComparison g 0 N ≫ _),
    ← CategoryTheory.Functor.map_comp, ← h, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc,
    ← Category.assoc, ← hnat, Category.assoc]
  rw [← Category.assoc _ (ringedToposSinglePullbackComparison g 0 N) _,
    ringedToposSinglePullbackComparison_naturality, Category.assoc,
    ← CategoryTheory.Functor.map_comp, ← Category.assoc ((modulePullback S T g).map r.hom),
    ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp, hsingle]

end HodgeAtoms.Stack

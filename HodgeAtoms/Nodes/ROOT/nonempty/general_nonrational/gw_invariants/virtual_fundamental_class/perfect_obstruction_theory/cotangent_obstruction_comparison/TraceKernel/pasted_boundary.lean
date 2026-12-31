module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pasted_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.inverse_augmentation
public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
universe w

set_option backward.isDefEq.respectTransparency false in
/-- A negative boundary computed on an intermediate presentation, after
pasting, is the negative boundary for the direct cotangent pullback. -/
theorem traceKernel_pasted_boundary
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
    {A : Sheaf J CommRingCat.{w}} {A' : Sheaf K CommRingCat.{w}}
    {A'' : Sheaf H CommRingCat.{w}}
    (ψ : A ⟶ R) (ψm ψ₀ : A' ⟶ S) (q : A'' ⟶ T) (he : ψm = ψ₀)
    (a : (ringedInverseImage f.geometric).obj A ⟶ A')
    (b : (ringedInverseImage g.geometric).obj A' ⟶ A'')
    (l : (ringedInverseImage p.geometric).obj A ⟶ A'')
    (hl : l = (RingedToposMorphism.inverseImageTwoMorphismComparison σ.toGeometricIso).hom.app A ≫
      (RingedToposMorphism.inverseImageCompositionComparison f.geometric g.geometric).hom.app A ≫
      (ringedInverseImage g.geometric).map a ≫ b)
    (hf : (ringedInverseImage f.geometric).map ψ ≫ f.structureMap = a ≫ ψ₀)
    (hg : (ringedInverseImage g.geometric).map ψm ≫ g.structureMap = b ≫ q)
    (hp : (ringedInverseImage p.geometric).map ψ ≫ p.structureMap = l ≫ q) :
    let M := (sheafDifferentialPair ψ).1
    let N := (sheafDifferentialPair ψ₀).1
    let e := (modulePullbackTwoIso σ).app M ≪≫ (modulePullbackCompIso f g).app M
    let W := modulePullback S T g
    let P := ringedToposTotalLeftPullback S T g
    let α := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique ψ).choose
    let β := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique ψ₀).choose
    ∀ (η : (modulePullback R S f).obj M ≅ N),
      (ringedToposTotalLeftPullback R S f).map α ≫ ringedToposSinglePullbackComparison f 0 M ≫
        (DerivedCategory.singleFunctor _ 0).map η.hom =
        ringedToposCotangentMap ψ ψ₀ f a hf ≫ β →
    ∀ {V : SheafOfModules.{w} (ringCatSheaf S)} (v : V ≅ N)
      {Z : DerivedCategory (SheafOfModules.{w} (ringCatSheaf T))}
      (x : DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap q) ⟶ Z)
      (δ : (DerivedCategory.singleFunctor _ 0).obj ((modulePullback R T p).obj M) ⟶ Z),
      ringedToposCotangentMap ψm q g b hg ≫ x =
        -((P.map (DerivedCategory.Q.map (eqToHom (congrArg cotangentCochainComplexOfSheafMap he)) ≫
          β ≫ (DerivedCategory.singleFunctor _ 0).map v.inv) ≫
          ringedToposSinglePullbackComparison g 0 V ≫
          (DerivedCategory.singleFunctor _ 0).map
            (W.mapIso v ≪≫ ((W.mapIso η).symm ≪≫ e.symm)).hom) ≫ δ) →
      ringedToposCotangentMap ψ q p l hp ≫ x =
        -(((ringedToposTotalLeftPullback R T p).map α ≫
          ringedToposSinglePullbackComparison p 0 M) ≫ δ) := by
  subst ψm
  intro M N e W P α β η hη V v Z x δ hx
  have ht := traceKernel_pasted_augmentation f g p σ α (ringedToposCotangentMap ψ ψ₀ f a hf)
    (β ≫ (DerivedCategory.singleFunctor _ 0).map v.inv) (η ≪≫ v.symm) (by
      rw [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.map_comp,
        ← Category.assoc, ← Category.assoc, Category.assoc _ _ ((DerivedCategory.singleFunctor _ 0).map η.hom),
        hη, Category.assoc])
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
    CategoryTheory.Functor.mapIso_inv, Category.assoc] at hx
  simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_inv, Iso.trans_inv,
    Iso.symm_inv, CategoryTheory.Functor.map_comp, Category.assoc] at ht
  rw [ringedToposCotangentMap_paste (σP := σ) hl hf hg hp, Category.assoc, Category.assoc, hx,
    Preadditive.comp_neg, Preadditive.comp_neg, ← ht]
  simp only [Category.assoc, CategoryTheory.Functor.map_comp, P, W, e, M, Iso.trans_inv]

end HodgeAtoms.Stack

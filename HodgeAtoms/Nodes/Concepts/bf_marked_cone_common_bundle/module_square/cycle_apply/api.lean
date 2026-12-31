module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.projected_class.api
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.projected_class.api
public section
set_option autoImplicit false
set_option synthInstance.maxSize 512
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (f : Sheaf.RingedToposMorphism R S) [(Sheaf.modulePullback R S f).Additive]


  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

open CategoryTheory.Sheaf

set_option backward.isDefEq.respectTransparency false in
/-- For an isomorphism of the underlying objects, the signed transport
equation compares the two cycle classes by the forward dual comparison. -/
theorem markedCycleTransportApply
    (G : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S))
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (i : Sheaf.modulePullback R S f ≅ G)
    {M : SheafOfModules.{w} (ringCatSheaf R)} {N : SheafOfModules.{w} (ringCatSheaf S)}
    (m : (modulePullback R S f).obj M ⟶ N)
    (X₀ : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (Z₀ : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ)
    (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (Z : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ)
    (γ : X₀ ≅ (sheafCochainDual R).obj (op X))
    (γ' : Z₀ ≅ (sheafCochainDual S).obj (op Z))
    (x : M ⟶ X₀.X 1) (z : N ⟶ Z₀.X 1)
    (hx : x ≫ X₀.d 1 2 = 0) (hz : z ≫ Z₀.d 1 2 = 0) :
    let L := ringedToposTotalLeftPullback R S f
    let Q := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))
    let Q' := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))
    ∀ {Y : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))}
      {Y' : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))}
      (b : L.obj Y ≅ Y') (a : L ≅ G.mapDerivedCategory)
      (y : Y ⟶ Q.obj X) (y' : Y' ⟶ Q'.obj Z),
    MarkedCycleTransport R S f G i m X₀ Z₀ X Z γ γ' x z hx hz b.hom a y y' →
    letI := derived_monoidal_structure R
    letI := derived_monoidal_structure S
    letI := (derivedSheafMonoidalClosed R).some
    letI := (derivedSheafMonoidalClosed S).some
    letI : L.Monoidal := (pullback_symmetric_monoidal R S f).toMonoidal
    let H := DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf R)) 1
    let H' := DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) 1
    let t := Q.map γ.hom ≫ derivedDualEvaluation R X ≫ (pre y).app (𝟙_ _)
    let t' := Q'.map γ'.hom ≫ derivedDualEvaluation S Z ≫ (pre y').app (𝟙_ _)
    ∀ (u : M ⟶ H.obj ((ihom Y).obj (𝟙_ _))) (v : N ⟶ H'.obj ((ihom Y').obj (𝟙_ _))),
    u = derivedCycleClass X₀ x hx ≫ H.map t →
    v = derivedCycleClass Z₀ z hz ≫ H'.map t' →
    G.map u ≫ (G.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app ((ihom Y).obj (𝟙_ _)) ≫
      H'.map (a.inv.app ((ihom Y).obj (𝟙_ _)) ≫ monoidalInternalDualComparison L Y ≫
        (pre b.inv).app (𝟙_ _)) =
    (i.inv.app M ≫ m) ≫ v := by
  intro L Q Q' Y Y' b a y y' h H H' t t' u v hu hv
  letI := derived_monoidal_structure R
  letI := derived_monoidal_structure S
  letI := (derivedSheafMonoidalClosed R).some
  letI := (derivedSheafMonoidalClosed S).some
  letI : L.Monoidal := (pullback_symmetric_monoidal R S f).toMonoidal
  unfold MarkedCycleTransport at h
  change i.hom.app M ≫ G.map (derivedCycleClass X₀ x hx ≫ H.map t) ≫
      (G.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app ((ihom Y).obj (𝟙_ _)) ≫
        H'.map (a.inv.app ((ihom Y).obj (𝟙_ _)) ≫ monoidalInternalDualComparison L Y) =
      m ≫ derivedCycleClass Z₀ z hz ≫ H'.map (t' ≫ (pre b.hom).app (𝟙_ _)) at h
  rw [← hu, H'.map_comp t', ← Category.assoc (derivedCycleClass Z₀ z hz), ← hv] at h
  apply (cancel_epi (i.hom.app M)).mp
  rw [Category.assoc (i.inv.app M), i.hom_inv_id_app_assoc,
    ← Category.assoc (a.inv.app _), H'.map_comp, reassoc_of% h,
    ← H'.map_comp, ← NatTrans.comp_app, ← pre_map, b.inv_hom_id, pre_id]
  simp

end HodgeAtoms.Stack

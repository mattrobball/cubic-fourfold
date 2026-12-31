module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.dual_reindex
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.cycle_square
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
/-- A square on the underlying cotangent maps transports the signed class
of a section through the comparison on homology. -/
theorem markedClassReindex
    (G : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S))
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (i : Sheaf.modulePullback R S f ≅ G)
    (X X₀ : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (Z Z₀ : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ)
    (γ : X₀ ≅ (sheafCochainDual R).obj (op X))
    (γ' : Z₀ ≅ (sheafCochainDual S).obj (op Z)) :
    letI : (Sheaf.modulePullback R S f).Monoidal := Sheaf.modulePullbackMonoidal R S f
    let Fc := (Sheaf.modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)
    let r : ((sheafCochainDual R).obj (op X)).X 1 ≅ (ihom (X.X (-1))).obj (𝟙_ _) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1
    let t : ((sheafCochainDual S).obj (op (Fc.obj X))).X 1 ≅
        (ihom ((Sheaf.modulePullback R S f).obj (X.X (-1)))).obj (𝟙_ _) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1
    ∀ (q : Fc.obj X ≅ Z),
    ∀ {M : SheafOfModules.{w} (ringCatSheaf R)} {N : SheafOfModules.{w} (ringCatSheaf S)} (x : M ⟶ X₀.X 1) (z : N ⟶ Z₀.X 1)
      (j : M ⟶ (ihom (X.X (-1))).obj (𝟙_ _))
      (k : N ⟶ (ihom ((Sheaf.modulePullback R S f).obj (X.X (-1)))).obj (𝟙_ _)),
      x ≫ γ.hom.f 1 ≫ r.hom = -j →
      z ≫ γ'.hom.f 1 ≫ ((sheafCochainDual S).map q.hom.op).f 1 ≫ t.hom = -k →
    ∀ (m : (Sheaf.modulePullback R S f).obj M ⟶ N),
      m ≫ k = (Sheaf.modulePullback R S f).map j ≫
        monoidalInternalDualComparison (Sheaf.modulePullback R S f) (X.X (-1)) →
    ∀ (hx : x ≫ X₀.d 1 2 = 0) (hz : z ≫ Z₀.d 1 2 = 0),
    letI := derived_monoidal_structure R
    letI := derived_monoidal_structure S
    letI := (derivedSheafMonoidalClosed R).some
    letI := (derivedSheafMonoidalClosed S).some
    letI : (ringedToposTotalLeftPullback R S f).Monoidal :=
      (pullback_symmetric_monoidal R S f).toMonoidal
    let L := ringedToposTotalLeftPullback R S f
    let Q := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))
    let Q' := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))
    let c := ringedToposPullbackCochainComparison R S f
    ∀ {Y : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))}
      {Y' : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))}
      (y : Y ⟶ Q.obj X) (y' : Y' ⟶ Q'.obj Z) (b : L.obj Y ⟶ Y'),
      L.map y ≫ c.app X ≫ Q'.map q.hom = b ≫ y' →
    ∀ (a : L ≅ G.mapDerivedCategory),
      a.hom.app (Q.obj X₀) = c.app X₀ ≫ Q'.map
        ((NatTrans.mapHomologicalComplex i.hom (ComplexShape.up ℤ)).app X₀) ≫
          G.mapDerivedCategoryFactors.inv.app X₀ →
    let H := DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf R)) 1
    let H' := DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) 1
    let e := Q.map γ.hom ≫ derivedDualEvaluation R X ≫ (pre y).app (𝟙_ _)
    let e' := Q'.map γ'.hom ≫ derivedDualEvaluation S Z ≫ (pre y').app (𝟙_ _)
    i.hom.app M ≫ G.map (derivedCycleClass X₀ x hx ≫ H.map e) ≫
      (G.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app ((ihom Y).obj (𝟙_ _)) ≫
        H'.map (a.inv.app ((ihom Y).obj (𝟙_ _)) ≫ monoidalInternalDualComparison L Y) =
      m ≫ derivedCycleClass Z₀ z hz ≫ H'.map (e' ≫ (pre b).app (𝟙_ _)) := by
  intro Fc r t q M N x z j k h₁ h₂ m hm hx hz L Q Q' c Y Y' y y' b hb a ha H H' e e'
  let := derived_monoidal_structure R
  let := derived_monoidal_structure S
  let := (derivedSheafMonoidalClosed R).some
  let := (derivedSheafMonoidalClosed S).some
  let : L.Monoidal := (pullback_symmetric_monoidal R S f).toMonoidal
  refine (markedDualReindex R S f X X₀ Z Z₀ γ γ' q).elim fun w hw => ?_
  exact markedCycleSquare i L a X₀ Z₀ (c.app X₀) ha w e (e' ≫ (pre b).app (𝟙_ _))
    (monoidalInternalDualComparison L Y) (hw.2 y y' b hb) x z hx hz m
    (hw.1 x z j k h₁ h₂ m hm)

end HodgeAtoms.Stack

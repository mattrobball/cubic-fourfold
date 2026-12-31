module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.class_reindex
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.signed_reindex.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.projected_square.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.double_reindex.api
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
/-- Compatibility of degree-one cycles with the two comparison maps on
duals, one on modules and one in the derived category. -/
def MarkedCycleTransport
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
      (b : L.obj Y ⟶ Y') (a : L ≅ G.mapDerivedCategory)
      (y : Y ⟶ Q.obj X) (y' : Y' ⟶ Q'.obj Z), Prop := by
  intro L Q Q' Y Y' b a y y'
  letI := derived_monoidal_structure R
  letI := derived_monoidal_structure S
  letI := (derivedSheafMonoidalClosed R).some
  letI := (derivedSheafMonoidalClosed S).some
  letI : (ringedToposTotalLeftPullback R S f).Monoidal :=
    (pullback_symmetric_monoidal R S f).toMonoidal
  exact (
    let H := DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf R)) 1
    let H' := DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) 1
    let t := Q.map γ.hom ≫ derivedDualEvaluation R X ≫ (pre y).app (𝟙_ _)
    let t' := Q'.map γ'.hom ≫ derivedDualEvaluation S Z ≫ (pre y').app (𝟙_ _)
    i.hom.app M ≫
      G.map (derivedCycleClass X₀ x hx ≫ H.map t) ≫
      (G.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app ((ihom Y).obj (𝟙_ _)) ≫
        H'.map (a.inv.app ((ihom Y).obj (𝟙_ _)) ≫ monoidalInternalDualComparison L Y) =
      m ≫ derivedCycleClass Z₀ z hz ≫
        H'.map (t' ≫ (pre b).app (𝟙_ _)))

set_option backward.isDefEq.respectTransparency false in
/-- A square on the underlying cotangent maps transports the signed class
of a section through the comparison on homology. -/
theorem markedCycleOfSquare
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
    MarkedCycleTransport R S f G i m X₀ Z₀ X Z γ γ' x z hx hz b a y y' := by
  intro Fc r t q M N x z j k hj hk m hm hx hz L Q Q' c Y Y' y y' b hb a ha
  exact markedClassReindex R S f G i X X₀ Z Z₀ γ γ' q x z j k hj hk m hm hx hz y y' b hb a ha

set_option backward.isDefEq.respectTransparency false in
/-- The sign on degree one cancels on the two charts, leaving just the
monoidal comparison on the dual of the identified conormal modules. -/
theorem markedProjectedClass
    {C₁ C₂ : Type w} [SmallCategory C₁] [SmallCategory C₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J₂ AddCommGrpCat.{w}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {T : Sheaf J₁ CommRingCat.{w}} {T' : Sheaf J₂ CommRingCat.{w}}
    {v : RingedToposMorphism T R} {v' : RingedToposMorphism T' S}
    [(modulePullback T R v).Additive] [(modulePullback T' S v').Additive]
    {M P : SheafOfModules.{w} (ringCatSheaf R)} {N P' : SheafOfModules.{w} (ringCatSheaf S)}
    {d : M ⟶ P} {d' : N ⟶ P'}
    (Ξ : TwoTermDualData T R v d) (Ξ' : TwoTermDualData T' S v' d')
    (hp : IsZero P) (hp' : IsZero P')
    (G : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S))
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (i : Sheaf.modulePullback R S f ≅ G)
    (e : (modulePullback R S f).obj M ≅ N) :
    letI : (modulePullback R S f).Monoidal := modulePullbackMonoidal R S f
    let A := SheafOfModules.{w} (ringCatSheaf R)
    let B := SheafOfModules.{w} (ringCatSheaf S)
    let X := (cochainDoubleFunctor A (-1)).obj (Arrow.mk d)
    let Z := (cochainDoubleFunctor B (-1)).obj (Arrow.mk d')
    let u := Arrow.mk ((internalHom.flip.obj (𝟙_ A)).map d.op)
    let u' := Arrow.mk ((internalHom.flip.obj (𝟙_ B)).map d'.op)
    let X₀ := (cochainDoubleFunctor A 0).obj u
    let Z₀ := (cochainDoubleFunctor B 0).obj u'
    let x : SheafOfModules.dual M ⟶ X₀.X 1 := doubleInclusion u
    let z : SheafOfModules.dual N ⟶ Z₀.X 1 := doubleInclusion u'
    let hx : x ≫ X₀.d 1 2 = 0 := doubleInclusion_d u
    let hz : z ≫ Z₀.d 1 2 = 0 := doubleInclusion_d u'
    let F := modulePullback R S f
    let L := ringedToposTotalLeftPullback R S f
    let Q := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))
    let Q' := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))
    let c := ringedToposPullbackCochainComparison R S f
    ∀ {Y : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))}
      {Y' : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))}
      (y : Y ⟶ Q.obj X) (y' : Y' ⟶ Q'.obj Z) (b : L.obj Y ⟶ Y'),
      L.map (y ≫ Q.map (markedDoubleProjection d hp).choose.hom) ≫
        derivedSingleCochainComparison F L c (-1) M ≫
          (DerivedCategory.singleFunctor B (-1)).map e.hom =
          b ≫ y' ≫ Q'.map (markedDoubleProjection d' hp').choose.hom →
    ∀ (a : L ≅ G.mapDerivedCategory),
      a.hom.app (Q.obj X₀) = c.app X₀ ≫ Q'.map
        ((NatTrans.mapHomologicalComplex i.hom (ComplexShape.up ℤ)).app X₀) ≫
          G.mapDerivedCategoryFactors.inv.app X₀ →
    let m := monoidalInternalDualComparison F M ≫ (pre e.inv).app (𝟙_ B)
    MarkedCycleTransport R S f G i m X₀ Z₀ X Z Ξ.dualIso.symm Ξ'.dualIso.symm x z hx hz b a y y' := by
  intro A B X Z u u' X₀ Z₀ x z hx hz F L Q Q' c Y Y' y y' b hb a ha m
  refine (markedDoubleReindex F d d' hp hp' e).elim fun q hq => ?_
  have hq' := markedProjectedSquare F L c d d' hp hp' e.hom q.hom hq y y' b _ _ rfl rfl hb
  refine (markedSignedReindex R S f Ξ Ξ' e q hq).elim fun j h => ?_
  refine h.elim fun k hk => ?_
  exact markedCycleOfSquare R S f G i X X₀ Z Z₀ Ξ.dualIso.symm Ξ'.dualIso.symm q
    x z j k hk.1 hk.2.1 m hk.2.2 hx hz y y' b hq' a ha

end HodgeAtoms.Stack

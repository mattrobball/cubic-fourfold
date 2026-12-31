module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.dual_reindex_one
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.realization_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization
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
/-- A change of complex induces a comparison of signed duals which
simultaneously transports the cycle and realizes the derived evaluation square. -/
theorem markedDualReindex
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
    ∃ w : Fc.obj X₀ ⟶ Z₀,
    (∀ {M : SheafOfModules.{w} (ringCatSheaf R)} {N : SheafOfModules.{w} (ringCatSheaf S)} (x : M ⟶ X₀.X 1) (z : N ⟶ Z₀.X 1)
      (j : M ⟶ (ihom (X.X (-1))).obj (𝟙_ _))
      (k : N ⟶ (ihom ((Sheaf.modulePullback R S f).obj (X.X (-1)))).obj (𝟙_ _)),
      x ≫ γ.hom.f 1 ≫ r.hom = -j →
      z ≫ γ'.hom.f 1 ≫ ((sheafCochainDual S).map q.hom.op).f 1 ≫ t.hom = -k →
    ∀ (m : (Sheaf.modulePullback R S f).obj M ⟶ N),
      m ≫ k = (Sheaf.modulePullback R S f).map j ≫
        monoidalInternalDualComparison (Sheaf.modulePullback R S f) (X.X (-1)) →
      (Sheaf.modulePullback R S f).map x ≫ w.f 1 = m ≫ z) ∧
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
      L.map (Q.map γ.hom ≫ derivedDualEvaluation R X ≫ (pre y).app (𝟙_ _)) ≫
        monoidalInternalDualComparison L Y =
          c.app X₀ ≫ Q'.map w ≫
            (Q'.map γ'.hom ≫ derivedDualEvaluation S Z ≫ (pre y').app (𝟙_ _)) ≫
              (pre b).app (𝟙_ _) := by
  intro Fc r t q
  let i := γ' ≪≫ (sheafCochainDual S).mapIso q.op
  let p := Fc.map γ.hom ≫ pullbackCochainDualComparison R S f X
  let w := p ≫ i.inv
  have hw : p = w ≫ γ'.hom ≫ (sheafCochainDual S).map q.hom.op := by
    change p = (p ≫ i.inv) ≫ i.hom
    rw [Category.assoc, i.inv_hom_id, Category.comp_id]
  refine ⟨w, markedDualReindexOne R S f X X₀ Z Z₀ γ γ' q w hw, ?_⟩
  intro L Q Q' c Y Y' y y' b hb
  exact isDerivedCochainDualEvaluation_restrict f X X₀ Z Z₀ γ.hom γ'.hom w q.hom hw y y' b hb
    _ (isDerivedCochainDualEvaluation_derivedDualEvaluation R X)
    _ (isDerivedCochainDualEvaluation_derivedDualEvaluation S Z)

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.flat_pullback_single
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_tensor_attach
universe w
public section
namespace HodgeAtoms.Stack
open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

@[blueprint "HodgeAtoms.Stack.flatSingleTensorCoefficientMap"]
noncomputable def flatSingleTensorCoefficientMap
    {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w})
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    (V : SheafOfModules.{w} (ringCatSheaf R)) (hV : _root_.Flat R V) (j : ℤ) :
    let A := SheafOfModules.{w} (ringCatSheaf R)
    letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
    letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
    ∀ (N : A) {X : DerivedCategory A}, (X ⟶ (DerivedCategory.singleFunctor A j).obj N) →
      ((DerivedCategory.singleFunctor A 0).obj V ⊗ X ⟶
        (DerivedCategory.singleFunctor A j).obj (V ⊗ N)) := by
  intro A
  letI := TauCeti.SheafOfModules.monoidalPreadditive R
  letI := derived_monoidal_structure R
  intro N X p
  exact ((DerivedCategory.singleFunctor A 0).obj V ◁ p) ≫
    (flatSingleTensorComparison R V hV j).choose_spec.choose.hom.app N

open CategoryTheory.Sheaf Functor.OplaxMonoidal

@[blueprint "HodgeAtoms.Stack.flatSingleTensorCoefficientMap_pullback"]
theorem flatSingleTensorCoefficientMap_pullback
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (g : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    {V N : SheafOfModules.{w} (ringCatSheaf R)}
    {V' N' : SheafOfModules.{w} (ringCatSheaf S)}
    (hV : _root_.Flat R V) (hV' : _root_.Flat S V')
    (a : (modulePullback R S g).obj V ⟶ V')
    (b : (modulePullback R S g).obj N ⟶ N') (n : ℤ) :
    let A := SheafOfModules.{w} (ringCatSheaf R)
    let B := SheafOfModules.{w} (ringCatSheaf S)
    letI := TauCeti.SheafOfModules.monoidalPreadditive R
    letI := TauCeti.SheafOfModules.monoidalPreadditive S
    letI := derived_monoidal_structure R
    letI := derived_monoidal_structure S
    letI := moduleDirectImageLaxMonoidal R S g
    letI := modulePullbackMonoidal R S g
    letI : (ringedToposTotalLeftPullback R S g).Monoidal :=
      (pullback_symmetric_monoidal R S g).toMonoidal
    let L := ringedToposTotalLeftPullback R S g
    let F := modulePullback R S g
    let W := (DerivedCategory.singleFunctor A 0).obj V
    let W' := (DerivedCategory.singleFunctor B 0).obj V'
    ∀ {X : DerivedCategory A} {X' : DerivedCategory B}
      (p : X ⟶ (DerivedCategory.singleFunctor A n).obj N)
      (q : X' ⟶ (DerivedCategory.singleFunctor B n).obj N')
      (l : L.obj X ⟶ X') (t : F.obj (V ⊗ N) ⟶ V' ⊗ N'),
      t = δ F V N ≫ (a ⊗ₘ b) →
      L.map p ≫ ringedToposSinglePullbackComparison g n N ≫
        (DerivedCategory.singleFunctor B n).map b = l ≫ q →
      L.map (flatSingleTensorCoefficientMap R V hV n N p) ≫ ringedToposSinglePullbackComparison g n (V ⊗ N) ≫
        (DerivedCategory.singleFunctor B n).map t =
      δ L W X ≫
        ((ringedToposSinglePullbackComparison g 0 V ≫ (DerivedCategory.singleFunctor B 0).map a) ⊗ₘ l) ≫
        flatSingleTensorCoefficientMap S V' hV' n N' q := by
  exact dmTraceKernel_singleTensor_attach R S g hV hV' a b n

@[blueprint "HodgeAtoms.Stack.dmTraceKernel_tensor_test_eq"]
theorem dmTraceKernel_tensor_test_eq
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (φ : Sheaf.RingedToposMorphism R S)
    (V : SheafOfModules.{w} (ringCatSheaf S)) (i : ℤ) :
    let A := SheafOfModules.{w} (ringCatSheaf R)
    let B := SheafOfModules.{w} (ringCatSheaf S)
    letI : MonoidalPreadditive B := TauCeti.SheafOfModules.monoidalPreadditive S
    letI : MonoidalCategory (DerivedCategory B) := derived_monoidal_structure S
    let F := Sheaf.modulePullback R S φ
    let L := Sheaf.ringedToposTotalLeftPullback R S φ
    let W := (DerivedCategory.singleFunctor B 0).obj V
    ∀ (H : ∃ hV : _root_.Flat S V,
      let c := (flatSingleTensorComparison S V hV i).choose_spec.choose
      ∃ e : (DerivedCategory.singleFunctor A i ⋙ L) ⋙ tensorLeft W ≅
        F ⋙ tensorLeft V ⋙ DerivedCategory.singleFunctor B i,
        ∀ M, e.hom.app M = (W ◁ ringedToposSinglePullbackComparison φ i M) ≫
          c.hom.app (F.obj M)) (M : A),
      H.choose_spec.choose.hom.app M = flatSingleTensorCoefficientMap S V H.choose i
        (F.obj M) (ringedToposSinglePullbackComparison φ i M) := by
  intro A B F L W H M
  exact H.choose_spec.choose_spec M

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.flat_single_tensor

universe w
public section
namespace HodgeAtoms.Stack
open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

@[blueprint "HodgeAtoms.Stack.dmTraceKernel_resolved_tensor"]
theorem dmTraceKernel_resolved_tensor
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
    let K := (CochainComplex.singleFunctor A 0).obj V
    let S := CochainComplex.singleFunctor A j
    let Q := DerivedCategory.Q (C := A)
    let e := (flatSingleTensorComparison R V hV j).choose_spec.choose
    ∀ (M : A) (X Y : CochainComplex A ℤ) (hX : X.IsKFlat ∧ ∀ i, _root_.Flat R (X.X i))
      (hY : Y.IsKFlat ∧ ∀ i, _root_.Flat R (Y.X i)) (a : X ⟶ K) (b : Y ⟶ S.obj M),
      (Q.map a ⊗ₘ Q.map b) ≫ e.hom.app M =
        (ringedSiteDerivedFlatTensorIso R X Y hX hY).hom ≫
          Q.map (HomologicalComplex.tensorHom a b) ≫
          Q.map ((((curriedTensor A).mapBifunctorSingleRowZeroNatIso V).app (S.obj M) ≪≫
            (HomologicalComplex.singleMapHomologicalComplex (tensorLeft V)
              (ComplexShape.up ℤ) j).app M).hom) := by
  intro A
  letI := TauCeti.SheafOfModules.monoidalPreadditive R
  letI := derived_monoidal_structure R
  letI := (SchemeFlatCochain.sourceData R).monoidal
  intro K S Q e M X Y hX hY a b
  have he := (flatSingleTensorComparison R V hV j).choose_spec.choose_spec M Y hY b
  have ha := ringedSiteDerivedFlatTensorIso_naturality R a (𝟙 Y) hX hY
    (flatSingleTensorComparison R V hV j).choose hY
  rw [CategoryTheory.Functor.map_id, tensorHom_id] at ha
  rw [tensorHom_def, Category.assoc]
  erw [he, ← Category.assoc, ha, Category.assoc, ← Category.assoc (Q.map _),
    ← Q.map_comp]
  have ht : HomologicalComplex.tensorHom a (𝟙 Y) ≫ (K ◁ b) =
      HomologicalComplex.tensorHom a b := by
    change (a ⊗ₘ 𝟙 Y) ≫ (K ◁ b) = a ⊗ₘ b
    rw [tensorHom_id, tensorHom_def]
  rw [ht]

end HodgeAtoms.Stack

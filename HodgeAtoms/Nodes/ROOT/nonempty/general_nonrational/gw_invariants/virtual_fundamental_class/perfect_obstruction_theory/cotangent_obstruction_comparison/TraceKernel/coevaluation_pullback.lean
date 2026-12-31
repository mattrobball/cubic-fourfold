module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_tensor_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.derived_pullback_unit_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open TauCeti.SheafOfModules (ringCatSheaf)
universe w
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- If a map from the derived unit to the tensor of two single complexes represents a module coevaluation, its pullback represents the ordinary monoidal pullback of that coevaluation under the single comparisons. The first module and its pullback are flat. -/
theorem dmTraceKernel_single_coevaluation_pullback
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
    (hV : _root_.Flat R V) (hW : _root_.Flat S ((modulePullback R S g).obj V)) :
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
    let Q := DerivedCategory.singleFunctor A 0
    let T := DerivedCategory.singleFunctor B 0
    let e := (flatSingleTensorComparison R V hV 0).choose_spec.choose
    let f := (flatSingleTensorComparison S (F.obj V) hW 0).choose_spec.choose
    let u : 𝟙_ (DerivedCategory A) ⟶ Q.obj (𝟙_ A) :=
      (DerivedCategory.quotientCompQhIso A).hom.app
        (HomologicalComplex.tensorUnit A (ComplexShape.up ℤ))
    let v : 𝟙_ (DerivedCategory B) ⟶ T.obj (𝟙_ B) :=
      (DerivedCategory.quotientCompQhIso B).hom.app
        (HomologicalComplex.tensorUnit B (ComplexShape.up ℤ))
    ∀ (x : 𝟙_ (DerivedCategory A) ⟶ Q.obj V ⊗ Q.obj N) (a : 𝟙_ A ⟶ V ⊗ N),
      x ≫ e.hom.app N = u ≫ Q.map a →
      ε L ≫ L.map x ≫ δ L (Q.obj V) (Q.obj N) ≫
        (ringedToposSinglePullbackComparison g 0 V ⊗ₘ ringedToposSinglePullbackComparison g 0 N) ≫
        f.hom.app (F.obj N) =
      v ≫ T.map (ε F ≫ F.map a ≫ δ F V N) := by
  intro A B
  letI := TauCeti.SheafOfModules.monoidalPreadditive R
  letI := TauCeti.SheafOfModules.monoidalPreadditive S
  letI := derived_monoidal_structure R
  letI := derived_monoidal_structure S
  letI := moduleDirectImageLaxMonoidal R S g
  letI := modulePullbackMonoidal R S g
  letI : (ringedToposTotalLeftPullback R S g).Monoidal :=
    (pullback_symmetric_monoidal R S g).toMonoidal
  intro L F Q T e f u v x a hx
  have ht := dmTraceKernel_singleTensor_pullback R S g (N := N) hV hW (𝟙 _) (𝟙 _) 0
  simp only [id_tensorHom_id, Category.comp_id, CategoryTheory.Functor.map_id] at ht
  have hu : ε L ≫ L.map u ≫ ringedToposSinglePullbackComparison g 0 (𝟙_ A) ≫
      T.map (η F) = v := totalPullback_unit_singleComparison g
  have hn := ringedToposSinglePullbackComparison_naturality g 0 a
  rw [← ht, ← Category.assoc (L.map x), ← CategoryTheory.Functor.map_comp, hx,
    CategoryTheory.Functor.map_comp, Category.assoc, ← Category.assoc (L.map (Q.map a)),
    hn, Category.assoc, ← hu]
  simp only [Category.assoc, CategoryTheory.Functor.map_comp]
  rw [← Category.assoc (T.map (η F)) (T.map (ε F)), ← T.map_comp (η F) (ε F), Functor.Monoidal.η_ε, T.map_id, Category.id_comp]

end HodgeAtoms.Stack

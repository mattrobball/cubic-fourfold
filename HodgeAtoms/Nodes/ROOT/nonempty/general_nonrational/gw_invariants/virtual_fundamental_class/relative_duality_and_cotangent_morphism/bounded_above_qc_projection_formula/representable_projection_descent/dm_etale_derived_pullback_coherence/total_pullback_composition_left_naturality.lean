module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api

public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]

/-- Naturality of the total derived composition comparison in the first morphism: for an
invertible ring-compatible 2-morphism `e : A ≅ A'` and any invertible ring-compatible 2-morphism
`e' : A ⋙ B ≅ A' ⋙ B` whose inverse-image part is the whiskering of that of `e` by the inverse
image of `B`, the comparison of `e'` followed by the composition comparison for `(A', B)` is the
composition comparison for `(A, B)` followed by the comparison of `e` whiskered by `LB^*`. -/
@[blueprint "total_pullback_composition_left_naturality"]
theorem totalPullbackCompositionComparison_left_naturality
    {A A' : RingedToposMorphism R S} (B : RingedToposMorphism S T)
    [(modulePullback R S A).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S A).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R S A').Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S A').mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback S T B).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback S T B).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R T (RingedToposMorphism.comp A B)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R T (RingedToposMorphism.comp A B)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R T (RingedToposMorphism.comp A' B)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R T (RingedToposMorphism.comp A' B)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (e : RingedToposMorphism.Iso A A')
    (e' : RingedToposMorphism.Iso (RingedToposMorphism.comp A B) (RingedToposMorphism.comp A' B))
    (he : e'.toGeometricIso.alpha =
      Functor.isoWhiskerRight e.toGeometricIso.alpha B.geometric.L) :
    totalPullbackTwoMorphismComparison e' ≪≫ totalPullbackCompositionComparison A' B =
      totalPullbackCompositionComparison A B ≪≫
        Functor.isoWhiskerRight (totalPullbackTwoMorphismComparison e) _ := by
  obtain ⟨c, hc_alpha, hc_ord⟩ := (modulePullback_coherence.2.2.2.2 A A' B B).1 e
  have he'_eq : e' = c := by
    apply RingedToposMorphism.Iso.ext
    have hα : e'.toGeometricIso.alpha = c.toGeometricIso.alpha := he.trans hc_alpha.symm
    have hβ : e'.toGeometricIso.beta = c.toGeometricIso.beta := by
      rw [geometricIso_beta_eq_conjugate e'.toGeometricIso,
        geometricIso_beta_eq_conjugate c.toGeometricIso, hα]
    cases h1 : e'.toGeometricIso
    cases h2 : c.toGeometricIso
    rw [h1, h2] at hα hβ
    dsimp only at hα hβ
    subst hα; subst hβ; rfl
  subst he'_eq
  let shape := ComplexShape.up ℤ
  let qR := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) shape
  let qS := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) shape
  let qT := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf T)) shape
  let WR := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) shape
  let WS := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) shape
  let FA := (modulePullback R S A).mapHomotopyCategory shape ⋙ DerivedCategory.Qh
  let FA' := (modulePullback R S A').mapHomotopyCategory shape ⋙ DerivedCategory.Qh
  let FB := (modulePullback S T B).mapHomotopyCategory shape ⋙ DerivedCategory.Qh
  let FAB := (modulePullback R T (RingedToposMorphism.comp A B)).mapHomotopyCategory shape ⋙ DerivedCategory.Qh
  let FA'B := (modulePullback R T (RingedToposMorphism.comp A' B)).mapHomotopyCategory shape ⋙ DerivedCategory.Qh
  let LA' := Functor.totalLeftDerived FA' DerivedCategory.Qh WR
  let LB := Functor.totalLeftDerived FB DerivedCategory.Qh WS
  let LAB := Functor.totalLeftDerived FAB DerivedCategory.Qh WR
  let εA := Functor.totalLeftDerivedCounit FA DerivedCategory.Qh WR
  let εA' := Functor.totalLeftDerivedCounit FA' DerivedCategory.Qh WR
  let εB := Functor.totalLeftDerivedCounit FB DerivedCategory.Qh WS
  let εAB := Functor.totalLeftDerivedCounit FAB DerivedCategory.Qh WR
  let εA'B := Functor.totalLeftDerivedCounit FA'B DerivedCategory.Qh WR
  let AC := (modulePullback R S A).mapHomologicalComplex shape
  let A'C := (modulePullback R S A').mapHomologicalComplex shape
  let BC := (modulePullback S T B).mapHomologicalComplex shape
  let F₂ := ((modulePullback R S A').mapHomotopyCategory shape ⋙
    (modulePullback S T B).mapHomotopyCategory shape) ⋙ DerivedCategory.Qh
  let α : ∀ X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
      (LA' ⋙ LB).obj (DerivedCategory.Qh.obj (qR.obj X)) ⟶ F₂.obj (qR.obj X) :=
    fun X => LB.map (εA'.app (qR.obj X)) ≫ εB.app (qS.obj (A'C.obj X))
  let ordIso : ∀ X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
      ((modulePullback R T (RingedToposMorphism.comp A B)).mapHomologicalComplex shape).obj X ≅
        BC.obj (A'C.obj X) :=
    fun X =>
      (NatIso.mapHomologicalComplex (modulePullbackTwoIso e') shape).app X ≪≫
        (Functor.mapHomologicalComplexCompIso (modulePullbackCompIso A' B).symm shape).symm.app X
  let τ : ∀ X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
      FAB.obj (qR.obj X) ≅ F₂.obj (qR.obj X) :=
    fun X => DerivedCategory.Qh.mapIso (qT.mapIso (ordIso X))
  refine derivedPullback_iso_eq_of_counit (F₁ := FAB) (F₂ := F₂) (L₁ := LAB) (G := LA' ⋙ LB)
    εAB _ _ α τ (fun X => ?_) (fun X => ?_)
  · have hcA'B : (totalPullbackCompositionComparison A' B).hom.app (DerivedCategory.Qh.obj (qR.obj X)) ≫
        LB.map (εA'.app (qR.obj X)) ≫ εB.app (qS.obj (A'C.obj X)) =
        εA'B.app (qR.obj X) ≫ DerivedCategory.Qh.map (qT.map
          ((Functor.mapHomologicalComplexCompIso (modulePullbackCompIso A' B).symm shape).inv.app X)) :=
      (((ringedToposTotalLeftPullback_coherence.{w}.2.2).choose_spec).choose_spec).choose_spec.2.1 A' B X
    have hte' : (totalPullbackTwoMorphismComparison e').hom.app (DerivedCategory.Qh.obj (qR.obj X)) ≫
        εA'B.app (qR.obj X) =
        εAB.app (qR.obj X) ≫ DerivedCategory.Qh.map (qT.map
          ((NatIso.mapHomologicalComplex (modulePullbackTwoIso e') shape).hom.app X)) :=
      totalPullbackTwoMorphismComparison_hom_app_counit e' X
    change ((totalPullbackTwoMorphismComparison e').hom.app _ ≫
        (totalPullbackCompositionComparison A' B).hom.app _) ≫
        (LB.map (εA'.app (qR.obj X)) ≫ εB.app (qS.obj (A'C.obj X))) =
      εAB.app (qR.obj X) ≫ DerivedCategory.Qh.map (qT.map (ordIso X).hom)
    calc
      _ = (totalPullbackTwoMorphismComparison e').hom.app _ ≫
          ((totalPullbackCompositionComparison A' B).hom.app _ ≫
            LB.map (εA'.app (qR.obj X)) ≫ εB.app (qS.obj (A'C.obj X))) := by
        simp only [Category.assoc]
      _ = ((totalPullbackTwoMorphismComparison e').hom.app _ ≫ εA'B.app (qR.obj X)) ≫
          DerivedCategory.Qh.map (qT.map
            ((Functor.mapHomologicalComplexCompIso (modulePullbackCompIso A' B).symm shape).inv.app X)) := by
        rw [hcA'B]; simp only [Category.assoc]
      _ = εAB.app (qR.obj X) ≫
          DerivedCategory.Qh.map (qT.map
            ((NatIso.mapHomologicalComplex (modulePullbackTwoIso e') shape).hom.app X)) ≫
          DerivedCategory.Qh.map (qT.map
            ((Functor.mapHomologicalComplexCompIso (modulePullbackCompIso A' B).symm shape).inv.app X)) := by
        rw [hte']; simp only [Category.assoc]
      _ = εAB.app (qR.obj X) ≫ DerivedCategory.Qh.map (qT.map (ordIso X).hom) := by
        simp only [← Functor.map_comp]; rfl
  · have hcAB : (totalPullbackCompositionComparison A B).hom.app (DerivedCategory.Qh.obj (qR.obj X)) ≫
        LB.map (εA.app (qR.obj X)) ≫ εB.app (qS.obj (AC.obj X)) =
        εAB.app (qR.obj X) ≫ DerivedCategory.Qh.map (qT.map
          ((Functor.mapHomologicalComplexCompIso (modulePullbackCompIso A B).symm shape).inv.app X)) :=
      (((ringedToposTotalLeftPullback_coherence.{w}.2.2).choose_spec).choose_spec).choose_spec.2.1 A B X
    have hte : (totalPullbackTwoMorphismComparison e).hom.app (DerivedCategory.Qh.obj (qR.obj X)) ≫
        εA'.app (qR.obj X) =
        εA.app (qR.obj X) ≫ DerivedCategory.Qh.map (qS.map
          ((NatIso.mapHomologicalComplex (modulePullbackTwoIso e) shape).hom.app X)) :=
      totalPullbackTwoMorphismComparison_hom_app_counit e X
    have hNatB : LB.map (DerivedCategory.Qh.map (qS.map
        ((NatIso.mapHomologicalComplex (modulePullbackTwoIso e) shape).hom.app X))) ≫
        εB.app (qS.obj (A'C.obj X)) =
        εB.app (qS.obj (AC.obj X)) ≫
          DerivedCategory.Qh.map (qT.map (BC.map
            ((NatIso.mapHomologicalComplex (modulePullbackTwoIso e) shape).hom.app X))) :=
      εB.naturality (qS.map
        ((NatIso.mapHomologicalComplex (modulePullbackTwoIso e) shape).hom.app X))
    have hordX :
        (Functor.mapHomologicalComplexCompIso (modulePullbackCompIso A B).symm shape).inv.app X ≫
          BC.map ((NatIso.mapHomologicalComplex (modulePullbackTwoIso e) shape).hom.app X) =
        (ordIso X).hom := by
      apply HomologicalComplex.hom_ext
      intro n
      have hn := congrArg (fun u => u.hom.app (X.X n)) hc_ord
      exact hn.symm
    change ((totalPullbackCompositionComparison A B).hom.app _ ≫
        LB.map ((totalPullbackTwoMorphismComparison e).hom.app (DerivedCategory.Qh.obj (qR.obj X)))) ≫
        (LB.map (εA'.app (qR.obj X)) ≫ εB.app (qS.obj (A'C.obj X))) =
      εAB.app (qR.obj X) ≫ DerivedCategory.Qh.map (qT.map (ordIso X).hom)
    calc
      _ = (totalPullbackCompositionComparison A B).hom.app _ ≫
          LB.map ((totalPullbackTwoMorphismComparison e).hom.app (DerivedCategory.Qh.obj (qR.obj X)) ≫
            εA'.app (qR.obj X)) ≫
          εB.app (qS.obj (A'C.obj X)) := by
        simp only [Functor.map_comp, Category.assoc]
      _ = (totalPullbackCompositionComparison A B).hom.app _ ≫
          LB.map (εA.app (qR.obj X)) ≫
          (LB.map (DerivedCategory.Qh.map (qS.map
            ((NatIso.mapHomologicalComplex (modulePullbackTwoIso e) shape).hom.app X))) ≫
            εB.app (qS.obj (A'C.obj X))) := by
        rw [hte, Functor.map_comp]; simp only [Category.assoc]
      _ = ((totalPullbackCompositionComparison A B).hom.app _ ≫
            LB.map (εA.app (qR.obj X)) ≫ εB.app (qS.obj (AC.obj X))) ≫
          DerivedCategory.Qh.map (qT.map (BC.map
            ((NatIso.mapHomologicalComplex (modulePullbackTwoIso e) shape).hom.app X))) := by
        rw [hNatB]; simp only [Category.assoc]
      _ = εAB.app (qR.obj X) ≫
          DerivedCategory.Qh.map (qT.map
            ((Functor.mapHomologicalComplexCompIso (modulePullbackCompIso A B).symm shape).inv.app X ≫
              BC.map ((NatIso.mapHomologicalComplex (modulePullbackTwoIso e) shape).hom.app X))) := by
        rw [hcAB]; simp only [Functor.map_comp, Category.assoc]
      _ = εAB.app (qR.obj X) ≫ DerivedCategory.Qh.map (qT.map (ordIso X).hom) := by
        rw [hordX]

end CategoryTheory.Sheaf

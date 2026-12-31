module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
public import StacksFrontier.CategoryTheory.Sites.Point.ModuleStalkDerived
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.flat_k_resolution_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.bounded_above_flat

public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- The stalk of the derived pullback of a bounded above complex of flat modules is the complex of
the stalks of the pullbacks of its terms. -/
theorem exists_stalk_totalLeftPullback_of_flat
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {Ktop : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [Ktop.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasSheafify Ktop AddCommGrpCat.{w}] [Ktop.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf Ktop CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S) (q : Ktop.Point)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (ModuleCat.{w} ((q.presheafFiber (A := CommRingCat.{w})).obj S.obj))]
    (G : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) (n : ℤ) (hG : G.IsStrictlyLE n)
    (hflat : ∀ i, _root_.Flat.{w} R (G.X i)) :
    ∃ F : CochainComplex
        (ModuleCat.{w} ((q.presheafFiber (A := CommRingCat.{w})).obj S.obj)) ℤ,
      (∀ i, Nonempty (F.X i ≅ (Stacks.sheafModuleFiberOfCommRing q S).obj
        ((Sheaf.modulePullback R S φ).obj (G.X i)))) ∧
      Nonempty ((Stacks.derivedModuleFiber q S).obj
        ((Sheaf.ringedToposTotalLeftPullback R S φ).obj (DerivedCategory.Q.obj G)) ≅
          DerivedCategory.Q.obj F) := by
  classical
  let ModR := SheafOfModules.{w} (ringCatSheaf R)
  let ModS := SheafOfModules.{w} (ringCatSheaf S)
  let fiber := Stacks.sheafModuleFiberOfCommRing q S
  obtain ⟨hAdd, hDerived, e, _, _, _⟩ :=
    CategoryTheory.Sheaf.ringedToposTotalLeftPullback_flatKResolution_comparison R S φ
  let : (Sheaf.modulePullback R S φ).Additive := hAdd
  let φc := (Sheaf.modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)
  let r : FlatKResolution R G :=
    { P := G
      toK := 𝟙 G
      termwise_epi := fun i => by
        change Epi (𝟙 (G.X i))
        infer_instance
      quasi_iso := by
        infer_instance
      kFlat := FlatKResolution.bounded_above_flat R G n
        (fun i hi => (CochainComplex.isStrictlyLE_iff G n).1 hG i hi) hflat
      flat_terms := hflat }
  let F : CochainComplex
      (ModuleCat.{w} ((q.presheafFiber (A := CommRingCat.{w})).obj S.obj)) ℤ :=
    (fiber.mapHomologicalComplex (ComplexShape.up ℤ)).obj (φc.obj G)
  have e0 :
      (Sheaf.ringedToposTotalLeftPullback R S φ).obj (DerivedCategory.Q.obj G) ≅
        DerivedCategory.Q.obj (φc.obj G) :=
    (Sheaf.ringedToposTotalLeftPullback R S φ).mapIso
        ((DerivedCategory.quotientCompQhIso ModR).app G).symm ≪≫
      e G r ≪≫
      (DerivedCategory.quotientCompQhIso ModS).app (φc.obj G)
  refine ⟨F, ?_, ?_⟩
  · intro i
    have h : F.X i = fiber.obj ((Sheaf.modulePullback R S φ).obj (G.X i)) := by
      dsimp only [F, φc]
      simp only [Functor.mapHomologicalComplex_obj_X]
    exact ⟨eqToIso h⟩
  · refine ⟨(Stacks.derivedModuleFiber q S).mapIso e0 ≪≫ ?_⟩
    exact (Functor.mapDerivedCategoryFactors fiber).app (φc.obj G)

end HodgeAtoms.Stack

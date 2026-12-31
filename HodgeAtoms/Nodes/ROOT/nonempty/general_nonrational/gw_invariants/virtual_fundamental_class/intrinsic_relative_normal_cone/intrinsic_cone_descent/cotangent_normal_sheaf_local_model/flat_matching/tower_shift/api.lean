module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison_shift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.exact_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.exact_single
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison

public noncomputable section
open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- An exact functor induces a triangulated shift structure on an isomorphic derived functor compatible with its cochain comparison. -/
theorem exactPullback_commShift
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]
    (L : DerivedCategory A ⥤ DerivedCategory B)
    (α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (e : F.mapDerivedCategory ≅ L)
    (h : ∀ X, α.app X ≫ F.mapDerivedCategoryFactors.inv.app X ≫ e.hom.app (DerivedCategory.Q.obj X) = 𝟙 _) :
    ∃ c : L.CommShift ℤ, letI := c; L.IsTriangulated ∧ NatTrans.CommShift α ℤ := by
  letI := Functor.CommShift.ofIso e ℤ
  haveI := Functor.CommShift.ofIso_compatibility e ℤ
  refine ⟨inferInstance, Functor.isTriangulated_of_iso e, ?_⟩
  have ha : α = Functor.whiskerLeft DerivedCategory.Q e.inv ≫ F.mapDerivedCategoryFactors.hom := by
    ext X
    apply (cancel_mono (F.mapDerivedCategoryFactors.inv.app X ≫ e.hom.app (DerivedCategory.Q.obj X))).mp
    rw [h X]
    simp
  rw [ha]
  infer_instance

/-- A shift-compatible comparison on complexes commutes with the identification of a shifted single complex. -/
theorem singleComparison_commShift
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]
    (L : DerivedCategory A ⥤ DerivedCategory B)
    (α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    [L.CommShift ℤ] [NatTrans.CommShift α ℤ] (n n' : ℤ) (h : 1 + n' = n) (M : A) :
    L.map (((DerivedCategory.singleFunctors A).shiftIso 1 n' n h).hom.app M) ≫
        derivedSingleCochainComparison F L α n' M =
      (L.commShiftIso (1 : ℤ)).hom.app ((DerivedCategory.singleFunctor A n).obj M) ≫
        (derivedSingleCochainComparison F L α n M)⟦1⟧' ≫
          ((DerivedCategory.singleFunctors B).shiftIso 1 n' n h).hom.app
            (F.obj M) := by
  have hσ : ∀ K : CochainComplex A ℤ,
      (L.commShiftIso (1 : ℤ)).hom.app (DerivedCategory.Q.obj K) ≫ (α.app K)⟦1⟧' =
        L.map ((DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app K) ≫
          α.app (K⟦1⟧) ≫
            ((Functor.mapHomologicalComplex F (ComplexShape.up ℤ) ⋙
              DerivedCategory.Q).commShiftIso (1 : ℤ)).hom.app K := by
    intro K
    have hcomp := congrArg (fun τ => τ.app K) (NatTrans.shift_comm (α) (1 : ℤ))
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.comp_obj] at hcomp
    rw [Functor.commShiftIso_comp_hom_app] at hcomp
    have hinv : L.map ((DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app K) ≫
        L.map ((DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app K) = 𝟙 _ := by
      rw [← Functor.map_comp]
      have hc : (DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app K ≫
          (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app K =
          𝟙 ((DerivedCategory.Q (C := A) ⋙
            shiftFunctor (DerivedCategory A) (1 : ℤ)).obj K) := by
        simp
      rw [hc]
      simp
    calc (L.commShiftIso (1 : ℤ)).hom.app (DerivedCategory.Q.obj K) ≫ (α.app K)⟦1⟧'
        = L.map ((DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app K) ≫
          (L.map ((DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app K) ≫
            (L.commShiftIso (1 : ℤ)).hom.app (DerivedCategory.Q.obj K) ≫
              (α.app K)⟦1⟧') := by
          simp only [← Category.assoc]
          rw [hinv]
          simp only [Category.id_comp]
      _ = L.map ((DerivedCategory.Q.commShiftIso (1 : ℤ)).inv.app K) ≫
          α.app (K⟦1⟧) ≫
            ((Functor.mapHomologicalComplex F (ComplexShape.up ℤ) ⋙
              DerivedCategory.Q).commShiftIso (1 : ℤ)).hom.app K := by
          rw [Category.assoc] at hcomp
          rw [hcomp]
  exact derivedSingleCochainComparison_shift F L α (1 : ℤ)
    (L.commShiftIso (1 : ℤ)).hom hσ n' n h M

/-- For exact pullback of modules the derived pullback has a triangulated shift structure compatible with the single-complex comparisons. -/
theorem ringedToposSinglePullbackComparison_shift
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
    [PreservesFiniteLimits (Sheaf.modulePullback R S φ)]
    [PreservesFiniteColimits (Sheaf.modulePullback R S φ)]
    :
    let L := Sheaf.ringedToposTotalLeftPullback R S φ
    ∃ c : L.CommShift ℤ, letI := c; L.IsTriangulated ∧
      ∀ (M : SheafOfModules.{w} (ringCatSheaf R)),
      L.map (((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by decide)).hom.app M) ≫
        ringedToposSinglePullbackComparison φ (-1) M =
      (L.commShiftIso (1 : ℤ)).hom.app ((DerivedCategory.singleFunctor _ 0).obj M) ≫
        (ringedToposSinglePullbackComparison φ 0 M)⟦1⟧' ≫
          ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by decide)).hom.app
            ((Sheaf.modulePullback R S φ).obj M) := by
  intro L
  let F := Sheaf.modulePullback R S φ
  have h := Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ
  let _ : F.Additive := h.choose
  let _ : (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) := h.choose_spec.2
  have hi := (Sheaf.ringedToposTotalLeftPullback_structures R S φ).2.2.choose
  let e : F.mapDerivedCategory ≅ L := asIso (Functor.leftDerivedLift
    ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalLeftDerived
      DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))
    (Functor.totalLeftDerivedCounit _ _ _)
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) F.mapDerivedCategory
    F.mapDerivedCategoryFactorsh.hom)
  let α := Sheaf.ringedToposPullbackCochainComparison R S φ
  obtain ⟨c, ht, hc⟩ := exactPullback_commShift F L α e
    (ringedToposPullbackCochainComparison_exact R S φ e rfl)
  letI := c
  exact ⟨c, ht, fun M => singleComparison_commShift F L α 0 (-1) (by decide) M⟩

end HodgeAtoms.Stack

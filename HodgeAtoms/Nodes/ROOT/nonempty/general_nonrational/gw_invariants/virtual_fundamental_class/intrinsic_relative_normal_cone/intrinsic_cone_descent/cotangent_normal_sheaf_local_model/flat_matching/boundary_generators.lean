module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv.api
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option hygiene false in
set_option quotPrecheck false in
/-- The ring map `φ` as a map to the direct image along the identity. -/
local notation "RingMap" J:max φ:max B:max =>
  ((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map φ ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app (ringCatSheaf B))

/-- To compare two candidates for the boundary on degree minus one cohomology
it suffices to test the polynomial cycles of local sections of the kernel. -/
theorem conormalBoundary_on_generators
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    {e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧}
    (he : isCotangentConormalTruncation φ e)
    {G : SheafOfModules.{w} (ringCatSheaf B)} :
    let L := cotangentCochainComplexOfSheafMap φ
    let H := DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf B)) (-1)
    let π := L.homologyπ (-1) ≫ (DerivedCategory.homologyFunctorFactors _ (-1)).inv.app L
    ∀ (b c : H.obj (DerivedCategory.Q.obj L) ⟶ G),
      (∀ (V : C) (s : (cotangentKernelInSourceRing φ).val.obj (op V))
          (z : (L.cycles (-1)).val.obj (op V)),
        (L.iCycles (-1)).val.app (op V) z = cotangentConormalCycleValue φ V
          ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C)
            (RingMap J φ B))).val.app (op V) s) →
        ((π ≫ b).val.app (op V)).hom z = ((π ≫ c).val.app (op V)).hom z) →
      b = c := by
  intro L H π b c test
  let a := H.map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app
      (DerivedCategory.Q.obj L) ≫ e.hom ≫
        (((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).app
          (cotangentKernelInQuotientRing φ)).hom) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-1)).hom.app
          (cotangentKernelInQuotientRing φ)
  have ha : IsIso a := by
    have : IsIso (H.map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (DerivedCategory.Q.obj L))) :=
      DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app _ le_rfl
    dsimp only [a]
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  apply (cancel_epi (inv a)).mp
  have : (PresheafOfModules.pushforward.{w} (F := 𝟭 C) (RingMap J φ B).hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  have : (SheafOfModules.pushforward.{w} (F := 𝟭 C) (RingMap J φ B)).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward _
  let η := (SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C)
    (RingMap J φ B)).unit.app (cotangentKernelInSourceRing φ)
  have h_ext : ∀ (k k' : cotangentKernelInQuotientRing φ ⟶ G),
      (∀ (V : C) (s : (cotangentKernelInSourceRing φ).val.obj (op V)),
        (k.val.app (op V)).hom ((η.val.app (op V)).hom s) =
          (k'.val.app (op V)).hom ((η.val.app (op V)).hom s)) → k = k' := by
    intro k k' h
    apply ((SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C)
      (RingMap J φ B)).homEquiv
      (cotangentKernelInSourceRing φ) G).injective
    refine (Adjunction.homEquiv_unit _ _ _ _).trans
      (Eq.trans ?_ (Adjunction.homEquiv_unit _ _ _ _).symm)
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro X
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact h X.unop s
  refine h_ext _ _ fun V s => ?_
  obtain ⟨z, hz, hval⟩ := he.exists_homology_value φ V s
  have hv : ((π ≫ a).val.app (op V)).hom z = (η.val.app (op V)).hom s := by
    dsimp only [π]
    rw [Category.assoc]
    exact hval
  have aux (m : H.obj (DerivedCategory.Q.obj L) ⟶ G) :
      ((inv a ≫ m).val.app (op V)).hom ((η.val.app (op V)).hom s) =
        ((π ≫ m).val.app (op V)).hom z := by
    rw [← hv]
    have hc : (π ≫ a) ≫ inv a ≫ m = π ≫ m := by simp
    exact congrArg (fun r => (r.val.app (op V)).hom z) hc
  exact (aux b).trans ((test V s z hz).trans (aux c).symm)

end HodgeAtoms.Stack

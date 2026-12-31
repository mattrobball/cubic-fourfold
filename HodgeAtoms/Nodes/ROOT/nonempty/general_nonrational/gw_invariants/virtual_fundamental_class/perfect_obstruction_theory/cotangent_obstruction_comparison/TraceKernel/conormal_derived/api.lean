module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.naive_conormal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.cycle_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_conormal
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import StacksFrontier.AlgebraicGeometry.PseudoCoherent.BoundedComplex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology

public section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.CategoryTheory.Sheaf Stacks.Sites.Conormal

namespace HodgeAtoms.Stack
universe u


set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison to the naive complex, followed by the inverse
conormal isomorphism, computes the project truncation with the coefficient
identified by its values on all sections of the ideal. -/
theorem traceKernel_conormal_derived
    {C : Type (u + 1)} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J CommRingCat.{u + 1}]
    {A B : Sheaf J CommRingCat.{u + 1}} (φ : A ⟶ B)
    [hD : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B))]
    [hs : Presheaf.IsLocallySurjective J φ.hom] (sq : cotangentStructureKernelSquareZero φ) :
    letI : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (Stacks.SheafOfModules.Tensor.ringSheaf B)) := hD
    let e := cotangentSquareZeroQuotientTruncation φ hs sq
    let i := Stacks.SheafOfModules.conormalToNaiveCotangentComplex J A B φ
    letI : IsIso (DerivedCategory.Q.map i) := Stacks.SheafOfModules.isIso_Q_map_conormalToNaiveCotangentComplex J A B φ
    let c := (cotangentComplexComparison_with_faces φ).choose_spec.choose_spec.choose;
    ∃ (θ : cotangentKernelInQuotientRing φ ≅ Stacks.Sites.Conormal.conormalSheaf.{u+1, u+1, u+1, u+1} J A B φ),
      (∀ (V : C) (s : (cotangentKernelInSourceRing φ).val.obj (op V)),
        θ.hom.val.app (op V) (cotangentKernelSectionClass φ s) =
          conormalClass.{u+1, u+1, u+1, u+1} J A A B (𝟙 A) φ (op V) ⟨cotangentKernelSectionValue φ s,
            RingHom.mem_ker.mpr (map_cotangentKernelSectionValue φ s)⟩) ∧
      DerivedCategory.Q.map (c.hom ≫ canonicalNaiveComparison.{u+1, u+1, u+1} J φ) ≫
          inv (DerivedCategory.Q.map i) =
        conormalTruncationMap e ≫ (DerivedCategory.singleFunctor _ (-1)).map θ.hom := by
  letI : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (Stacks.SheafOfModules.Tensor.ringSheaf B)) := hD
  intro e i
  have : IsIso (DerivedCategory.Q.map i) := Stacks.SheafOfModules.isIso_Q_map_conormalToNaiveCotangentComplex J A B φ
  intro c
  have hc := traceKernel_naive_conormal φ
  let K := cotangentCochainComplexOfSheafMap φ
  let f := c.hom ≫ canonicalNaiveComparison.{u+1, u+1, u+1} J φ
  let x := DerivedCategory.Q.map f ≫ inv (DerivedCategory.Q.map i)
  have hK := isLE_of_conormalTruncation e
  let α := homologyToSingleAddEquiv _ (-1) hK _ (conormalTruncationMap e)
  let β := homologyToSingleAddEquiv _ (-1) hK _ x
  have hα : IsIso α := isIso_homology_conormalTruncationMap φ e hK
  have hβ : IsIso β := by
    have hf : IsIso (HomologicalComplex.homologyMap f (-1)) := by
      dsimp only [f]
      rw [HomologicalComplex.homologyMap_comp]
      have := canonicalNaiveComparison_isIso_homologyMap.{u+1, u+1, u+1} J φ (-1) le_rfl
      infer_instance
    have := Stacks.CategoryTheory.isIso_homologyFunctor_map_Q_map f (-1) hf
    dsimp only [β, x]
    rw [homologyToSingleAddEquiv_apply, CategoryTheory.Functor.map_comp]
    infer_instance
  let θ := (asIso α).symm ≪≫ asIso β
  refine ⟨θ, ?_, ?_⟩
  · intro V s
    have he := cotangentSquareZeroQuotientTruncation_isCotangentConormalTruncation φ hs sq
    obtain ⟨z, hz, hv⟩ := he.exists_cycle φ hK s
    let a : kernelIdeal φ.hom (op V) := ⟨cotangentKernelSectionValue φ s,
      RingHom.mem_ker.mpr (map_cotangentKernelSectionValue φ s)⟩
    have h := traceKernel_cycle_homology (-1) hK f i (op V) z
      (conormalClass.{u+1, u+1, u+1, u+1} J A A B (𝟙 A) φ (op V) a)
      ((congrArg (fun y => (f.f (-1)).val.app (op V) y) hz).trans (hc V a))
    let r := K.homologyπ (-1) ≫ (DerivedCategory.homologyFunctorFactors _ (-1)).inv.app K
    have hh : (r ≫ α) ≫ θ.hom = r ≫ β := by simp [θ]
    rw [← hv]
    exact (congrArg (fun g => g.val.app (op V) z) hh).trans h
  · apply (homologyToSingleAddEquiv _ (-1) hK _).injective
    rw [homologyToSingleAddEquiv_comp_single]
    change β = α ≫ θ.hom
    simp [θ]

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.cyclesChernCap
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».line_bundle_section_divisor.canonical_section
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.scheme_fundamental
import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree.intersection_cup_pairing.cap_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.section_divisor_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.fundamental_class
import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent
import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.CartierDivisor.Effectivity
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.Topology.KrullDimension.Basic

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow TauCeti.AlgebraicGeometry.Spaces
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open HodgeAtoms.Chow.StacksHomotopyBridge
open scoped TensorProduct Classical

namespace HodgeAtoms

/-- A closed immersion sends points of dimension `n` to points of dimension `n`. -/
theorem mem_pointsOfDimension_of_isClosedImmersion {Z Y : Scheme.{0}} (i : Z ⟶ Y) [IsClosedImmersion i]
    {n : ℤ} {z : Z} (hz : z ∈ pointsOfDimension Z n) : i z ∈ pointsOfDimension Y n := by
  obtain ⟨m, hm, h⟩ := mem_pointsOfDimension.1 hz
  exact mem_pointsOfDimension.2 ⟨m, (i.isClosedEmbedding.height_apply_eq_height z).trans hm, h⟩

/-- On a smooth projective variety of dimension `k + 1`, every point of dimension `k` is the first Chern class of a
line bundle capped with the fundamental cycle. -/
theorem exists_line_cyclesChernCap_point (k : ℕ) (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [IsLocallyNoetherian X.left]
    [SmoothOfRelativeDimension (k + 1) X.hom] [IsProjective X.hom] [ConnectedSpace X.left]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (hgen : genericPoint X.left ∈ pointsOfDimension X.left ((k : ℤ) + 1))
    (y : X.left) (hy : y ∈ pointsOfDimension X.left (k : ℤ)) :
    ∃ L : InvertibleSheaf X.left,
      haveI := L.property
      HodgeAtoms.Chow.cyclesChernCap ℂ L.obj
          ⟨Function.locallyFinsuppWithin.single (genericPoint X.left) (1 : ℤ),
            HodgeAtoms.Chow.single_mem_cyclesOfDimension hgen⟩ =
        cycleClass ⟨Function.locallyFinsuppWithin.single y (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hy⟩ := by
  have : AlgebraicGeometry.IsNoetherian X.left := AlgebraicGeometry.isNoetherian_of_isProjective X
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := k + 1) (f := X.hom)
  have hreg : ∀ x : X.left, IsRegularLocalRing (X.left.presheaf.stalk x) :=
    fun x => TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth X.hom x
  have : ∀ x : X.left, UniqueFactorizationMonoid (X.left.presheaf.stalk x) := fun x => inferInstance
  have : IsNormalScheme X.left := IsNormalScheme.of_uniqueFactorizationMonoid_stalk
  have hDim : topologicalKrullDim X.left = ((k + 1 : ℕ) : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_orderKrullDim]
    exact SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := X.hom) (d := k + 1)
  have hco : Order.coheight y = 1 :=
    (coheight_eq_one_iff_mem_pointsOfDimension ℂ hDim).2 (by
      rw [show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega]; exact hy)
  let E : CodimensionOnePoint X.left := ⟨y, hco⟩
  obtain ⟨C, hC⟩ := toWeilDivisorHom_surjective (X := X.left) (Finsupp.single E 1)
  rw [toWeilDivisorHom_apply] at hC
  have heff : C.IsEffective := (isEffective_iff_toWeilDivisor_nonneg C).2 (by
    rw [hC]; exact Finsupp.single_nonneg.2 zero_le_one)
  have hs : heff.canonicalSection ≠ 0 := by
    intro h
    have h1 := heff.rationalFunctionsEquiv_sheafι_app_map_canonicalSection (⊤ : X.left.Opens)
    rw [h, map_zero, map_zero, map_zero] at h1
    exact zero_ne_one h1
  have hdiv := (OfflineLineSectionDivisor.lineBundleSectionDivisor_canonicalSection (k := k) (X := X)
    C heff hs).trans hC
  let L : InvertibleSheaf X.left := ⟨C.sheaf, C.isInvertible_sheaf⟩
  refine ⟨L, ?_⟩
  have hcap := cyclesChernCap_eq_sum_sectionDivisor k X L heff.canonicalSection hs hgen 1 (fun _ => E)
    (fun a b _ => Subsingleton.elim a b) (fun E₀ h => ⟨0, by
      by_contra hne
      refine h ((congrArg (fun D => WeilDivisor.coeff D E₀) hdiv).trans ?_)
      exact Finsupp.single_eq_of_ne (Ne.symm hne)⟩) (fun _ => hy)
  refine hcap.trans ?_
  rw [Fin.sum_univ_one]
  have hone : WeilDivisor.coeff (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1)
      L.obj heff.canonicalSection hs) E = 1 :=
    (congrArg (fun D => WeilDivisor.coeff D E) hdiv).trans Finsupp.single_eq_same
  rw [hone, one_zsmul]

/-- The class of the whole of an integral closed subvariety is sent to the class of its generic point. -/
theorem chowMap_genericPoint_of_isClosedImmersion {Z Y : Over (Spec (CommRingCat.of ℂ))}
    [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian Z.left]
    [LocallyOfFiniteType (Z.left ↘ Spec (CommRingCat.of ℂ))] [IsLocallyNoetherian Y.left]
    [LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ))]
    (i : Z ⟶ Y) [IsClosedImmersion i.left] {n : ℤ} (hz : genericPoint Z.left ∈ pointsOfDimension Z.left n) :
    HodgeAtoms.Chow.ChowGroup.map ℂ i.left
        (cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint Z.left) (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hz⟩) =
      cycleClass ⟨Function.locallyFinsuppWithin.single (i.left (genericPoint Z.left)) (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension (mem_pointsOfDimension_of_isClosedImmersion i.left hz)⟩ :=
  chowMap_point i hz (mem_pointsOfDimension_of_isClosedImmersion i.left hz) rfl
    (Stacks.Chow.residueDegree_eq_one_of_isClosedImmersion i.left _)

namespace Stack

/-- The fundamental class of the stack of an integral scheme is the class of its generic point. -/
theorem lTensor_fundamentalChowClass_schemeStack (Z : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian Z.left] [hZft : LocallyOfFiniteType Z.hom]
    (hZ : IsSeparatedDMFiniteType (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (n : ℕ) (hn : topologicalKrullDim Z.left = n) :
    letI : Z.left.Over (Spec (CommRingCat.of ℂ)) := ⟨Z.hom⟩
    letI : LocallyOfFiniteType (Z.left ↘ Spec (CommRingCat.of ℂ)) := hZft
    ∀ hξ : genericPoint Z.left ∈ pointsOfDimension Z.left (n : ℤ),
    LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Z.left (n : ℤ)).toIntLinearMap
        (closedSubstackFundamentalChowClass (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ
          (ClosedSubstack.top _) (n : ℤ)) =
      (1 : ℚ) ⊗ₜ[ℤ] cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint Z.left) (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hξ⟩ := by
  let : Z.left.Over (Spec (CommRingCat.of ℂ)) := ⟨Z.hom⟩
  let : LocallyOfFiniteType (Z.left ↘ Spec (CommRingCat.of ℂ)) := hZft
  intro hξ
  let C := Stacks.Chow.fieldChowSituation ℂ
  let A := (exists_addEquiv_chowGroup_schemeStack ℂ Z.left (n : ℤ)).choose
  let T := (tauCeti_chowEquiv Z.hom (n : ℤ)).trans
    (Stacks.Chow.chowGroupEquivOfIso C Z.hom Z.hom (𝟙 Z.left) (Category.id_comp _) (n : ℤ))
  let c := cycleClass (⟨Function.locallyFinsuppWithin.single (genericPoint Z.left) (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hξ⟩ : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Z.left (n : ℤ))
  have hT : T c = Stacks.Chow.fundamentalChowClass C Z.hom (n : ℤ) := by
    have hb : tauCeti_chowEquiv Z.hom (n : ℤ) c = Stacks.Chow.fundamentalChowClass C Z.hom (n : ℤ) :=
      tauCeti_chowEquiv_genericPoint (k := ℂ) (X := Z.left) (n : ℤ) hξ
    refine (AddEquiv.trans_apply _ _ _).trans ((congrArg _ hb).trans ?_)
    rw [Stacks.Chow.chowGroupEquivOfIso_apply, Stacks.Chow.chowPushforwardOfIso_fundamentalChowClass]
  have hA : A ((A.trans T).symm (Stacks.Chow.fundamentalChowClass C Z.hom (n : ℤ))) = c := by
    rw [← hT]
    exact (congrArg A (AddEquiv.symm_trans_apply _ _ _)).trans
      ((A.apply_symm_apply _).trans (T.symm_apply_apply c))
  have h := schemeStack_fundamentalChowClass_of_iso Z Z (𝟙 Z.left) (Category.id_comp _) hZ n hn
  refine (LinearMap.congr_fun (congrArg
    (fun f : ChowGroup (schemeStack Z.left) (n : ℤ) →+
      TauCeti.AlgebraicGeometry.Chow.ChowGroup Z.left (n : ℤ) => LinearMap.lTensor ℚ f.toIntLinearMap)
    (chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom ℂ Z.left (n : ℤ))) _).trans ?_
  refine (congrArg _ h).trans ?_
  refine (LinearMap.lTensor_tmul _ _ _ _).trans ?_
  exact congrArg (fun a => (1 : ℚ) ⊗ₜ[ℤ] a) hA

end Stack

end HodgeAtoms

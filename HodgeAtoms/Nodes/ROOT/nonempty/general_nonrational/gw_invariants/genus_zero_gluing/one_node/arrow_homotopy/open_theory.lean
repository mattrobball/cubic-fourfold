module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.arrow_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.pulled_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.module_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.module_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.module_finite
import HodgeAtoms.Nodes.Concepts.dm_stack_derived_pullback_homology
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.exact
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.homology
import HodgeAtoms.Nodes.def.stack_layer.representable_open_immersion_is_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "Unit[" X "]" =>
  SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
local notation "Hcoh(" X "," i ")" =>
  DerivedCategory.homologyFunctor (DifferentialStackModules X) i

/-- Let `E` be an obstruction theory with arrow `a`, let `φ` be a second arrow from the same complex that
is invertible on `H⁰` and surjective on `H⁻¹`, and let `σ` be an endomorphism of the structure sheaf. Then
there is an open substack `U` on which `a + σ(φ - a)` is an obstruction theory for the restricted map, with
the same ranks, and every map along which `σ` becomes `0` or `1` factors through `U`. -/
theorem exists_openTheory {Z C : StackOver S} {d : ℤ} {r₁ r₀ : ℕ}
    (hZ : IsSeparatedDMFiniteType Z) (hC : SmoothAlgebraicStackOfDimension C d)
    (P : StackOver.Hom Z C) (E : RelativePerfectObstructionTheory (X := Z.X) (Y := C.X) P.left hZ.1 hC.1)
    (ranks : E.HasRanks r₁ r₀)
    (φ : (DerivedCategory.Q.obj E.resolution :
      DerivedCategory (DifferentialStackModules Z.X)) ⟶ E.presentation.cotangentObject hZ.1 hC.1)
    (h0 : IsIso (Hcoh(Z.X,0).map φ)) (h1 : Epi (Hcoh(Z.X,-1).map φ))
    (σ : Unit[Z.X] ⟶ Unit[Z.X]) :
    ∃ (T : ClosedSubstack Z.X) (hU : IsSeparatedDMFiniteType (T.openComplement Z).1),
      let j := (T.openComplement Z).2
      let q : StackOver.Hom (T.openComplement Z).1 C :=
        @CategoryStruct.comp _ _ (T.openComplement Z).1.toOver Z.toOver C.toOver j P
      let e : (j.left ≫ P.left : (T.openComplement Z).1.X.toSchPseudofunctor ⟶
          C.X.toSchPseudofunctor) ≅ q.left ≫ (𝟙 C.X : StackInGroupoids.Hom C.X C.X) :=
        (Bicategory.rightUnitor (a := (T.openComplement Z).1.X.toSchPseudofunctor)
          (b := C.X.toSchPseudofunctor) (j.left.vcomp P.left)).symm
      ∃ (G : RelativePerfectObstructionTheory (X := (T.openComplement Z).1.X) (Y := C.X)
          q.left hU.1 hC.1)
        (κ : (dmStackDerivedPullback j.left hZ.1 hU.1).obj (DerivedCategory.Q.obj E.resolution) ≅
          DerivedCategory.Q.obj G.resolution),
        G.HasRanks r₁ r₀ ∧
        κ.hom ≫ G.morphism = (dmStackDerivedPullback j.left hZ.1 hU.1).map
            (E.morphism + derivedUnitAction σ _ ≫ (φ - E.morphism)) ≫
          (RelativeDmCotangentDescent hZ.1 hU.1 hC.1 hC.1 P.left q.left j.left
            (𝟙 C.X : StackInGroupoids.Hom C.X C.X) e E.presentation G.presentation).val ∧
        ∀ {H : StackOver S} (hH : IsDeligneMumford H.X) (g : StackOver.Hom H Z),
          ((∀ A : DifferentialStackModules Z.X,
              (dmModulePullback g.left hZ.1 hH).map ((λ_ A).inv ≫ (σ ▷ A) ≫ (λ_ A).hom) = 0) ∨
            (∀ A : DifferentialStackModules Z.X,
              (dmModulePullback g.left hZ.1 hH).map ((λ_ A).inv ≫ (σ ▷ A) ≫ (λ_ A).hom) = 𝟙 _)) →
            ∃ g' : StackOver.Hom H (T.openComplement Z).1, g'.left.vcomp j.left = g.left := by
  -- the cohomology sheaves of both complexes
  let M : ℤ → DifferentialStackModules Z.X := fun i => Hcoh(Z.X,i).obj (DerivedCategory.Q.obj E.resolution)
  let N : ℤ → DifferentialStackModules Z.X :=
    fun i => Hcoh(Z.X,i).obj (E.presentation.cotangentObject hZ.1 hC.1)
  let ψ : (DerivedCategory.Q.obj E.resolution : DerivedCategory (DifferentialStackModules Z.X)) ⟶
      E.presentation.cotangentObject hZ.1 hC.1 := E.morphism + derivedUnitAction σ _ ≫ (φ - E.morphism)
  have hE0 : IsIso (Hcoh(Z.X,0).map E.morphism) := E.isoH0
  have hE1 : Epi (Hcoh(Z.X,-1).map E.morphism) := E.epiHMinus1
  have qM := fun i => (obstructionTheory_homology_finiteType hZ hC P E i).1
  have tM := fun i => (obstructionTheory_homology_finiteType hZ hC P E i).2
  have qN := fun i => relativeDmCotangent_cohomology_isQuasicoherent E.presentation hZ.1 hC.1 i
  have tN0 : (N 0).IsFiniteType :=
    isFiniteType_of_epi_stackModule hZ.1 (Hcoh(Z.X,0).map E.morphism) inferInstance (tM 0)
  have tN1 : (N (-1)).IsFiniteType :=
    isFiniteType_of_epi_stackModule hZ.1 (Hcoh(Z.X,-1).map E.morphism) hE1 (tM (-1))
  obtain ⟨qW, tW⟩ := biprod_cokernel_quasicoherent_finiteType hZ.1 (Hcoh(Z.X,0).map ψ)
    (Hcoh(Z.X,-1).map ψ) (qM 0) (qN 0) (qM (-1)) (qN (-1)) tN0 tN1
  obtain ⟨T, hT0, hTg⟩ := exists_moduleSupport hZ _ qW tW
  obtain ⟨-, hU, -, -, -, hop, -⟩ := chowLocalizationSequence Z T hZ
  refine ⟨T, hU, ?_⟩
  intro j q e
  have het := isRepresentableWith_etale_of_representableOpenImmersion hop
  have hfl : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) j.left :=
    isRepresentableWith_flat_of_etaleMap het
  haveI := dmModulePullback_additive j.left hZ.1 hU.1
  haveI := dmModulePullback_preservesFiniteColimits j.left hZ.1 hU.1
  obtain ⟨z0, z1⟩ := (isZero_map_biprod_iff _ _ _).1 (hT0 hU.1)
  have epi0 : Epi (Hcoh((T.openComplement Z).1.X,0).map
      ((dmStackDerivedPullback j.left hZ.1 hU.1).map ψ)) :=
    epi_homology_derivedPullback hZ.1 hU.1 j.left hfl ψ 0 (epi_map_of_isZero_map_cokernel _ _ z0)
  have epi1 : Epi (Hcoh((T.openComplement Z).1.X,-1).map
      ((dmStackDerivedPullback j.left hZ.1 hU.1).map ψ)) :=
    epi_homology_derivedPullback hZ.1 hU.1 j.left hfl ψ (-1) (epi_map_of_isZero_map_cokernel _ _ z1)
  have hLE : (DerivedCategory.Q.obj E.resolution :
      DerivedCategory (DifferentialStackModules Z.X)).IsLE 0 := by
    haveI : E.resolution.IsStrictlyLE 0 := E.boundedAbove
    haveI : E.resolution.IsLE 0 := inferInstance
    infer_instance
  obtain ⟨p0, p1⟩ := dmStackDerivedPullback_homology_iso_epi j.left hZ.1 hU.1 E.morphism hLE
    (relativeDmCotangent_isLE E.presentation hZ.1 hC.1) hE0 hE1
  -- the restriction of `E` itself shows that `H⁰` of the restricted complex is of finite type
  obtain ⟨G₀, κ₀, -, -⟩ := exists_pulledTheory hZ hU hC P E ranks j het E.morphism p0 p1
  have iso0 : IsIso (Hcoh((T.openComplement Z).1.X,0).map
      ((dmStackDerivedPullback j.left hZ.1 hU.1).map ψ)) :=
    isIso_of_epi_of_isIso _ _ p0 epi0 (Hcoh((T.openComplement Z).1.X,0).mapIso κ₀) fun f hf =>
      isIso_of_epi_finiteType hU _ (obstructionTheory_homology_finiteType hU hC q G₀ 0).1
        (obstructionTheory_homology_finiteType hU hC q G₀ 0).2 f
  obtain ⟨G, κ, hr, hκ⟩ := exists_pulledTheory hZ hU hC P E ranks j het ψ iso0 epi1
  refine ⟨G, κ, hr, hκ, ?_⟩
  intro H hH g hσ
  apply hTg hH g
  haveI := dmModulePullback_additive g.left hZ.1 hH
  haveI := dmModulePullback_preservesFiniteColimits g.left hZ.1 hH
  have key : ∀ i : ℤ, Epi (Hcoh(Z.X,i).map E.morphism) → Epi (Hcoh(Z.X,i).map φ) →
      IsZero ((dmModulePullback g.left hZ.1 hH).obj (cokernel (Hcoh(Z.X,i).map ψ))) := by
    intro i a b
    apply isZero_map_cokernel_of_epi_map
    have hs := map_step Hcoh(Z.X,i) E.morphism φ (derivedUnitAction σ _)
    rw [homologyFunctor_map_derivedUnitAction] at hs
    rw [show Hcoh(Z.X,i).map ψ = _ from hs]
    exact epi_map_step _ _ _ _ (hσ.imp (fun h => h _) (fun h => h _)) inferInstance inferInstance
  exact (isZero_map_biprod_iff _ _ _).2 ⟨key 0 inferInstance inferInstance, key (-1) hE1 h1⟩

end HodgeAtoms.Stack

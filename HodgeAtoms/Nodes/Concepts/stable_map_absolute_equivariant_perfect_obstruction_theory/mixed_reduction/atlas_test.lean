module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.flat_square.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex.etale_dual.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex.of_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex.of_two_term
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_trace_composite_test_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_square
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.compare_descended
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.index_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.target_differentials
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.CategoryTheory.Limits.CategoricalPullback (squareComparison)
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
attribute [local instance 2000] SheafOfModules.instAbelian
attribute [local irreducible] instCategoryDerivedCategory inducedEtaleRingedToposMorphism

/-- Test the intrinsic source and every atlas arrow using the same universal base
change calculation. No amplitude hypothesis is needed to mark the source. -/
theorem mixedAtlasTestOfBaseChange
    {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y] {M U B C : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (p : StackInGroupoids.Hom M B) (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U M) (ρ : StackInGroupoids.Hom U C)
    (e : Cell(U, B; π.vcomp p, ρ.vcomp q))
    (hq : IsRepresentableWith (HoldsViaSome @Flat) q)
    (hcart : ∀ Z : Scheme.{0},
      (squareComparison fib[π,⟨op Z⟩] fib[ρ,⟨op Z⟩] fib[p,⟨op Z⟩] fib[q,⟨op Z⟩]
        cell[e,⟨op Z⟩]).IsEquivalence)
    (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
    (h : StackInGroupoids.Hom C (schemeStack S)) (F : StackInGroupoids.Hom U (schemeStack Y))
    (eF : Cell(U, schemeStack S; F.vcomp (schemeStackMap y), ρ.vcomp h))
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π) (htr : IsNormalizedSchemeTraceFamily tr)
    (s : StackInGroupoids.Hom M (schemeStack (Spec (CommRingCat.of ℂ))))
    (hπ : IsRepresentableWith (fun _ _ _ => True) π)
    (mark : Der[M] → Prop)
    (test : ∀ (I : RelativeDmCotangentPresentation p) (E : Der[M]),
      (E ⟶ I.cotangentObject hM hB) → Prop) :
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap y)
      (SDM S) (SDM Y)).structureMap).1
    let L := relativeMapObstructionComplex F π (SDM Y) hU hM Ω
    let A := (DerivedCategory.singleFunctor (Modules U) 0).obj
      ((modulePullback (Ret[schemeStack Y]) (Ret[U])
        (inducedEtaleRingedToposMorphism F (SDM Y) hU)).obj Ω)
    let H := (DerivedCategory.singleFunctor (Modules U) (-1)).obj (system.descent π hU hM hc).data.line
    let E := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj (A ⊗ H)
    (∀ (a : SmoothAtlas B.toSchPseudofunctor) (a' : SmoothAtlas C.toSchPseudofunctor)
      (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor),
      let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hM hB a
      let J := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) hU hC a'
      let c := (RelativeDmCotangentDescent hM hU hB hC p ρ π q e I J).val
      let d := (smoothTargetRelativeDifferential y (SDM Y) (SDM S) aS hU hC ρ hρ a' h F eF).val
      ∀ (φ : E ⟶ I.cotangentObject hM hB) (_i : E ≅ L),
        IsDmSmallQcoh hM E → IsDmSmallQcoh hM (I.cotangentObject hM hB) →
        UniversalCotangentMorphismBaseChange π hU hM p q ρ e hB hC I J system hc A d c φ →
        mark L ∧ test I E φ) →
    mark L ∧
      ∀ (a : SmoothAtlas B.toSchPseudofunctor) (a' : SmoothAtlas C.toSchPseudofunctor)
        (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor)
        (I : RelativeDmCotangentPresentation p) (E' : Der[M]) (φ : E' ⟶ I.cotangentObject hM hB),
        Nonempty (E' ≅ L) →
        StableMapObstructionComplexWith y p q π ρ e hM hU hB hC hρ h F eF system hc
          (fun condition => condition a a' aS)
          (fun _ I' E'' φ' => (⟨I', E'', φ'⟩ : Σ (I : RelativeDmCotangentPresentation p)
            (E : Der[M]), E ⟶ I.cotangentObject hM hB) = ⟨I, E', φ⟩) →
        test I E' φ := by
  intro Ω L A H E htest
  have hd := cotangentMorphismDescentOnSquare_of_cartesian y hM hU hB hC p q π ρ e hq hcart
    (SDM Y) (SDM S) hρ h F eF system hc htr s
  have h1 := (cotangentMorphismDescentOnSquare_iff y p q π ρ e hM hU hB hC (SDM Y) (SDM S) hρ h F eF
    system hc).mp hd
  have hiso := EtaleSingleDualComparison.nonempty_iso_relativeMapObstructionComplex _ _ _ _ _ _ _ _
    h1.1
  obtain ⟨i⟩ := hiso
  have hL := mixedIntrinsicQcoh F π (SDM Y) hU hM Ω
    (etaleNodalTargetDifferentials_isFiniteLocallyFree y _ _) s hπ hc htr
  have hE := isDmSmallQcoh_of_retract hM hL i.hom i.inv i.hom_inv_id
  have hI (I : RelativeDmCotangentPresentation p) : IsDmSmallQcoh hM (I.cotangentObject hM hB) :=
    (isDmSmallQcoh_iff hM _).mpr (relativeDmCotangent_cohomology_isQuasicoherent I hM hB)
  constructor
  · obtain ⟨_, _, _, hb, _⟩ := h1.2
    let a := hB.nonempty_smoothAtlas.some
    let a' := hC.nonempty_smoothAtlas.some
    let aS := (SDM S).isAlgebraicStack.nonempty_smoothAtlas.some
    exact (htest a a' aS _ i hE (hI _) (hb a a' aS)).1
  intro a a' aS I E' φ _ hobs
  have hx := (stableMapObstructionComplexWith_iff y p q π ρ e hM hU hB hC hρ h F eF system hc
    (fun condition => condition a a' aS) _).mp hobs
  obtain ⟨hbc, hproj, eq⟩ := hx.2.2.2
  have hb := (CotangentMorphismDescentOnSquare.baseChange_at y p q π ρ e
    hM hU hB hC hρ h F eF system hc hd a a a' aS hbc hproj).2
  let T := Σ (I : RelativeDmCotangentPresentation p) (E : Der[M]), E ⟶ I.cotangentObject hM hB
  let Q := fun z : T => test z.1 z.2.1 z.2.2
  exact (congrArg Q eq).mp (htest a a' aS _ i hE (hI _) hb).2

end HodgeAtoms.Stack

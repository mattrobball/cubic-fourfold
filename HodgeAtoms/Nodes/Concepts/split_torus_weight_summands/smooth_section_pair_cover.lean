module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_covering_for_fu
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_situations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.section_pair_local_atlas_cover
import StacksFrontier.CategoryTheory.Sites.Topos.TypeSheafSections
public import StacksFrontier.AlgebraicGeometry.Spaces.AffineChartwiseIsomorphismDetection

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans IsMulCommutative

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

local notation "Small" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Etale
local notation "Lisse" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Smooth

/-- Affine source charts admitting a section pair over an affine target chart form a basis. -/
theorem affineSectionPair_hasEnoughObjects {P X : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom P X) (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) :
    Stacks.CategoryTheory.GrothendieckTopology.HasEnoughObjects
      (etaleTopology P.toSchPseudofunctor)
      (fun W : Small P => IsAffineEtaleObject W ∧
        ∃ U : Small X, IsAffineEtaleObject U ∧
          Nonempty ((sectionPairPresheaf p U hX hP).obj (op W))) := by
  intro W
  let J := etaleTopology P.toSchPseudofunctor
  let R : Presieve W := fun V _ => IsAffineEtaleObject V ∧
    ∃ U : Small X, IsAffineEtaleObject U ∧
      Nonempty ((sectionPairPresheaf p U hX hP).obj (op V))
  refine ⟨R.preZeroHypercover.I₀, R.preZeroHypercover.X, R.preZeroHypercover.f,
    ?_, fun i => i.property⟩
  change R.preZeroHypercover.sieve₀ ∈ J W
  rw [preZeroHypercover_sieve₀_eq_generate]
  obtain ⟨A, a, ha, S, hS, h⟩ := sectionPair_localAtlasCover p hX hP W
  let U : Small X := ⟨Spaces.AlgSpace.ofScheme.obj A, a, ha⟩
  obtain ⟨B, hB, hAff⟩ := etale_basis_cover (X := X) U
  refine J.transitive hS _ ?_
  intro V b hb
  obtain ⟨s⟩ := h b hb
  let F := sectionPairFunctor p hX hP
  let I := Σ d : Small X, {f : d ⟶ U // B.sieve₀ f}
  let D : I → Sheaf J (Type (u + 1)) := fun i => F.obj i.1
  let ψ : ∀ i, D i ⟶ F.obj U := fun i => F.map i.2.1
  haveI : Epi (Sigma.desc ψ) := sectionPairCoveringForFu p hX hP U B.sieve₀ hB
  obtain ⟨T, hT, hl⟩ := Stacks.Sheaves.TypeSheaf.exists_covering_of_epi_sigmaDesc D ψ V s
  refine J.transitive hT _ ?_
  intro Y c hc
  obtain ⟨i, t, -⟩ := hl c hc
  obtain ⟨j, k, -⟩ := (Sieve.mem_ofArrows_iff B.X B.f i.2.1).mp i.2.2
  let r := (F.map k).hom.app (op Y) t
  obtain ⟨C, hC, hCA⟩ := etale_basis_cover (X := P) Y
  refine J.superset_covering ?_ hC
  intro L l hl
  obtain ⟨m, n, rfl⟩ := (Sieve.mem_ofArrows_iff C.X C.f l).mp hl
  change Sieve.generate R (((n ≫ C.f m) ≫ c) ≫ b)
  refine ⟨C.X m, n, C.f m ≫ c ≫ b, ?_, by simp only [Category.assoc]⟩
  exact ⟨hCA m, B.X j, hAff j, ⟨(F.obj (B.X j)).obj.map (C.f m).op r⟩⟩

end HodgeAtoms.Stack

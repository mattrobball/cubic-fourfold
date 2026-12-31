module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.finite_scheme_representable_precompose
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u


/-- A finite surjective scheme cover remains one after precomposition by a finite surjective
scheme morphism over the base. -/
@[blueprint "finite_cover_compose_finite_surjective_morphism"]
theorem finiteCover_composeFiniteSurjectiveMorphism
    {B : Scheme.{u}}
    (S : StackOver B)
    (Z : Over B)
    (p : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) S)
    (hCover : IsFiniteSurjectiveSchemeCoverDMStack S Z p)
    (N : Over B)
    (ν : N.left ⟶ Z.left)
    (hSepN : IsSeparated N.hom)
    (hLFTN : LocallyOfFiniteType N.hom)
    (hQCN : QuasiCompact N.hom)
    (hFin : IsFinite ν)
    (hSurj : Function.Surjective (fun x : N.left => ν x))
    (hCompat : N.hom = ν ≫ Z.hom) :
    let q : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom)))
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) :=
        StackOver.Hom.mk'
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ν))
          (by
            intro T x
            change (x.down.as ≫ ν) ≫ Z.hom = x.down.as ≫ N.hom
            rw [hCompat]
            exact Category.assoc _ _ _)
    let pN : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))) S :=
        Over.homMk (q.left ≫ p.left) (by simp only [Category.assoc, Over.w])
    IsFiniteSurjectiveSchemeCoverDMStack S N pN := by
  obtain ⟨hDM, hSepS, hFTS, _hSepZ, _hLFTZ, _hQCZ, hFinRep, hSurjRep⟩ := hCover
  refine ⟨hDM, hSepS, hFTS, hSepN, hLFTN, hQCN, ?_, ?_⟩
  · exact finiteSchemeRepresentable_precompose (X := S.X) (Z := Z.left) p.left hFinRep ν hFin
  · have hνsurj : Surjective ν := (surjective_iff ν).mpr hSurj
    exact compositionRepresentable_of_comp
      (fun {X Y Z} k l hk hl => (@Surjective.comp_iff _ _ _ k l hk).mpr hl) _ _
      (schemeMap_isRepresentableWith ν hνsurj) hSurjRep

end HodgeAtoms.Stack

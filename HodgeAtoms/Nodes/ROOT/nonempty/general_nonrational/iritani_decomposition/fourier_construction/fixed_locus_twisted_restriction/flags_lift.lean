module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordering_rank
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.etale_local_finite_of_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_etale_local_finite_scheme
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleColimits
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Limits

/-- An ordering map split as a finite family over an étale atlas is
representable étale, including after lifting it to the pullback over an
identity base map. -/
theorem bigJFixed_flags_lift {K : Type} [Field K]
    {X U B : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X B) (pU : StackOver.Hom U B) (j : StackOver.Hom U X)
    (I : Type) [Fintype I] {V : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack V) X.X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) v)
    (R : SpaceRep j.left v)
    (hR : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 V)) ≅ Over.mk R.toBase))
    (e : (j.left ≫ p.left : U.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      pU.left ≫ (𝟙 B.X : StackInGroupoids.Hom B.X B.X)) :
    IsRepresentableWith (HoldsViaSome @Etale) j.left ∧
    IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{1, 0} p.left
        (𝟙 B.X : StackInGroupoids.Hom B.X B.X) j.left pU.left e) := by
  have hj_etale : IsRepresentableWith (HoldsViaSome @Etale) j.left := by
    refine ⟨U.X.isGroupoid, X.X.isGroupoid, fun T t => ?_⟩
    let f := Sigma.desc fun _ : I => 𝟙 V
    have hf : IsFinite f := (Stacks.FundamentalGroup.finiteEtale_sigmaDesc
      (f := fun _ : I => 𝟙 V) (fun _ => ⟨inferInstance, inferInstance⟩)).1
    obtain ⟨A⟩ := nonempty_spaceRep_of_etale_atlas (S := U.X) (W := X.X)
      j.left v hv hs R T t
    obtain ⟨W,g,i,_,hi⟩ := FiniteInertiaOfSeparated.finite_scheme_of_etale_local_finite_scheme
      A.isAlgebraicSpace A.toBase (spaceRep_etaleLocal_finite_of_atlas (S := U.X) (W := X.X)
        j.left v hv hs f hf R hR T t A)
    refine ⟨A, ⟨W,i.hom,EtaleAtlas.of_isIso _⟩, ?_⟩
    change Etale (yoneda.preimage (i.hom ≫ A.toBase))
    rw [hi,Functor.preimage_map]
    exact (bigJFixed_ordering_rank_of_fintype (S := U.X) (W := X.X) j.left v hv hs I R
      hR t A g ⟨Over.isoMk i hi⟩).1
  refine ⟨hj_etale,?_⟩
  exact isRepresentableEtale_lift_of_etale p.left (𝟙 B.X) j.left pU.left e hj_etale
    (isRepresentableEtale_of_isFiberwiseEquiv _ (StackInGroupoids.Hom.isFiberwiseEquiv_id B.X))

end HodgeAtoms.Stack

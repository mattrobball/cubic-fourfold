module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_presentation_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_point_identities

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- An invariant affine open of the pulled-back presentation through a lifted point, with its open substack and the restricted presentation. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_chart"]
theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_chart
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U) (hq : IsIntegralHom q)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (κ : Scheme.{u}) (hκ : IsSpecOfField κ) (iV : κ ⟶ V)
    (xκ : W.toSchPseudofunctor.obj ⟨op κ⟩)
    (hxκ : pt (yoneda.obj U) ((w.app ⟨op κ⟩).toFunctor.obj xκ) = iV ≫ q)
    (VA : Scheme.{u}) (hVA : IsAffine VA)
    (a : yoneda.obj VA ⟶ A.obj)
    (hAet : (MorphismProperty.presheaf (@Etale) a))
    (hAsep : (MorphismProperty.presheaf (@IsSeparated) a))
    (W' : StackInGroupoids.{u}) (fst : StackInGroupoids.Hom W' W)
    (snd : StackInGroupoids.Hom W' (schemeStack VA)) (hW' : IsAlgebraicStack W')
    (comm : Nonempty (Pseudofunctor.StrongTrans.Modification
      (snd.vcomp (HodgeAtoms.Stack.ofPresheafHom a)) (fst.vcomp h)))
    (hCart : HodgeAtoms.Stack.IsTwoCartesian fst snd h
      (HodgeAtoms.Stack.ofPresheafHom a))
    (κ' : Scheme.{u}) (hκ' : IsSpecOfField κ') (r : κ' ⟶ κ) (j : κ' ⟶ VA) (p : κ' ⟶ V)
    (hj : pt A.obj ((h.app ⟨op κ'⟩).toFunctor.obj
        ((W.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj xκ)) = a.app (op κ') j)
    (hp : Nonempty
      ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)).vcomp v).app ⟨op κ'⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 κ'))) ≅
        (W.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj xκ))
    (P : Scheme.{u}) (pV : P ⟶ V) (pW' : StackInGroupoids.Hom (schemeStack P) W')
    (hP : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack V) pW'
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)) fst v) :
    ∃ (W0 : StackInGroupoids.{u}) (ι : StackInGroupoids.Hom W0 W')
      (V0 : Scheme.{u}) (o : V0 ⟶ P) (π0 : StackInGroupoids.Hom (schemeStack V0) W0)
      (z : κ' ⟶ V0),
      AlgebraicGeometry.IsOpenImmersion o ∧
      HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack P) π0
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)) ι pW' ∧
      IsAlgebraicStack W0 ∧
      IsRepresentableWith
        (fun Y T (r : Y ⟶ yoneda.obj T) =>
          ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
            e.hom ≫ r = yoneda.map p ∧ AlgebraicGeometry.IsOpenImmersion p)
        (F := W0.toSchPseudofunctor) (G := W'.toSchPseudofunctor) ι ∧
      IsAffine V0 ∧
      IsRepresentableWith
        (fun Y T (q : Y ⟶ yoneda.obj T) =>
          ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
            e.hom ≫ q = yoneda.map p ∧
            IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
        (F := (schemeStack V0).toSchPseudofunctor) (G := W0.toSchPseudofunctor) π0 ∧
      pt (yoneda.obj U)
          ((w.app ⟨op κ'⟩).toFunctor.obj
            ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map z)).vcomp
                (π0.vcomp (ι.vcomp fst))).app
                ⟨op κ'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 κ'))))) =
        r ≫ iV ≫ q ∧
      pt A.obj
          ((h.app ⟨op κ'⟩).toFunctor.obj
            ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map z)).vcomp
                (π0.vcomp (ι.vcomp fst))).app
                ⟨op κ'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 κ'))))) =
        a.app (op κ') j := by
  have hpW' :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_presentationProperties
      W V hV v hv W' fst P pV pW' hP
  obtain ⟨V0, o, z, ho, hV0, hz, hsat⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_open
      W V hV v hv A h VA hVA a hAet hAsep W' fst snd comm hCart κ hκ xκ κ' hκ' r j p hj hp
      P pV pW' hP
  obtain ⟨W0, ι, π0, hCart0, hW0, hι, hπ0⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openSubstack
      W' hW' P pW' hpW' V0 o ho hV0 hsat
  have hpt :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_pointIdentities
      W V v U w q hmod A h VA a κ iV xκ hxκ κ' r j p hj hp W' fst P pV pW' hP
      W0 ι V0 o π0 z hz hCart0
  exact ⟨W0, ι, V0, o, π0, z, ho, hCart0, hW0, hι, hV0, hπ0, hpt.1, hpt.2⟩

end HodgeAtoms.Stack

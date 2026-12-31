module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_map_smooth_of_is_representable_smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

@[blueprint "normalization_morphism_proper.finite_factorization.atlas_representation_map_lft"]
theorem atlas_map_to_representation_locallyOfFiniteType {X Y : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X Y)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y)
    (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} p t))
    (R : SpaceRep p t) {V : Scheme.{u}} (e : yoneda.obj V ≅ R.space) :
    LocallyOfFiniteType (yoneda.preimage
      (homOfStrongTrans (A.map ≫ R.bicategoricalEquivalence.inv) ≫ e.inv)) := by
  let eTarget : Bicategory.Equivalence (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)) := by
    let mapInv : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V) :=
      HodgeAtoms.Stack.ofPresheafHom e.inv
    let mapHom : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V) ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
      HodgeAtoms.Stack.ofPresheafHom e.hom
    let unit : 𝟙 (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) ≅ mapInv ≫ mapHom :=
      Pseudofunctor.StrongTrans.isoMk
        (fun b => Cat.Hom.isoMk <| NatIso.ofComponents
          (fun s => eqToIso (congrArg (fun r => ULift.up (Discrete.mk r)) (by
            have h : e.hom.app b.as (e.inv.app b.as s.down.as) = s.down.as := by simp
            exact h.symm)))
          (fun _ => Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _))
        (fun _ => by ext s; exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _)
    let counit : mapHom ≫ mapInv ≅ 𝟙 (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)) :=
      Pseudofunctor.StrongTrans.isoMk
        (fun b => Cat.Hom.isoMk <| NatIso.ofComponents
          (fun s => eqToIso (congrArg (fun r => ULift.up (Discrete.mk r)) (by
            have h : e.inv.app b.as (e.hom.app b.as s.down.as) = s.down.as := by simp
            exact h)))
          (fun _ => Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _))
        (fun _ => by ext s; exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _)
    exact Bicategory.Equivalence.mkOfAdjointifyCounit unit counit
  let E : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} p t) (schemeStack V).toSchPseudofunctor :=
    R.bicategoricalEquivalence.symm.trans eTarget
  have hAtlas : IsRepresentableWith (HoldsViaSome @Smooth) (A.map ≫ E.hom) :=
    (representability_for_artin_clauses_transport E A.U A.map).2.1.mp A.isSmooth
  let k : A.U ⟶ V := yoneda.preimage
    (homOfStrongTrans (A.map ≫ R.bicategoricalEquivalence.inv) ≫ e.inv)
  have hcomp : homOfStrongTrans (A.map ≫ E.hom) =
      homOfStrongTrans (A.map ≫ R.bicategoricalEquivalence.inv) ≫ e.inv := by
    ext S x
    rfl
  have hk : yoneda.map k = homOfStrongTrans (A.map ≫ E.hom) := by
    dsimp [k]
    rw [yoneda.map_preimage]
    exact hcomp.symm
  let schemeMap : (schemeStack A.U).toSchPseudofunctor ⟶
      (schemeStack V).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
  have hIso : schemeMap ≅ A.map ≫ E.hom :=
    eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom) hk) ≪≫
      mapNatTransHomOfStrongTransIso (A.map ≫ E.hom)
  have hSchemeMap : IsRepresentableWith (HoldsViaSome @Smooth) schemeMap :=
    isRepresentableWith_of_iso hIso.symm hAtlas
  have hSmooth : Smooth k := schemeMap_smooth_of_isRepresentableSmooth k hSchemeMap
  have : Smooth k := hSmooth
  change LocallyOfFiniteType k
  infer_instance

end HodgeAtoms.Stack

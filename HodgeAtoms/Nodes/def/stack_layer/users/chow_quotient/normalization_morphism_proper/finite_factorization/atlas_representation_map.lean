module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
public import HodgeAtoms.Nodes.def.stack_layer.discrete_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

@[blueprint "normalization_morphism_proper.finite_factorization.atlas_representation_map"]
theorem exists_atlas_map_to_representation {B : Scheme.{u}} {X Y : StackOver B}
    (p : StackOver.Hom X Y)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X)
    (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left t))
    (R : SpaceRep p.left t) {V : Scheme.{u}} (e : yoneda.obj V ≅ R.space) :
    (yoneda.preimage (homOfStrongTrans (A.map ≫ R.bicategoricalEquivalence.inv) ≫ e.inv)) ≫
        yoneda.preimage (e.hom ≫ R.toBase) =
        yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
          (Y := yoneda.obj T)
          (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t))) := by
  apply yoneda.map_injective
  simp only [Functor.map_comp, yoneda.map_preimage]
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  let E := R.bicategoricalEquivalence
  let snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t
  let baseMap := CategoryTheory.Pseudofunctor.ofPresheafMap R.toBase
  have hbase : homOfStrongTrans baseMap = R.toBase := by
    ext S x
    rfl
  have hcomp :
      homOfStrongTrans (A.map ≫ R.bicategoricalEquivalence.inv ≫ baseMap) =
        homOfStrongTrans (A.map ≫ R.bicategoricalEquivalence.inv) ≫
          homOfStrongTrans baseMap := by
    ext S x
    rfl
  have hInv :
      E.inv ≫ baseMap ≅ snd := by
    calc
      _ ≅ E.inv ≫ (E.hom ≫ snd) :=
        Bicategory.whiskerLeftIso E.inv
          R.bicategoricalEquivalenceToBase.symm
      _ ≅ (E.inv ≫ E.hom) ≫ snd := (Bicategory.associator E.inv E.hom snd).symm
      _ ≅ 𝟙 _ ≫ snd := Bicategory.whiskerRightIso E.counit snd
      _ ≅ snd := Bicategory.leftUnitor _
  calc
    _ = homOfStrongTrans (A.map ≫ E.inv ≫ baseMap) := by
      rw [← hbase, ← hcomp]
    _ = homOfStrongTrans (A.map.vcomp snd) :=
      by
        ext c x
        exact hom_eq _ ((hInv.hom.as.app ⟨c⟩).toNatTrans.app
          ((A.map.app ⟨c⟩).toFunctor.obj ⟨⟨x⟩⟩))

end HodgeAtoms.Stack

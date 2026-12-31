module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_factorization.atlas_representation_map
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_factorization.atlas_representation_map_lft
public import HodgeAtoms.Nodes.def.stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a representable morphism with finite scheme base changes, the map from a smooth atlas of
its base change to the test scheme factors through a scheme by a locally finite type map followed
by a finite map. -/
@[blueprint "normalization_morphism_proper.finite_factorization"]
theorem exists_lft_finite_factorization {B : Scheme.{u}} {X Y : StackOver B}
    (p : StackOver.Hom X Y)
    (hp : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z),
          IsFinite (yoneda.preimage (e.hom ≫ q)))
      p.left)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X)
    (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left t)) :
    ∃ (V : Scheme.{u}) (f : A.U ⟶ V) (g : V ⟶ T),
      LocallyOfFiniteType f ∧ IsFinite g ∧
        f ≫ g = yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
          (Y := yoneda.obj T)
          (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t))) := by
  obtain ⟨R, hR⟩ := hp.2.2 T t
  obtain ⟨V, e, hg⟩ := hR
  let f : A.U ⟶ V := yoneda.preimage
    (homOfStrongTrans (A.map ≫ R.bicategoricalEquivalence.inv) ≫ e.inv)
  have hfg := exists_atlas_map_to_representation p T t A R e
  have hf := atlas_map_to_representation_locallyOfFiniteType p.left T t A R e
  exact ⟨V, f, yoneda.preimage (e.hom ≫ R.toBase), hf, hg, hfg⟩

end HodgeAtoms.Stack

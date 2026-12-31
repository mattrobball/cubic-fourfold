module
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_exists_of_source_equiv
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import TauCeti.CategoryTheory.Sites.Descent.Discrete
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- If `G ×_H T` is represented by an algebraic space and `f : F ⟶ G` is an equivalence on every
scheme, then an isomorphic space over `T` represents `F ×_H T`. -/
theorem exists_spaceRep_vcomp_of_isEquivalence {F G H : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom F G) (g : StackInGroupoids.Hom G H)
    (hf : ∀ a, (f.app a).toFunctor.IsEquivalence) {T : Scheme.{u}}
    {t : StackInGroupoids.Hom (schemeStack T) H} (R : SpaceRep g t) :
    ∃ (R' : SpaceRep (f.vcomp g) t) (e : R'.space ≅ R.space), R'.toBase = e.hom ≫ R.toBase := by
  let f' : F.toSchPseudofunctor ⟶ G.toSchPseudofunctor := f
  let g' : G.toSchPseudofunctor ⟶ H.toSchPseudofunctor := g
  have hf' : ∀ a, (f'.app a).toFunctor.IsEquivalence := hf
  let E := f'.equivalenceOfIsEquivalence
  let i : E.inv ≫ f' ≫ g' ≅ g' :=
    (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso E.counit g' ≪≫
      Bicategory.leftUnitor g'
  exact SpaceRep.exists_of_sourceEquiv (A₁ := G) (A₂ := F) (f₁ := g) (f₂ := f.vcomp g)
    E.inv f E.counit.hom.as E.unit.inv.as i.hom.as R

/-- An open locus in `T` representing `G ×_H T` also represents `F ×_H T` when `f : F ⟶ G` is an
equivalence on every scheme. -/
theorem exists_openLocus_vcomp_of_isEquivalence {F G H : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom F G) (g : StackInGroupoids.Hom G H)
    (hf : ∀ a, (f.app a).toFunctor.IsEquivalence) {T : Scheme.{u}}
    {t : StackInGroupoids.Hom (schemeStack T) H} (R : SpaceRep g t)
    (ho : (MorphismProperty.presheaf @IsOpenImmersion) R.toBase) {C : Over T → Prop}
    (h : ∀ V : Over T,
      (∃ z : yoneda.obj V.left ⟶ R.space, z ≫ R.toBase = yoneda.map V.hom) ↔ C V) :
    ∃ R' : SpaceRep (f.vcomp g) t, (MorphismProperty.presheaf @IsOpenImmersion) R'.toBase ∧
      ∀ V : Over T,
        (∃ z : yoneda.obj V.left ⟶ R'.space, z ≫ R'.toBase = yoneda.map V.hom) ↔ C V := by
  obtain ⟨R', e, he⟩ := exists_spaceRep_vcomp_of_isEquivalence f g hf R
  have hres : (MorphismProperty.presheaf @IsOpenImmersion.{u}).RespectsIso := inferInstance
  refine ⟨R', ?_, fun V => ?_⟩
  · rw [he]
    exact (MorphismProperty.cancel_left_of_respectsIso
      (P := MorphismProperty.presheaf @IsOpenImmersion.{u}) e.hom R.toBase).mpr ho
  · rw [← h V, he]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z ≫ e.hom, (Category.assoc _ _ _).trans hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨z ≫ e.inv, by rw [Category.assoc, e.inv_hom_id_assoc, hz]⟩

/-- The map of stacks induced by an isomorphism of schemes is an equivalence on every scheme. -/
theorem schemeStackMap_isEquivalence {V W : Scheme.{u}} (φ : V ⟶ W) [IsIso φ]
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((schemeStackMap φ).app T).toFunctor.IsEquivalence := by
  let K := ((schemeStackMap φ).app T).toFunctor
  have hs (x y : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).obj T) :
      Subsingleton (x ⟶ y) := inferInstance
  have hs' (x y : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W)).obj T) :
      Subsingleton (x ⟶ y) := inferInstance
  refine
    { faithful := ⟨fun {x y} a b _ => (hs x y).elim a b⟩
      full := ⟨fun {x y} a => ?_⟩
      essSurj := ⟨fun y => ?_⟩ }
  · have h : pt (yoneda.obj V) (T := T.as.unop) x = pt (yoneda.obj V) (T := T.as.unop) y :=
      (cancel_mono φ).mp (hom_eq (yoneda.obj W) (T := T.as.unop) a)
    exact ⟨homOfEq (yoneda.obj V) h, (hs' _ _).elim _ _⟩
  · let z : T.as.unop ⟶ W := pt (yoneda.obj W) (T := T.as.unop) y
    let x : (schemeStack V).toSchPseudofunctor.obj T :=
      show ULift.{u + 1} (Discrete (T.as.unop ⟶ V)) from ⟨⟨z ≫ inv φ⟩⟩
    have h : pt (yoneda.obj W) (T := T.as.unop) (K.obj x) = z :=
      (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (IsIso.inv_hom_id φ)).trans
        (Category.comp_id z))
    exact ⟨x, ⟨⟨homOfEq (yoneda.obj W) h, homOfEq (yoneda.obj W) h.symm, (hs' _ _).elim _ _,
      (hs' _ _).elim _ _⟩⟩⟩

end HodgeAtoms.Stack

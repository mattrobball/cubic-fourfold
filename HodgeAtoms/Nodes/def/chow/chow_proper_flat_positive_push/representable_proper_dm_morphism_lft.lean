module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_lft.smooth_atlas_equiv_transport
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_lft.stack_over_alg_space_atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.separated_finite_type_of_space_quotient.lft_atlas_of_alg_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private def strongTransAssociator {F G H K : SchPseudofunctor.{u}}
    (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ K) :
    (f ≫ g) ≫ h ≅ f ≫ (g ≫ h) := α_ f g h

private def strongTransWhiskerLeft {F G H : SchPseudofunctor.{u}}
    (f : F ⟶ G) {g h : G ⟶ H} (e : g ≅ h) : f ≫ g ≅ f ≫ h :=
  Bicategory.whiskerLeftIso f e

private theorem smoothAtlas_comp_map {U T : Scheme.{u}}
    {D P : SchPseudofunctor.{u}}
    (e : Bicategory.Equivalence D P)
    (a : (schemeStack U).toSchPseudofunctor ⟶ P)
    (p : D ⟶ (schemeStack T).toSchPseudofunctor)
    (q : P ⟶ (schemeStack T).toSchPseudofunctor)
    (h : e.symm.hom ≫ p ≅ 𝟙 P ≫ q) :
    homOfStrongTrans ((a ≫ e.symm.hom) ≫ p) = homOfStrongTrans (a ≫ q) := by
  have hMap : (a ≫ e.symm.hom) ≫ p ≅ a ≫ (𝟙 P ≫ q) :=
    (strongTransAssociator a e.symm.hom p).trans (strongTransWhiskerLeft a h)
  have hUnit : a ≫ (𝟙 P ≫ q) ≅ a ≫ q :=
    strongTransWhiskerLeft a (λ_ q)
  exact ((homOfStrongTrans_functorial).2.2 hMap).trans
    ((homOfStrongTrans_functorial).2.2 hUnit)

/-- Locally finite type on every smooth atlas of a base change of a proper morphism of
Deligne–Mumford stacks. -/
@[blueprint "representable_proper_dm_morphism.lft"]
theorem representableProperDM_morphism_lft {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackInGroupoids.Hom X.X Y.X) (hf : IsProperStack f) :
    ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X)
      (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t)),
      LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
        (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)))) := by
  intro T t A
  have hfRep : IsRepresentableWith IsProperHom f :=
    IsProperStack.iff_representable f |>.1 hf
  obtain ⟨R, hR⟩ := hfRep.2.2 T t
  have hLft : HoldsViaSome @LocallyOfFiniteType R.toBase :=
    (isProperHom_iff R.toBase).mp hR |>.2.1.2
  let M : Over (AlgSpace.ofScheme.obj T) :=
    Over.mk (ObjectProperty.homMk (Y := AlgSpace.ofScheme.obj T)
      (X := (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u})) R.toBase)
  let e := R.bicategoricalEquivalence
  have he : e = R.bicategoricalEquivalence := rfl
  have hTransport := smoothAtlas_equiv_transport e.symm A
  let A' : SmoothAtlas (StackOver.ofAlgSpace M).X.toSchPseudofunctor :=
    ⟨A.U, A.map ≫ e.symm.hom, hTransport.1, hTransport.2⟩
  have hA := locally_finite_type_atlas_of_alg_space M hLft A'
  have hBaseRaw :
      R.bicategoricalEquivalence.symm.hom ≫ HodgeAtoms.Stack.ofPresheafHom R.toBase ≅
        𝟙 _ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t := by
    calc
      R.bicategoricalEquivalence.symm.hom ≫ HodgeAtoms.Stack.ofPresheafHom R.toBase ≅
          R.bicategoricalEquivalence.symm.hom ≫
            (R.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) :=
        Bicategory.whiskerLeftIso R.bicategoricalEquivalence.symm.hom
          R.bicategoricalEquivalenceToBase.symm
      _ ≅ (R.bicategoricalEquivalence.symm.hom ≫ R.bicategoricalEquivalence.hom) ≫
            TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t :=
        (α_ _ _ _).symm
      _ ≅ 𝟙 _ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t :=
        Bicategory.whiskerRightIso R.bicategoricalEquivalence.counit _
  have hBase : e.symm.hom ≫ HodgeAtoms.Stack.ofPresheafHom R.toBase ≅
      𝟙 _ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t := by
    simpa only [he] using hBaseRaw
  have hHom := smoothAtlas_comp_map e A.map
    (HodgeAtoms.Stack.ofPresheafHom R.toBase)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) hBase
  have hAtlasStr := stackOverOfAlgSpace_atlasStr M A'
  have hHom' : homOfStrongTrans (A'.map.vcomp (StackOver.ofAlgSpace M).toBase) =
      homOfStrongTrans (A.map ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) := by
    change homOfStrongTrans ((A.map ≫ e.symm.hom) ≫ HodgeAtoms.Stack.ofPresheafHom R.toBase) =
      homOfStrongTrans (A.map ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)
    exact hHom
  have hScheme := congrArg yoneda.preimage hHom'
  rw [hAtlasStr, hScheme] at hA
  exact hA

end HodgeAtoms.Stack

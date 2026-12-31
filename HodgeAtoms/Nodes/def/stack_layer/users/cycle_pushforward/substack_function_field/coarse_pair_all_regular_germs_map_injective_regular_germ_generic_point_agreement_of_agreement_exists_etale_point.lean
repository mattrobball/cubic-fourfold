module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm
public import Mathlib.AlgebraicGeometry.Stalk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_injective_regular_germ_generic_point_agreement_of_agreement_exists_restricted_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_injective_regular_germ_generic_point_agreement_of_agreement_generic_point_image

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- There is an étale object over a dense open subset of `|W|` contained in the coarse
preimage of `U`, a morphism from it to `h_U` compatible with the coarse morphism, and a
scheme point of its underlying algebraic space mapping to the generic point of `U`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_injective.regular_germ.generic_point_agreement_of_agreement.exists_etale_point"]
theorem coarsePairSectionToRationalGerm_genericPointAgreement_existsEtalePoint
    {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X) (M : AlgSpace.{u})
    (hDM : IsDeligneMumford W.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (π : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M π)
    (V : Scheme.{u}) (hV : IsAffine V ∧ Nonempty V ∧ IsIntegral V)
    (j : yoneda.obj V ⟶ M.obj) (hj : (@IsOpenImmersion).presheaf j)
    (hd : DenseRange (Points.map j))
    (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
    (i : U.1 ⟶ V) [IsOpenImmersion i] [AlgebraicGeometry.IsIntegral U.1]
    (hOpenDense : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        (coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j)) ∧
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        (coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j)))
    (hRange : ∀ (hJ : (@IsOpenImmersion).presheaf (yoneda.map i ≫ j))
      (S : denseOpenEtaleSubcategory W.W.toStack
        ⟨coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j), hOpenDense⟩)
      (T : Scheme.{u}) (g : yoneda.obj T ⟶ S.1.V.obj),
      Set.range (𝟙 T) ⊆
        Set.range (hJ.rep.snd (g ≫ homOfStrongTrans (X := S.1.V.obj) (Y := M.obj)
          (S.1.v.vcomp π))))
    (B0 : {s : Set (dmFiniteTypeProperStacks.points W.W.toStack) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s})
    (hB0 : B0.1 ⊆ coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j)) :
    ∃ (W' : denseOpenEtaleSubcategory W.W.toStack B0)
      (φ : W'.1.V.obj ⟶ yoneda.obj U.1)
      (T : Scheme.{u}) (x : yoneda.obj T ⟶ W'.1.V.obj) (t₀ : T) (u : T ⟶ U.1),
      φ ≫ (yoneda.map i ≫ j) =
        homOfStrongTrans (X := W'.1.V.obj) (Y := M.obj) (W'.1.v.vcomp π) ∧
      x ≫ φ = yoneda.map u ∧
      u t₀ = genericPoint ↥U.1 := by
  obtain ⟨A₁, p₁, z₁, hη, hmem, hEt⟩ :=
    coarsePairSectionToRationalGerm_genericPointAgreement_existsRestrictedAtlas X W hDM B0
  let W'obj : AlgebraicSpaceEtaleObject W.W.toStack.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj A₁, p₁, hEt⟩
  have hmem' : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ W'obj.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
        ((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp W'obj.v) t ∈ B0.1 := by
    intro T g t
    exact hmem T g.hom t
  let W' : denseOpenEtaleSubcategory W.W.toStack B0 := ⟨W'obj, hmem'⟩
  let W'A : denseOpenEtaleSubcategory W.W.toStack
      ⟨coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j), hOpenDense⟩ :=
    ⟨W'obj, fun T g t => hB0 (hmem' T g t)⟩
  have hJU : (@IsOpenImmersion).presheaf (yoneda.map i ≫ j) :=
    MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map_iff.mpr (inferInstance : IsOpenImmersion i)) hj
  haveI : Mono (yoneda.map i ≫ j) := by
    apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ hJU
    intro B' C' f' hf'
    exact (inferInstance : Mono f')
  have hinv : inv (Subfunctor.toRange (yoneda.map i ≫ j)) ≫ (yoneda.map i ≫ j) =
      (Subfunctor.range (yoneda.map i ≫ j)).ι := by
    calc
      inv (Subfunctor.toRange (yoneda.map i ≫ j)) ≫ (yoneda.map i ≫ j) =
          inv (Subfunctor.toRange (yoneda.map i ≫ j)) ≫
            (Subfunctor.toRange (yoneda.map i ≫ j) ≫ (Subfunctor.range (yoneda.map i ≫ j)).ι) :=
        congrArg (fun k => inv (Subfunctor.toRange (yoneda.map i ≫ j)) ≫ k)
          (Subfunctor.toRange_ι (yoneda.map i ≫ j)).symm
      _ = (Subfunctor.range (yoneda.map i ≫ j)).ι := IsIso.inv_hom_id_assoc _ _
  have imageContainment : ∀ S : denseOpenEtaleSubcategory W.W.toStack
        ⟨coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j), hOpenDense⟩,
      Subfunctor.range (homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π)) ≤
        Subfunctor.range (yoneda.map i ≫ j) := by
    intro S T y hy
    obtain ⟨x, rfl⟩ := hy
    let c := homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π)
    let g : yoneda.obj T.unop ⟶ M.obj := yonedaEquiv.symm x ≫ c
    let : IsOpenImmersion (hJU.rep.snd g) := hJU.property_snd g
    let l := IsOpenImmersion.lift (hJU.rep.snd g) (𝟙 T.unop)
      (hRange hJU S T.unop (yonedaEquiv.symm x))
    have hl : l ≫ hJU.rep.snd g = 𝟙 T.unop :=
      IsOpenImmersion.lift_fac _ _ _
    have hfac : yoneda.map (l ≫ hJU.rep.fst' g) ≫ (yoneda.map i ≫ j) = g := by
      rw [Functor.map_comp, Category.assoc, hJU.rep.map_fst', hJU.rep.w,
        ← Functor.map_comp_assoc, hl, yoneda.map_id, Category.id_comp]
    refine ⟨l ≫ hJU.rep.fst' g, ?_⟩
    have h2 := congrArg yonedaEquiv hfac
    simpa only [g, yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply] using h2
  let φ : W'.1.V.obj ⟶ yoneda.obj U.1 :=
    Subfunctor.lift (homOfStrongTrans (X := W'A.1.V.obj) (Y := M.obj) (W'A.1.v.vcomp π))
      (imageContainment W'A) ≫ inv (Subfunctor.toRange (yoneda.map i ≫ j))
  have hφfac : φ ≫ (yoneda.map i ≫ j) =
      homOfStrongTrans (X := W'.1.V.obj) (Y := M.obj) (W'.1.v.vcomp π) := by
    show (Subfunctor.lift (homOfStrongTrans (X := W'A.1.V.obj) (Y := M.obj) (W'A.1.v.vcomp π))
        (imageContainment W'A) ≫ inv (Subfunctor.toRange (yoneda.map i ≫ j))) ≫
        (yoneda.map i ≫ j) = _
    rw [Category.assoc, hinv, Subfunctor.lift_ι]
  refine ⟨W', φ, A₁, 𝟙 _, z₁, yoneda.preimage φ, hφfac, ?_, ?_⟩
  · exact (Category.id_comp φ).trans (yoneda.map_preimage φ).symm
  · refine coarsePairSectionToRationalGerm_genericPointAgreement_genericPointImage X W M hDM
      hSep hFT π hc V hV j hj U i A₁ p₁ z₁ hη (yoneda.preimage φ) ?_
    rw [show yoneda.map (yoneda.preimage φ) = φ from yoneda.map_preimage φ]
    exact hφfac

end HodgeAtoms.Stack

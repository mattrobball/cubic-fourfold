module

public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm
import all HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section_germ_eqvgen

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- If two global functions on `U` have the same coarse-pair rational germ, then the
representatives defining those germs agree on a common dense open subset of `|W|`: there is a
dense open `B ⊆ A` such that on every étale object over `B` the sheafified pullbacks along any
morphism to `h_U` compatible with the coarse morphism agree. -/
theorem coarsePairSectionToRationalGerm_germAgreement_of_eq {B : Scheme.{u}} (X : StackOver B)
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
    (i : U.1 ⟶ V) [IsOpenImmersion i]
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
    (f g : globalFunctions (yoneda.obj U.1))
    (h : coarsePairSectionToRationalGerm X W M hDM hSep hFT π hc V hV j hj hd U i
        hOpenDense hRange f =
      coarsePairSectionToRationalGerm X W M hDM hSep hFT π hc V hV j hj hd U i
        hOpenDense hRange g) :
    ∃ B : {s : Set (dmFiniteTypeProperStacks.points W.W.toStack) //
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s ∧
          @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s},
      B.1 ⊆ coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j) ∧
      ∀ (W' : denseOpenEtaleSubcategory W.W.toStack B)
        (φ : W'.1.V.obj ⟶ yoneda.obj U.1),
        φ ≫ (yoneda.map i ≫ j) =
          homOfStrongTrans (X := W'.1.V.obj) (Y := M.obj) (W'.1.v.vcomp π) →
        (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
            (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
              forget₂ CommRingCat RingCat)).app (op W'.1) (globalFunctionsMap φ f) =
          (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
            (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
              forget₂ CommRingCat RingCat)).app (op W'.1) (globalFunctionsMap φ g) := by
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
            (Subfunctor.toRange (yoneda.map i ≫ j) ≫
              (Subfunctor.range (yoneda.map i ≫ j)).ι) :=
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
  let liftφ : ∀ S : denseOpenEtaleSubcategory W.W.toStack
        ⟨coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j), hOpenDense⟩,
      S.1.V.obj ⟶ yoneda.obj U.1 := fun S =>
    Subfunctor.lift (homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π))
      (imageContainment S) ≫ inv (Subfunctor.toRange (yoneda.map i ≫ j))
  have liftφ_fac : ∀ S : denseOpenEtaleSubcategory W.W.toStack
        ⟨coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j), hOpenDense⟩,
      liftφ S ≫ (yoneda.map i ≫ j) =
        homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π) := by
    intro S
    show (Subfunctor.lift (homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π))
        (imageContainment S) ≫ inv (Subfunctor.toRange (yoneda.map i ≫ j))) ≫
        (yoneda.map i ≫ j) =
      homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π)
    rw [Category.assoc, hinv, Subfunctor.lift_ι]
  unfold coarsePairSectionToRationalGerm at h
  dsimp only at h
  obtain ⟨B, hBA, heq⟩ :=
    rationalSectionGerm_eqvgen _ _ _ _ (rationalSection.mk_eq_mk.mp h)
  refine ⟨B, hBA.trans Set.inter_subset_left, fun W' φ hφ => ?_⟩
  have hcomp := heq (op W')
  dsimp only at hcomp
  have hlift : liftφ ⟨W'.1, fun T g t => (hBA (W'.2 T g t)).1⟩ = φ :=
    (cancel_mono (yoneda.map i ≫ j)).mp ((liftφ_fac _).trans hφ.symm)
  rw [← hlift]
  exact hcomp

/-- If a representative `r` of a rational section of `O_W` and a global function `s` on `U`
agree on every étale object over a dense open `Bd` contained in both domains (the component
of `r` equals the sheafified pullback of `s` along every morphism to `h_U` compatible with
the coarse morphism), then the germ of `r` is the coarse-pair rational germ of `s`. This is
the converse reading of `coarsePairSectionToRationalGerm_germAgreement_of_eq`: the
representative used in the definition of `coarsePairSectionToRationalGerm` has components
the sheafified pullbacks of `s` along its induced morphisms to `h_U`. -/
theorem coarsePairSectionToRationalGerm_mk_eq_of_agreement {B : Scheme.{u}} (X : StackOver B)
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
    (i : U.1 ⟶ V) [IsOpenImmersion i]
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
    (s : globalFunctions (yoneda.obj U.1))
    (r : rationalSectionRepresentative W.W.toStack
      (SheafOfModules.unit (structureSheaf W.W.toStack.toSchPseudofunctor)))
    (Bd : {s : Set (dmFiniteTypeProperStacks.points W.W.toStack) //
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s ∧
          @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s})
    (hBd : Bd.1 ⊆ r.1.1 ∩
      coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j))
    (hcomp : (letI : Category (denseOpenEtaleSubcategory W.W.toStack r.1) :=
          ObjectProperty.FullSubcategory.category _
        ∀ (S : (denseOpenEtaleSubcategory W.W.toStack Bd)ᵒᵖ)
          (φ : S.unop.1.V.obj ⟶ yoneda.obj U.1),
          φ ≫ (yoneda.map i ≫ j) =
            homOfStrongTrans (X := S.unop.1.V.obj) (Y := M.obj) (S.unop.1.v.vcomp π) →
          r.2.1 (op ⟨S.unop.1, fun T g t => (hBd (S.unop.2 T g t)).1⟩) =
            (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
              (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
                forget₂ CommRingCat RingCat)).app (op S.unop.1) (globalFunctionsMap φ s))) :
    rationalSection.mk r =
      coarsePairSectionToRationalGerm X W M hDM hSep hFT π hc V hV j hj hd U i
        hOpenDense hRange s := by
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
            (Subfunctor.toRange (yoneda.map i ≫ j) ≫
              (Subfunctor.range (yoneda.map i ≫ j)).ι) :=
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
  let liftφ : ∀ S : denseOpenEtaleSubcategory W.W.toStack
        ⟨coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j), hOpenDense⟩,
      S.1.V.obj ⟶ yoneda.obj U.1 := fun S =>
    Subfunctor.lift (homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π))
      (imageContainment S) ≫ inv (Subfunctor.toRange (yoneda.map i ≫ j))
  have liftφ_fac : ∀ S : denseOpenEtaleSubcategory W.W.toStack
        ⟨coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j), hOpenDense⟩,
      liftφ S ≫ (yoneda.map i ≫ j) =
        homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π) := by
    intro S
    show (Subfunctor.lift (homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π))
        (imageContainment S) ≫ inv (Subfunctor.toRange (yoneda.map i ≫ j))) ≫
        (yoneda.map i ≫ j) =
      homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π)
    rw [Category.assoc, hinv, Subfunctor.lift_ι]
  unfold coarsePairSectionToRationalGerm
  apply rationalSection.sound
  refine ⟨Bd, hBd, fun V => ?_⟩
  have hφ := hcomp V
    (liftφ ⟨V.unop.1, fun T g t => (hBd (V.unop.2 T g t)).2⟩) (liftφ_fac _)
  exact hφ

/-- Converse reading of `coarsePairSectionToRationalGerm_mk_eq_of_agreement`: if a
representative `r` has the same germ as the coarse-pair rational germ of `s`, then `r` agrees
with the sheafified pullbacks of `s` along every morphism to `h_U` compatible with the coarse
morphism, on every étale object over some dense open contained in both domains. -/
theorem coarsePairSectionToRationalGerm_agreement_of_mk_eq {B : Scheme.{u}} (X : StackOver B)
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
    (i : U.1 ⟶ V) [IsOpenImmersion i]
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
    (s : globalFunctions (yoneda.obj U.1))
    (r : rationalSectionRepresentative W.W.toStack
      (SheafOfModules.unit (structureSheaf W.W.toStack.toSchPseudofunctor)))
    (h : rationalSection.mk r =
      coarsePairSectionToRationalGerm X W M hDM hSep hFT π hc V hV j hj hd U i
        hOpenDense hRange s) :
    ∃ Bd : {s : Set (dmFiniteTypeProperStacks.points W.W.toStack) //
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s ∧
          @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s},
      ∃ hBd : Bd.1 ⊆ r.1.1 ∩
        coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j),
      (letI : Category (denseOpenEtaleSubcategory W.W.toStack r.1) :=
          ObjectProperty.FullSubcategory.category _
        ∀ (S : (denseOpenEtaleSubcategory W.W.toStack Bd)ᵒᵖ)
          (φ : S.unop.1.V.obj ⟶ yoneda.obj U.1),
          φ ≫ (yoneda.map i ≫ j) =
            homOfStrongTrans (X := S.unop.1.V.obj) (Y := M.obj) (S.unop.1.v.vcomp π) →
          r.2.1 (op ⟨S.unop.1, fun T g t => (hBd (S.unop.2 T g t)).1⟩) =
            (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
              (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
                forget₂ CommRingCat RingCat)).app (op S.unop.1) (globalFunctionsMap φ s)) := by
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
            (Subfunctor.toRange (yoneda.map i ≫ j) ≫
              (Subfunctor.range (yoneda.map i ≫ j)).ι) :=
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
  let liftφ : ∀ S : denseOpenEtaleSubcategory W.W.toStack
        ⟨coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j), hOpenDense⟩,
      S.1.V.obj ⟶ yoneda.obj U.1 := fun S =>
    Subfunctor.lift (homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π))
      (imageContainment S) ≫ inv (Subfunctor.toRange (yoneda.map i ≫ j))
  have liftφ_fac : ∀ S : denseOpenEtaleSubcategory W.W.toStack
        ⟨coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j), hOpenDense⟩,
      liftφ S ≫ (yoneda.map i ≫ j) =
        homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π) := by
    intro S
    show (Subfunctor.lift (homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π))
        (imageContainment S) ≫ inv (Subfunctor.toRange (yoneda.map i ≫ j))) ≫
        (yoneda.map i ≫ j) =
      homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π)
    rw [Category.assoc, hinv, Subfunctor.lift_ι]
  unfold coarsePairSectionToRationalGerm at h
  dsimp only at h
  obtain ⟨Bd, hBA, heq⟩ :=
    rationalSectionGerm_eqvgen _ _ _ _ (rationalSection.mk_eq_mk.mp h)
  refine ⟨Bd, hBA, fun S φ hφ => ?_⟩
  have hcomp := heq S
  dsimp only at hcomp
  have hlift : liftφ ⟨S.unop.1, fun T g t => (hBA (S.unop.2 T g t)).2⟩ = φ :=
    (cancel_mono (yoneda.map i ≫ j)).mp ((liftφ_fac _).trans hφ.symm)
  rw [← hlift]
  exact hcomp

end HodgeAtoms.Stack

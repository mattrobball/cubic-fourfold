module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPointPreimage_open_dense
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPullback_imageContainment
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_exists_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The coarse-pair rational germ depends only on the function-field germ of the section. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.exists.germ_eq_rationalGerm_eq"]
theorem coarsePair_allRegularGerms_exists_germEqRationalGermEq {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X) (M : AlgSpace.{u})
    (hDM : IsDeligneMumford W.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (π : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M π)
    (V : Scheme.{u}) (hV : IsAffine V ∧ Nonempty V ∧ IsIntegral V)
    (j : yoneda.obj V ⟶ M.obj) (hj : (@IsOpenImmersion).presheaf j)
    (hd : DenseRange (Points.map j)) [IsIntegral V]
    (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
    (i : U.1 ⟶ V) [IsOpenImmersion i]
    (U₀ : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
    (i₀ : U₀.1 ⟶ V) [IsOpenImmersion i₀]
    (s : globalFunctions (yoneda.obj U.1))
    (s₀ : globalFunctions (yoneda.obj U₀.1))
    (h : letI : Nonempty U.1 := U.2.2
      letI : Nonempty i.opensRange :=
        Nonempty.map (fun x : U.1 =>
          (⟨i x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i.opensRange)) U.2.2
      letI : Nonempty U₀.1 := U₀.2.2
      letI : Nonempty i₀.opensRange :=
        Nonempty.map (fun x : U₀.1 =>
          (⟨i₀ x, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩ : i₀.opensRange)) U₀.2.2
      V.germToFunctionField i.opensRange
          ((IsOpenImmersion.ΓIsoTop i).hom
            (s.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1)))) =
        V.germToFunctionField i₀.opensRange
          ((IsOpenImmersion.ΓIsoTop i₀).hom
            (s₀.1 ((yoneda.obj U₀.1).elementsMk (op U₀.1) (𝟙 U₀.1))))) :
    coarsePairSectionToRationalGerm X W M hDM hSep hFT π hc V hV j hj hd U i
        (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)
        (coarsePairPullback_imageContainment X W M hDM hSep hFT π hc V hV j hj hd U i
          (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)) s =
      coarsePairSectionToRationalGerm X W M hDM hSep hFT π hc V hV j hj hd U₀ i₀
        (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U₀ i₀)
        (coarsePairPullback_imageContainment X W M hDM hSep hFT π hc V hV j hj hd U₀ i₀
          (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U₀ i₀)) s₀ := by
  classical
  obtain ⟨D, hDne, hDaff, h1, h2, heqD⟩ :=
    coarsePair_allRegularGerms_exists_commonRefinement hV U i U₀ i₀ s s₀
      (by simpa only [← representedGlobalSectionsEvaluation_apply] using h)
  let UD : { U : Scheme.{u} // IsAffine U ∧ Nonempty U } := ⟨D.toScheme, hDaff, hDne⟩
  have hODD := coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd UD D.ι
  have hRangeD := coarsePairPullback_imageContainment X W M hDM hSep hFT π hc V hV j hj hd UD D.ι hODD
  let p : D.toScheme ⟶ U.1 :=
    IsOpenImmersion.lift i.opensRange.ι D.ι (by
      rintro y ⟨x, rfl⟩
      exact ⟨⟨x.1, h1 x.2⟩, rfl⟩) ≫ i.isoOpensRange.inv
  have hp_fac : p ≫ i = D.ι := by
    dsimp only [p]
    rw [Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
    exact IsOpenImmersion.lift_fac _ _ _
  let p₀ : D.toScheme ⟶ U₀.1 :=
    IsOpenImmersion.lift i₀.opensRange.ι D.ι (by
      rintro y ⟨x, rfl⟩
      exact ⟨⟨x.1, h2 x.2⟩, rfl⟩) ≫ i₀.isoOpensRange.inv
  have hp₀_fac : p₀ ≫ i₀ = D.ι := by
    dsimp only [p₀]
    rw [Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
    exact IsOpenImmersion.lift_fac _ _ _
  -- Naturality of `ΓIsoTop` under the factorisation through `D`.
  have key : ∀ {A : Scheme.{u}} (q : D.toScheme ⟶ A) (k : A ⟶ V) [IsOpenImmersion k]
      (hq : q ≫ k = D.ι) (hDle : D.ι.opensRange ≤ k.opensRange) (t : Γ(A, ⊤)),
      (IsOpenImmersion.ΓIsoTop D.ι).hom (Scheme.Γ.map q.op t)
        = V.presheaf.map (homOfLE hDle).op ((IsOpenImmersion.ΓIsoTop k).hom t) := by
    intro A q k _ hq hDle t
    have hinv_eq : ∀ {X T : Scheme.{u}} (f : X ⟶ T) [IsOpenImmersion f],
        (IsOpenImmersion.ΓIsoTop f).inv = f.appLE f.opensRange ⊤ (by simp) := by
      intro X T f _
      simp only [IsOpenImmersion.ΓIsoTop, Iso.trans_inv, Functor.mapIso_inv,
        Iso.op_inv, eqToIso.inv, eqToHom_op, Iso.symm_inv,
        Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
    have hnat_morph : V.presheaf.map (homOfLE hDle).op ≫ (IsOpenImmersion.ΓIsoTop D.ι).inv =
        (IsOpenImmersion.ΓIsoTop k).inv ≫ q.appTop := by
      rw [hinv_eq, hinv_eq, Scheme.Hom.map_appLE]
      have hf : q.appTop = q.appLE ⊤ ⊤ (by simp) := by
        rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
        congr 1
      rw [hf]
      convert (Scheme.Hom.appLE_comp_appLE q k k.opensRange ⊤ ⊤ (by simp) le_top).symm using 2
      exact hq.symm
    have hinj : Function.Injective (IsOpenImmersion.ΓIsoTop D.ι).inv := by
      intro a b hab
      have h2 := congrArg (IsOpenImmersion.ΓIsoTop D.ι).hom hab
      simpa using h2
    refine hinj ?_
    have h1 : (IsOpenImmersion.ΓIsoTop D.ι).inv
        ((IsOpenImmersion.ΓIsoTop D.ι).hom (Scheme.Γ.map q.op t)) =
        Scheme.Γ.map q.op t := by
      exact CategoryTheory.ConcreteCategory.congr_hom
        (IsOpenImmersion.ΓIsoTop D.ι).hom_inv_id (Scheme.Γ.map q.op t)
    have h2 : (IsOpenImmersion.ΓIsoTop D.ι).inv
        (V.presheaf.map (homOfLE hDle).op ((IsOpenImmersion.ΓIsoTop k).hom t)) =
        Scheme.Γ.map q.op t := by
      have he := CategoryTheory.ConcreteCategory.congr_hom hnat_morph
        ((IsOpenImmersion.ΓIsoTop k).hom t)
      simp only [CategoryTheory.comp_apply] at he
      have hc : (IsOpenImmersion.ΓIsoTop k).inv ((IsOpenImmersion.ΓIsoTop k).hom t) = t :=
        CategoryTheory.ConcreteCategory.congr_hom (IsOpenImmersion.ΓIsoTop k).hom_inv_id t
      rw [hc] at he
      rw [he]
      rfl
    exact h1.trans h2.symm
  -- Evaluation of a pullback of global functions at the identity.
  have heval : ∀ {A : Scheme.{u}} (q : D.toScheme ⟶ A) (t : globalFunctions (yoneda.obj A)),
      representedGlobalSectionsEvaluation D.toScheme (globalFunctionsMap (yoneda.map q) t)
        = Scheme.Γ.map q.op (t.1 ((yoneda.obj A).elementsMk (op A) (𝟙 A))) := by
    intro A q t
    have hflat := t.2 (j := (yoneda.obj A).elementsMk (op A) (𝟙 A))
      (j' := (yoneda.obj A).elementsMk (op D.toScheme) q) { hom := q.op, map_val := by simp }
    show (globalFunctionsMap (yoneda.map q) t).1
        ((yoneda.obj D.toScheme).elementsMk (op D.toScheme) (𝟙 D.toScheme)) = _
    rw [globalFunctionsMap_apply_val]
    simp only [NatTrans.mapElements, Functor.Elements.π_obj, Functor.Elements.π_map]
    exact hflat.symm
  have h1' : D.ι.opensRange ≤ i.opensRange :=
    (le_of_eq (Scheme.Opens.opensRange_ι D)).trans h1
  have h2' : D.ι.opensRange ≤ i₀.opensRange :=
    (le_of_eq (Scheme.Opens.opensRange_ι D)).trans h2
  have heqD' : V.presheaf.map (homOfLE h1').op
        ((IsOpenImmersion.ΓIsoTop i).hom
          (s.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1)))) =
      V.presheaf.map (homOfLE h2').op
        ((IsOpenImmersion.ΓIsoTop i₀).hom
          (s₀.1 ((yoneda.obj U₀.1).elementsMk (op U₀.1) (𝟙 U₀.1)))) := by
    have htr := congrArg
      (V.presheaf.map (homOfLE (le_of_eq (Scheme.Opens.opensRange_ι D))).op) heqD
    rw [← CategoryTheory.comp_apply (f := V.presheaf.map (homOfLE h1).op),
      ← CategoryTheory.comp_apply (f := V.presheaf.map (homOfLE h2).op),
      ← Functor.map_comp, ← Functor.map_comp] at htr
    rw [representedGlobalSectionsEvaluation_apply, representedGlobalSectionsEvaluation_apply] at htr
    exact htr
  have hsD : globalFunctionsMap (yoneda.map p) s = globalFunctionsMap (yoneda.map p₀) s₀ := by
    apply (representedGlobalSectionsEvaluation D.toScheme).injective
    rw [heval p s, heval p₀ s₀]
    have hinj : Function.Injective (IsOpenImmersion.ΓIsoTop D.ι).hom := by
      intro a b hab
      have h2 := congrArg (IsOpenImmersion.ΓIsoTop D.ι).inv hab
      simpa using h2
    apply hinj
    exact (key p i hp_fac h1' _).trans (heqD'.trans (key p₀ i₀ hp₀_fac h2' _).symm)
  -- The representative for `(U, i, s)`, as in the definition of the coarse-pair germ.
  have hODU := coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i
  have hRangeU := coarsePairPullback_imageContainment X W M hDM hSep hFT π hc V hV j hj hd U i hODU
  let jU : yoneda.obj U.1 ⟶ M.obj := yoneda.map i ≫ j
  have hJU : (@IsOpenImmersion).presheaf jU :=
    MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map_iff.mpr (inferInstance : IsOpenImmersion i)) hj
  letI : Mono jU := by
    apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ hJU
    intro B C f hf
    exact (inferInstance : Mono f)
  let A : {s : Set (dmFiniteTypeProperStacks.points W.W.toStack) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s} :=
    ⟨coarseOpenPointPreimage (M := M.obj) π jU, hODU⟩
  letI : Category (denseOpenEtaleSubcategory W.W.toStack A) :=
    CategoryTheory.ObjectProperty.FullSubcategory.category _
  have imageContainmentU (S : denseOpenEtaleSubcategory W.W.toStack A) :
      Subfunctor.range (homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π)) ≤
        Subfunctor.range jU := by
    intro T y hy
    obtain ⟨x, rfl⟩ := hy
    let c := homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π)
    let g : yoneda.obj T.unop ⟶ M.obj := yonedaEquiv.symm x ≫ c
    let : IsOpenImmersion (hJU.rep.snd g) := hJU.property_snd g
    let l := IsOpenImmersion.lift (hJU.rep.snd g) (𝟙 T.unop)
      (hRangeU hJU S T.unop (yonedaEquiv.symm x))
    have hl : l ≫ hJU.rep.snd g = 𝟙 T.unop :=
      IsOpenImmersion.lift_fac _ _ _
    have hfac : yoneda.map (l ≫ hJU.rep.fst' g) ≫ jU = g := by
      rw [Functor.map_comp, Category.assoc, hJU.rep.map_fst', hJU.rep.w,
        ← Functor.map_comp_assoc, hl, yoneda.map_id, Category.id_comp]
    refine ⟨l ≫ hJU.rep.fst' g, ?_⟩
    have h := congrArg yonedaEquiv hfac
    simpa only [g, yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply]
      using h
  let liftU : ∀ S : denseOpenEtaleSubcategory W.W.toStack A, S.1.V.obj ⟶ yoneda.obj U.1 :=
    fun S =>
      Subfunctor.lift (homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π))
        (imageContainmentU S) ≫ inv (Subfunctor.toRange jU)
  have liftU_fac (S : denseOpenEtaleSubcategory W.W.toStack A) :
      liftU S ≫ jU = homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π) := by
    have inv_fac : inv (Subfunctor.toRange jU) ≫ jU = (Subfunctor.range jU).ι := by
      calc
        inv (Subfunctor.toRange jU) ≫ jU =
            inv (Subfunctor.toRange jU) ≫
              (Subfunctor.toRange jU ≫ (Subfunctor.range jU).ι) :=
          congrArg (fun k => inv (Subfunctor.toRange jU) ≫ k) (Subfunctor.toRange_ι jU).symm
        _ = (Subfunctor.range jU).ι := IsIso.inv_hom_id_assoc _ _
    dsimp only [liftU]
    rw [Category.assoc, inv_fac, Subfunctor.lift_ι]
  have liftU_natural : ∀ {S S' : denseOpenEtaleSubcategory W.W.toStack A} (f : S ⟶ S'),
      (EtaleSiteHom.φ f.hom).hom ≫ liftU S' = liftU S := by
    intro S S' f
    apply (cancel_mono jU).mp
    rw [Category.assoc, liftU_fac, liftU_fac]
    ext T x
    exact (hom_eq M.obj ((π.app ⟨T⟩).toFunctor.map ((EtaleSiteHom.α f.hom T x).hom))).symm
  let repU : rationalSectionRepresentative W.W.toStack
      (SheafOfModules.unit (structureSheaf W.W.toStack.toSchPseudofunctor)) := by
    refine ⟨A, ?_⟩
    refine ⟨fun W' =>
      (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
        (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app
          (op W'.unop.1) (globalFunctionsMap (liftU W'.unop) s), ?_⟩
    intro W' W'' f
    change (structureSheaf W.W.toStack.toSchPseudofunctor).obj.map f.unop.hom.op
        ((toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app
            (op W'.unop.1) (globalFunctionsMap (liftU W'.unop) s)) = _
    erw [← NatTrans.naturality_apply
      (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
        (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat))]
    congr 1
    change globalFunctionsMap (EtaleSiteHom.φ f.unop.hom).hom
        (globalFunctionsMap (liftU W'.unop) s) = globalFunctionsMap (liftU W''.unop) s
    rw [globalFunctionsMap_comp_apply]
    exact congrArg (fun k => globalFunctionsMap k s) (liftU_natural f.unop)
  have hrepU : coarsePairSectionToRationalGerm X W M hDM hSep hFT π hc V hV j hj hd U i
        (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)
        (coarsePairPullback_imageContainment X W M hDM hSep hFT π hc V hV j hj hd U i
          (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U i)) s =
      rationalSection.mk repU := rfl
  -- The representative for `(U₀, i₀, s₀)`.
  have hODU0 := coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U₀ i₀
  have hRangeU0 := coarsePairPullback_imageContainment X W M hDM hSep hFT π hc V hV j hj hd U₀ i₀ hODU0
  let jU0 : yoneda.obj U₀.1 ⟶ M.obj := yoneda.map i₀ ≫ j
  have hJU0 : (@IsOpenImmersion).presheaf jU0 :=
    MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map_iff.mpr (inferInstance : IsOpenImmersion i₀)) hj
  letI : Mono jU0 := by
    apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ hJU0
    intro B C f hf
    exact (inferInstance : Mono f)
  let A0 : {s : Set (dmFiniteTypeProperStacks.points W.W.toStack) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s} :=
    ⟨coarseOpenPointPreimage (M := M.obj) π jU0, hODU0⟩
  letI : Category (denseOpenEtaleSubcategory W.W.toStack A0) :=
    CategoryTheory.ObjectProperty.FullSubcategory.category _
  have imageContainmentU0 (S : denseOpenEtaleSubcategory W.W.toStack A0) :
      Subfunctor.range (homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π)) ≤
        Subfunctor.range jU0 := by
    intro T y hy
    obtain ⟨x, rfl⟩ := hy
    let c := homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π)
    let g : yoneda.obj T.unop ⟶ M.obj := yonedaEquiv.symm x ≫ c
    let : IsOpenImmersion (hJU0.rep.snd g) := hJU0.property_snd g
    let l := IsOpenImmersion.lift (hJU0.rep.snd g) (𝟙 T.unop)
      (hRangeU0 hJU0 S T.unop (yonedaEquiv.symm x))
    have hl : l ≫ hJU0.rep.snd g = 𝟙 T.unop :=
      IsOpenImmersion.lift_fac _ _ _
    have hfac : yoneda.map (l ≫ hJU0.rep.fst' g) ≫ jU0 = g := by
      rw [Functor.map_comp, Category.assoc, hJU0.rep.map_fst', hJU0.rep.w,
        ← Functor.map_comp_assoc, hl, yoneda.map_id, Category.id_comp]
    refine ⟨l ≫ hJU0.rep.fst' g, ?_⟩
    have h := congrArg yonedaEquiv hfac
    simpa only [g, yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply]
      using h
  let liftU0 : ∀ S : denseOpenEtaleSubcategory W.W.toStack A0, S.1.V.obj ⟶ yoneda.obj U₀.1 :=
    fun S =>
      Subfunctor.lift (homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π))
        (imageContainmentU0 S) ≫ inv (Subfunctor.toRange jU0)
  have liftU0_fac (S : denseOpenEtaleSubcategory W.W.toStack A0) :
      liftU0 S ≫ jU0 = homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π) := by
    have inv_fac : inv (Subfunctor.toRange jU0) ≫ jU0 = (Subfunctor.range jU0).ι := by
      calc
        inv (Subfunctor.toRange jU0) ≫ jU0 =
            inv (Subfunctor.toRange jU0) ≫
              (Subfunctor.toRange jU0 ≫ (Subfunctor.range jU0).ι) :=
          congrArg (fun k => inv (Subfunctor.toRange jU0) ≫ k) (Subfunctor.toRange_ι jU0).symm
        _ = (Subfunctor.range jU0).ι := IsIso.inv_hom_id_assoc _ _
    dsimp only [liftU0]
    rw [Category.assoc, inv_fac, Subfunctor.lift_ι]
  have liftU0_natural : ∀ {S S' : denseOpenEtaleSubcategory W.W.toStack A0} (f : S ⟶ S'),
      (EtaleSiteHom.φ f.hom).hom ≫ liftU0 S' = liftU0 S := by
    intro S S' f
    apply (cancel_mono jU0).mp
    rw [Category.assoc, liftU0_fac, liftU0_fac]
    ext T x
    exact (hom_eq M.obj ((π.app ⟨T⟩).toFunctor.map ((EtaleSiteHom.α f.hom T x).hom))).symm
  let repU0 : rationalSectionRepresentative W.W.toStack
      (SheafOfModules.unit (structureSheaf W.W.toStack.toSchPseudofunctor)) := by
    refine ⟨A0, ?_⟩
    refine ⟨fun W' =>
      (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
        (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app
          (op W'.unop.1) (globalFunctionsMap (liftU0 W'.unop) s₀), ?_⟩
    intro W' W'' f
    change (structureSheaf W.W.toStack.toSchPseudofunctor).obj.map f.unop.hom.op
        ((toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app
            (op W'.unop.1) (globalFunctionsMap (liftU0 W'.unop) s₀)) = _
    erw [← NatTrans.naturality_apply
      (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
        (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat))]
    congr 1
    change globalFunctionsMap (EtaleSiteHom.φ f.unop.hom).hom
        (globalFunctionsMap (liftU0 W'.unop) s₀) = globalFunctionsMap (liftU0 W''.unop) s₀
    rw [globalFunctionsMap_comp_apply]
    exact congrArg (fun k => globalFunctionsMap k s₀) (liftU0_natural f.unop)
  have hrepU0 : coarsePairSectionToRationalGerm X W M hDM hSep hFT π hc V hV j hj hd U₀ i₀
        (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U₀ i₀)
        (coarsePairPullback_imageContainment X W M hDM hSep hFT π hc V hV j hj hd U₀ i₀
          (coarsePairPointPreimage_open_dense X W M hDM hSep hFT π hc V hV j hj hd U₀ i₀)) s₀ =
      rationalSection.mk repU0 := rfl
  -- The lift to `D` of an étale object over the preimage of `D`.
  let jD : yoneda.obj D.toScheme ⟶ M.obj := yoneda.map D.ι ≫ j
  have hJD : (@IsOpenImmersion).presheaf jD :=
    MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map_iff.mpr (inferInstance : IsOpenImmersion D.ι)) hj
  letI : Mono jD := by
    apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ hJD
    intro B C f hf
    exact (inferInstance : Mono f)
  let Bsub : {s : Set (dmFiniteTypeProperStacks.points W.W.toStack) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s} :=
    ⟨coarseOpenPointPreimage (M := M.obj) π jD, hODD⟩
  letI : Category (denseOpenEtaleSubcategory W.W.toStack Bsub) :=
    CategoryTheory.ObjectProperty.FullSubcategory.category _
  have imageContainmentD (S : denseOpenEtaleSubcategory W.W.toStack Bsub) :
      Subfunctor.range (homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π)) ≤
        Subfunctor.range jD := by
    intro T y hy
    obtain ⟨x, rfl⟩ := hy
    let c := homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π)
    let g : yoneda.obj T.unop ⟶ M.obj := yonedaEquiv.symm x ≫ c
    let : IsOpenImmersion (hJD.rep.snd g) := hJD.property_snd g
    let l := IsOpenImmersion.lift (hJD.rep.snd g) (𝟙 T.unop)
      (hRangeD hJD S T.unop (yonedaEquiv.symm x))
    have hl : l ≫ hJD.rep.snd g = 𝟙 T.unop :=
      IsOpenImmersion.lift_fac _ _ _
    have hfac : yoneda.map (l ≫ hJD.rep.fst' g) ≫ jD = g := by
      rw [Functor.map_comp, Category.assoc, hJD.rep.map_fst', hJD.rep.w,
        ← Functor.map_comp_assoc, hl, yoneda.map_id, Category.id_comp]
    refine ⟨l ≫ hJD.rep.fst' g, ?_⟩
    have h := congrArg yonedaEquiv hfac
    simpa only [g, yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply]
      using h
  let liftD : ∀ S : denseOpenEtaleSubcategory W.W.toStack Bsub,
      S.1.V.obj ⟶ yoneda.obj D.toScheme :=
    fun S =>
      Subfunctor.lift (homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π))
        (imageContainmentD S) ≫ inv (Subfunctor.toRange jD)
  have liftD_fac (S : denseOpenEtaleSubcategory W.W.toStack Bsub) :
      liftD S ≫ jD = homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π) := by
    have inv_fac : inv (Subfunctor.toRange jD) ≫ jD = (Subfunctor.range jD).ι := by
      calc
        inv (Subfunctor.toRange jD) ≫ jD =
            inv (Subfunctor.toRange jD) ≫
              (Subfunctor.toRange jD ≫ (Subfunctor.range jD).ι) :=
          congrArg (fun k => inv (Subfunctor.toRange jD) ≫ k) (Subfunctor.toRange_ι jD).symm
        _ = (Subfunctor.range jD).ι := IsIso.inv_hom_id_assoc _ _
    dsimp only [liftD]
    rw [Category.assoc, inv_fac, Subfunctor.lift_ι]
  have hfacU : yoneda.map p ≫ jU = jD := by
    dsimp only [jU, jD]
    rw [← Category.assoc, ← Functor.map_comp, hp_fac]
  have hfacU0 : yoneda.map p₀ ≫ jU0 = jD := by
    dsimp only [jU0, jD]
    rw [← Category.assoc, ← Functor.map_comp, hp₀_fac]
  rw [hrepU, hrepU0]
  apply rationalSection.sound
  refine ⟨Bsub, ?_, ?_⟩
  · intro x hx
    have hx' : coarseOpenPointMap π x ∈ Set.range (Points.map jD) := hx
    obtain ⟨y, hy⟩ := hx'
    refine ⟨?_, ?_⟩
    · exact ⟨Points.map (yoneda.map p) y, by
        rw [← pointsMap_comp, hfacU]; exact hy⟩
    · exact ⟨Points.map (yoneda.map p₀) y, by
        rw [← pointsMap_comp, hfacU0]; exact hy⟩
  · intro Vop
    have hliftU : liftU ⟨Vop.unop.1, fun T g t => by
          have hx : dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
              (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)
                Vop.unop.1.v) t ∈ Bsub.1 := Vop.unop.2 T g t
          have hx' : coarseOpenPointMap π (dmFiniteTypeProperStacks.pointOfScheme
              W.W.toStack T
              (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)
                Vop.unop.1.v) t) ∈ Set.range (Points.map jD) := hx
          obtain ⟨y, hy⟩ := hx'
          exact ⟨Points.map (yoneda.map p) y, by rw [← pointsMap_comp, hfacU]; exact hy⟩⟩ =
        liftD Vop.unop ≫ yoneda.map p := by
      apply (cancel_mono jU).mp
      exact (liftU_fac _).trans ((liftD_fac _).symm.trans (by simp only [Category.assoc, hfacU]))
    have hliftU0 : liftU0 ⟨Vop.unop.1, fun T g t => by
          have hx : dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
              (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)
                Vop.unop.1.v) t ∈ Bsub.1 := Vop.unop.2 T g t
          have hx' : coarseOpenPointMap π (dmFiniteTypeProperStacks.pointOfScheme
              W.W.toStack T
              (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)
                Vop.unop.1.v) t) ∈ Set.range (Points.map jD) := hx
          obtain ⟨y, hy⟩ := hx'
          exact ⟨Points.map (yoneda.map p₀) y, by rw [← pointsMap_comp, hfacU0]; exact hy⟩⟩ =
        liftD Vop.unop ≫ yoneda.map p₀ := by
      apply (cancel_mono jU0).mp
      exact (liftU0_fac _).trans ((liftD_fac _).symm.trans (by simp only [Category.assoc, hfacU0]))
    show (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
        (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app
          (op Vop.unop.1) (globalFunctionsMap (liftU ⟨Vop.unop.1, fun T g t => by
          have hx : dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
              (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)
                Vop.unop.1.v) t ∈ Bsub.1 := Vop.unop.2 T g t
          have hx' : coarseOpenPointMap π (dmFiniteTypeProperStacks.pointOfScheme
              W.W.toStack T
              (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)
                Vop.unop.1.v) t) ∈ Set.range (Points.map jD) := hx
          obtain ⟨y, hy⟩ := hx'
          exact ⟨Points.map (yoneda.map p) y, by rw [← pointsMap_comp, hfacU]; exact hy⟩⟩) s) =
        (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app
          (op Vop.unop.1) (globalFunctionsMap (liftU0 ⟨Vop.unop.1, fun T g t => by
          have hx : dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
              (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)
                Vop.unop.1.v) t ∈ Bsub.1 := Vop.unop.2 T g t
          have hx' : coarseOpenPointMap π (dmFiniteTypeProperStacks.pointOfScheme
              W.W.toStack T
              (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)
                Vop.unop.1.v) t) ∈ Set.range (Points.map jD) := hx
          obtain ⟨y, hy⟩ := hx'
          exact ⟨Points.map (yoneda.map p₀) y, by rw [← pointsMap_comp, hfacU0]; exact hy⟩⟩) s₀)
    congr 1
    simp only [hliftU, hliftU0, ← globalFunctionsMap_comp_apply, hsD]
    rfl

end HodgeAtoms.Stack

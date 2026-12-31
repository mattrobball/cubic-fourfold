module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_normalization_fiber_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_normalization.equiv_integral_substacks_and_fiber_degree
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import Hironaka.Scheme.Smooth.ExceptionalBaseChange
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_exists_of_source_equiv

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order Limits
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For a corresponding pair of integral closed substacks of the sources of two
normalization data of integral closed substacks with the same underlying stack
and with equal embedded closed substacks under the identification of the
ambient stacks, compatible with the normalization morphisms, the finite point
fibre degrees agree, the point on the second model being the transport of the
point on the first along the identification of the ambient pairs. -/
@[blueprint "stack_div_anchor_model_retarget_fiber_degree"]
theorem stackDivAnchorModelRetargetFiberDegree {K K' F : Type u}
    [Field K] [Field K'] [Field F]
    (X : StackOver (Spec (CommRingCat.of K)))
    (Y : StackOver (Spec (CommRingCat.of K')))
    (ξ : StackPoints X.X) (ζ : StackPoints Y.X)
    (hY : (⟨Y.X, ζ⟩ : Σ Z : StackInGroupoids.{u}, StackPoints Z) = ⟨X.X, ξ⟩)
    (W : IntegralClosedSubstack X)
    (W' : IntegralClosedSubstack Y)
    (hToStack : W'.W.toStack = W.W.toStack)
    (hEmbedded : Eq.ndrec
      (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        ClosedSubstack w.1) W'.W hY = W.W)
    (ν : normalizationDatum X W) (νY : normalizationDatum Y W')
    (Φ : StackInGroupoids.Hom ν.source.X νY.source.X)
    (Ψ : StackInGroupoids.Hom νY.source.X ν.source.X)
    (ηΦΨ : Pseudofunctor.StrongTrans.Modification
      (Φ.vcomp Ψ) (Pseudofunctor.StrongTrans.id _))
    (ηΨΦ : Pseudofunctor.StrongTrans.Modification
      (Ψ.vcomp Φ) (Pseudofunctor.StrongTrans.id _))
    (ηΦν : Pseudofunctor.StrongTrans.Modification
      (Φ.vcomp (Eq.ndrec
        (motive := fun Z : StackInGroupoids.{u} =>
          StackInGroupoids.Hom νY.source.X Z) νY.nu.left hToStack))
      ν.nu.left)
    (ηΨν : Pseudofunctor.StrongTrans.Modification
      (Ψ.vcomp ν.nu.left)
      (Eq.ndrec
        (motive := fun Z : StackInGroupoids.{u} =>
          StackInGroupoids.Hom νY.source.X Z) νY.nu.left hToStack))
    (r₀ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X.X)
    (D₁ : IntegralClosedSubstack ν.source) (D₂ : IntegralClosedSubstack νY.source)
    (hSpec : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (s : νY.source.X.toSchPseudofunctor.obj T),
      D₂.W.objects.prop T s ↔ D₁.W.objects.prop T ((Ψ.app T).toFunctor.obj s)) :
    finitePointFiberDegree
      ((ClosedSubstack.inclusionOver ν.source D₁.W).left.vcomp
        ((ν.nu ≫ ClosedSubstack.inclusionOver X W.W :
          ν.source.toOver ⟶ X.toOver).left)) r₀ =
    finitePointFiberDegree
      ((ClosedSubstack.inclusionOver νY.source D₂.W).left.vcomp
        ((νY.nu ≫ ClosedSubstack.inclusionOver Y W'.W :
          νY.source.toOver ⟶ Y.toOver).left))
      (Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) w.1)
        r₀ hY.symm) := by
  classical
  -- The transport of `νY.nu.left` to a morphism into `W.W.toStack`.
  let νL : StackInGroupoids.Hom νY.source.X W.W.toStack :=
    Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
      StackInGroupoids.Hom νY.source.X Z) νY.nu.left hToStack
  have hXY : Y.X = X.X := congrArg Sigma.fst hY
  -- Sigma casts agree with casts along the first-component equality.
  have cast_sigma_z : ∀ {p q : Σ Z : StackInGroupoids.{u}, StackPoints Z} (E : p = q)
      (a : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) p.1),
      Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) w.1) a E =
      Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
        StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Z) a
        (congrArg Sigma.fst E) := by
    rintro p q rfl a; rfl
  have cast_sigma_closed : ∀ {p q : Σ Z : StackInGroupoids.{u}, StackPoints Z} (E : p = q)
      (C : ClosedSubstack p.1),
      Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
        ClosedSubstack w.1) C E =
      Eq.ndrec (motive := fun Z : StackInGroupoids.{u} => ClosedSubstack Z) C
        (congrArg Sigma.fst E) := by
    rintro p q rfl C; rfl
  have hC_W : Eq.ndrec (motive := fun Z : StackInGroupoids.{u} => ClosedSubstack Z)
      W'.W hXY = W.W :=
    (cast_sigma_closed hY W'.W).symm.trans hEmbedded
  -- Cast of a closed-substack inclusion under equalities of ambient stack and substack.
  have cast_incl : ∀ {Z₁ Z₂ : StackInGroupoids.{u}} (hZ : Z₁ = Z₂)
      {C₁ : ClosedSubstack Z₁} {C₂ : ClosedSubstack Z₂}
      (hC : Eq.ndrec (motive := fun Z : StackInGroupoids.{u} => ClosedSubstack Z) C₁ hZ = C₂)
      (hsrc : C₁.toStack = C₂.toStack)
      [C₁.objects.IsClosedUnderMapObj] [C₂.objects.IsClosedUnderMapObj],
      Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
        StackInGroupoids.Hom C₂.toStack Z)
        (Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
          StackInGroupoids.Hom Z Z₁) C₁.objects.ι hsrc) hZ = C₂.objects.ι := by
    intro Z₁ Z₂ hZ C₁ C₂ hC hsrc _inst₁ _inst₂
    subst hZ
    obtain rfl : C₁ = C₂ := hC
    have hsrc_eq : hsrc = Eq.refl C₁.toStack := Subsingleton.elim _ _
    rw [hsrc_eq]
  -- Cast of a composite along a target equality, and along a middle equality.
  have cast_comp_target : ∀ {S₁ B : StackInGroupoids.{u}} {C₁ C₂ : StackInGroupoids.{u}}
      (hC : C₁ = C₂) (f : StackInGroupoids.Hom S₁ B) (g : StackInGroupoids.Hom B C₁),
      Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
        StackInGroupoids.Hom S₁ Z) (f.vcomp g) hC =
        f.vcomp (Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
          StackInGroupoids.Hom B Z) g hC) := by
    intro S₁ B C₁ C₂ hC f g; subst hC; rfl
  have cast_comp_mid : ∀ {S B₁ B₂ C₁ C₂ : StackInGroupoids.{u}} (hB : B₁ = B₂)
      (hC : C₁ = C₂)
      (f : StackInGroupoids.Hom S B₁) (g : StackInGroupoids.Hom B₁ C₁)
      (g' : StackInGroupoids.Hom B₂ C₂),
      Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
          StackInGroupoids.Hom B₂ Z)
          (Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
            StackInGroupoids.Hom Z C₁) g hB) hC = g' →
      Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
        StackInGroupoids.Hom S Z) (f.vcomp g) hC =
        (Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
          StackInGroupoids.Hom S Z) f hB).vcomp g' := by
    intro S B₁ B₂ C₁ C₂ hB hC f g g' Hg
    subst hB; subst hC
    obtain rfl : g = g' := Hg
    rfl
  -- The degree is unchanged by transporting map and point along an equality of targets.
  have cast_degree : ∀ {S Z₁ Z₂ : StackInGroupoids.{u}} (h : Z₁ = Z₂)
      (q : StackInGroupoids.Hom S Z₁)
      (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Z₂),
      finitePointFiberDegree q
          (Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
            StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Z) t h.symm) =
        finitePointFiberDegree
          (Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
            StackInGroupoids.Hom S Z) q h) t := by
    intro S Z₁ Z₂ h q t; subst h; rfl
  let q₁ := (ClosedSubstack.inclusionOver ν.source D₁.W).left.vcomp
    (ν.nu.left.vcomp (ClosedSubstack.inclusionOver X W.W).left)
  let q₂ := (ClosedSubstack.inclusionOver νY.source D₂.W).left.vcomp
    (νY.nu.left.vcomp (ClosedSubstack.inclusionOver Y W'.W).left)
  let q₂X : StackInGroupoids.Hom D₂.W.toStack X.X :=
    Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
      StackInGroupoids.Hom D₂.W.toStack Z) q₂ hXY
  have hq₂X : q₂X = (ClosedSubstack.inclusionOver νY.source D₂.W).left.vcomp
      (νL.vcomp (ClosedSubstack.inclusionOver X W.W).left) := by
    show Eq.ndrec (motive := fun Z : StackInGroupoids.{u} =>
        StackInGroupoids.Hom D₂.W.toStack Z)
        ((ClosedSubstack.inclusionOver νY.source D₂.W).left.vcomp
          (νY.nu.left.vcomp (ClosedSubstack.inclusionOver Y W'.W).left)) hXY = _
    refine Eq.trans (cast_comp_target hXY _ _) ?_
    congr 1
    exact cast_comp_mid hToStack hXY νY.nu.left
      (ClosedSubstack.inclusionOver Y W'.W).left
      (ClosedSubstack.inclusionOver X W.W).left
      (@cast_incl _ _ hXY _ _ hC_W hToStack W'.W.isClosedUnderMapObj
        W.W.isClosedUnderMapObj)
  -- `Φ` sends `D₁` into `D₂`, and `Ψ` sends `D₂` into `D₁`.
  have hΦ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : D₁.W.toStack.toSchPseudofunctor.obj T),
      D₂.W.objects.prop T ((Φ.app T).toFunctor.obj x.obj) := fun T x =>
    (hSpec T ((Φ.app T).toFunctor.obj x.obj)).2 (by
      let P₁ : ν.source.X.toSchPseudofunctor.ObjectProperty := D₁.W.objects
      have hIso : (P₁.prop T).IsClosedUnderIsomorphisms :=
        D₁.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
      exact @ObjectProperty.prop_of_iso _ _ (P₁.prop T) hIso _ _
        (@asIso _ _ _ _ ((ηΦΨ.app T).toNatTrans.app x.obj)
          (((ν.source.X).isGroupoid (T.as).unop).all_isIso _)).symm x.property)
  have hΨ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (y : D₂.W.toStack.toSchPseudofunctor.obj T),
      D₁.W.objects.prop T ((Ψ.app T).toFunctor.obj y.obj) := fun T y =>
    (hSpec T y.obj).1 y.property
  let Φ_D := restrictClosedSubstackHom Φ D₁.W D₂.W hΦ
  let Ψ_D := restrictClosedSubstackHom Ψ D₂.W D₁.W hΨ
  let ηΦΨ_D := restrictClosedSubstackModId Φ Ψ ηΦΨ D₁.W D₂.W hΦ hΨ
  let ηΨΦ_D := restrictClosedSubstackModId Ψ Φ ηΨΦ D₂.W D₁.W hΨ hΦ
  -- Commutation of a restricted morphism with the inclusions, whiskered from `η`.
  have restrictCommGen : ∀ {S₁ S₂ B C : StackInGroupoids.{u}}
      (Φ : StackInGroupoids.Hom S₁ S₂)
      (f₁ : StackInGroupoids.Hom S₁ B) (f₂ : StackInGroupoids.Hom S₂ B)
      (η : Pseudofunctor.StrongTrans.Modification (Φ.vcomp f₂) f₁)
      (I_B : StackInGroupoids.Hom B C)
      (C₁ : ClosedSubstack S₁) (C₂ : ClosedSubstack S₂)
      (hΦ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x : C₁.toStack.toSchPseudofunctor.obj T),
        C₂.objects.prop T ((Φ.app T).toFunctor.obj x.obj))
      [C₁.objects.IsClosedUnderMapObj] [C₂.objects.IsClosedUnderMapObj],
      Pseudofunctor.StrongTrans.Modification
        ((restrictClosedSubstackHom Φ C₁ C₂ hΦ).vcomp
          (C₂.objects.ι.vcomp (f₂.vcomp I_B)))
        (C₁.objects.ι.vcomp (f₁.vcomp I_B)) := by
    intro S₁ S₂ B C Φ f₁ f₂ η I_B C₁ C₂ hΦ _inst₁ _inst₂
    let I₁ := C₁.objects.ι
    let I₂ := C₂.objects.ι
    let Φ_D := restrictClosedSubstackHom Φ C₁ C₂ hΦ
    letI : (C₁.objects : S₁.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
      C₁.isClosedUnderMapObj
    letI : (C₂.objects : S₂.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
      C₂.isClosedUnderMapObj
    let φΦ : StackInGroupoids.Hom C₁.toStack S₂ :=
      (Pseudofunctor.ObjectProperty.ι C₁.objects).vcomp Φ
    have hΦincl : Φ_D.vcomp I₂ = I₁.vcomp Φ := by
      change (C₂.lift φΦ hΦ).vcomp (Pseudofunctor.ObjectProperty.ι C₂.objects) = φΦ
      exact ClosedSubstack.lift_comp_inclusion C₂ φΦ hΦ
    letI : Category (StackInGroupoids.Hom C₁.toStack C) :=
      Pseudofunctor.StrongTrans.homCategory
    letI : Category (StackInGroupoids.Hom C₁.toStack B) :=
      Pseudofunctor.StrongTrans.homCategory
    let eSource : @Iso _ Pseudofunctor.StrongTrans.homCategory
        (Φ_D.vcomp (I₂.vcomp (f₂.vcomp I_B)))
          ((I₁.vcomp (Φ.vcomp f₂)).vcomp I_B) :=
      (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
        Φ_D I₂ (f₂.vcomp I_B)).symm ≪≫
        CategoryTheory.Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hΦincl)
          (f₂.vcomp I_B) ≪≫
        CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
          I₁ Φ (f₂.vcomp I_B) ≪≫
        CategoryTheory.Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) I₁
          (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
            Φ f₂ I_B).symm ≪≫
        (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
          I₁ (Φ.vcomp f₂) I_B).symm
    let ηHom : Pseudofunctor.StrongTrans.Hom (Φ.vcomp f₂) f₁ := ⟨η⟩
    let η' := CategoryTheory.Bicategory.whiskerRight (B := SchPseudofunctor.{u})
      (CategoryTheory.Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) I₁ ηHom) I_B
    exact (eSource.hom ≫ η' ≫
      (CategoryTheory.Bicategory.associator (B := SchPseudofunctor.{u})
        I₁ f₁ I_B).hom).as
  have ηComm₁₂ : Pseudofunctor.StrongTrans.Modification (Φ_D.vcomp q₂X) q₁ := by
    rw [hq₂X]
    exact @restrictCommGen _ _ _ _ Φ ν.nu.left νL ηΦν
      (ClosedSubstack.inclusionOver X W.W).left D₁.W D₂.W hΦ
      D₁.W.isClosedUnderMapObj D₂.W.isClosedUnderMapObj
  have ηComm₂₁ : Pseudofunctor.StrongTrans.Modification (Ψ_D.vcomp q₁) q₂X := by
    rw [hq₂X]
    exact @restrictCommGen _ _ _ _ Ψ νL ν.nu.left ηΨν
      (ClosedSubstack.inclusionOver X W.W).left D₂.W D₁.W hΨ
      D₂.W.isClosedUnderMapObj D₁.W.isClosedUnderMapObj
  have hA : finitePointFiberDegree q₂
        (Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
          StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) w.1) r₀ hY.symm) =
      finitePointFiberDegree q₂X r₀ := by
    rw [cast_sigma_z hY.symm r₀]
    exact cast_degree hXY q₂ r₀
  change finitePointFiberDegree q₁ r₀ = finitePointFiberDegree q₂
    (Eq.ndrec (motive := fun w : Σ Z : StackInGroupoids.{u}, StackPoints Z =>
      StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) w.1) r₀ hY.symm)
  rw [hA]
  unfold finitePointFiberDegree
  have hIff : (∃ (R : SpaceRep q₁ r₀) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase))) ↔
    (∃ (R : SpaceRep q₂X r₀) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase))) := by
    constructor
    · rintro ⟨R₁, T, eT, hfin⟩
      obtain ⟨R', e, he⟩ := SpaceRep.exists_of_sourceEquiv Φ_D Ψ_D ηΦΨ_D ηΨΦ_D ηComm₁₂ R₁
      refine ⟨R', T, eT ≪≫ e.symm, ?_⟩
      have hq : (eT ≪≫ e.symm).hom ≫ R'.toBase = eT.hom ≫ R₁.toBase := by
        rw [he]
        erw [Iso.trans_hom, Iso.symm_hom, Category.assoc, e.inv_hom_id_assoc]
        rfl
      exact (congrArg (fun q => IsFinite (yoneda.preimage q)) hq).mpr hfin
    · rintro ⟨R₂, T, eT, hfin⟩
      obtain ⟨R', e, he⟩ := SpaceRep.exists_of_sourceEquiv Ψ_D Φ_D ηΨΦ_D ηΦΨ_D ηComm₂₁ R₂
      refine ⟨R', T, eT ≪≫ e.symm, ?_⟩
      have hq : (eT ≪≫ e.symm).hom ≫ R'.toBase = eT.hom ≫ R₂.toBase := by
        rw [he]
        erw [Iso.trans_hom, Iso.symm_hom, Category.assoc, e.inv_hom_id_assoc]
        rfl
      exact (congrArg (fun q => IsFinite (yoneda.preimage q)) hq).mpr hfin
  split_ifs with h₁ h₂ h₃
  · let R₁ := h₁.choose
    let T₁ := h₁.choose_spec.choose
    let e₁ := h₁.choose_spec.choose_spec.choose
    let R₂ := h₂.choose
    let T₂ := h₂.choose_spec.choose
    let e₂ := h₂.choose_spec.choose_spec.choose
    have hfin₂ : IsFinite (yoneda.preimage (e₂.hom ≫ R₂.toBase)) :=
      h₂.choose_spec.choose_spec.choose_spec
    obtain ⟨R₁', e', he'⟩ := SpaceRep.exists_of_sourceEquiv Φ_D Ψ_D ηΦΨ_D ηΨΦ_D ηComm₁₂ R₁
    obtain ⟨isoR, hisoR⟩ := space_representation_iso_over_base R₁' R₂
    let isoY : yoneda.obj T₁ ≅ yoneda.obj T₂ :=
      e₁ ≪≫ e'.symm ≪≫ isoR ≪≫ e₂.symm
    let isoT : T₁ ≅ T₂ := yoneda.preimageIso isoY
    let g₁ : T₁ ⟶ Spec (CommRingCat.of F) := yoneda.preimage (e₁.hom ≫ R₁.toBase)
    let g₂ : T₂ ⟶ Spec (CommRingCat.of F) := yoneda.preimage (e₂.hom ≫ R₂.toBase)
    have hcomm : isoT.hom ≫ g₂ = g₁ := by
      apply yoneda.map_injective
      rw [Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage]
      have hisoT : yoneda.map isoT.hom = isoY.hom := yoneda.map_preimage isoY.hom
      rw [hisoT]
      dsimp only [isoY]
      erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
        Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hisoR]
      exact congrArg (e₁.hom ≫ ·) (by rw [he', e'.inv_hom_id_assoc]; rfl)
    have hFlat₂ : Flat g₂ := AlgebraicGeometry.flat_of_field g₂
    have hOverIso : Nonempty (Over.mk g₁ ≅ Over.mk g₂) :=
      ⟨Over.isoMk isoT hcomm⟩
    have : IsFinite (Over.mk g₂).hom := hfin₂
    have : Flat (Over.mk g₂).hom := hFlat₂
    exact congrFun (TauCeti.finrank_eq_of_nonempty_iso_over hOverIso) (IsLocalRing.closedPoint F)
  · exact absurd (hIff.1 h₁) h₂
  · exact absurd (hIff.2 h₃) h₁
  · rfl

end HodgeAtoms.Stack

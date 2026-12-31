module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import StacksFrontier.AlgebraicGeometry.Descent.SurjectiveEtaleDescent

@[expose] public noncomputable section

attribute [local instance] CategoryTheory.uliftCategory

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order Opposite
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Common-refinement step for `dm_stack_flat_inverse_image_fibre_flat_pure`: given the
atlas restriction data of `flat_inverse_image_fibre_atlas_restriction` and a representable
étale chart `r : U_Z ⟶ Z ×_V U_V` with scheme map `g`, there is a scheme `C` with étale
surjective `c₁ : C ⟶ U_Z` and étale `c₂ : C ⟶ A` such that `c₁ ≫ g = c₂ ≫ ψ`, and `g` is
locally of finite type. -/
@[blueprint "flat_inverse_image_fibre_common_refinement"]
theorem flat_inverse_image_fibre_common_refinement
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent f V Z)
    (U_V : Scheme.{u}) (p_V : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (sV : U_V ⟶ Spec (CommRingCat.of K))
    (U_Z : Scheme.{u}) (p_Z : StackInGroupoids.Hom (schemeStack U_Z) Z.W.toStack)
    (sZ : U_Z ⟶ Spec (CommRingCat.of K))
    (r : StackInGroupoids.Hom (schemeStack U_Z)
      (twoFibreProductStack
        (ClosedSubstack.liftOver Z.W V.W f (by
          intro T w
          exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V))
    (g : U_Z ⟶ U_V)
    (hr : IsRepresentableWith (HoldsViaSome @Etale) r)
    (_eZ : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (ClosedSubstack.liftOver Z.W V.W f (by
        intro T w
        exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V ≅ p_Z)
    (_eV : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (ClosedSubstack.liftOver Z.W V.W f (by
        intro T w
        exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V ≅ schemeStackMap g)
    (heq : g ≫ sV = sZ) (hFlat : Flat g)
    {W A : Scheme.{u}} (i : A ⟶ W) (φ : W ⟶ U_V) (ψ : A ⟶ U_V)
    (qA : StackInGroupoids.Hom (schemeStack A)
      (twoFibreProductStack
        (ClosedSubstack.liftOver Z.W V.W f (by
          intro T w
          exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left
        p_V))
    (_hi : AlgebraicGeometry.IsClosedImmersion i) (_hcomm : i ≫ φ = ψ)
    (_hφpure : TauCeti.AlgebraicGeometry.PureRelativeDimension n φ)
    (_hφLFT : LocallyOfFiniteType φ) (_hψLFT : LocallyOfFiniteType ψ)
    (_hqAEtale : IsRepresentableWith (HoldsViaSome @Etale) qA)
    (_hqASurj : IsRepresentableWith (HoldsViaSome @Surjective) qA)
    (_hqAsnd : Nonempty (qA ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (ClosedSubstack.liftOver Z.W V.W f (by
            intro T w
            exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left
          p_V) ≅ schemeStackMap ψ)) :
    ∃ (C : Scheme.{u}) (c₁ : C ⟶ U_Z) (c₂ : C ⟶ A),
      Etale c₁ ∧ Surjective c₁ ∧ Etale c₂ ∧ LocallyOfFiniteType g ∧ c₁ ≫ g = c₂ ≫ ψ := by
  obtain ⟨eψ⟩ := _hqAsnd
  have hg_eq : yoneda.preimage (homOfStrongTrans (r.vcomp
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (ClosedSubstack.liftOver Z.W V.W f (by
          intro T w
          exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left
        p_V))) = g := by
    have h1 : homOfStrongTrans (r.vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (ClosedSubstack.liftOver Z.W V.W f (by
            intro T w
            exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left
          p_V)) = homOfStrongTrans (schemeStackMap g) :=
      homOfStrongTrans_functorial.2.2 _eV
    have h2 : homOfStrongTrans (schemeStackMap g) = yoneda.map g := by
      ext b x
      rfl
    rw [h1, h2]
    simp
  have hψ_eq : yoneda.preimage (homOfStrongTrans (qA.vcomp
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (ClosedSubstack.liftOver Z.W V.W f (by
          intro T w
          exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left
        p_V))) = ψ := by
    have h1 : homOfStrongTrans (qA.vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (ClosedSubstack.liftOver Z.W V.W f (by
            intro T w
            exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left
          p_V)) = homOfStrongTrans (schemeStackMap ψ) :=
      homOfStrongTrans_functorial.2.2 eψ
    have h2 : homOfStrongTrans (schemeStackMap ψ) = yoneda.map ψ := by
      ext b x
      rfl
    rw [h1, h2]
    simp
  have key : ∃ (C : Scheme.{u}) (c₁ : C ⟶ U_Z) (c₂ : C ⟶ A),
      Etale c₁ ∧ Surjective c₁ ∧ Etale c₂ ∧
      c₁ ≫ yoneda.preimage (homOfStrongTrans (r.vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (ClosedSubstack.liftOver Z.W V.W f (by
            intro T w
            exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left
          p_V))) =
      c₂ ≫ yoneda.preimage (homOfStrongTrans (qA.vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (ClosedSubstack.liftOver Z.W V.W f (by
            intro T w
            exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left
          p_V))) := by
    set πT := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (ClosedSubstack.liftOver Z.W V.W f (by
        intro T w
        exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left
      p_V with hπT
    obtain ⟨R₂, π₂, h₂E, h₂S⟩ : ∃ (R : SpaceRep qA r) (π : EtalePresentation R.space),
        Etale (yoneda.preimage (π.a ≫ R.toBase)) ∧
          Surjective (yoneda.preimage (π.a ≫ R.toBase)) := by
      obtain ⟨R₁, π₁, hπ₁⟩ := _hqAEtale.2.2 U_Z r
      obtain ⟨R₂', π₂', hπ₂'⟩ := _hqASurj.2.2 U_Z r
      have hRS : HoldsViaSome @Surjective R₁.toBase :=
        (representation_invariance (P := HoldsViaSome @Surjective) (Or.inr (Or.inl rfl))
          R₂' R₁).mp ⟨π₂', hπ₂'⟩
      exact ⟨R₁, π₁, hπ₁,
        (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl))
          R₁.isAlgebraicSpace R₁.toBase).mp hRS π₁⟩
    obtain ⟨R₁, h₁E⟩ := hr.2.2 A qA
    obtain ⟨π₁, h₁E'⟩ := (holdsViaSome_iff_exists R₁.toBase).mp h₁E
    obtain ⟨R₂', hspace, hswap⟩ :=
      atlas_pair_common_smooth_refinement_chart_projection_swapped_representation qA r R₂
    obtain ⟨e', he'⟩ := space_representation_iso_over_base R₂' R₁
    let e : R₂.space ≅ R₁.space := eqToIso hspace.symm ≪≫ e'
    let τ : yoneda.obj π₂.U ⟶ R₁.space := π₂.a ≫ e.hom
    have hτ : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas τ := π₂.isEtaleAtlas.comp_iso e
    let hrel := π₁.isEtaleAtlas.relativelyRepresentable
    let C : Scheme.{u} := hrel.pullback τ
    let q₁ : C ⟶ π₁.U := hrel.fst' τ
    let q₂ : C ⟶ π₂.U := hrel.snd τ
    have hq₂E : Etale q₂ := π₁.isEtaleAtlas.etale_snd τ
    have hq₂S : Surjective q₂ := π₁.isEtaleAtlas.surjective_snd τ
    have hpb_flip : IsPullback (yoneda.map q₂) (yoneda.map q₁) τ π₁.a :=
      (hrel.isPullback' τ).flip
    have hq₁E : Etale q₁ := hτ.etale.2 π₁.a (yoneda.map q₂) q₁ hpb_flip
    have hq₁S : Surjective q₁ := hτ.surjective.2 π₁.a (yoneda.map q₂) q₁ hpb_flip
    let c₁ : C ⟶ U_Z := q₂ ≫ yoneda.preimage (π₂.a ≫ R₂.toBase)
    let c₂ : C ⟶ A := q₁ ≫ yoneda.preimage (π₁.a ≫ R₁.toBase)
    have hc₁E : Etale c₁ := by
      haveI : Etale q₂ := hq₂E
      haveI : Etale (yoneda.preimage (π₂.a ≫ R₂.toBase)) := h₂E
      infer_instance
    have hc₁S : Surjective c₁ := by
      haveI : Surjective q₂ := hq₂S
      haveI : Surjective (yoneda.preimage (π₂.a ≫ R₂.toBase)) := h₂S
      infer_instance
    have hc₂E : Etale c₂ := by
      haveI : Etale q₁ := hq₁E
      haveI : Etale (yoneda.preimage (π₁.a ≫ R₁.toBase)) := h₁E'
      infer_instance
    refine ⟨C, c₁, c₂, hc₁E, hc₁S, hc₂E, ?_⟩
    let u₁ : U_Z ⟶ U_V := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U_Z)
      (Y := yoneda.obj U_V) (r.vcomp πT))
    let u₂ : A ⟶ U_V := yoneda.preimage (homOfStrongTrans (X := yoneda.obj A)
      (Y := yoneda.obj U_V) (qA.vcomp πT))
    let x₂ : R₂.space.obj (op C) := π₂.a.app (op C) q₂
    let x₂' : R₂'.space.obj (op C) := (eqToIso hspace.symm).hom.app (op C) x₂
    have hx₂_eq : hspace ▸ x₂' = x₂ := by
      have hcast : ∀ {F₁ F₂ : SchemePresheaf.{u}} (h : F₁ = F₂) (z : F₂.obj (op C)),
          h ▸ ((eqToIso h.symm).hom.app (op C) z) = z := by
        rintro F₁ _ rfl z
        rfl
      exact hcast hspace x₂
    let obj := (R₂.equiv (op C)).obj (show ULift.{u + 1} (Discrete (R₂.space.obj (op C)))
      from ⟨⟨x₂⟩⟩)
    have hc₁_eq : pt (yoneda.obj U_Z) obj.snd = c₁ := by
      have h := congrArg (fun φ : yoneda.obj π₂.U ⟶ yoneda.obj U_Z => φ.app (op C) q₂)
        (yoneda.map_preimage (π₂.a ≫ R₂.toBase))
      change q₂ ≫ yoneda.preimage (π₂.a ≫ R₂.toBase) = R₂.toBase.app (op C) x₂ at h
      exact h.symm
    have hc₂_eq : pt (yoneda.obj A) obj.fst = c₂ := by
      have h1 : pt (yoneda.obj A) obj.fst =
          pt (yoneda.obj A) ((R₂'.equiv (op C)).obj ⟨⟨x₂'⟩⟩).snd := by
        have hs := hswap (op C) x₂'
        rw [hx₂_eq] at hs
        exact hs
      have h2 : pt (yoneda.obj A) ((R₂'.equiv (op C)).obj ⟨⟨x₂'⟩⟩).snd =
          R₂'.toBase.app (op C) x₂' := rfl
      have h3 : R₂'.toBase.app (op C) x₂' = R₁.toBase.app (op C) (e'.hom.app (op C) x₂') := by
        exact (congrArg (fun φ : R₂'.space ⟶ yoneda.obj A => φ.app (op C) x₂') he').symm
      have h4 : e'.hom.app (op C) x₂' = π₁.a.app (op C) q₁ := by
        have hw := congrArg (fun φ : yoneda.obj C ⟶ R₁.space => φ.app (op C) (𝟙 C)) hpb_flip.w
        change e'.hom.app (op C) ((eqToIso hspace.symm).hom.app (op C)
            (π₂.a.app (op C) (𝟙 C ≫ q₂))) = π₁.a.app (op C) (𝟙 C ≫ q₁) at hw
        rw [Category.id_comp, Category.id_comp] at hw
        exact hw
      have h5 : R₁.toBase.app (op C) (π₁.a.app (op C) q₁) = c₂ := by
        have h := congrArg (fun φ : yoneda.obj π₁.U ⟶ yoneda.obj A => φ.app (op C) q₁)
          (yoneda.map_preimage (π₁.a ≫ R₁.toBase))
        change q₁ ≫ yoneda.preimage (π₁.a ≫ R₁.toBase) =
          R₁.toBase.app (op C) (π₁.a.app (op C) q₁) at h
        exact h.symm
      exact h1.trans (h2.trans (h3.trans ((congrArg (R₁.toBase.app (op C)) h4).trans h5)))
    have hIsoT := (πT.app ⟨op C⟩).toFunctor.mapIso obj.iso
    have hpt1 : pt (yoneda.obj U_V) ((πT.app ⟨op C⟩).toFunctor.obj
        ((r.app ⟨op C⟩).toFunctor.obj obj.snd)) = c₁ ≫ u₁ := by
      have hu₁ : yoneda.map u₁ = homOfStrongTrans (X := yoneda.obj U_Z) (Y := yoneda.obj U_V)
          (r.vcomp πT) := yoneda.map_preimage _
      have h := congrArg (fun τ' : yoneda.obj U_Z ⟶ yoneda.obj U_V => τ'.app (op C) c₁) hu₁
      change c₁ ≫ u₁ = pt (yoneda.obj U_V) (((r.vcomp πT).app ⟨op C⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (C ⟶ U_Z)) from ⟨⟨c₁⟩⟩)) at h
      have hsnd : obj.snd = (show ULift.{u + 1} (Discrete (C ⟶ U_Z)) from ⟨⟨c₁⟩⟩) := by
        rcases hs₀ : obj.snd with ⟨⟨m⟩⟩
        rw [hs₀] at hc₁_eq
        exact ULift.ext (Discrete.ext hc₁_eq)
      rw [hsnd]
      exact h.symm
    have hpt2 : pt (yoneda.obj U_V) ((πT.app ⟨op C⟩).toFunctor.obj
        ((qA.app ⟨op C⟩).toFunctor.obj obj.fst)) = c₂ ≫ u₂ := by
      have hu₂ : yoneda.map u₂ = homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj U_V)
          (qA.vcomp πT) := yoneda.map_preimage _
      have h := congrArg (fun τ' : yoneda.obj A ⟶ yoneda.obj U_V => τ'.app (op C) c₂) hu₂
      change c₂ ≫ u₂ = pt (yoneda.obj U_V) (((qA.vcomp πT).app ⟨op C⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (C ⟶ A)) from ⟨⟨c₂⟩⟩)) at h
      have hfst : obj.fst = (show ULift.{u + 1} (Discrete (C ⟶ A)) from ⟨⟨c₂⟩⟩) := by
        rcases hf₀ : obj.fst with ⟨⟨m⟩⟩
        rw [hf₀] at hc₂_eq
        exact ULift.ext (Discrete.ext hc₂_eq)
      rw [hfst]
      exact h.symm
    exact hpt1.symm.trans ((hom_eq (yoneda.obj U_V) hIsoT.inv).trans hpt2)
  obtain ⟨C, c₁, c₂, hc₁E, hc₁S, hc₂E, hcomm⟩ := key
  rw [hg_eq, hψ_eq] at hcomm
  have hgLFT : LocallyOfFiniteType g := by
    haveI : Etale c₂ := hc₂E
    haveI : LocallyOfFiniteType ψ := _hψLFT
    have hcomp : LocallyOfFiniteType (c₂ ≫ ψ) := inferInstance
    rw [← hcomm] at hcomp
    exact Stacks.AlgebraicGeometry.locallyOfFiniteType_of_comp_surjective_etale c₁ g hc₁S hc₁E hcomp
  exact ⟨C, c₁, c₂, hc₁E, hc₁S, hc₂E, hgLFT, hcomm⟩

end HodgeAtoms.Stack

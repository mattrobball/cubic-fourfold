module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.scheme_flat_pure_dim_comp
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.two_fibre_product_pullback_etale_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_base_change_locally_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Algebra.Order.Star.Basic
import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.Opposite
import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.LinearAlgebra.Dual.Lemmas

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Composition of flat morphisms of pure relative dimension between separated finite-type
Deligne–Mumford stacks over a field is flat and has pure relative dimension the sum of the
relative dimensions. -/
@[blueprint "stack_rational_flat_pullback_comp.flat_and_pure_rel_dim_comp"]
theorem flat_and_pure_rel_dim_comp
    {K : Type u} [Field K] {X Y Z : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y) (hZ : IsSeparatedDMFiniteType Z)
    (f : StackOver.Hom X Y) (g : StackOver.Hom Y Z)
    (hf : IsFlatMorphismDMStacks f.left) (hg : IsFlatMorphismDMStacks g.left)
    (r s : ℕ)
    (hfd : IsPureRelativeDimensionDMStacks f.left r)
    (hgd : IsPureRelativeDimensionDMStacks g.left s) :
    IsFlatMorphismDMStacks (f.left ≫ g.left) ∧
      IsPureRelativeDimensionDMStacks (f.left ≫ g.left) (s + r) := by
  let fg : StackOver.Hom X Z :=
    Over.homMk (f.left ≫ g.left) (by rw [Category.assoc, Over.w g, Over.w f])
  have lft_of_atlas : ∀ {A B : StackOver (Spec (CommRingCat.of K))}
      (_hA : IsSeparatedDMFiniteType A) (_hB : IsSeparatedDMFiniteType B)
      (m : StackOver.Hom A B) (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans B.X.toSchPseudofunctor)
      (U : Scheme.{u})
      (p : (schemeStack U).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} m.left t)),
      IsRepresentableWith (HoldsViaSome @Etale) p →
      IsRepresentableWith (HoldsViaSome @Surjective) p →
      LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} m.left t)))) := by
    intro A B hA hB m T t U p hpE hpS
    have hA_lft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack A := by
      rcases hA.2.2 with ⟨hAlg, A₀, _, hlft⟩
      exact ⟨hAlg, A₀, hlft⟩
    let WT : StackOver T :=
      ⟨twoFibreProductStack m.left t, TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} m.left t⟩
    have hWT_lft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack WT :=
      stackBaseChange_locallyOfFiniteType m hA_lft hB.1.isAlgebraicStack t
    let AU : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} m.left t) :=
      { U := U
        map := p
        isSmooth := ⟨hpE.1, hpE.2.1, fun S s₀ => by
          obtain ⟨R, π, hπ⟩ := hpE.2.2 S s₀
          have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
          exact ⟨R, π, inferInstance⟩⟩
        isSurjective := hpS }
    have hstr_lft : LocallyOfFiniteType (WT.str ((p.app (.mk (op U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) :=
      ((finite_type_atlas_criterion WT hWT_lft.1).1.mpr hWT_lft) AU
    have hstr_eq : WT.str ((p.app (.mk (op U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) =
        yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} m.left t))) := by
      let φ : yoneda.obj U ⟶ yoneda.obj T := homOfStrongTrans (X := yoneda.obj U)
        (Y := yoneda.obj T) (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} m.left t))
      have h := congrArg (fun ψ : yoneda.obj U ⟶ yoneda.obj T => ψ.app (op U) (𝟙 U))
        (yoneda.map_preimage φ)
      change φ.app (op U) (𝟙 U) = yoneda.preimage φ
      rw [← h]
      exact Category.id_comp (yoneda.preimage φ)
    rwa [← hstr_eq]
  have common_cover_over_base : ∀ {T U₁ U₂ : Scheme.{u}} {G : StackInGroupoids.{u}}
      (πT : G.toSchPseudofunctor.StrongTrans (schemeStack T).toSchPseudofunctor)
      (p₁ : (schemeStack U₁).toSchPseudofunctor.StrongTrans G.toSchPseudofunctor)
      (p₂ : (schemeStack U₂).toSchPseudofunctor.StrongTrans G.toSchPseudofunctor),
      IsRepresentableWith (HoldsViaSome @Etale) p₁ →
      IsRepresentableWith (HoldsViaSome @Surjective) p₁ →
      IsRepresentableWith (HoldsViaSome @Etale) p₂ →
      IsRepresentableWith (HoldsViaSome @Surjective) p₂ →
      ∃ (C : Scheme.{u}) (c₁ : C ⟶ U₁) (c₂ : C ⟶ U₂),
        Etale c₁ ∧ Surjective c₁ ∧ Etale c₂ ∧ Surjective c₂ ∧
        c₁ ≫ yoneda.preimage (homOfStrongTrans (X := yoneda.obj U₁) (Y := yoneda.obj T)
          (p₁.vcomp πT)) =
        c₂ ≫ yoneda.preimage (homOfStrongTrans (X := yoneda.obj U₂) (Y := yoneda.obj T)
          (p₂.vcomp πT)) := by
    intro T U₁ U₂ G πT p₁ p₂ hp₁E hp₁S hp₂E hp₂S
    have exists_etale_surj_rep : ∀ {U S : Scheme.{u}}
        (p : (schemeStack U).toSchPseudofunctor.StrongTrans G.toSchPseudofunctor)
        (_ : IsRepresentableWith (HoldsViaSome @Etale) p)
        (_ : IsRepresentableWith (HoldsViaSome @Surjective) p)
        (t : (schemeStack S).toSchPseudofunctor.StrongTrans G.toSchPseudofunctor),
        ∃ (R : SpaceRep p t) (π : EtalePresentation R.space),
          Etale (yoneda.preimage (π.a ≫ R.toBase)) ∧
            Surjective (yoneda.preimage (π.a ≫ R.toBase)) := by
      intro U S p hpE hpS t
      obtain ⟨R₁, π₁, hπ₁⟩ := hpE.2.2 S t
      obtain ⟨R₂, π₂, hπ₂⟩ := hpS.2.2 S t
      have hRS : HoldsViaSome @Surjective R₁.toBase :=
        (representation_invariance (P := HoldsViaSome @Surjective) (Or.inr (Or.inl rfl))
          R₂ R₁).mp ⟨π₂, hπ₂⟩
      exact ⟨R₁, π₁, hπ₁,
        (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl))
          R₁.isAlgebraicSpace R₁.toBase).mp hRS π₁⟩
    obtain ⟨R₁, π₁, h₁E, h₁S⟩ := exists_etale_surj_rep p₁ hp₁E hp₁S p₂
    obtain ⟨R₂, π₂, h₂E, h₂S⟩ := exists_etale_surj_rep p₂ hp₂E hp₂S p₁
    obtain ⟨R₂', hspace, hswap⟩ :=
      atlas_pair_common_smooth_refinement_chart_projection_swapped_representation p₂ p₁ R₂
    obtain ⟨e', he'⟩ := space_representation_iso_over_base R₂' R₁
    let e : R₂.space ≅ R₁.space := eqToIso hspace.symm ≪≫ e'
    let τ : yoneda.obj π₂.U ⟶ R₁.space := π₂.a ≫ e.hom
    have hτ : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas τ := π₂.isEtaleAtlas.comp_iso e
    let hr := π₁.isEtaleAtlas.relativelyRepresentable
    let C : Scheme.{u} := hr.pullback τ
    let q₁ : C ⟶ π₁.U := hr.fst' τ
    let q₂ : C ⟶ π₂.U := hr.snd τ
    have : Etale q₂ := π₁.isEtaleAtlas.etale_snd τ
    have : Surjective q₂ := π₁.isEtaleAtlas.surjective_snd τ
    have hpb_flip : IsPullback (yoneda.map q₂) (yoneda.map q₁) τ π₁.a :=
      (hr.isPullback' τ).flip
    have : Etale q₁ := hτ.etale.2 π₁.a (yoneda.map q₂) q₁ hpb_flip
    have : Surjective q₁ := hτ.surjective.2 π₁.a (yoneda.map q₂) q₁ hpb_flip
    have : Etale (yoneda.preimage (π₁.a ≫ R₁.toBase)) := h₁E
    have : Surjective (yoneda.preimage (π₁.a ≫ R₁.toBase)) := h₁S
    have : Etale (yoneda.preimage (π₂.a ≫ R₂.toBase)) := h₂E
    have : Surjective (yoneda.preimage (π₂.a ≫ R₂.toBase)) := h₂S
    let c₁ : C ⟶ U₁ := q₂ ≫ yoneda.preimage (π₂.a ≫ R₂.toBase)
    let c₂ : C ⟶ U₂ := q₁ ≫ yoneda.preimage (π₁.a ≫ R₁.toBase)
    refine ⟨C, c₁, c₂, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
    let u₁ : U₁ ⟶ T := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U₁) (Y := yoneda.obj T)
      (p₁.vcomp πT))
    let u₂ : U₂ ⟶ T := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U₂) (Y := yoneda.obj T)
      (p₂.vcomp πT))
    let x₂ : R₂.space.obj (op C) := π₂.a.app (op C) q₂
    let x₂' : R₂'.space.obj (op C) := (eqToIso hspace.symm).hom.app (op C) x₂
    have hx₂_eq : hspace ▸ x₂' = x₂ := by
      have hcast : ∀ {F₁ F₂ : Scheme.{u}ᵒᵖ ⥤ Type u} (h : F₁ = F₂) (z : F₂.obj (op C)),
          h ▸ ((eqToIso h.symm).hom.app (op C) z) = z := by
        rintro F₁ _ rfl z
        rfl
      exact hcast hspace x₂
    let obj := (R₂.equiv (op C)).obj (show ULift.{u + 1} (Discrete (R₂.space.obj (op C))) from ⟨⟨x₂⟩⟩)
    have hc₁_eq : pt (yoneda.obj U₁) obj.snd = c₁ := by
      have h := congrArg (fun φ : yoneda.obj π₂.U ⟶ yoneda.obj U₁ => φ.app (op C) q₂)
        (yoneda.map_preimage (π₂.a ≫ R₂.toBase))
      change q₂ ≫ yoneda.preimage (π₂.a ≫ R₂.toBase) = R₂.toBase.app (op C) x₂ at h
      exact h.symm
    have hc₂_eq : pt (yoneda.obj U₂) obj.fst = c₂ := by
      have h1 : pt (yoneda.obj U₂) obj.fst =
          pt (yoneda.obj U₂) ((R₂'.equiv (op C)).obj ⟨⟨x₂'⟩⟩).snd := by
        have hs := hswap (op C) x₂'
        rw [hx₂_eq] at hs
        exact hs
      have h2 : pt (yoneda.obj U₂) ((R₂'.equiv (op C)).obj ⟨⟨x₂'⟩⟩).snd =
          R₂'.toBase.app (op C) x₂' := rfl
      have h3 : R₂'.toBase.app (op C) x₂' = R₁.toBase.app (op C) (e'.hom.app (op C) x₂') := by
        exact (congrArg (fun φ : R₂'.space ⟶ yoneda.obj U₂ => φ.app (op C) x₂') he').symm
      have h4 : e'.hom.app (op C) x₂' = π₁.a.app (op C) q₁ := by
        have hw := congrArg (fun φ : yoneda.obj C ⟶ R₁.space => φ.app (op C) (𝟙 C)) hpb_flip.w
        change e'.hom.app (op C) ((eqToIso hspace.symm).hom.app (op C)
            (π₂.a.app (op C) (𝟙 C ≫ q₂))) = π₁.a.app (op C) (𝟙 C ≫ q₁) at hw
        rw [Category.id_comp, Category.id_comp] at hw
        exact hw
      have h5 : R₁.toBase.app (op C) (π₁.a.app (op C) q₁) = c₂ := by
        have h := congrArg (fun φ : yoneda.obj π₁.U ⟶ yoneda.obj U₂ => φ.app (op C) q₁)
          (yoneda.map_preimage (π₁.a ≫ R₁.toBase))
        change q₁ ≫ yoneda.preimage (π₁.a ≫ R₁.toBase) =
          R₁.toBase.app (op C) (π₁.a.app (op C) q₁) at h
        exact h.symm
      exact h1.trans (h2.trans (h3.trans ((congrArg (R₁.toBase.app (op C)) h4).trans h5)))
    have hIsoT := (πT.app ⟨op C⟩).toFunctor.mapIso obj.iso
    have hpt1 : pt (yoneda.obj T) ((πT.app ⟨op C⟩).toFunctor.obj
        ((p₁.app ⟨op C⟩).toFunctor.obj obj.snd)) = c₁ ≫ u₁ := by
      have hu₁ : yoneda.map u₁ = homOfStrongTrans (X := yoneda.obj U₁) (Y := yoneda.obj T)
          (p₁.vcomp πT) := yoneda.map_preimage _
      have h := congrArg (fun τ : yoneda.obj U₁ ⟶ yoneda.obj T => τ.app (op C) c₁) hu₁
      change c₁ ≫ u₁ = pt (yoneda.obj T) (((p₁.vcomp πT).app ⟨op C⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (C ⟶ U₁)) from ⟨⟨c₁⟩⟩)) at h
      have hsnd : obj.snd = (show ULift.{u + 1} (Discrete (C ⟶ U₁)) from ⟨⟨c₁⟩⟩) := by
        rcases hs₀ : obj.snd with ⟨⟨m⟩⟩
        rw [hs₀] at hc₁_eq
        exact ULift.ext (Discrete.ext hc₁_eq)
      rw [hsnd]
      exact h.symm
    have hpt2 : pt (yoneda.obj T) ((πT.app ⟨op C⟩).toFunctor.obj
        ((p₂.app ⟨op C⟩).toFunctor.obj obj.fst)) = c₂ ≫ u₂ := by
      have hu₂ : yoneda.map u₂ = homOfStrongTrans (X := yoneda.obj U₂) (Y := yoneda.obj T)
          (p₂.vcomp πT) := yoneda.map_preimage _
      have h := congrArg (fun τ : yoneda.obj U₂ ⟶ yoneda.obj T => τ.app (op C) c₂) hu₂
      change c₂ ≫ u₂ = pt (yoneda.obj T) (((p₂.vcomp πT).app ⟨op C⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (C ⟶ U₂)) from ⟨⟨c₂⟩⟩)) at h
      have hfst : obj.fst = (show ULift.{u + 1} (Discrete (C ⟶ U₂)) from ⟨⟨c₂⟩⟩) := by
        rcases hf₀ : obj.fst with ⟨⟨m⟩⟩
        rw [hf₀] at hc₂_eq
        exact ULift.ext (Discrete.ext hc₂_eq)
      rw [hfst]
      exact h.symm
    exact hpt1.symm.trans ((hom_eq (yoneda.obj T) hIsoT.inv).trans hpt2)
  have main_per_T : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans Z.X.toSchPseudofunctor),
      (∃ (W : Scheme.{u})
          (pW : (schemeStack W).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f.left ≫ g.left) t)),
          IsRepresentableWith (HoldsViaSome @Etale) pW ∧
          IsRepresentableWith (HoldsViaSome @Surjective) pW) ∧
      (∀ (U : Scheme.{u})
          (p : (schemeStack U).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f.left ≫ g.left) t)),
          IsRepresentableWith (HoldsViaSome @Etale) p →
          IsRepresentableWith (HoldsViaSome @Surjective) p →
          Flat (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
            (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f.left ≫ g.left) t)))) ∧
          PureRelativeDimension (s + r)
            (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
              (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f.left ≫ g.left) t))))) := by
    intro T t
    obtain ⟨V, q, hqE, hqS⟩ := (hgd T t).1
    let v : V ⟶ T := yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj T)
      (q.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t)))
    have hvFlat : Flat v := hg T t V q hqE hqS
    have hvPure : PureRelativeDimension s v := (hgd T t).2 V q hqE hqS
    have hvLFT : LocallyOfFiniteType v := lft_of_atlas hY hZ g T t V q hqE hqS
    let qY : (schemeStack V).toSchPseudofunctor.StrongTrans Y.X.toSchPseudofunctor :=
      q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left t)
    obtain ⟨W, a, haE, haS⟩ := (hfd V qY).1
    let w : W ⟶ V := yoneda.preimage (homOfStrongTrans (X := yoneda.obj W) (Y := yoneda.obj V)
      (a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left qY)))
    have hwFlat : Flat w := hf V qY W a haE haS
    have hwPure : PureRelativeDimension r w := (hfd V qY).2 W a haE haS
    have hwLFT : LocallyOfFiniteType w := lft_of_atlas hX hY f V qY W a haE haS
    obtain ⟨pW, hpWE, hpWS, _, ⟨eSnd⟩⟩ :=
      twoFibreProduct_iterated_etale_atlas (W := schemeStack T) f.left g.left t q hqE hqS a haE haS
    refine ⟨⟨W, pW, hpWE, hpWS⟩, fun U p hpE hpS => ?_⟩
    let u : U ⟶ T := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f.left ≫ g.left) t)))
    have huLFT : LocallyOfFiniteType u := lft_of_atlas hX hZ fg T t U p hpE hpS
    let P_stack : StackInGroupoids.{u} := twoFibreProductStack (f.left ≫ g.left) t
    obtain ⟨C, c₁, c₂, hc₁E, hc₁S, hc₂E, hc₂S, hcomm0⟩ :=
      common_cover_over_base (G := P_stack) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f.left ≫ g.left) t)
        p pW hpE hpS hpWE hpWS
    have hpW_snd : yoneda.preimage (homOfStrongTrans (X := yoneda.obj W) (Y := yoneda.obj T)
        (pW.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f.left ≫ g.left) t))) = w ≫ v := by
      let uW := yoneda.preimage (homOfStrongTrans (X := yoneda.obj W) (Y := yoneda.obj T)
        (pW.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f.left ≫ g.left) t)))
      have huW_eq : pt (yoneda.obj T)
          (((pW.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f.left ≫ g.left) t)).app ⟨op W⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)) = uW := by
        have h := congrArg (fun τ : yoneda.obj W ⟶ yoneda.obj T => τ.app (op W) (𝟙 W))
          (yoneda.map_preimage (homOfStrongTrans (X := yoneda.obj W) (Y := yoneda.obj T)
            (pW.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f.left ≫ g.left) t))))
        change 𝟙 W ≫ uW = _ at h
        rw [Category.id_comp] at h
        exact h.symm
      have hwv_eq : pt (yoneda.obj T)
          ((((a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left qY)).vcomp
            (q.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t))).app ⟨op W⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)) = w ≫ v := by
        have hw_app : pt (yoneda.obj V)
            (((a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left qY)).app ⟨op W⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)) = w := by
          have h := congrArg (fun τ : yoneda.obj W ⟶ yoneda.obj V => τ.app (op W) (𝟙 W))
            (yoneda.map_preimage (homOfStrongTrans (X := yoneda.obj W) (Y := yoneda.obj V)
              (a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left qY))))
          change 𝟙 W ≫ w = _ at h
          rw [Category.id_comp] at h
          exact h.symm
        have ha_obj : ((a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left qY)).app ⟨op W⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩) =
            (show ULift.{u + 1} (Discrete (W ⟶ V)) from ⟨⟨w⟩⟩) := by
          rcases hm : ((a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left qY)).app ⟨op W⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩) with ⟨⟨m⟩⟩
          rw [hm] at hw_app
          exact ULift.ext (Discrete.ext hw_app)
        have hv_app := congrArg (fun τ : yoneda.obj V ⟶ yoneda.obj T => τ.app (op W) w)
          (yoneda.map_preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj T)
            (q.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t))))
        change w ≫ v = pt (yoneda.obj T)
          (((q.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t)).app ⟨op W⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W ⟶ V)) from ⟨⟨w⟩⟩)) at hv_app
        change pt (yoneda.obj T)
          (((q.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t)).app ⟨op W⟩).toFunctor.obj
            (((a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left qY)).app ⟨op W⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))) = w ≫ v
        rw [ha_obj]
        exact hv_app.symm
      have hiso := hom_eq (yoneda.obj T)
        ((eSnd.hom.as.app ⟨op W⟩).toNatTrans.app
          (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))
      exact huW_eq.symm.trans (hiso.trans hwv_eq)
    have hcomm : c₁ ≫ u = c₂ ≫ w ≫ v := by
      rw [← hpW_snd]
      exact hcomm0
    have hres := scheme_flat_and_pure_rel_dim_of_etale_cover c₁ c₂ u w v hcomm hwFlat hvFlat
    exact ⟨hres.1, hres.2 r s huLFT hwLFT hvLFT hwPure hvPure⟩
  refine ⟨fun T t U p hpE hpS => ((main_per_T T t).2 U p hpE hpS).1,
    fun T t => ⟨(main_per_T T t).1, fun U p hpE hpS => ((main_per_T T t).2 U p hpE hpS).2⟩⟩

end HodgeAtoms.Stack

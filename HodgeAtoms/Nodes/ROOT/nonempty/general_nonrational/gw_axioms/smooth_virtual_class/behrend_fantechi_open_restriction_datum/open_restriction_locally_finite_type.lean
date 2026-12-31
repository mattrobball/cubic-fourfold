module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.def.stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.def.stack_layer.discrete_hom
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.two_fibre_product_smooth_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.locally_of_finite_presentation.ring_source_descent_finite_presentation.faithfully_flat_finite_presentation_approximation
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- Precomposing with a representable open immersion preserves relative local finite type on all
smooth atlases of base changes. -/
@[blueprint "smooth_virtual_class_bf_open_restriction_locally_finite_type"]
theorem openRestriction_locallyFiniteType
    {X U B : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (p : StackInGroupoids.Hom X B)
    (j : StackInGroupoids.Hom U X)
    (openImmersion : representableOpenImmersion X.toSchPseudofunctor U.toSchPseudofunctor j)
    (hLFT : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) B)
        (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} p t)),
      LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
        (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t))))) :
    ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) B)
        (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} (j.vcomp p) t)),
      LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
        (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (j.vcomp p) t)))) := by
  -- Step 1: LocallyOfFiniteType descends along smooth surjective morphisms of schemes.
  have hsmooth_source_lft : ∀ (W₁ U₁ V₁ : Scheme.{u}) (e : W₁ ⟶ U₁) (f : U₁ ⟶ V₁),
      Smooth e → Surjective e → LocallyOfFiniteType (e ≫ f) → LocallyOfFiniteType f := by
    intro W₁ U₁ V₁ e f he hs hc
    have flatGeneralizing : ∀ {X₀ Y₀ : Scheme.{u}} (g : X₀ ⟶ Y₀) [Flat g], GeneralizingMap g := by
      intro X₀ Y₀ g _
      have hRingHomGeneralizing :=
        HasRingHomProperty.of_isZariskiLocalAtSource_of_isZariskiLocalAtTarget
          (topologically GeneralizingMap)
      change topologically GeneralizingMap g
      rw [HasRingHomProperty.iff_appLE (P := topologically GeneralizingMap)]
      intro A₀ B₀ h
      algebraize [(g.appLE A₀ B₀ h).hom]
      apply Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mp
      convert! Algebra.HasGoingDown.of_flat
      exact HasRingHomProperty.appLE @Flat g ‹_› A₀ B₀ h
    have openMapAffine : ∀ {X₀ Y₀ : Scheme.{u}} [IsAffine X₀] [IsAffine Y₀]
        (g : X₀ ⟶ Y₀) [Flat g] [LocallyOfFinitePresentation g], IsOpenMap g := by
      intro X₀ Y₀ _ _ g _ _
      let g' := X₀.isoSpec.inv ≫ g ≫ Y₀.isoSpec.hom
      have hFlat' : Flat g' := by infer_instance
      have hLFP' : LocallyOfFinitePresentation g' := by infer_instance
      have hOpen' : IsOpenMap g' := by
        obtain ⟨φ, hφ⟩ := Spec.map_surjective g'
        have hFlatSpec : Flat (Spec.map φ) := by rw [hφ]; exact hFlat'
        have hLFPspec : LocallyOfFinitePresentation (Spec.map φ) := by rw [hφ]; exact hLFP'
        algebraize [φ.hom]
        rw [← hφ]
        convert! PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
        · rw [Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap]
          exact flatGeneralizing (Spec.map φ)
        · apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp hLFPspec
      have hOpenComp : IsOpenMap (X₀.isoSpec.hom ≫ g') :=
        show IsOpenMap (⇑g' ∘ ⇑X₀.isoSpec.hom) from
          hOpen'.comp X₀.isoSpec.hom.homeomorph.isOpenMap
      have hOpenFull : IsOpenMap (X₀.isoSpec.hom ≫ g' ≫ Y₀.isoSpec.inv) :=
        show IsOpenMap (⇑Y₀.isoSpec.inv ∘ ⇑(X₀.isoSpec.hom ≫ g')) from
          Y₀.isoSpec.inv.homeomorph.isOpenMap.comp hOpenComp
      have hEq : X₀.isoSpec.hom ≫ g' ≫ Y₀.isoSpec.inv = g := by simp [g']
      rwa [hEq] at hOpenFull
    have affineTest : ∀ (A₀ B₀ C₀ : Scheme.{u}) [IsAffine A₀] [IsAffine B₀] [IsAffine C₀]
        (a : A₀ ⟶ B₀) (b : B₀ ⟶ C₀),
        Smooth a → Surjective a → LocallyOfFiniteType (a ≫ b) → LocallyOfFiniteType b := by
      intro A₀ B₀ C₀ _ _ _ a b ha has hab
      rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)] at hab ⊢
      rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] at hab
      have hff : a.appTop.hom.FaithfullyFlat :=
        (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine a).mp ⟨inferInstance, has⟩
      have hfp : a.appTop.hom.FinitePresentation :=
        HasRingHomProperty.appTop (P := @LocallyOfFinitePresentation) a inferInstance
      obtain ⟨A', B', f₀, i, j₀, k, hf₀i, hjk, hf₀, hjff, -, eq, -⟩ :=
        faithfully_flat_finite_presentation_approximation _ _ _ b.appTop a.appTop hff hfp
      have hk : k.hom.FiniteType := by
        refine RingHom.FiniteType.of_comp_finiteType (f := (f₀ ≫ j₀).hom) ?_
        rw [← CommRingCat.hom_comp, Category.assoc, hjk, ← Category.assoc, hf₀i]
        exact hab
      have hi : i.hom.FiniteType := by
        let := j₀.hom.toAlgebra; let := i.hom.toAlgebra; let := k.hom.toAlgebra
        have : Module.FaithfullyFlat A' B' := hjff
        have : Algebra.FiniteType B' Γ(A₀, ⊤) := hk
        have : Algebra.FiniteType B' (TensorProduct A' B' Γ(B₀, ⊤)) :=
          Algebra.FiniteType.equiv this eq.symm
        exact Algebra.FiniteType.of_finiteType_tensorProduct_of_faithfullyFlat B'
      rw [← hf₀i, CommRingCat.hom_comp]
      let := f₀.hom.toAlgebra
      have : Algebra.FinitePresentation Γ(C₀, ⊤) A' := hf₀
      exact hi.comp (Algebra.FiniteType.of_finitePresentation : Algebra.FiniteType Γ(C₀, ⊤) A')
    have affineCase : ∀ {W₀ U₀ V₀ : Scheme.{u}} [IsAffine U₀] [IsAffine V₀]
        (e₀ : W₀ ⟶ U₀) (f₀ : U₀ ⟶ V₀),
        Smooth e₀ → Surjective e₀ → LocallyOfFiniteType (e₀ ≫ f₀) → LocallyOfFiniteType f₀ := by
      intro W₀ U₀ V₀ _ _ e₀ f₀ he₀ hs₀ hp₀
      classical
      let 𝒰 := W₀.affineCover
      let g (i : 𝒰.I₀) : 𝒰.X i ⟶ U₀ := 𝒰.f i ≫ e₀
      have hopen (i : 𝒰.I₀) : IsOpen (Set.range (g i)) := by
        have : Smooth (g i) := by dsimp [g]; infer_instance
        exact (openMapAffine (g i)).isOpen_range
      have hcover : Set.univ ⊆ ⋃ i, Set.range (g i) := by
        intro x _
        obtain ⟨w, hw⟩ := hs₀.surj x
        obtain ⟨i, y, hy⟩ := 𝒰.exists_eq w
        refine Set.mem_iUnion.mpr ⟨i, ⟨y, ?_⟩⟩
        change e₀ (𝒰.f i y) = x
        rw [hy, hw]
      obtain ⟨t, ht⟩ :=
        isCompact_univ.elim_finite_subcover (fun i : 𝒰.I₀ => Set.range (g i)) hopen hcover
      let J := {i : 𝒰.I₀ // i ∈ t}
      have : Finite J := inferInstance
      let a : (∐ fun i : J => 𝒰.X i.1) ⟶ U₀ := Limits.Sigma.desc fun i : J => g i.1
      have : IsAffine (∐ fun i : J => 𝒰.X i.1) := inferInstance
      have hrange : ⋃ i : J, Set.range (g i.1) = Set.univ := by
        apply Set.eq_univ_iff_forall.mpr
        intro x
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
        obtain ⟨hi_mem, y, hy⟩ := Set.mem_iUnion.mp hi
        exact Set.mem_iUnion.mpr ⟨⟨i, hi_mem⟩, ⟨y, hy⟩⟩
      have haS : Surjective a := Surjective.sigmaDesc_of_union_range_eq_univ hrange
      have haSm : Smooth a := by
        let 𝒱 := sigmaOpenCover (fun i : J => 𝒰.X i.1)
        have : ∀ i : 𝒱.I₀, IsAffine (𝒱.X i) := fun i => by
          change IsAffine (𝒰.X i.1); dsimp [𝒰, Scheme.affineCover]; infer_instance
        rw [HasRingHomProperty.iff_of_source_openCover (P := @Smooth) 𝒱]
        intro i
        have hSm_i : Smooth (g i.1) := by dsimp [g]; infer_instance
        have hcomp : 𝒱.f i ≫ a = g i.1 := by
          change Limits.Sigma.ι (fun i : J => 𝒰.X i.1) i ≫ a = g i.1; simp [a, g]
        rw [hcomp]
        exact HasRingHomProperty.appTop (P := @Smooth) (f := g i.1) hSm_i
      have haP : LocallyOfFiniteType (a ≫ f₀) := by
        have hSigma : LocallyOfFiniteType (Limits.Sigma.desc fun i : J => g i.1 ≫ f₀) := by
          apply IsZariskiLocalAtSource.sigmaDesc
          intro i
          exact IsZariskiLocalAtSource.comp hp₀ (𝒰.f i.1)
        have hEq : a ≫ f₀ = Limits.Sigma.desc (fun i : J => g i.1 ≫ f₀) := by
          apply Limits.Sigma.hom_ext; intro i; simp [a, g, Category.assoc]
        rwa [hEq]
      exact affineTest _ _ _ a f₀ haSm haS haP
    classical
    rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @LocallyOfFiniteType)
      (fun i : V₁.affineOpens => i.1) (iSup_affineOpens_eq_top V₁)]
    intro v
    let f₁ := f ∣_ v.1
    let e₁ := e ∣_ (f ⁻¹ᵁ v.1)
    have he₁ : Smooth e₁ := by dsimp [e₁]; infer_instance
    have hs₁ : Surjective e₁ := IsZariskiLocalAtTarget.restrict hs (f ⁻¹ᵁ v.1)
    have hp₁ : LocallyOfFiniteType (e₁ ≫ f₁) := by
      have hcomp : (e ≫ f) ∣_ v.1 = e₁ ≫ f₁ := by dsimp [e₁, f₁]; rw [morphismRestrict_comp]
      rw [← hcomp]
      exact IsZariskiLocalAtTarget.restrict hc v.1
    let X₁ := (f ⁻¹ᵁ v.1).toScheme
    rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType) X₁.affineCover]
    intro i
    let j₁ := X₁.affineCover.f i
    let U₂ := j₁.opensRange
    let e₂ := e₁ ∣_ U₂
    let f₂ := U₂.ι ≫ f₁
    have he₂ : Smooth e₂ := by dsimp [e₂]; infer_instance
    have hs₂ : Surjective e₂ := IsZariskiLocalAtTarget.restrict hs₁ U₂
    have : IsAffine U₂.toScheme := isAffineOpen_opensRange j₁
    have hp₂ : LocallyOfFiniteType (e₂ ≫ f₂) := by
      have hcomp : e₂ ≫ f₂ = (e₁ ⁻¹ᵁ U₂).ι ≫ e₁ ≫ f₁ := by
        calc e₂ ≫ f₂ = (e₁ ∣_ U₂ ≫ U₂.ι) ≫ f₁ := by simp [e₂, f₂, Category.assoc]
          _ = ((e₁ ⁻¹ᵁ U₂).ι ≫ e₁) ≫ f₁ := by rw [morphismRestrict_ι]
          _ = (e₁ ⁻¹ᵁ U₂).ι ≫ e₁ ≫ f₁ := by simp [Category.assoc]
      rw [hcomp]
      simpa [Category.assoc] using IsZariskiLocalAtSource.comp hp₁ (e₁ ⁻¹ᵁ U₂).ι
    have hP₂ : LocallyOfFiniteType f₂ := affineCase e₂ f₂ he₂ hs₂ hp₂
    have hrange : Set.range j₁ = Set.range U₂.ι := by rw [Scheme.Opens.range_ι]; rfl
    let k := IsOpenImmersion.isoOfRangeEq j₁ U₂.ι hrange
    change LocallyOfFiniteType (j₁ ≫ f₁)
    rw [show j₁ = k.hom ≫ U₂.ι by simp [k]]
    simpa [f₂, Category.assoc] using IsZariskiLocalAtSource.comp hP₂ k.hom
  -- Step 2: A representable open immersion `j : U → X` is itself relatively locally of finite type.
  have hj_lft : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X)
      (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} j t)),
      LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
        (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j t)))) := by
    intro T t A
    obtain ⟨R, U₀, eU, hOpen⟩ := openImmersion.2.2 T t
    let g : U₀ ⟶ T := yoneda.preimage (eU.inv ≫ R.toBase)
    have : IsOpenImmersion g := hOpen
    have hg_eq : yoneda.map g = eU.inv ≫ R.toBase := yoneda.map_preimage _
    -- Map `U₀` into `TauCeti.Stack.twoFiberProduct j t` via `eU.inv` and `R.equiv`.
    let qU : (schemeStack U₀).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} j t) :=
      { app := fun b =>
          ({ obj := fun s => (R.equiv b.as).obj (ULift.up (Discrete.mk (eU.inv.app b.as (pt (yoneda.obj U₀) s))))
             map := fun {s₁ s₂} k => eqToHom (congrArg
               (fun r => (R.equiv b.as).obj (ULift.up (Discrete.mk (eU.inv.app b.as r))))
               (hom_eq (yoneda.obj U₀) k))
             map_id := fun _ => by simp
             map_comp := fun _ _ => by simp } :
            (schemeStack U₀).toSchPseudofunctor.obj b ⥤ (TauCeti.Stack.twoFiberProduct.{u + 1, u} j t).obj b).toCatHom
        naturality := fun {b₁ b₂} v => Cat.Hom.isoMk <| NatIso.ofComponents
          (fun s => eqToIso (congrArg (fun r => (R.equiv b₂.as).obj (ULift.up (Discrete.mk r)))
            (ConcreteCategory.congr_hom (eU.inv.naturality v.as) (pt (yoneda.obj U₀) s))) ≪≫
            (R.naturality v.as).app (ULift.up (Discrete.mk (eU.inv.app b₁.as (pt (yoneda.obj U₀) s)))))
          (fun {s₁ s₂} k => (R.subsingleton_hom b₂.as _ _).elim _ _)
        naturality_naturality := fun {a b v v'} η => by
          obtain rfl : v = v' := LocallyDiscrete.eq_of_hom η
          obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
          ext s; exact (R.subsingleton_hom b.as _ _).elim _ _
        naturality_id := fun a => by ext s; exact (R.subsingleton_hom a.as _ _).elim _ _
        naturality_comp := fun {a b c} v w => by ext s; exact (R.subsingleton_hom c.as _ _).elim _ _ }
    -- Pull `A.map` back along `qU : schemeStack U₀ → TauCeti.Stack.twoFiberProduct j t`.
    obtain ⟨RA, πA, hSmA⟩ := A.isSmooth.2.2 U₀ qU
    obtain ⟨RB, πB, hSurjB⟩ := A.isSurjective.2.2 U₀ qU
    -- Build the map `f : A.U ⟶ U₀` using `R.pointOf` and `eU.hom`.
    let fNat : yoneda.obj A.U ⟶ yoneda.obj U₀ :=
      { app := fun b => TypeCat.ofHom fun s =>
          eU.hom.app b (R.pointOf ((A.map.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk s))))
        naturality := fun {b₁ b₂} v => by
          apply ConcreteCategory.hom_ext; intro s
          change eU.hom.app b₂ (R.pointOf ((A.map.app ⟨b₂⟩).toFunctor.obj
              (ULift.up (Discrete.mk (v.unop ≫ s))))) =
            v.unop ≫ eU.hom.app b₁ (R.pointOf ((A.map.app ⟨b₁⟩).toFunctor.obj (ULift.up (Discrete.mk s))))
          have hnat : R.pointOf ((A.map.app ⟨b₂⟩).toFunctor.obj
              (ULift.up (Discrete.mk (v.unop ≫ s)))) =
              R.space.map v (R.pointOf ((A.map.app ⟨b₁⟩).toFunctor.obj (ULift.up (Discrete.mk s)))) := by
            rw [← R.pointOf_restrict]
            exact (R.pointOf_eq_iff).2 ⟨(Cat.Hom.toNatIso (A.map.naturality v.toLoc)).app
              (ULift.up (Discrete.mk s))⟩
          rw [hnat]
          exact ConcreteCategory.congr_hom (eU.hom.naturality v) _ }
    let f : A.U ⟶ U₀ := yoneda.preimage fNat
    have hf_eq : yoneda.map f = fNat := yoneda.map_preimage fNat
    let φ : A.U ⟶ T := yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
      (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j t)))
    have hφ_eq : φ = f ≫ g := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, hf_eq, hg_eq, yoneda.map_preimage]
      ext b s
      change pt (yoneda.obj T) ((A.map.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk s))).snd =
        R.toBase.app b (eU.inv.app b (eU.hom.app b
          (R.pointOf ((A.map.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk s))))))
      have hinv : eU.inv.app b (eU.hom.app b
          (R.pointOf ((A.map.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk s))))) =
          R.pointOf ((A.map.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk s))) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app eU.hom_inv_id b) _
      rw [hinv]
      obtain ⟨e⟩ := (R.pointOf_eq_iff
        (c := R.objOf (R.pointOf ((A.map.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk s)))))
        (d := (A.map.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk s)))).1 (R.pointOf_objOf _)
      exact (hom_eq (yoneda.obj T) e.hom.snd).symm
    -- Show `f : A.U ⟶ U₀` is locally of finite type using `πA.U ⟶ A.U` (étale surjective) and `πA.U ⟶ U₀` (smooth).
    let wU₀ : πA.U ⟶ U₀ := yoneda.preimage (πA.a ≫ RA.toBase)
    have hwU₀_smooth : Smooth wU₀ := hSmA
    let wA_nat : yoneda.obj πA.U ⟶ yoneda.obj A.U :=
      { app := fun b => TypeCat.ofHom fun s =>
          pt (yoneda.obj A.U) (RA.objOf (πA.a.app b s)).fst
        naturality := fun {b₁ b₂} v => by
          apply ConcreteCategory.hom_ext; intro s
          have h1 : πA.a.app b₂ (v.unop ≫ s) = RA.space.map v (πA.a.app b₁ s) :=
            ConcreteCategory.congr_hom (πA.a.naturality v) s
          change pt (yoneda.obj A.U) (RA.objOf (πA.a.app b₂ (v.unop ≫ s))).fst =
            v.unop ≫ pt (yoneda.obj A.U) (RA.objOf (πA.a.app b₁ s)).fst
          rw [h1]
          exact hom_eq (yoneda.obj A.U)
            ((RA.naturality v).app (ULift.up (Discrete.mk (πA.a.app b₁ s)))).hom.fst }
    let wA : πA.U ⟶ A.U := yoneda.preimage wA_nat
    have hwA_eq : yoneda.map wA = wA_nat := yoneda.map_preimage wA_nat
    have hcomm_f : wA ≫ f = wU₀ := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, hwA_eq, hf_eq, yoneda.map_preimage]
      ext b s
      let r := RA.objOf (πA.a.app b s)
      have hr : R.pointOf ((A.map.app ⟨b⟩).toFunctor.obj r.fst) =
          eU.inv.app b (pt (yoneda.obj U₀) r.snd) := by
        have h1 : R.pointOf ((A.map.app ⟨b⟩).toFunctor.obj r.fst) =
            R.pointOf ((qU.app ⟨b⟩).toFunctor.obj r.snd) :=
          (R.pointOf_eq_iff).2 ⟨r.iso⟩
        exact h1.trans (R.pointOf_objOf _)
      change eU.hom.app b (R.pointOf ((A.map.app ⟨b⟩).toFunctor.obj r.fst)) =
        pt (yoneda.obj U₀) r.snd
      rw [hr]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app eU.inv_hom_id b) _
    -- Wait: `wA : πA.U ⟶ A.U` is étale and surjective because `qU` is an equivalence!
    -- Build the iso `RA.space ≅ yoneda.obj A.U` identifying `wA` with `πA.a`!
    let kIso : RA.space ⟶ yoneda.obj A.U :=
      { app := fun b => TypeCat.ofHom fun x => pt (yoneda.obj A.U) (RA.objOf x).fst
        naturality := fun {b₁ b₂} v => by
          apply ConcreteCategory.hom_ext; intro x
          exact hom_eq (yoneda.obj A.U) ((RA.naturality v).app (ULift.up (Discrete.mk x))).hom.fst }
    let kInv : yoneda.obj A.U ⟶ RA.space :=
      { app := fun b => TypeCat.ofHom fun s =>
          RA.pointOf ⟨ULift.up (Discrete.mk s), ULift.up (Discrete.mk (fNat.app b s)),
            (R.pointOf_eq_iff).1 (by
              have h1 := R.pointOf_objOf (eU.inv.app b (fNat.app b s))
              have h2 : eU.inv.app b (fNat.app b s) =
                  R.pointOf ((A.map.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk s))) :=
                ConcreteCategory.congr_hom (NatTrans.congr_app eU.hom_inv_id b) _
              exact h2.symm.trans h1.symm) |>.some⟩
        naturality := fun {b₁ b₂} v => by
          apply ConcreteCategory.hom_ext; intro s
          change RA.pointOf _ = RA.space.map v (RA.pointOf _)
          rw [← RA.pointOf_restrict]
          refine (RA.pointOf_eq_iff).2 ⟨CategoricalPullback.mkIso (Iso.refl _)
            (eqToIso (congrArg (fun r => ULift.up (Discrete.mk r))
              (ConcreteCategory.congr_hom (fNat.naturality v) s)))
            ((R.subsingleton_hom b₂ _ _).elim _ _)⟩ }
    have hk_iso : IsIso kIso := by
      refine ⟨kInv, ?_, ?_⟩
      · ext b x
        change RA.pointOf _ = x
        have heq : R.pointOf ((A.map.app ⟨b⟩).toFunctor.obj (RA.objOf x).fst) =
            eU.inv.app b (pt (yoneda.obj U₀) (RA.objOf x).snd) :=
          ((R.pointOf_eq_iff).2 ⟨(RA.objOf x).iso⟩).trans (R.pointOf_objOf _)
        have hfx : fNat.app b (pt (yoneda.obj A.U) (RA.objOf x).fst) =
            pt (yoneda.obj U₀) (RA.objOf x).snd := by
          change eU.hom.app b (R.pointOf ((A.map.app ⟨b⟩).toFunctor.obj (RA.objOf x).fst)) = _
          rw [heq]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app eU.inv_hom_id b) _
        refine Eq.trans ?_ (RA.pointOf_objOf x)
        exact (RA.pointOf_eq_iff).2 ⟨CategoricalPullback.mkIso (Iso.refl _)
          (eqToIso (congrArg (fun r => ULift.up (Discrete.mk r)) hfx))
          ((R.subsingleton_hom b _ _).elim _ _)⟩
      · ext b s
        change pt (yoneda.obj A.U) (RA.objOf (RA.pointOf _)).fst = s
        obtain ⟨e⟩ := (RA.pointOf_eq_iff (c := RA.objOf (RA.pointOf _)) (d := _)).1
          (RA.pointOf_objOf _)
        exact hom_eq (yoneda.obj A.U) e.hom.fst
    have hwA_eq_comp : yoneda.map wA = πA.a ≫ kIso := by
      rw [hwA_eq]; ext b s; rfl
    have hatlas : EtaleAtlas (yoneda.map wA) :=
      hwA_eq_comp.symm ▸ πA.isEtaleAtlas.comp_iso (asIso kIso)
    let hr := hatlas.relativelyRepresentable
    have hpb := hr.isPullback' (𝟙 (yoneda.obj A.U))
    have hpb2 : IsPullback (𝟙 (yoneda.obj πA.U)) (yoneda.map wA) (yoneda.map wA) (𝟙 (yoneda.obj A.U)) :=
      IsPullback.of_id_fst
    let e : hr.pullback (𝟙 (yoneda.obj A.U)) ≅ πA.U :=
      yoneda.preimageIso (IsPullback.isoIsPullback _ _ hpb hpb2)
    have hwA_fac : e.inv ≫ hr.snd (𝟙 (yoneda.obj A.U)) = wA := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, show yoneda.map e.inv = (IsPullback.isoIsPullback _ _ hpb hpb2).inv from
        yoneda.map_preimage _]
      exact IsPullback.isoIsPullback_inv_snd _ _ hpb hpb2
    have hwA_etale : Etale wA := by
      have : Etale (hr.snd (𝟙 (yoneda.obj A.U))) := hatlas.etale_snd (𝟙 (yoneda.obj A.U))
      rw [← hwA_fac]
      infer_instance
    have hwA_surj : Surjective wA := by
      have : Surjective (hr.snd (𝟙 (yoneda.obj A.U))) := hatlas.surjective_snd (𝟙 (yoneda.obj A.U))
      rw [← hwA_fac]
      infer_instance
    have hf_lft : LocallyOfFiniteType f := by
      have hcomp : LocallyOfFiniteType (wA ≫ f) := by rw [hcomm_f]; infer_instance
      exact locallyOfFiniteType_of_etale_surjective_comp πA.U A.U U₀ wA f hwA_etale hwA_surj hcomp
    change LocallyOfFiniteType φ
    rw [hφ_eq]
    exact inferInstance
  -- Step 3: Compose `hj_lft` and `hLFT` through a smooth atlas of `TauCeti.Stack.twoFiberProduct p t`.
  intro T t A
  obtain ⟨AU⟩ := twoFibreProduct_nonempty_smoothAtlas p t
    hX.isAlgebraicStack hB (schemeStack_isDeligneMumford T).isAlgebraicStack
  let U₁ := AU.U
  let u := AU.map
  let ψ : U₁ ⟶ T := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U₁) (Y := yoneda.obj T)
    (u.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t)))
  have hψ : LocallyOfFiniteType ψ := hLFT T t AU
  let y : StackInGroupoids.Hom (schemeStack U₁) X := u.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p t)
  let aY : StackInGroupoids.Hom (schemeStack A.U) (twoFibreProductStack p t) :=
    A.map.vcomp (twoFibreProductCompMap j p t)
  obtain ⟨R₁, π₁, hwA_smooth⟩ := AU.isSmooth.2.2 A.U aY
  obtain ⟨R₂, π₂, hwA2_surj⟩ := AU.isSurjective.2.2 A.U aY
  let wA : π₁.U ⟶ A.U := yoneda.preimage (π₁.a ≫ R₁.toBase)
  have hwA_surj : Surjective wA :=
    etalePresentation_surjective_of_spaceRep R₁ R₂ π₁ π₂ hwA2_surj
  let hπ₁ : (schemeStack π₁.U).toSchPseudofunctor.StrongTrans (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₁.space) :=
    Pseudofunctor.ofPresheafMap.{u + 1} π₁.a
  obtain ⟨hπ₁E, hπ₁S⟩ := etalePresentation_representable π₁
  let c := spaceRepPullbackMap j p t u A R₁
  obtain ⟨hcSm, hcSu⟩ := spaceRepPullbackMap_rep j p t u A R₁
  let AW : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} j y) :=
    ⟨π₁.U, hπ₁.vcomp c,
      compositionRepresentableEtaleSmooth hπ₁ c hπ₁E hcSm,
      compositionRepresentableSurjective hπ₁ c hπ₁E hπ₁S hcSu⟩
  let wU : π₁.U ⟶ U₁ := yoneda.preimage (homOfStrongTrans (X := yoneda.obj π₁.U) (Y := yoneda.obj U₁)
    (AW.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j y)))
  have hwU : LocallyOfFiniteType wU := hj_lft U₁ y AW
  let φ : A.U ⟶ T := yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U) (Y := yoneda.obj T)
    (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (j.vcomp p) t)))
  have hcomm : wA ≫ φ = wU ≫ ψ := by
    apply yoneda.map_injective
    simp only [yoneda.map_comp, wA, φ, wU, ψ, yoneda.map_preimage]
    ext b f
    let r := (R₁.equiv b).obj ⟨⟨π₁.a.app b f⟩⟩
    exact (hom_eq (yoneda.obj T) r.iso.hom.snd).symm
  have hcomp_lft : LocallyOfFiniteType (wA ≫ φ) := by
    rw [hcomm]
    exact inferInstance
  exact hsmooth_source_lft π₁.U A.U T wA φ hwA_smooth hwA_surj hcomp_lft

end HodgeAtoms.Stack

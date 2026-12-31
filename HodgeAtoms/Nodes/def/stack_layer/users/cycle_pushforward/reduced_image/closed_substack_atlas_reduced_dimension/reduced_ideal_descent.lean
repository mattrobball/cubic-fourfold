module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.fppf_closed_scheme_descent.ideal_order_reflection
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Given a stack in groupoids `X`, an étale surjective scheme atlas `p₀ : h_{U₀} ⟶ X`, and a
closed subset `T` of `|X|`, the vanishing ideal sheaf `J₀` on `U₀` of the preimage of `T` descends
to a functorial, isomorphism-invariant family of ideal sheaves `J(S, x)` on all test schemes `S`
and objects `x ∈ X(S)` whose vanishing locus on field points is `T`. -/
theorem exists_reduced_descended_ideal {X : StackInGroupoids.{u}} {U₀ : Scheme.{u}}
    (p₀ : StackInGroupoids.Hom (schemeStack U₀) X)
    (hp₀E : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    (hp₀S : IsRepresentableWith (HoldsViaSome @Surjective) p₀)
    (T : Set (dmFiniteTypeProperStacks.points X))
    (_hTclosed : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology X) T)
    (S₀ : TopologicalSpace.Closeds U₀)
    (hS₀ : (S₀ : Set U₀) = StackPoints.ofScheme p₀ ⁻¹' T) :
    let J₀ : U₀.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal S₀
    ∃ J : ∀ (S : Scheme.{u}), X.toSchPseudofunctor.obj ⟨op S⟩ → S.IdealSheafData,
      (∀ {S : Scheme.{u}} {x x' : X.toSchPseudofunctor.obj ⟨op S⟩},
        (x ≅ x') → J S x = J S x') ∧
      (∀ {S' S : Scheme.{u}} (q : S' ⟶ S) (x : X.toSchPseudofunctor.obj ⟨op S⟩),
        J S' ((X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) = (J S x).comap q) ∧
      (∀ {S : Scheme.{u}} (h : S ⟶ U₀),
        J S ((p₀.app ⟨op S⟩).toFunctor.obj ⟨⟨h⟩⟩) = J₀.comap h) ∧
      (∀ a : StackFieldPoint X.toSchPseudofunctor,
        J a.S a.x = ⊥ ↔
          (show dmFiniteTypeProperStacks.points X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ T) := by
  classical
  let J₀ : U₀.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal S₀
  let f₀ : U₀ → StackPoints X := StackPoints.ofScheme p₀
  have comap_vanishingIdeal_of_etale : ∀ {U₁ U₂ : Scheme.{u}} (f : U₁ ⟶ U₂) [Etale f]
      (S : TopologicalSpace.Closeds U₂),
      (Scheme.IdealSheafData.vanishingIdeal S).comap f =
        Scheme.IdealSheafData.vanishingIdeal (S.preimage f.continuous) := by
    intro U₁ U₂ f _ S
    let I := Scheme.IdealSheafData.vanishingIdeal S
    have hred_pb : IsReduced (Limits.pullback f I.subschemeι) := by
      have : Smooth (Limits.pullback.snd f I.subschemeι) :=
        MorphismProperty.of_isPullback (IsPullback.of_hasPullback f I.subschemeι)
          (inferInstance : Smooth f)
      exact (Limits.pullback.snd f I.subschemeι).isReduced_of_smooth
    have hred : IsReduced (I.comap f).subscheme :=
      isReduced_of_isOpenImmersion (I.comapIso f).hom
    have hrad : (I.comap f).radical = I.comap f :=
      (Scheme.IdealSheafData.isReduced_subscheme_iff_radical_eq _).mp hred
    rw [← hrad, ← Scheme.IdealSheafData.vanishingIdeal_support,
      Scheme.IdealSheafData.support_comap]
    congr 1
  have exists_etale_surj_rep : ∀ {S : Scheme.{u}}
      (t : StackInGroupoids.Hom (schemeStack S) X),
      ∃ (R : SpaceRep p₀ t) (π : EtalePresentation R.space),
        Etale (yoneda.preimage (π.a ≫ R.toBase)) ∧
          Surjective (yoneda.preimage (π.a ≫ R.toBase)) := by
    intro S t
    obtain ⟨R₁, π₁, hπ₁⟩ := hp₀E.2.2 S t
    obtain ⟨R₂, π₂, hπ₂⟩ := hp₀S.2.2 S t
    have hRS : HoldsViaSome @Surjective R₁.toBase :=
      (representation_invariance (P := HoldsViaSome @Surjective) (Or.inr (Or.inl rfl)) R₂ R₁).mp
        ⟨π₂, hπ₂⟩
    exact ⟨R₁, π₁, hπ₁,
      (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl))
        R₁.isAlgebraicSpace R₁.toBase).mp hRS π₁⟩
  have hpullIso : ∀ {S₁ S₂ S₃ : Scheme.{u}} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃)
      (x : X.toSchPseudofunctor.obj (.mk (op S₃))),
      (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        ((X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ≅
      (X.toSchPseudofunctor.map (f ≫ g).op.toLoc).toFunctor.obj x := fun f g x =>
    (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp g.op.toLoc f.op.toLoc)).symm.app x
  have hschemeNat : ∀ {U S : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack U) X)
      (v : S ⟶ U),
      (X.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
        ((p.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) ≅
      (p.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨v⟩⟩) := by
    intro U S p v
    refine (Cat.Hom.toNatIso (p.naturality v.op.toLoc)).symm.app
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩) ≪≫
      (p.app (.mk (op S))).toFunctor.mapIso
        (eqToIso (congrArg (fun m : S ⟶ U => (show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨m⟩⟩))
          (Category.comp_id v)))
  have hschemeNat_comp : ∀ {U S₁ S₂ : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack U) X)
      (f : S₁ ⟶ S₂) (v : S₂ ⟶ U),
      (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        ((p.app (.mk (op S₂))).toFunctor.obj ⟨⟨v⟩⟩) ≅
      (p.app (.mk (op S₁))).toFunctor.obj ⟨⟨f ≫ v⟩⟩ := fun p f v =>
    (Cat.Hom.toNatIso (p.naturality f.op.toLoc)).symm.app ⟨⟨v⟩⟩
  have hpointEq_of_iso : ∀ {Q : Scheme.{u}} (h₁ h₂ : Q ⟶ U₀),
      Nonempty ((p₀.app ⟨op Q⟩).toFunctor.obj ⟨⟨h₁⟩⟩ ≅ (p₀.app ⟨op Q⟩).toFunctor.obj ⟨⟨h₂⟩⟩) →
      ∀ q : Q, f₀ (h₁ q) = f₀ (h₂ q) := by
    intro Q h₁ h₂ ⟨e⟩ q
    let L : Scheme.{u} := Spec (Q.residueField q)
    have hL : IsSpecOfField L := ⟨Q.residueField q, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let k : L ⟶ Q := Q.fromSpecResidueField q
    have hres : ∀ (u : Q ⟶ U₀),
        ∃ (u' : U₀) (ku : L ⟶ Spec (U₀.residueField u')),
          ku ≫ U₀.fromSpecResidueField u' = k ≫ u := by
      intro u
      have h := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField
        (Q.residueField q) U₀ (k ≫ u)
      exact ⟨_, Spec.map _, h⟩
    obtain ⟨u₁, ku₁, hku₁⟩ := hres h₁
    obtain ⟨u₂, ku₂, hku₂⟩ := hres h₂
    have hkq : k (default : Spec (Q.residueField q)) = q :=
      Scheme.fromSpecResidueField_apply q default
    have hu₁ : u₁ = h₁ q := by
      have h1 := congrArg (fun φ : L ⟶ U₀ => φ (default : Spec (Q.residueField q))) hku₁
      simpa [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hkq] using h1
    have hu₂ : u₂ = h₂ q := by
      have h1 := congrArg (fun φ : L ⟶ U₀ => φ (default : Spec (Q.residueField q))) hku₂
      simpa [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hkq] using h1
    subst hu₁; subst hu₂
    refine Quot.sound ⟨L, hL, ku₁, ku₂, ⟨?_⟩⟩
    refine hpullIso ku₁ (U₀.fromSpecResidueField (h₁ q)) _ ≪≫
      eqToIso (by rw [hku₁]) ≪≫
      hschemeNat p₀ (k ≫ h₁) ≪≫
      (hschemeNat_comp p₀ k h₁).symm ≪≫
      (X.toSchPseudofunctor.map k.op.toLoc).toFunctor.mapIso e ≪≫
      hschemeNat_comp p₀ k h₂ ≪≫
      (hschemeNat p₀ (k ≫ h₂)).symm ≪≫
      eqToIso (by rw [hku₂]) ≪≫
      (hpullIso ku₂ (U₀.fromSpecResidueField (h₂ q)) _).symm
  -- Key compatibility of `J₀.comap` for any two maps `h₁, h₂ : Q ⟶ U₀` with `p₀(h₁) ≅ p₀(h₂)`.
  have hcompat_J₀ : ∀ {Q : Scheme.{u}} (h₁ h₂ : Q ⟶ U₀),
      Nonempty ((p₀.app ⟨op Q⟩).toFunctor.obj ⟨⟨h₁⟩⟩ ≅ (p₀.app ⟨op Q⟩).toFunctor.obj ⟨⟨h₂⟩⟩) →
      J₀.comap h₁ = J₀.comap h₂ := by
    obtain ⟨R₀, π₀, hs₂E, hs₂S⟩ := exists_etale_surj_rep p₀
    let s₁ : π₀.U ⟶ U₀ := yoneda.preimage (π₀.a ≫ R₀.toSource)
    let s₂ : π₀.U ⟶ U₀ := yoneda.preimage (π₀.a ≫ R₀.toBase)
    have hs₁_map : yoneda.map s₁ = π₀.a ≫ R₀.toSource := yoneda.map_preimage _
    have hs₂_map : yoneda.map s₂ = π₀.a ≫ R₀.toBase := yoneda.map_preimage _
    have hs_eq : J₀.comap s₁ = J₀.comap s₂ := by
      obtain ⟨⟨Rspace, Ralg, Requiv, RisEquiv, Rnat⟩, hspace, hswap⟩ :=
        atlas_pair_common_smooth_refinement_chart_projection_swapped_representation p₀ p₀ R₀
      cases hspace
      let R₀' : SpaceRep p₀ p₀ := ⟨R₀.space, Ralg, Requiv, RisEquiv, Rnat⟩
      obtain ⟨e, he⟩ := space_representation_iso_over_base R₀' R₀
      have hswap_base : R₀'.toBase = R₀.toSource := by
        ext b x
        exact (hswap b x).symm
      have he_src : e.hom ≫ R₀.toBase = R₀.toSource := he.trans hswap_base
      let τ : yoneda.obj π₀.U ⟶ R₀.space := π₀.a ≫ e.hom
      have hτ : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas τ := π₀.isEtaleAtlas.comp_iso e
      let hr := π₀.isEtaleAtlas.relativelyRepresentable
      let V₀ : Scheme.{u} := hr.pullback τ
      let q₁ : V₀ ⟶ π₀.U := hr.fst' τ
      let q₂ : V₀ ⟶ π₀.U := hr.snd τ
      have : Etale q₂ := π₀.isEtaleAtlas.etale_snd τ
      have : Surjective q₂ := π₀.isEtaleAtlas.surjective_snd τ
      have : Etale q₁ := hτ.etale.2 π₀.a (yoneda.map q₂) q₁ (hr.isPullback' τ).flip
      have : Etale s₂ := hs₂E
      have hv₁_eq : q₂ ≫ s₁ = q₁ ≫ s₂ := by
        apply yoneda.map_injective
        rw [Functor.map_comp, Functor.map_comp, hs₁_map, hs₂_map, ← he_src]
        calc yoneda.map q₂ ≫ π₀.a ≫ e.hom ≫ R₀.toBase
            = (yoneda.map q₂ ≫ τ) ≫ R₀.toBase := by simp [τ, Category.assoc]
          _ = (yoneda.map q₁ ≫ π₀.a) ≫ R₀.toBase := by rw [(hr.isPullback' τ).w]
          _ = yoneda.map q₁ ≫ π₀.a ≫ R₀.toBase := by rw [Category.assoc]
      have : Etale (q₂ ≫ s₁) := by rw [hv₁_eq]; infer_instance
      have : Etale (q₂ ≫ s₂) := inferInstance
      have hs_iso : Nonempty ((p₀.app ⟨op π₀.U⟩).toFunctor.obj ⟨⟨s₁⟩⟩ ≅
          (p₀.app ⟨op π₀.U⟩).toFunctor.obj ⟨⟨s₂⟩⟩) := by
        let r : R₀.space.obj (op π₀.U) := π₀.a.app (op π₀.U) (𝟙 π₀.U)
        let c := (R₀.equiv (op π₀.U)).obj ⟨⟨r⟩⟩
        have h1 : pt (yoneda.obj U₀) c.fst = s₁ := by
          change (π₀.a ≫ R₀.toSource).app (op π₀.U) (𝟙 π₀.U) = s₁
          rw [← hs₁_map]; exact Category.id_comp s₁
        have h2 : pt (yoneda.obj U₀) c.snd = s₂ := by
          change (π₀.a ≫ R₀.toBase).app (op π₀.U) (𝟙 π₀.U) = s₂
          rw [← hs₂_map]; exact Category.id_comp s₂
        refine ⟨(p₀.app ⟨op π₀.U⟩).toFunctor.mapIso
            (eqToIso (pt_injective (P := yoneda.obj U₀) h1.symm)) ≪≫
          c.iso ≪≫
          (p₀.app ⟨op π₀.U⟩).toFunctor.mapIso
            (eqToIso (pt_injective (P := yoneda.obj U₀) h2))⟩
      have hv_pts : ∀ x : V₀, f₀ ((q₂ ≫ s₁) x) = f₀ ((q₂ ≫ s₂) x) := fun x => by
        simpa [Scheme.Hom.comp_apply] using hpointEq_of_iso s₁ s₂ hs_iso (q₂ x)
      have hv_eq : J₀.comap (q₂ ≫ s₁) = J₀.comap (q₂ ≫ s₂) := by
        rw [comap_vanishingIdeal_of_etale (q₂ ≫ s₁) S₀,
          comap_vanishingIdeal_of_etale (q₂ ≫ s₂) S₀]
        congr 1
        ext x
        change (q₂ ≫ s₁) x ∈ (S₀ : Set U₀) ↔ (q₂ ≫ s₂) x ∈ (S₀ : Set U₀)
        rw [hS₀]
        change f₀ ((q₂ ≫ s₁) x) ∈ T ↔ f₀ ((q₂ ≫ s₂) x) ∈ T
        rw [hv_pts x]
      rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp] at hv_eq
      have hcov : ∀ t : π₀.U, ∃ (_ : PUnit.{1}) (x : V₀), q₂ x = t :=
        fun t => ⟨PUnit.unit, (inferInstance : Surjective q₂).surj t⟩
      exact le_antisymm
        (HodgeAtoms.FppfClosedSchemeDescent.ideal_order_reflection (fun _ : PUnit.{1} => q₂) hcov
          (J₀.comap s₁) (J₀.comap s₂) fun _ => hv_eq.le)
        (HodgeAtoms.FppfClosedSchemeDescent.ideal_order_reflection (fun _ : PUnit.{1} => q₂) hcov
          (J₀.comap s₂) (J₀.comap s₁) fun _ => hv_eq.symm.le)
    intro Q h₁ h₂ ⟨e⟩
    let c : Limits.CategoricalPullback (p₀.app ⟨op Q⟩).toFunctor (p₀.app ⟨op Q⟩).toFunctor :=
      ⟨⟨⟨h₁⟩⟩, ⟨⟨h₂⟩⟩, e⟩
    have : (R₀.equiv (op Q)).IsEquivalence := R₀.isEquivalence (op Q)
    let rObj := (R₀.equiv (op Q)).asEquivalence.inverse.obj c
    let r : R₀.space.obj (op Q) := pt R₀.space rObj
    let rc := (R₀.equiv (op Q)).asEquivalence.counitIso.app c
    have hr_fst : R₀.toSource.app (op Q) r = h₁ := hom_eq (yoneda.obj U₀) rc.hom.fst
    have hr_snd : R₀.toBase.app (op Q) r = h₂ := hom_eq (yoneda.obj U₀) rc.hom.snd
    let hr := π₀.isEtaleAtlas.relativelyRepresentable
    let τ : yoneda.obj Q ⟶ R₀.space := yonedaEquiv.symm r
    let Q' : Scheme.{u} := hr.pullback τ
    let k : Q' ⟶ π₀.U := hr.fst' τ
    let eQ : Q' ⟶ Q := hr.snd τ
    have : Etale eQ := π₀.isEtaleAtlas.etale_snd τ
    have : Surjective eQ := π₀.isEtaleAtlas.surjective_snd τ
    have hk₁ : k ≫ s₁ = eQ ≫ h₁ := by
      apply yoneda.map_injective
      calc yoneda.map (k ≫ s₁) = (yoneda.map k ≫ π₀.a) ≫ R₀.toSource := by
            rw [Functor.map_comp, hs₁_map, Category.assoc]
        _ = (yoneda.map eQ ≫ τ) ≫ R₀.toSource := by rw [(hr.isPullback' τ).w]
        _ = yoneda.map eQ ≫ (τ ≫ R₀.toSource) := by rw [Category.assoc]
        _ = yoneda.map eQ ≫ yoneda.map h₁ := by
            congr 1; apply yonedaEquiv.injective
            simpa [τ, yonedaEquiv_comp, yonedaEquiv] using hr_fst
        _ = yoneda.map (eQ ≫ h₁) := (Functor.map_comp _ _ _).symm
    have hk₂ : k ≫ s₂ = eQ ≫ h₂ := by
      apply yoneda.map_injective
      calc yoneda.map (k ≫ s₂) = (yoneda.map k ≫ π₀.a) ≫ R₀.toBase := by
            rw [Functor.map_comp, hs₂_map, Category.assoc]
        _ = (yoneda.map eQ ≫ τ) ≫ R₀.toBase := by rw [(hr.isPullback' τ).w]
        _ = yoneda.map eQ ≫ (τ ≫ R₀.toBase) := by rw [Category.assoc]
        _ = yoneda.map eQ ≫ yoneda.map h₂ := by
            congr 1; apply yonedaEquiv.injective
            simpa [τ, yonedaEquiv_comp, yonedaEquiv] using hr_snd
        _ = yoneda.map (eQ ≫ h₂) := (Functor.map_comp _ _ _).symm
    have hpull : (J₀.comap h₁).comap eQ = (J₀.comap h₂).comap eQ := by
      rw [← Scheme.IdealSheafData.comap_comp, ← hk₁, Scheme.IdealSheafData.comap_comp, hs_eq,
        ← Scheme.IdealSheafData.comap_comp, hk₂, Scheme.IdealSheafData.comap_comp]
    have hcov : ∀ t : Q, ∃ (_ : PUnit.{1}) (x : Q'), eQ x = t :=
      fun t => ⟨PUnit.unit, (inferInstance : Surjective eQ).surj t⟩
    exact le_antisymm
      (HodgeAtoms.FppfClosedSchemeDescent.ideal_order_reflection (fun _ : PUnit.{1} => eQ) hcov
        (J₀.comap h₁) (J₀.comap h₂) fun _ => hpull.le)
      (HodgeAtoms.FppfClosedSchemeDescent.ideal_order_reflection (fun _ : PUnit.{1} => eQ) hcov
        (J₀.comap h₂) (J₀.comap h₁) fun _ => hpull.symm.le)
  have exists_atlas_pullback : ∀ (S : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op S⟩),
      ∃ (V : Scheme.{u}) (g : V ⟶ S) (h : V ⟶ U₀),
        Etale g ∧ Surjective g ∧
        Nonempty ((p₀.app ⟨op V⟩).toFunctor.obj ⟨⟨h⟩⟩ ≅
          (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) := by
    intro S x
    let t : StackInGroupoids.Hom (schemeStack S) X := pointTrans X.toSchPseudofunctor S x
    obtain ⟨R, π, hgE, hgS⟩ := exists_etale_surj_rep t
    let g : π.U ⟶ S := yoneda.preimage (π.a ≫ R.toBase)
    let h : π.U ⟶ U₀ := yoneda.preimage (π.a ≫ R.toSource)
    have hg_map : yoneda.map g = π.a ≫ R.toBase := yoneda.map_preimage _
    have hh_map : yoneda.map h = π.a ≫ R.toSource := yoneda.map_preimage _
    let r : R.space.obj (op π.U) := π.a.app (op π.U) (𝟙 π.U)
    let c := (R.equiv (op π.U)).obj ⟨⟨r⟩⟩
    have h1 : pt (yoneda.obj U₀) c.fst = h := by
      change (π.a ≫ R.toSource).app (op π.U) (𝟙 π.U) = h
      rw [← hh_map]; exact Category.id_comp h
    have h2 : pt (yoneda.obj S) c.snd = g := by
      change (π.a ≫ R.toBase).app (op π.U) (𝟙 π.U) = g
      rw [← hg_map]; exact Category.id_comp g
    refine ⟨π.U, g, h, hgE, hgS, ⟨?_⟩⟩
    exact (p₀.app ⟨op π.U⟩).toFunctor.mapIso
        (eqToIso (pt_injective (P := yoneda.obj U₀) h1.symm)) ≪≫
      c.iso ≪≫
      eqToIso (congrArg
        (fun k : π.U ⟶ S => (X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj x) h2)
  have exists_descended_ideal : ∀ (S : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op S⟩),
      ∃ J : S.IdealSheafData,
        ∀ (Q : Scheme.{u}) (q : Q ⟶ S) (h : Q ⟶ U₀),
          Nonempty ((p₀.app ⟨op Q⟩).toFunctor.obj ⟨⟨h⟩⟩ ≅
            (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) →
          J.comap q = J₀.comap h := by
    intro S x
    obtain ⟨V, g, h, hgE, hgS, ⟨e_gh⟩⟩ := exists_atlas_pullback S x
    have hcov : ∀ s : S, ∃ (_ : PUnit.{1}) (u : V), g u = s :=
      fun s => ⟨PUnit.unit, hgS.surj s⟩
    have hcompat : ∀ (_ _ : PUnit.{1}),
        (J₀.comap h).comap (Limits.pullback.fst g g) =
          (J₀.comap h).comap (Limits.pullback.snd g g) := by
      intro _ _
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
      apply hcompat_J₀
      refine ⟨(hschemeNat_comp p₀ (Limits.pullback.fst g g) h).symm ≪≫
        (X.toSchPseudofunctor.map (Limits.pullback.fst g g).op.toLoc).toFunctor.mapIso e_gh ≪≫
        hpullIso (Limits.pullback.fst g g) g x ≪≫
        eqToIso (by rw [Limits.pullback.condition]) ≪≫
        (hpullIso (Limits.pullback.snd g g) g x).symm ≪≫
        (X.toSchPseudofunctor.map (Limits.pullback.snd g g).op.toLoc).toFunctor.mapIso e_gh.symm ≪≫
        hschemeNat_comp p₀ (Limits.pullback.snd g g) h⟩
    obtain ⟨J, hJ, _⟩ := HodgeAtoms.FppfClosedSchemeDescent.fppf_closed_scheme_descent.{u, 0, 0}
      (fun _ : PUnit.{1} => g) hcov (fun _ => J₀.comap h) hcompat
    refine ⟨J, ?_⟩
    intro Q q h' ⟨e'⟩
    let P_gq : Scheme.{u} := Limits.pullback g q
    let k : P_gq ⟶ V := Limits.pullback.fst g q
    let eQ : P_gq ⟶ Q := Limits.pullback.snd g q
    have : Etale eQ := inferInstance
    have : Surjective eQ := inferInstance
    have hpull : (J.comap q).comap eQ = (J₀.comap h').comap eQ := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Limits.pullback.condition,
        Scheme.IdealSheafData.comap_comp, hJ PUnit.unit,
        ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
      apply hcompat_J₀
      refine ⟨(hschemeNat_comp p₀ k h).symm ≪≫
        (X.toSchPseudofunctor.map k.op.toLoc).toFunctor.mapIso e_gh ≪≫
        hpullIso k g x ≪≫
        eqToIso (by rw [Limits.pullback.condition]) ≪≫
        (hpullIso eQ q x).symm ≪≫
        (X.toSchPseudofunctor.map eQ.op.toLoc).toFunctor.mapIso e'.symm ≪≫
        hschemeNat_comp p₀ eQ h'⟩
    have hcovQ : ∀ s : Q, ∃ (_ : PUnit.{1}) (u : P_gq), eQ u = s :=
      fun s => ⟨PUnit.unit, (inferInstance : Surjective eQ).surj s⟩
    exact le_antisymm
      (HodgeAtoms.FppfClosedSchemeDescent.ideal_order_reflection (fun _ : PUnit.{1} => eQ) hcovQ
        (J.comap q) (J₀.comap h') fun _ => hpull.le)
      (HodgeAtoms.FppfClosedSchemeDescent.ideal_order_reflection (fun _ : PUnit.{1} => eQ) hcovQ
        (J₀.comap h') (J.comap q) fun _ => hpull.symm.le)
  let J_of : ∀ (S : Scheme.{u}), X.toSchPseudofunctor.obj ⟨op S⟩ → S.IdealSheafData :=
    fun S x => (exists_descended_ideal S x).choose
  have hJ_of : ∀ (S : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op S⟩)
      (Q : Scheme.{u}) (q : Q ⟶ S) (h : Q ⟶ U₀),
      Nonempty ((p₀.app ⟨op Q⟩).toFunctor.obj ⟨⟨h⟩⟩ ≅
        (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) →
      (J_of S x).comap q = J₀.comap h :=
    fun S x => (exists_descended_ideal S x).choose_spec
  refine ⟨J_of, ?_, ?_, ?_, ?_⟩
  · intro S x x' e
    obtain ⟨V, g, h, hgE, hgS, ⟨e_gh⟩⟩ := exists_atlas_pullback S x
    have h1 : (J_of S x).comap g = J₀.comap h := hJ_of S x V g h ⟨e_gh⟩
    have h2 : (J_of S x').comap g = J₀.comap h :=
      hJ_of S x' V g h ⟨e_gh ≪≫ (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso e⟩
    have hcov : ∀ s : S, ∃ (_ : PUnit.{1}) (v : V), g v = s := fun s => ⟨PUnit.unit, hgS.surj s⟩
    exact le_antisymm
      (HodgeAtoms.FppfClosedSchemeDescent.ideal_order_reflection (fun _ : PUnit.{1} => g) hcov
        (J_of S x) (J_of S x') fun _ => (h1.trans h2.symm).le)
      (HodgeAtoms.FppfClosedSchemeDescent.ideal_order_reflection (fun _ : PUnit.{1} => g) hcov
        (J_of S x') (J_of S x) fun _ => (h2.trans h1.symm).le)
  · intro S' S q x
    obtain ⟨V, g, h, hgE, hgS, ⟨e_gh⟩⟩ := exists_atlas_pullback S'
      ((X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)
    have h1 : (J_of S' ((X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)).comap g =
        J₀.comap h := hJ_of S' _ V g h ⟨e_gh⟩
    have h2 : ((J_of S x).comap q).comap g = J₀.comap h := by
      rw [← Scheme.IdealSheafData.comap_comp]
      exact hJ_of S x V (g ≫ q) h ⟨e_gh ≪≫ hpullIso g q x⟩
    have hcov : ∀ s : S', ∃ (_ : PUnit.{1}) (v : V), g v = s := fun s => ⟨PUnit.unit, hgS.surj s⟩
    exact le_antisymm
      (HodgeAtoms.FppfClosedSchemeDescent.ideal_order_reflection (fun _ : PUnit.{1} => g) hcov
        _ _ fun _ => (h1.trans h2.symm).le)
      (HodgeAtoms.FppfClosedSchemeDescent.ideal_order_reflection (fun _ : PUnit.{1} => g) hcov
        _ _ fun _ => (h2.trans h1.symm).le)
  · intro S h
    have h1 := hJ_of S ((p₀.app ⟨op S⟩).toFunctor.obj ⟨⟨h⟩⟩) S (𝟙 S) h
      ⟨((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨op S⟩)).app _).symm⟩
    simpa only [Scheme.IdealSheafData.comap_id] using h1
  · intro a
    obtain ⟨V, g, h, hgE, hgS, ⟨e_gh⟩⟩ := exists_atlas_pullback a.S a.x
    have hJ_pull : (J_of a.S a.x).comap g = J₀.comap h := hJ_of a.S a.x V g h ⟨e_gh⟩
    obtain ⟨K, hK, ⟨eK⟩⟩ := a.isSpecOfField
    let _ := hK.toField
    let eK : a.S ≅ Spec (CommRingCat.of K) := eK
    have hS_sub : Subsingleton a.S := ⟨fun s₁ s₂ => by
      rw [← Scheme.hom_inv_apply eK s₁, ← Scheme.hom_inv_apply eK s₂,
        Subsingleton.elim (eK.hom s₁) (eK.hom s₂)]⟩
    let s₀ : a.S := eK.inv default
    obtain ⟨w₀, _⟩ := hgS.surj s₀
    have hpt_eq : f₀ (h w₀) =
        (show dmFiniteTypeProperStacks.points X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) := by
      let L : Scheme.{u} := Spec (V.residueField w₀)
      have hL : IsSpecOfField L := ⟨V.residueField w₀, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let k : L ⟶ V := V.fromSpecResidueField w₀
      have hkw₀ : k (default : Spec (V.residueField w₀)) = w₀ :=
        Scheme.fromSpecResidueField_apply w₀ default
      have hres := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField
        (V.residueField w₀) U₀ (k ≫ h)
      obtain ⟨u', ku, hku⟩ : ∃ (u' : U₀) (ku : L ⟶ Spec (U₀.residueField u')),
          ku ≫ U₀.fromSpecResidueField u' = k ≫ h := ⟨_, Spec.map _, hres⟩
      have hu' : u' = h w₀ := by
        have h1 := congrArg (fun φ : L ⟶ U₀ => φ (default : Spec (V.residueField w₀))) hku
        simpa [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hkw₀] using h1
      subst hu'
      refine Quot.sound ⟨L, hL, ku, k ≫ g, ⟨?_⟩⟩
      exact hpullIso ku (U₀.fromSpecResidueField (h w₀)) _ ≪≫
        eqToIso (by rw [hku]) ≪≫
        hschemeNat p₀ (k ≫ h) ≪≫
        (hschemeNat_comp p₀ k h).symm ≪≫
        (X.toSchPseudofunctor.map k.op.toLoc).toFunctor.mapIso e_gh ≪≫
        hpullIso k g a.x
    have : IsReduced a.S := isReduced_of_isOpenImmersion eK.hom
    have hfield_bot_iff (I : a.S.IdealSheafData) :
        I = ⊥ ↔ (I.support : Set a.S).Nonempty := by
      rw [← Scheme.IdealSheafData.support_eq_top_iff]
      constructor
      · intro hI
        rw [hI]
        exact ⟨s₀, trivial⟩
      · rintro ⟨s, hs⟩
        ext t
        change t ∈ (I.support : Set a.S) ↔ True
        rw [Subsingleton.elim t s]
        exact iff_true_intro hs
    rw [hfield_bot_iff, ← hpt_eq]
    have hsupp_eq : g ⁻¹' ((J_of a.S a.x).support : Set a.S) = h ⁻¹' (S₀ : Set U₀) := by
      have h1 := congrArg (fun C : TopologicalSpace.Closeds V => (C : Set V))
        (congrArg Scheme.IdealSheafData.support hJ_pull)
      simpa only [J₀, Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
        Scheme.IdealSheafData.coe_support_vanishingIdeal] using h1
    constructor
    · rintro ⟨s, hs⟩
      have hgw : g w₀ ∈ ((J_of a.S a.x).support : Set a.S) := by
        rwa [Subsingleton.elim (g w₀) s]
      have hw : w₀ ∈ h ⁻¹' (S₀ : Set U₀) := by
        rw [← hsupp_eq]
        exact hgw
      change h w₀ ∈ (S₀ : Set U₀) at hw
      rw [hS₀] at hw
      exact hw
    · intro hTmem
      have hw : w₀ ∈ g ⁻¹' ((J_of a.S a.x).support : Set a.S) := by
        rw [hsupp_eq]
        change h w₀ ∈ (S₀ : Set U₀)
        rw [hS₀]
        exact hTmem
      exact ⟨g w₀, hw⟩

end HodgeAtoms.Stack

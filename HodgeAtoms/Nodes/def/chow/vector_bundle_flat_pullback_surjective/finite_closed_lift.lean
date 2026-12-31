module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_representable_comp
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A closed immersion of schemes induces a representable finite morphism of stacks. -/
@[blueprint "finite_scheme_stack_closed_immersion"]
theorem finite_scheme_stack_closed_immersion {D T : Scheme.{u}} (iD : D ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion iD] :
    IsRepresentableWith (fun _ _ q => MorphismProperty.presheaf @IsFinite q)
      (schemeStackMap iD) := by
  classical
  refine ⟨(schemeStack D).isGroupoid, (schemeStack T).isGroupoid, fun T0 t0 => ?_⟩
  let f0 : T0 ⟶ T := ((t0.app ⟨op T0⟩).toFunctor.obj ⟨⟨𝟙 T0⟩⟩).down.as
  let PB := Limits.pullback iD f0
  have : AlgebraicGeometry.IsClosedImmersion (Limits.pullback.snd iD f0) := inferInstance
  have : IsFinite (Limits.pullback.snd iD f0) := inferInstance
  have ht0_eq : ∀ (b : Scheme.{u}ᵒᵖ) (v : b.unop ⟶ T0),
      ((t0.app ⟨b⟩).toFunctor.obj ⟨⟨v⟩⟩).down.as = v ≫ f0 := fun b v => by
    have hn := Discrete.eq_of_hom ((Cat.Hom.toNatIso (t0.naturality v.op.toLoc)).hom.app ⟨⟨𝟙 T0⟩⟩)
    have h1 : ((t0.app ⟨b⟩).toFunctor.obj ⟨⟨v ≫ 𝟙 T0⟩⟩).down.as = v ≫ f0 := hn
    simpa [Category.comp_id] using h1
  have hthinPB : ∀ (b : Scheme.{u}ᵒᵖ)
      (x y : Limits.CategoricalPullback ((schemeStackMap iD).app ⟨b⟩).toFunctor (t0.app ⟨b⟩).toFunctor)
      (k l : x ⟶ y), k = l := fun b _ _ k l =>
    Limits.CategoricalPullback.hom_ext (hom_schemeFibre_eq k.fst l.fst)
      (hom_schemeFibre_eq k.snd l.snd)
  let Fpb (b : Scheme.{u}ᵒᵖ) :
      (schemeStack PB).toSchPseudofunctor.obj ⟨b⟩ ⥤
        Limits.CategoricalPullback ((schemeStackMap iD).app ⟨b⟩).toFunctor (t0.app ⟨b⟩).toFunctor :=
    { obj := fun g =>
        { fst := ⟨⟨g.down.as ≫ Limits.pullback.fst iD f0⟩⟩
          snd := ⟨⟨g.down.as ≫ Limits.pullback.snd iD f0⟩⟩
          iso := eqToIso (ULift.ext (Discrete.ext (by
            show (g.down.as ≫ Limits.pullback.fst iD f0) ≫ iD =
              ((t0.app ⟨b⟩).toFunctor.obj ⟨⟨g.down.as ≫ Limits.pullback.snd iD f0⟩⟩).down.as
            rw [ht0_eq, Category.assoc, Category.assoc, Limits.pullback.condition]))) }
      map := fun {g₁ g₂} α => by
        have hg : g₁ = g₂ := ULift.ext (Discrete.ext (Discrete.eq_of_hom α))
        subst hg; exact 𝟙 _
      map_id := fun _ => hthinPB b _ _ _ _
      map_comp := fun _ _ => hthinPB b _ _ _ _ }
  let Gpb (b : Scheme.{u}ᵒᵖ) :
      Limits.CategoricalPullback ((schemeStackMap iD).app ⟨b⟩).toFunctor (t0.app ⟨b⟩).toFunctor ⥤
        (schemeStack PB).toSchPseudofunctor.obj ⟨b⟩ :=
    { obj := fun x => ⟨⟨Limits.pullback.lift x.fst.down.as x.snd.down.as (by
          have h1 := Discrete.eq_of_hom x.iso.hom
          change x.fst.down.as ≫ iD = ((t0.app ⟨b⟩).toFunctor.obj x.snd).down.as at h1
          have hx : x.snd = ⟨⟨x.snd.down.as⟩⟩ := rfl
          rw [hx, ht0_eq] at h1
          exact h1)⟩⟩
      map := fun {x₁ x₂} α => by
        have h1 : x₁.fst = x₂.fst := ULift.ext (Discrete.ext (Discrete.eq_of_hom α.fst))
        have h2 : x₁.snd = x₂.snd := ULift.ext (Discrete.ext (Discrete.eq_of_hom α.snd))
        exact eqToHom (ULift.ext (Discrete.ext (by
          apply Limits.pullback.hom_ext <;> simp [h1, h2])))
      map_id := fun _ => hom_schemeFibre_eq _ _
      map_comp := fun _ _ => hom_schemeFibre_eq _ _ }
  have hFpb_eq : ∀ b : Scheme.{u}ᵒᵖ, (Fpb b).IsEquivalence := fun b =>
    (CategoryTheory.Equivalence.mk (Fpb b) (Gpb b)
      (NatIso.ofComponents (fun g => eqToIso (ULift.ext (Discrete.ext (by
        apply Limits.pullback.hom_ext
        · exact (Limits.pullback.lift_fst _ _ _).symm
        · exact (Limits.pullback.lift_snd _ _ _).symm))))
        (fun _ => hom_schemeFibre_eq _ _))
      (NatIso.ofComponents (fun x => Limits.CategoricalPullback.mkIso
        (eqToIso (ULift.ext (Discrete.ext (Limits.pullback.lift_fst _ _ _))))
        (eqToIso (ULift.ext (Discrete.ext (Limits.pullback.lift_snd _ _ _))))
        (hom_schemeFibre_eq _ _))
        (fun _ => hthinPB b _ _ _ _))).isEquivalence_functor
  let Rpb : SpaceRep (schemeStackMap iD) t0 :=
    { space := yoneda.obj PB
      isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj PB
      equiv := Fpb
      isEquivalence := hFpb_eq
      naturality := fun {b b'} u =>
        NatIso.ofComponents (fun g => Limits.CategoricalPullback.mkIso
          (eqToIso (ULift.ext (Discrete.ext (Category.assoc u.unop g.down.as _))))
          (eqToIso (ULift.ext (Discrete.ext (Category.assoc u.unop g.down.as _))))
          (hom_schemeFibre_eq _ _))
          (fun _ => hthinPB b' _ _ _ _) }
  refine ⟨Rpb, (IntegralSubstack.finite_presheaf_iff Rpb.toBase).mpr ⟨PB, Iso.refl _, ?_⟩⟩
  have hbase : Rpb.toBase = yoneda.map (Limits.pullback.snd iD f0) := by
    ext b g; rfl
  change IsFinite (yoneda.preimage (𝟙 (yoneda.obj PB) ≫ Rpb.toBase))
  rw [Category.id_comp, hbase, yoneda.preimage_map]
  infer_instance

/-- A finite map from a scheme stays finite after restricting the source to
a closed subscheme and factoring through a closed substack of the target. -/
@[blueprint "finite_closed_lift"]
theorem finite_closed_lift
    {K : Type u} [Field K] {V : StackOver (Spec (CommRingCat.of K))}
    (W : ClosedSubstack V.X)
    {T : Scheme.{u}} {hT : T ⟶ Spec (CommRingCat.of K)}
    (p'_T : StackOver.Hom ⟨schemeStack T, HodgeAtoms.Stack.ofPresheafHom (yoneda.map hT)⟩ V)
    (hp'_T_fin : IsRepresentableWith
      (fun _ _ q => MorphismProperty.presheaf @IsFinite q) p'_T.left)
    {D : Scheme.{u}} (iD : D ⟶ T) [AlgebraicGeometry.IsClosedImmersion iD]
    (ιD : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (iD ≫ hT))))
      (W.toStackOver V))
    (hιD_incl : ιD.left.vcomp (W.inclusionOver V).left = (schemeStackMap iD).vcomp p'_T.left) :
    IsRepresentableWith
      (fun _ _ q => MorphismProperty.presheaf @IsFinite q) ιD.left := by
  classical
  let qD : StackInGroupoids.Hom (schemeStack D) V.X := (schemeStackMap iD).vcomp p'_T.left
  have hiD_fin := finite_scheme_stack_closed_immersion iD
  have hqD_fin : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (V : Scheme.{u}) (e : yoneda.obj V ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q))) qD :=
    IsRepresentableWith.finite_comp (schemeStackMap iD) p'_T.left
    ⟨hiD_fin.1, hiD_fin.2.1, fun T t =>
      let ⟨R, hr⟩ := hiD_fin.2.2 T t
      ⟨R, (IntegralSubstack.finite_presheaf_iff _).mp hr⟩⟩
    ⟨hp'_T_fin.1, hp'_T_fin.2.1, fun T t =>
      let ⟨R, hr⟩ := hp'_T_fin.2.2 T t
      ⟨R, (IntegralSubstack.finite_presheaf_iff _).mp hr⟩⟩
  refine ⟨(schemeStack D).isGroupoid, W.toStack.isGroupoid, fun T0 t0 => ?_⟩
  let tV : StackInGroupoids.Hom (schemeStack T0) V.X :=
    t0.vcomp (W.inclusionOver V).left
  obtain ⟨R0, hR0fin⟩ := hqD_fin.2.2 T0 tV
  let Φ (b : Scheme.{u}ᵒᵖ) :
      Limits.CategoricalPullback (qD.app ⟨b⟩).toFunctor (tV.app ⟨b⟩).toFunctor ⥤
        Limits.CategoricalPullback (ιD.left.app ⟨b⟩).toFunctor (t0.app ⟨b⟩).toFunctor :=
    { obj := fun x =>
        { fst := x.fst, snd := x.snd
          iso := ObjectProperty.isoMk (W.objects.prop ⟨b⟩)
            (eqToIso (congrArg (fun τ => (τ.app ⟨b⟩).toFunctor.obj x.fst) hιD_incl) ≪≫ x.iso) }
      map := fun α =>
        { fst := α.fst, snd := α.snd
          w := by
            apply (ObjectProperty.ι (W.objects.prop ⟨b⟩)).map_injective
            have hw := α.w
            have h1 : ∀ {F₁ F₂ : (schemeStack D).toSchPseudofunctor.obj ⟨b⟩ ⥤ V.X.toSchPseudofunctor.obj ⟨b⟩}
                (hF : F₁ = F₂) {a₁ a₂} (φ : a₁ ⟶ a₂) {y₁ y₂} (i₁ : F₂.obj a₁ ⟶ y₁) (i₂ : F₂.obj a₂ ⟶ y₂) (ψ : y₁ ⟶ y₂),
                F₂.map φ ≫ i₂ = i₁ ≫ ψ →
                F₁.map φ ≫ (eqToHom (congrArg (fun F => F.obj a₂) hF) ≫ i₂) =
                  (eqToHom (congrArg (fun F => F.obj a₁) hF) ≫ i₁) ≫ ψ := by
              rintro F _ rfl a₁ a₂ φ y₁ y₂ i₁ i₂ ψ h; simpa using h
            exact h1 (congrArg (fun τ => (τ.app ⟨b⟩).toFunctor) hιD_incl) α.fst _ _ _ hw }
      map_id := fun _ => by apply Limits.CategoricalPullback.hom_ext <;> rfl
      map_comp := fun _ _ => by apply Limits.CategoricalPullback.hom_ext <;> rfl }
  let Ψ (b : Scheme.{u}ᵒᵖ) :
      Limits.CategoricalPullback (ιD.left.app ⟨b⟩).toFunctor (t0.app ⟨b⟩).toFunctor ⥤
        Limits.CategoricalPullback (qD.app ⟨b⟩).toFunctor (tV.app ⟨b⟩).toFunctor :=
    { obj := fun y =>
        { fst := y.fst, snd := y.snd
          iso := eqToIso (congrArg (fun τ => (τ.app ⟨b⟩).toFunctor.obj y.fst) hιD_incl.symm) ≪≫
            (ObjectProperty.ι (W.objects.prop ⟨b⟩)).mapIso y.iso }
      map := fun α =>
        { fst := α.fst, snd := α.snd
          w := by
            have hw := congrArg (ObjectProperty.ι (W.objects.prop ⟨b⟩)).map α.w
            have h1 : ∀ {F₁ F₂ : (schemeStack D).toSchPseudofunctor.obj ⟨b⟩ ⥤ V.X.toSchPseudofunctor.obj ⟨b⟩}
                (hF : F₁ = F₂) {a₁ a₂} (φ : a₁ ⟶ a₂) {y₁ y₂} (i₁ : F₁.obj a₁ ⟶ y₁) (i₂ : F₁.obj a₂ ⟶ y₂) (ψ : y₁ ⟶ y₂),
                F₁.map φ ≫ i₂ = i₁ ≫ ψ →
                F₂.map φ ≫ (eqToHom (congrArg (fun F => F.obj a₂) hF.symm) ≫ i₂) =
                  (eqToHom (congrArg (fun F => F.obj a₁) hF.symm) ≫ i₁) ≫ ψ := by
              rintro F _ rfl a₁ a₂ φ y₁ y₂ i₁ i₂ ψ h; simpa using h
            exact h1 (congrArg (fun τ => (τ.app ⟨b⟩).toFunctor) hιD_incl) α.fst _ _ _ hw }
      map_id := fun _ => by apply Limits.CategoricalPullback.hom_ext <;> rfl
      map_comp := fun _ _ => by apply Limits.CategoricalPullback.hom_ext <;> rfl }
  have hΦ_eq : ∀ b : Scheme.{u}ᵒᵖ, (Φ b).IsEquivalence := fun b =>
    (CategoryTheory.Equivalence.mk (Φ b) (Ψ b)
      (NatIso.ofComponents (fun x => Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        dsimp only [Functor.id_obj, Functor.comp_obj, Φ, Ψ]
        rw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
        change eqToHom (congrArg (fun τ => (τ.app ⟨b⟩).toFunctor.obj x.fst) hιD_incl.symm) ≫
            (eqToHom (congrArg (fun τ => (τ.app ⟨b⟩).toFunctor.obj x.fst) hιD_incl) ≫ x.iso.hom) =
          x.iso.hom
        erw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]))
        (fun _ => by
          apply Limits.CategoricalPullback.hom_ext
          · exact hom_schemeFibre_eq _ _
          · exact hom_schemeFibre_eq _ _))
      (NatIso.ofComponents (fun y => Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        apply (ObjectProperty.ι (W.objects.prop ⟨b⟩)).map_injective
        dsimp only [Functor.id_obj, Functor.comp_obj, Φ, Ψ]
        rw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
        change (ObjectProperty.ι (W.objects.prop ⟨b⟩)).map y.iso.hom =
          eqToHom (congrArg (fun τ => (τ.app ⟨b⟩).toFunctor.obj y.fst) hιD_incl) ≫
            (eqToHom (congrArg (fun τ => (τ.app ⟨b⟩).toFunctor.obj y.fst) hιD_incl.symm) ≫
              (ObjectProperty.ι (W.objects.prop ⟨b⟩)).map y.iso.hom)
        erw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]))
        (fun _ => by
          apply Limits.CategoricalPullback.hom_ext
          · exact hom_schemeFibre_eq _ _
          · exact hom_schemeFibre_eq _ _))).isEquivalence_functor
  have hΦ_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qD tV u) ⋙ Φ b' ≅
        Φ b ⋙ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ιD.left t0 u) := fun {b b'} u =>
    NatIso.ofComponents (fun x => Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
      apply (ObjectProperty.ι (W.objects.prop ⟨b'⟩)).map_injective
      have h1 : ∀ {τ₁ τ₂ : (schemeStack D).toSchPseudofunctor ⟶ V.X.toSchPseudofunctor}
          (h : τ₁ = τ₂) (a : (schemeStack D).toSchPseudofunctor.obj ⟨b⟩),
          (τ₁.naturality u.toLoc).hom.toNatTrans.app a =
            eqToHom (congrArg (fun τ => (τ.app ⟨b'⟩).toFunctor.obj (((schemeStack D).toSchPseudofunctor.map u.toLoc).toFunctor.obj a)) h) ≫
              (τ₂.naturality u.toLoc).hom.toNatTrans.app a ≫
              (V.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                (eqToHom (congrArg (fun τ => (τ.app ⟨b⟩).toFunctor.obj a) h.symm)) := by
        rintro τ _ rfl a; simp
      have hnat_incl : ∀ {G : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom G W.toStack)
          (a : G.toSchPseudofunctor.obj ⟨b⟩),
          (W.objects.prop ⟨b'⟩).ι.map ((φ.naturality u.toLoc).hom.toNatTrans.app a) =
            ((φ.vcomp (W.inclusionOver V).left).naturality u.toLoc).hom.toNatTrans.app a := by
        intro G φ a
        simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
          Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
          Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
        simp
        change _ = (W.objects.prop ⟨b'⟩).ι.map ((φ.naturality u.toLoc).hom.toNatTrans.app a) ≫ 𝟙 _
        exact (Category.comp_id _).symm
      have hnat_incl_inv : ∀ {G : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom G W.toStack)
          (a : G.toSchPseudofunctor.obj ⟨b⟩),
          (W.objects.prop ⟨b'⟩).ι.map ((φ.naturality u.toLoc).inv.toNatTrans.app a) =
            ((φ.vcomp (W.inclusionOver V).left).naturality u.toLoc).inv.toNatTrans.app a := by
        intro G φ a
        let e1 := (Cat.Hom.toNatIso ((φ.vcomp (W.inclusionOver V).left).naturality u.toLoc)).app a
        let e2 := (W.objects.prop ⟨b'⟩).ι.mapIso ((Cat.Hom.toNatIso (φ.naturality u.toLoc)).app a)
        have hhom : e2.hom = e1.hom := hnat_incl φ a
        have hinv : e2.inv = e1.inv := by
          rw [← Category.id_comp e2.inv]
          erw [← e1.inv_hom_id, Category.assoc, ← hhom, e2.hom_inv_id, Category.comp_id]
        exact hinv
      have hn := h1 hιD_incl x.fst
      dsimp only [Functor.comp_obj, Φ]
      erw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp,
        CategoryTheory.Functor.map_id, Category.comp_id]
      change (W.objects.prop ⟨b'⟩).ι.map ((ιD.left.naturality u.toLoc).hom.toNatTrans.app x.fst) ≫
            (V.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
              (eqToHom (congrArg (fun τ => (τ.app ⟨b⟩).toFunctor.obj x.fst) hιD_incl) ≫ x.iso.hom) ≫
            (W.objects.prop ⟨b'⟩).ι.map ((t0.naturality u.toLoc).inv.toNatTrans.app x.snd) =
        eqToHom (congrArg (fun τ => (τ.app ⟨b'⟩).toFunctor.obj
            (((schemeStack D).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.fst)) hιD_incl) ≫
          (qD.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
            (V.X.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom ≫
            (tV.naturality u.toLoc).inv.toNatTrans.app x.snd
      have hmid : (V.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
            (eqToHom (congrArg (fun τ => (τ.app ⟨b⟩).toFunctor.obj x.fst) hιD_incl.symm)) ≫
          (V.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
            (eqToHom (congrArg (fun τ => (τ.app ⟨b⟩).toFunctor.obj x.fst) hιD_incl) ≫ x.iso.hom) =
          (V.X.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom := by
        erw [← CategoryTheory.Functor.map_comp, ← Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp]
        rfl
      erw [hnat_incl, hnat_incl_inv, hn, Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (by
        erw [← Category.assoc]
        exact congrArg (· ≫ _) hmid))))
      (fun _ => by
        apply Limits.CategoricalPullback.hom_ext
        · exact hom_schemeFibre_eq _ _
        · exact hom_schemeFibre_eq _ _)
  let R1 : SpaceRep ιD.left t0 :=
    { space := R0.space
      isAlgebraicSpace := R0.isAlgebraicSpace
      equiv := fun b => R0.equiv b ⋙ Φ b
      isEquivalence := fun b => by
        letI : (R0.equiv b).IsEquivalence := R0.isEquivalence b
        letI : (Φ b).IsEquivalence := hΦ_eq b
        exact ((R0.equiv b).asEquivalence.trans (Φ b).asEquivalence).isEquivalence_functor
      naturality := fun u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R0.naturality u) (Φ _) ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R0.equiv _) (hΦ_nat u) ≪≫
          (Functor.associator _ _ _).symm }
  have hR1base : R1.toBase = R0.toBase := by ext b x; rfl
  refine ⟨R1, ?_⟩
  rw [hR1base]; exact (IntegralSubstack.finite_presheaf_iff _).mpr hR0fin

end HodgeAtoms.Stack

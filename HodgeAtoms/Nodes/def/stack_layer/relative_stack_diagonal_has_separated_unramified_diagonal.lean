module

public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
public import HodgeAtoms.Nodes.«def».stack_layer.separated_isom_of_diagonal
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_closed_in_source_isom
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_separated_dm_stack_separated
public import HodgeAtoms.Nodes.«def».stack_layer.has_separated_unramified_diagonal
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import HodgeAtoms.Nodes.«def».stack_layer.has_separated_unramified_diagonal.api
public import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_transport
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.mono_comp_separated
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
public import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_pullback_core
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equalizer
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_dm.isom_transfer
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.separated_comp

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

theorem isomToBase_eq_iso_comp_of_hasSUD {S : Scheme.{u}}
    {X : StackInGroupoids.{u}} (p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (hp : HasSeparatedUnramifiedDiagonal (X := X) (S := schemeStack S) p) {U : Scheme.{u}}
    (a b : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h : a ≫ p ≅ b ≫ p)
    (P : SpaceRep a b) :
    ∃ (F : SchemePresheaf.{u}) (q : F ⟶ yoneda.obj U) (e : P.isomSpace ≅ F),
      (IsSeparatedHom q ∧ HoldsViaSome @Unramified q) ∧ e.hom ≫ q = P.isomToBase := by
  obtain ⟨t, α, β, -⟩ :=
    (twoFibreProduct_universal.{u, u + 1} p p (schemeStack U).toSchPseudofunctor).1 a b h
  obtain ⟨eA, eB, hcompat⟩ :
      ∃ (eA : relativeStackDiagonal.{u, u + 1} p ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p ≅ 𝟙 X.toSchPseudofunctor)
        (eB : relativeStackDiagonal.{u, u + 1} p ≫
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p ≅ 𝟙 X.toSchPseudofunctor),
        eA.hom ▷ p =
          (α_ (relativeStackDiagonal.{u, u + 1} p)
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p) p).hom ≫
            (relativeStackDiagonal.{u, u + 1} p) ◁
              (twoFibreProductComm.{u, u + 1} p p).hom ≫
            (α_ (relativeStackDiagonal.{u, u + 1} p)
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p) p).inv ≫
            eB.hom ▷ p := by
    obtain ⟨eA, eB, he⟩ := Classical.choose_spec
      ((twoFibreProduct_universal.{u, u + 1} p p X.toSchPseudofunctor).1
        (𝟙 _) (𝟙 _) (Iso.refl _))
    simp only [Iso.refl_hom, Category.comp_id] at he
    exact ⟨eA, eB, he⟩
  obtain ⟨S', eS, heS⟩ := spaceRep_transport_isom α β P
  obtain ⟨R0, hR0⟩ := ((hasSeparatedUnramifiedDiagonal_iff (X := X) (S := schemeStack S) p).mp hp).2.2 U t
  have hmain := relativeDiagonalTest_of_isomSubspace p (relativeStackDiagonal p) eA eB hcompat
    U t S' S'.isomSpace (𝟙 _) S'.isomToBase
    (relativeDiagonalTest_isomSpace_algebraic S') (Category.id_comp _)
    (fun W => Function.injective_id)
  obtain ⟨R, hRspace, hRbase⟩ := hmain (by
    intro W z
    change (let source := (S'.equiv W).obj ⟨⟨(equalizer.ι S'.toSource S'.toBase).app W z⟩⟩;
    let g : W.unop ⟶ U := S'.isomToBase.app W z;
    (⟨source.fst, source.snd, (p.app ⟨W⟩).toFunctor.mapIso source.iso⟩ :
      CategoricalPullback (((t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p) ≫ p).app ⟨W⟩).toFunctor
        (((t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p) ≫ p).app ⟨W⟩).toFunctor) =
      ⟨⟨⟨g⟩⟩, ⟨⟨g⟩⟩, ((t.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩).iso⟩)
    dsimp only
    set c := (S'.equiv W).obj ⟨⟨(equalizer.ι S'.toSource S'.toBase).app W z⟩⟩ with hc
    have hzfst : c.fst = ⟨⟨S'.isomToBase.app W z⟩⟩ := by
      apply ULift.ext; apply Discrete.ext
      have heq := ConcreteCategory.congr_hom
        (NatTrans.congr_app (equalizer.condition S'.toSource S'.toBase) W) z
      exact heq
    have hzsnd : c.snd = ⟨⟨S'.isomToBase.app W z⟩⟩ := by
      apply ULift.ext; apply Discrete.ext
      rfl
    obtain ⟨cf, cs, ciso⟩ := c
    obtain rfl : cf = ⟨⟨S'.isomToBase.app W z⟩⟩ := hzfst
    obtain rfl : cs = ⟨⟨S'.isomToBase.app W z⟩⟩ := hzsnd
    congr 1
    apply Iso.ext
    exact @Subsingleton.elim _
      (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
        (yoneda.obj S) (T := W.unop) _ _) _ _) (by
    intro W g τ x _ _
    exact ⟨x, rfl⟩)
  obtain ⟨e, he⟩ := space_representation_iso_over_base R R0
  have h1 : S'.isomToBase = (eqToHom hRspace.symm ≫ e.hom) ≫ R0.toBase := by
    calc S'.isomToBase = eqToHom hRspace.symm ≫ R.toBase := by
          rw [← hRbase]
          simp [Category.assoc]
      _ = eqToHom hRspace.symm ≫ (e.hom ≫ R0.toBase) :=
          congrArg (fun q => eqToHom hRspace.symm ≫ q) he.symm
      _ = (eqToHom hRspace.symm ≫ e.hom) ≫ R0.toBase := (Category.assoc _ _ _).symm
  refine ⟨R0.space, R0.toBase, eS.symm ≪≫ eqToIso hRspace.symm ≪≫ e, hR0, ?_⟩
  have h2 : P.isomToBase = eS.inv ≫ S'.isomToBase := by
    rw [← heS, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [h2, h1]
  simp [Category.assoc]

open StacksBridge in
/-- The map on pointwise Isom presheaves induced by a transformation. -/
noncomputable def isomPointwiseMap {G H : SchPseudofunctor.{u}} {T : Scheme.{u}}
    (c d : (schemeStack T).toSchPseudofunctor.StrongTrans G) (F : G.StrongTrans H) :
    isomPointwise c d ⟶ isomPointwise (c.vcomp F) (d.vcomp F) where
  app X := TypeCat.ofHom fun s => ⟨s.1, (F.app (.mk X)).toFunctor.mapIso s.2⟩
  naturality X Y f := by
    refine ConcreteCategory.ext_apply fun ⟨p, i⟩ => ?_
    change (⟨f.unop ≫ p, (F.app (.mk Y)).toFunctor.mapIso (transpIso f.unop i)⟩ :
        isomPointwiseObj (c.vcomp F) (d.vcomp F) Y) =
      ⟨f.unop ≫ p, transpIso f.unop ((F.app (.mk X)).toFunctor.mapIso i)⟩
    exact congrArg (Sigma.mk _) (transpIso_vcomp_mapIso F f.unop p i).symm

open StacksBridge in
/-- Isom spaces in a 2-fibre product are separated when both component Isom spaces are. -/
theorem isSeparatedHom_isomToBase_twoFiberProduct {A B Z : SchPseudofunctor.{u}}
    (f : A ⟶ Z) (g : B ⟶ Z) {T : Scheme.{u}}
    (c d : (schemeStack T).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f g))
    (U : SpaceRep c d)
    (S₁ : SpaceRep (c.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g))
      (d.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g)))
    (S₂ : SpaceRep (c.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g))
      (d.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g)))
    (h₁ : IsSeparatedHom S₁.isomToBase) (h₂ : IsSeparatedHom S₂.isomToBase) :
    IsSeparatedHom U.isomToBase := by
  have hbase : ∀ {K : SchPseudofunctor.{u}} {γ δ : (schemeStack T).toSchPseudofunctor.StrongTrans K}
      (Q : SpaceRep γ δ), ∃ e : Q.isomSpace ≅ isomPointwise γ δ,
        e.hom ≫ isomPointwiseToBase γ δ = Q.isomToBase := by
    intro K γ δ Q
    obtain ⟨e, h1, -⟩ := isomSpace_iso_isomPointwise Q
    refine ⟨e, ?_⟩
    apply CategoryTheory.NatTrans.ext
    funext X
    refine ConcreteCategory.ext_apply fun s => ?_
    obtain ⟨i, hi⟩ := h1 X s
    change (isomPointwiseToBase γ δ).app X (e.hom.app X s) = _
    rw [isomPointwiseToBase_app, hi]
  obtain ⟨eU, hU⟩ := hbase U
  obtain ⟨e₁, he₁⟩ := hbase S₁
  obtain ⟨e₂, he₂⟩ := hbase S₂
  let μ₁ := isomPointwiseMap c d (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g)
  let μ₂ := isomPointwiseMap c d (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g)
  have hμ₁ : μ₁ ≫ isomPointwiseToBase _ _ = isomPointwiseToBase c d := by
    apply CategoryTheory.NatTrans.ext
    funext X
    refine ConcreteCategory.ext_apply fun s => ?_
    change (isomPointwiseToBase _ _).app X (μ₁.app X s) = (isomPointwiseToBase c d).app X s
    rw [isomPointwiseToBase_app, isomPointwiseToBase_app]
    rfl
  have hμ₂ : μ₂ ≫ isomPointwiseToBase _ _ = isomPointwiseToBase c d := by
    apply CategoryTheory.NatTrans.ext
    funext X
    refine ConcreteCategory.ext_apply fun s => ?_
    change (isomPointwiseToBase _ _).app X (μ₂.app X s) = (isomPointwiseToBase c d).app X s
    rw [isomPointwiseToBase_app, isomPointwiseToBase_app]
    rfl
  let ν₁ : U.isomSpace ⟶ S₁.isomSpace := eU.hom ≫ μ₁ ≫ e₁.inv
  let ν₂ : U.isomSpace ⟶ S₂.isomSpace := eU.hom ≫ μ₂ ≫ e₂.inv
  have hν₁ : ν₁ ≫ S₁.isomToBase = U.isomToBase := by
    simp only [ν₁, Category.assoc, ← he₁, Iso.inv_hom_id_assoc, hμ₁, hU]
  have hν₂ : ν₂ ≫ S₂.isomToBase = U.isomToBase := by
    simp only [ν₂, Category.assoc, ← he₂, Iso.inv_hom_id_assoc, hμ₂, hU]
  let ψ : U.isomSpace ⟶ pullback S₁.isomToBase S₂.isomToBase :=
    pullback.lift ν₁ ν₂ (hν₁.trans hν₂.symm)
  have hinj : ∀ (X : Scheme.{u}ᵒᵖ) (s t : (isomPointwise c d).obj X),
      μ₁.app X s = μ₁.app X t → μ₂.app X s = μ₂.app X t → s = t := by
    rintro X ⟨p, i⟩ ⟨p', i'⟩ h1 h2
    obtain rfl : p = p' := congrArg Sigma.fst h1
    have h1' := eq_of_heq (Sigma.mk.inj h1).2
    have h2' := eq_of_heq (Sigma.mk.inj h2).2
    refine congrArg (Sigma.mk p) (Iso.ext ?_)
    exact CategoricalPullback.hom_ext (congrArg Iso.hom h1') (congrArg Iso.hom h2')
  haveI hψ : Mono ψ := by
    refine ⟨fun {W} a b hab => ?_⟩
    have k1 : a ≫ ν₁ = b ≫ ν₁ := by
      have := congrArg (· ≫ pullback.fst _ _) hab
      simpa [ψ] using this
    have k2 : a ≫ ν₂ = b ≫ ν₂ := by
      have := congrArg (· ≫ pullback.snd _ _) hab
      simpa [ψ] using this
    have l1 : (a ≫ eU.hom) ≫ μ₁ = (b ≫ eU.hom) ≫ μ₁ := by
      have := congrArg (· ≫ e₁.hom) k1
      simpa [ν₁] using this
    have l2 : (a ≫ eU.hom) ≫ μ₂ = (b ≫ eU.hom) ≫ μ₂ := by
      have := congrArg (· ≫ e₂.hom) k2
      simpa [ν₂] using this
    apply (cancel_mono eU.hom).mp
    apply CategoryTheory.NatTrans.ext
    funext X
    refine ConcreteCategory.ext_apply fun w => ?_
    exact hinj X _ _ (ConcreteCategory.congr_hom (NatTrans.congr_app l1 X) w)
      (ConcreteCategory.congr_hom (NatTrans.congr_app l2 X) w)
  have hpb : IsSeparatedHom (pullback.fst S₁.isomToBase S₂.isomToBase ≫ S₁.isomToBase) :=
    isSeparatedHom_pullback S₁.isomToBase S₂.isomToBase h₁ h₂
  have hfac : U.isomToBase = ψ ≫ pullback.fst S₁.isomToBase S₂.isomToBase ≫ S₁.isomToBase := by
    rw [← Category.assoc, pullback.lift_fst, hν₁]
  rw [hfac]
  exact isSeparatedHom_comp_of_mono ψ _ hpb

/-- A1 reduction: relative diagonal of `p` is separated unramified once the Isom spaces are. -/
theorem hasSeparatedUnramifiedDiagonal_of_isom {Y Z : StackInGroupoids.{u}}
    (hY : IsAlgebraicStack Y) (hZ : IsAlgebraicStack Z) (p : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hS : ∀ (T : Scheme.{u}) (a b : (schemeStack T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor),
      Nonempty (a ≫ p ≅ b ≫ p) → ∀ S : SpaceRep a b,
        IsSeparatedHom S.isomToBase ∧ HoldsViaSome @Unramified S.isomToBase)
    (hU : ∀ (T : Scheme.{u}) (a b : (schemeStack T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor),
      Nonempty (a ≫ p ≅ b ≫ p) → ∀ U : SpaceRep (G := Z.toSchPseudofunctor) (F := (schemeStack T).toSchPseudofunctor)
        (a ≫ p) (b ≫ p),
        IsSeparatedHom U.isomToBase) :
    HasSeparatedUnramifiedDiagonal (X := Y) (S := Z) p := by
  classical
  refine (hasSeparatedUnramifiedDiagonal_iff (X := Y) (S := Z) p).mpr
    ((isRepresentableWith_iff _).mpr ⟨fun T => Y.isGroupoid T,
      fun T => twoFibreProduct_isGroupoid.{u, u + 1} p p
        (fun T => Y.isGroupoid T) (fun T => Y.isGroupoid T) T, fun T t => ?_⟩)
  obtain ⟨eA, eB, hcompat⟩ :
      ∃ (eA : relativeStackDiagonal.{u, u + 1} p ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p ≅ 𝟙 Y.toSchPseudofunctor)
        (eB : relativeStackDiagonal.{u, u + 1} p ≫
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p ≅ 𝟙 Y.toSchPseudofunctor),
        eA.hom ▷ p =
          (α_ (relativeStackDiagonal.{u, u + 1} p)
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p) p).hom ≫
            (relativeStackDiagonal.{u, u + 1} p) ◁
              (twoFibreProductComm.{u, u + 1} p p).hom ≫
            (α_ (relativeStackDiagonal.{u, u + 1} p)
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p) p).inv ≫
            eB.hom ▷ p := by
    obtain ⟨eA, eB, he⟩ := Classical.choose_spec
      ((twoFibreProduct_universal.{u, u + 1} p p Y.toSchPseudofunctor).1
        (𝟙 _) (𝟙 _) (Iso.refl _))
    simp only [Iso.refl_hom, Category.comp_id] at he
    exact ⟨eA, eB, he⟩
  obtain ⟨R, S, U, m, s, i, -, hm, hs, hpb⟩ :=
    relativeDiagonalTest_isomPullback hY hZ p (relativeStackDiagonal.{u, u + 1} p)
      eA eB hcompat T t
  have hab : Nonempty ((t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p) ≫ p ≅
      (t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p) ≫ p) :=
    ⟨(α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso t (twoFibreProductComm.{u, u + 1} p p) ≪≫
      (α_ _ _ _).symm⟩
  obtain ⟨hSsep, hSun⟩ := hS T _ _ hab S
  have hsep := (isSeparatedHom_iff _).mp (hU T _ _ hab U)
  let P := MorphismProperty.presheaf (@IsClosedImmersion.{u})
  letI : P.IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @IsClosedImmersion
  letI : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hgraph := P.of_isPullback (pullback_lift_diagonal_isPullback s U.isomToBase) hsep
  haveI hsi : IsIso (s ≫ U.isomToBase) := by
    rw [hs]
    infer_instance
  have hsection : P s := by
    rw [← pullback.lift_snd (𝟙 _) s (Category.id_comp (s ≫ U.isomToBase)),
      P.cancel_right_of_respectsIso]
    exact hgraph
  have hclose : P i := P.of_isPullback hpb.flip hsection
  have hi : i ≫ S.isomToBase = R.toBase := by
    rw [← hm, ← Category.assoc, hpb.w, Category.assoc, hs, Category.comp_id]
  haveI hsm : Mono s := by
    haveI : Mono (s ≫ U.isomToBase) := inferInstance
    exact mono_of_mono s U.isomToBase
  haveI him : Mono i := (MorphismProperty.monomorphisms _).of_isPullback hpb.flip hsm
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists (P := @Unramified) (q := S.isomToBase)).mp hSun
  have hfu : FormallyUnramified (yoneda.preimage (π.a ≫ S.isomToBase)) :=
    hπ.toFormallyUnramified
  have hlft : LocallyOfFiniteType (yoneda.preimage (π.a ≫ S.isomToBase)) :=
    hπ.toLocallyOfFiniteType
  have hVia : HoldsViaSome @Unramified (i ≫ S.isomToBase) := by
    apply (holdsViaSome_iff_exists (P := @Unramified) (q := i ≫ S.isomToBase)).mpr
    let k := hclose.rep.fst π.a
    have H := (hclose.rep.isPullback π.a).flip
    have he :=
      (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @Etale).of_isPullback
        H π.isEtaleAtlas.etale
    have hsurj :=
      (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @Surjective).of_isPullback
        H π.isEtaleAtlas.surjective
    refine ⟨⟨hclose.rep.pullback π.a, k, he, hsurj⟩, ?_⟩
    have hci : IsClosedImmersion (hclose.rep.snd π.a) := hclose.property_snd π.a
    have hpre : IsPreimmersion (hclose.rep.snd π.a) :=
      (IsClosedImmersion.iff_isPreimmersion.mp hci).1
    have hmono : Mono (hclose.rep.snd π.a) :=
      @SurjectiveOnStalks.mono_of_injective _ _ (hclose.rep.snd π.a) hpre.toSurjectiveOnStalks
        hpre.isEmbedding.injective
    have hlftI : LocallyOfFiniteType (hclose.rep.snd π.a) :=
      @instLocallyOfFiniteTypeOfIsClosedImmersion _ _ (hclose.rep.snd π.a) hci
    have hImm : Unramified (hclose.rep.snd π.a) :=
      @Unramified.of_mono _ _ (hclose.rep.snd π.a) hmono hlftI
    have hchart : Unramified (yoneda.preimage (π.a ≫ S.isomToBase)) :=
      { toLocallyOfFiniteType := hlft, toFormallyUnramified := hfu }
    have hw : k ≫ i = yoneda.map (hclose.rep.snd π.a) ≫ π.a :=
      (hclose.rep.isPullback π.a).w
    have hmorph : k ≫ i ≫ S.isomToBase =
        yoneda.map (hclose.rep.snd π.a ≫ yoneda.preimage (π.a ≫ S.isomToBase)) :=
      calc k ≫ i ≫ S.isomToBase
          = (k ≫ i) ≫ S.isomToBase := (Category.assoc k i S.isomToBase).symm
        _ = (yoneda.map (hclose.rep.snd π.a) ≫ π.a) ≫ S.isomToBase :=
            congrArg (· ≫ S.isomToBase) hw
        _ = yoneda.map (hclose.rep.snd π.a) ≫ (π.a ≫ S.isomToBase) :=
            Category.assoc (yoneda.map (hclose.rep.snd π.a)) π.a S.isomToBase
        _ = yoneda.map (hclose.rep.snd π.a) ≫
              yoneda.map (yoneda.preimage (π.a ≫ S.isomToBase)) :=
            congrArg (yoneda.map (hclose.rep.snd π.a) ≫ ·)
              (yoneda.map_preimage (π.a ≫ S.isomToBase)).symm
        _ = yoneda.map (hclose.rep.snd π.a ≫ yoneda.preimage (π.a ≫ S.isomToBase)) :=
            (Functor.map_comp yoneda (hclose.rep.snd π.a)
              (yoneda.preimage (π.a ≫ S.isomToBase))).symm
    have hcomp : yoneda.preimage (k ≫ i ≫ S.isomToBase) =
        hclose.rep.snd π.a ≫ yoneda.preimage (π.a ≫ S.isomToBase) := by
      rw [hmorph]
      exact Functor.preimage_map
        (hclose.rep.snd π.a ≫ yoneda.preimage (π.a ≫ S.isomToBase))
    refine (congrArg Unramified hcomp).mpr ?_
    exact MorphismProperty.comp_mem @Unramified (hclose.rep.snd π.a)
      (yoneda.preimage (π.a ≫ S.isomToBase)) hImm hchart
  refine ⟨R, ?_⟩
  have hfin : IsSeparatedHom (i ≫ S.isomToBase) ∧ HoldsViaSome @Unramified (i ≫ S.isomToBase) :=
    ⟨isSeparatedHom_comp_of_mono i S.isomToBase hSsep, hVia⟩
  exact (congrArg (fun r => IsSeparatedHom r ∧ HoldsViaSome @Unramified r) hi).mp hfin


theorem holdsViaSome_unramified_iso_comp {F G : SchemePresheaf.{u}} {T : Scheme.{u}}
    (e : F ≅ G) (q : G ⟶ yoneda.obj T) (h : HoldsViaSome @Unramified q) :
    HoldsViaSome @Unramified (e.hom ≫ q) := by
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists (P := @Unramified) (q := q)).mp h
  have h1 : (MorphismProperty.presheaf @Etale.{u}).RespectsIso :=
    MorphismProperty.relative_respectsIso (P := @Etale.{u}) (F := yoneda)
  have h2 : (MorphismProperty.presheaf @Surjective.{u}).RespectsIso :=
    MorphismProperty.relative_respectsIso (P := @Surjective.{u}) (F := yoneda)
  have he := (MorphismProperty.cancel_right_of_respectsIso
    (MorphismProperty.presheaf @Etale.{u}) π.a e.inv).mpr π.isEtaleAtlas.etale
  have hs := (MorphismProperty.cancel_right_of_respectsIso
    (MorphismProperty.presheaf @Surjective.{u}) π.a e.inv).mpr π.isEtaleAtlas.surjective
  refine (holdsViaSome_iff_exists (P := @Unramified) (q := e.hom ≫ q)).mpr
    ⟨⟨π.U, π.a ≫ e.inv, he, hs⟩, ?_⟩
  have hc : (π.a ≫ e.inv) ≫ e.hom ≫ q = π.a ≫ q := by simp
  exact (congrArg (fun r => Unramified (yoneda.preimage r)) hc).mpr hπ

/-- A1: the relative diagonal of a morphism to a scheme with separated unramified diagonal has
separated unramified diagonal. -/
theorem relativeStackDiagonal_hasSeparatedUnramifiedDiagonal {S : Scheme.{u}}
    {Y : StackInGroupoids.{u}} (hY : IsAlgebraicStack Y)
    (q : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (hq : HasSeparatedUnramifiedDiagonal (X := Y) (S := schemeStack S) q)
    (hD : IsAlgebraicStack (twoFibreProductStack (X := Y) (Y := schemeStack S) (Z := Y) q q)) :
    HasSeparatedUnramifiedDiagonal (X := Y)
      (S := twoFibreProductStack (X := Y) (Y := schemeStack S) (Z := Y) q q)
      (relativeStackDiagonal.{u, u + 1} q) := by
  let δ : Y.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} q q :=
    relativeStackDiagonal.{u, u + 1} q
  let f₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
  let f₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q
  obtain ⟨eA, -, -⟩ := Classical.choose_spec
    ((twoFibreProduct_universal.{u, u + 1} q q Y.toSchPseudofunctor).1
      (𝟙 _) (𝟙 _) (Iso.refl _))
  have eA' : δ ≫ f₁ ≅ 𝟙 Y.toSchPseudofunctor := eA
  have key : ∀ (T : Scheme.{u}) (a b : (schemeStack T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor),
      Nonempty (a ≫ q ≅ b ≫ q) → ∀ P : SpaceRep a b,
        IsSeparatedHom P.isomToBase ∧ HoldsViaSome @Unramified P.isomToBase := by
    rintro T a b ⟨h⟩ P
    obtain ⟨F, r, e, ⟨h1, h2⟩, h3⟩ := isomToBase_eq_iso_comp_of_hasSUD q hq a b h P
    rw [← h3]
    exact ⟨isSeparatedHom_comp_of_mono e.hom r h1, holdsViaSome_unramified_iso_comp e r h2⟩
  have c : ∀ {T : Scheme.{u}} (a : (schemeStack T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor),
      Nonempty ((a ≫ δ) ≫ f₁ ≫ q ≅ a ≫ q) := fun a =>
    ⟨(α_ a δ (f₁ ≫ q)) ≪≫ Bicategory.whiskerLeftIso a
      ((α_ δ f₁ q).symm ≪≫ Bicategory.whiskerRightIso eA' q ≪≫ λ_ q)⟩
  refine hasSeparatedUnramifiedDiagonal_of_isom hY hD
    (relativeStackDiagonal.{u, u + 1} q) ?_ ?_
  · rintro T a b ⟨h⟩ P
    have h' : a ≫ δ ≅ b ≫ δ := h
    obtain ⟨ca⟩ := c a
    obtain ⟨cb⟩ := c b
    exact key T a b ⟨ca.symm ≪≫ Bicategory.whiskerRightIso h' (f₁ ≫ q) ≪≫ cb⟩ P
  · rintro T a b ⟨h⟩ U
    have h' : a ≫ δ ≅ b ≫ δ := h
    obtain ⟨S₁, -⟩ := (hY.diagonal T ((a ≫ δ) ≫ f₁)).2.2 T ((b ≫ δ) ≫ f₁)
    obtain ⟨S₂, -⟩ := (hY.diagonal T ((a ≫ δ) ≫ f₂)).2.2 T ((b ≫ δ) ≫ f₂)
    have k₁ := key T ((a ≫ δ) ≫ f₁) ((b ≫ δ) ≫ f₁)
      ⟨Bicategory.whiskerRightIso (Bicategory.whiskerRightIso h' f₁) q⟩ S₁
    have k₂ := key T ((a ≫ δ) ≫ f₂) ((b ≫ δ) ≫ f₂)
      ⟨Bicategory.whiskerRightIso (Bicategory.whiskerRightIso h' f₂) q⟩ S₂
    exact isSeparatedHom_isomToBase_twoFiberProduct q q (a ≫ δ) (b ≫ δ) U S₁ S₂ k₁.1 k₂.1

end HodgeAtoms.Stack


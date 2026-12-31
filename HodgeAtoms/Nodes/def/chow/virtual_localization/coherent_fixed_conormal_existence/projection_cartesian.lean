module

public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map_projections
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalBaseChange
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- The projection square for `groupSchemeActionProductMap G.X i` is 2-Cartesian with the
canonical projection comparison cell `before`. -/
theorem isTwoCartesianWithCell_groupSchemeActionProductMap_proj
    {S : Scheme.{u}} {G : Grp (Over S)} {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X)) :
    let prF := groupSchemeActionProjectionPseudofunctor G.X (OnBase F)
    let prX := groupSchemeActionProjectionPseudofunctor G.X (OnBase X)
    let j := (groupSchemeActionProductMap G.X i).left
    let before : (prF ≫ i.left : (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor ⟶
      (OnBase X).X.toSchPseudofunctor) ≅ j ≫ prX :=
      eqToIso (groupSchemeActionProductMap_projections G.X i).2.symm
    IsTwoCartesianWithCell (F := (OnBase F).X) (X := (OnBase X).X)
      (F' := (groupSchemeActionProduct G.X (OnBase F)).X)
      (X' := (groupSchemeActionProduct G.X (OnBase X)).X) i.left prX prF j before := by
  intro prF prX j before
  have hOver : Pseudofunctor.StrongTrans.vcomp i.left (OnBase X).toBase = (OnBase F).toBase := i.w
  have hFst : Pseudofunctor.StrongTrans.vcomp j (actFst (G := G.X) (OnBase X).toBase) =
      actFst (G := G.X) (OnBase F).toBase := (groupSchemeActionProductMap_projections G.X i).1
  have hSnd : Pseudofunctor.StrongTrans.vcomp j prX =
      Pseudofunctor.StrongTrans.vcomp prF i.left :=
    (groupSchemeActionProductMap_projections G.X i).2
  have hS_sub : ∀ (b : Scheme.{u}ᵒᵖ) {u v : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩}
      (p q : u ⟶ v), p = q := fun _ _ _ p q => by
    rcases p with ⟨p⟩; rcases q with ⟨q⟩; exact congrArg _ (Subsingleton.elim p q)
  have hG_sub : ∀ (b : Scheme.{u}ᵒᵖ) {u v : (schemeStack G.X.left).toSchPseudofunctor.obj ⟨b⟩}
      (p q : u ⟶ v), p = q := fun _ _ _ p q => by
    rcases p with ⟨p⟩; rcases q with ⟨q⟩; exact congrArg _ (Subsingleton.elim p q)
  have hFst_obj : ∀ (b : Scheme.{u}ᵒᵖ)
      (p : (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.obj ⟨b⟩),
      ((j.app ⟨b⟩).toFunctor.obj p).fst = p.fst := fun b p =>
    congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p) hFst
  have hSnd_obj : ∀ (b : Scheme.{u}ᵒᵖ)
      (p : (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.obj ⟨b⟩),
      ((j.app ⟨b⟩).toFunctor.obj p).snd = (i.left.app ⟨b⟩).toFunctor.obj p.snd := fun b p =>
    congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p) hSnd
  have hOver_obj : ∀ (b : Scheme.{u}ᵒᵖ) (f : (OnBase F).X.toSchPseudofunctor.obj ⟨b⟩),
      ((OnBase X).toBase.app ⟨b⟩).toFunctor.obj ((i.left.app ⟨b⟩).toFunctor.obj f) =
        ((OnBase F).toBase.app ⟨b⟩).toFunctor.obj f := fun b f =>
    congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj f) hOver
  let sq : TwoCartesianSquare i.left prX :=
    { isGroupoidValued_source := (OnBase F).X.isGroupoid
      isGroupoidValued_target := (OnBase X).X.isGroupoid
      isGroupoidValued_base := (groupSchemeActionProduct G.X (OnBase X)).X.isGroupoid
      apex := (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor
      fst := prF
      snd := j
      comm := before
      isEquivalence := fun b => by
        let Φ := ((Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (i.left.app ⟨b⟩).toFunctor (prX.app ⟨b⟩).toFunctor
          ((groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.obj ⟨b⟩)).obj
          ({ fst := (prF.app ⟨b⟩).toFunctor
             snd := (j.app ⟨b⟩).toFunctor
             iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp before ⟨b⟩) }))
        let Ψ : Limits.CategoricalPullback (i.left.app ⟨b⟩).toFunctor (prX.app ⟨b⟩).toFunctor ⥤
            ((groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor.obj ⟨b⟩) :=
          { obj := fun q =>
              { fst := q.snd.fst
                snd := q.fst
                iso := q.snd.iso ≪≫ ((OnBase X).toBase.app ⟨b⟩).toFunctor.mapIso q.iso.symm ≪≫
                  eqToIso (hOver_obj b q.fst) }
            map := fun φ =>
              { fst := φ.snd.fst
                snd := φ.fst
                w := hS_sub b _ _ }
            map_id := fun _ => Limits.CategoricalPullback.hom_ext rfl rfl
            map_comp := fun _ _ => Limits.CategoricalPullback.hom_ext rfl rfl }
        have hη : 𝟭 _ ≅ Φ ⋙ Ψ := NatIso.ofComponents
          (fun p => Limits.CategoricalPullback.mkIso
            (eqToIso (hFst_obj b p).symm) (Iso.refl p.snd) (hS_sub b _ _))
          (fun {p₁ p₂} φ => by
            apply Limits.CategoricalPullback.hom_ext
            · exact hG_sub b _ _
            · exact (Category.comp_id φ.snd).trans (Category.id_comp φ.snd).symm)
        have hε : Ψ ⋙ Φ ≅ 𝟭 _ := NatIso.ofComponents
          (fun q =>
            let eFst : ((j.app ⟨b⟩).toFunctor.obj (Ψ.obj q)).fst ≅ q.snd.fst :=
              eqToIso (hFst_obj b (Ψ.obj q))
            let eSnd : ((j.app ⟨b⟩).toFunctor.obj (Ψ.obj q)).snd ≅ q.snd.snd :=
              eqToIso (hSnd_obj b (Ψ.obj q)) ≪≫ q.iso
            let eProd : (j.app ⟨b⟩).toFunctor.obj (Ψ.obj q) ≅ q.snd :=
              Limits.CategoricalPullback.mkIso eFst eSnd (hS_sub b _ _)
            Limits.CategoricalPullback.mkIso (Iso.refl q.fst) eProd (by
              have hcomp : ((Φ.obj (Ψ.obj q)).iso.hom : _) =
                  (eqToIso (hSnd_obj b (Ψ.obj q))).inv := by
                have aux : ∀ {t₁ t₂ : (groupSchemeActionProduct G.X (OnBase F)).X.Hom (OnBase X).X}
                    (ht : t₁ = t₂) (p),
                    ((Pseudofunctor.StrongTrans.isoApp (eqToIso ht.symm) ⟨b⟩).hom.toNatTrans.app p) =
                      (eqToIso (congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p) ht)).inv := by
                  intro t₁ t₂ ht p; subst ht; rw [Pseudofunctor.StrongTrans.isoApp_hom]; rfl
                exact aux hSnd (Ψ.obj q)
              show (i.left.app ⟨b⟩).toFunctor.map (𝟙 q.fst) ≫ q.iso.hom =
                (Φ.obj (Ψ.obj q)).iso.hom ≫ (eqToIso (hSnd_obj b (Ψ.obj q))).hom ≫ q.iso.hom
              rw [hcomp, CategoryTheory.Functor.map_id, Category.id_comp]
              exact (by simp : (eqToIso (hSnd_obj b (Ψ.obj q))).inv ≫
                ((eqToIso (hSnd_obj b (Ψ.obj q))).hom ≫ q.iso.hom) = q.iso.hom).symm))
          (fun {q₁ q₂} φ => by
            apply Limits.CategoricalPullback.hom_ext
            · exact (Category.comp_id φ.fst).trans (Category.id_comp φ.fst).symm
            · apply Limits.CategoricalPullback.hom_ext
              · exact hG_sub b _ _
              · change ((j.app ⟨b⟩).toFunctor.map (Ψ.map φ)).snd ≫
                    ((eqToIso (hSnd_obj b (Ψ.obj q₂))).hom ≫ q₂.iso.hom) =
                  ((eqToIso (hSnd_obj b (Ψ.obj q₁))).hom ≫ q₁.iso.hom) ≫ φ.snd.snd
                have hmap : ((j.app ⟨b⟩).toFunctor.map (Ψ.map φ)).snd ≫
                    (eqToIso (hSnd_obj b (Ψ.obj q₂))).hom =
                    (eqToIso (hSnd_obj b (Ψ.obj q₁))).hom ≫
                      (i.left.app ⟨b⟩).toFunctor.map φ.fst := by
                  have aux : ∀ {t₁ t₂ : (groupSchemeActionProduct G.X (OnBase F)).X.Hom (OnBase X).X}
                      (ht : t₁ = t₂) {p₁ p₂} (ψ : p₁ ⟶ p₂),
                      (t₁.app ⟨b⟩).toFunctor.map ψ ≫
                        (eqToIso (congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p₂) ht)).hom =
                        (eqToIso (congrArg (fun t => (t.app ⟨b⟩).toFunctor.obj p₁) ht)).hom ≫
                          (t₂.app ⟨b⟩).toFunctor.map ψ := by
                    intro t₁ t₂ ht p₁ p₂ ψ; subst ht; simp
                  exact aux hSnd (Ψ.map φ)
                rw [← Category.assoc, hmap, Category.assoc, φ.w]
                exact (Category.assoc _ _ _).symm)
        exact (CategoryTheory.Equivalence.mk Φ Ψ hη hε).isEquivalence_functor }
  exact IsTwoCartesianWithCell.of_square sq rfl HEq.rfl HEq.rfl HEq.rfl

private theorem flat_of_isRepresentableWith_flat {U' T' : Scheme.{u}}
    (h : (schemeStack U').toSchPseudofunctor.StrongTrans
      (schemeStack T').toSchPseudofunctor)
    (hh : IsRepresentableWith (HoldsViaSome @Flat) h) :
    Flat (yoneda.preimage (homOfStrongTrans h)) := by
  obtain ⟨R, hR⟩ := hh.2.2 T'
    (Pseudofunctor.StrongTrans.id ((schemeStack T').toSchPseudofunctor))
  obtain ⟨k, hpb⟩ := SpaceRep.exists_isPullback
    (X := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj U')
    (Y := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T') R
  have ht : homOfStrongTrans
      (Pseudofunctor.StrongTrans.id ((schemeStack T').toSchPseudofunctor)) =
      𝟙 (yoneda.obj T') := by
    ext b x
    rfl
  have hi : IsIso (homOfStrongTrans
      (Pseudofunctor.StrongTrans.id ((schemeStack T').toSchPseudofunctor))) := by
    rw [ht]
    infer_instance
  have : IsIso k := hpb.isIso_fst_of_isIso (inst := hi)
  have hk_eq : k ≫ homOfStrongTrans h = R.toBase := by
    calc k ≫ homOfStrongTrans h =
          R.toBase ≫ homOfStrongTrans
            (Pseudofunctor.StrongTrans.id ((schemeStack T').toSchPseudofunctor)) :=
        hpb.w
      _ = R.toBase := by
        rw [ht]
        simp
  obtain ⟨π, hπ⟩ := hR
  have hsome : HoldsViaSome @Flat
      (yoneda.map (yoneda.preimage (homOfStrongTrans h))) := by
    rw [yoneda.map_preimage]
    refine ⟨{ U := π.U
              a := π.a ≫ k
              isEtaleAtlas := π.isEtaleAtlas.comp_iso (asIso k) }, ?_⟩
    show Flat (yoneda.preimage ((π.a ≫ k) ≫ homOfStrongTrans h))
    have hcomp : (π.a ≫ k) ≫ homOfStrongTrans h = π.a ≫ R.toBase := by
      rw [Category.assoc, hk_eq]
    rw [hcomp]
    exact hπ
  exact ((scheme_agreement _).2.2.1).mp hsome

/-- Any morphism `act : G ×_S X ⟶ X` fitting into a 2-Cartesian square with `G ⟶ S`
and `X ⟶ S` is flat when `G ⟶ S` is flat. -/
theorem isFlatMorphismDMStacks_of_isTwoCartesian_groupToBase
    {S : Scheme.{u}} {G : Grp (Over S)} [Flat G.X.hom]
    {X : StackOver S}
    (act : StackInGroupoids.Hom (groupSchemeActionProduct G.X X).X X.X)
    (hCart : IsTwoCartesian act (actFst (G := G.X) X.toBase) X.toBase (groupToBase (G := G.X))) :
    IsFlatMorphismDMStacks act := by
  have hG : IsRepresentableWith (HoldsViaSome @Flat) (groupToBase (G := G.X)) :=
    schemeStackMap_representableFlat G.X.hom
  have hAct : IsRepresentableWith (HoldsViaSome @Flat) act :=
    HodgeAtoms.Stack.isRepresentableWith_fst_of_isTwoCartesian hCart hG
  intro T t U p hpE _hpS
  apply flat_of_isRepresentableWith_flat
  have hsndRep := twoFibreProductSnd_isRepresentableWith
    (X := (groupSchemeActionProduct G.X X).X) (S := X.X) (H := schemeStack T)
    act t hAct
  refine compositionRepresentable_of_comp ?_ p _ hpE hsndRep
  intro A B C k l hk hl
  have : Etale k := hk
  have : Flat l := hl
  exact MorphismProperty.comp_mem (W := @Flat) k l inferInstance inferInstance

end HodgeAtoms

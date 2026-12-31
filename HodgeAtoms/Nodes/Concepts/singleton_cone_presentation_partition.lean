module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_smooth_base_change
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.points_map_continuous_exists_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The singleton clopen partition of a stack over a scheme by its whole closed
substack: the inclusion of the whole substack is a fibrewise equivalence, it has a
fibrewise-equivalence inverse over the base, and the piece map over the base (the
inclusion followed by the given morphism) together with the inverse right unitor
exhibits an obstruction base-change square over the identity of the base. -/
@[blueprint "singleton_cone_presentation_partition"]
theorem exists_singleton_conePresentationPartition
    {S : Scheme.{0}} {X B : StackOver S} (pOver : StackOver.Hom X B) :
    ∃ (partition : ConePresentationPartition X PUnit.{1}),
      partition.piece PUnit.unit.{1} = ClosedSubstack.top X.X ∧
      ((partition.piece PUnit.unit.{1}).inclusionOver X).left.IsFiberwiseEquiv ∧
      ∃ u : StackOver.Hom X ((partition.piece PUnit.unit.{1}).toStackOver X),
        u.left.IsFiberwiseEquiv ∧
        Nonempty ((u.left ≫ ((partition.piece PUnit.unit.{1}).inclusionOver X).left :
            X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
          (𝟙 X.X : StackInGroupoids.Hom X.X X.X)) ∧
        Nonempty ((((partition.piece PUnit.unit.{1}).inclusionOver X).left ≫ u.left :
            ((partition.piece PUnit.unit.{1}).toStackOver X).X.toSchPseudofunctor ⟶
              ((partition.piece PUnit.unit.{1}).toStackOver X).X.toSchPseudofunctor) ≅
          (𝟙 ((partition.piece PUnit.unit.{1}).toStackOver X).X :
            StackInGroupoids.Hom ((partition.piece PUnit.unit.{1}).toStackOver X).X
              ((partition.piece PUnit.unit.{1}).toStackOver X).X)) ∧
      let j := (partition.piece PUnit.unit.{1}).inclusionOver X
      let pieceMap : StackOver.Hom ((partition.piece PUnit.unit.{1}).toStackOver X) B :=
        StackOver.Hom.mk' (j.left.vcomp pOver.left) (fun T x =>
          (StackOver.Hom.str_app pOver T _).trans (StackOver.Hom.str_app j T x))
      let pieceSquare :
          ((j.left ≫ pOver.left :
            ((partition.piece PUnit.unit.{1}).toStackOver X).X.toSchPseudofunctor ⟶
              B.X.toSchPseudofunctor)) ≅
          pieceMap.left ≫ (𝟙 B.X : StackInGroupoids.Hom B.X B.X) :=
        (Bicategory.rightUnitor _).symm
      IsObstructionBaseChangeSquare pOver pieceMap j (𝟙 B.toOver) pieceSquare := by
  classical
  set W : ClosedSubstack X.X := ClosedSubstack.top X.X with hWdef
  have hP : W.objects.prop = ⊤ := ClosedSubstack.top_objects_prop X.X
  haveI : W.objects.IsClosedUnderMapObj := W.isClosedUnderMapObj
  haveI : W.objects.IsClosedUnderIsomorphisms := W.isClosedUnderIsomorphisms
  set j : StackOver.Hom (W.toStackOver X) X := W.inclusionOver X with hjdef
  have hjEquiv : j.left.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    refine fun T => ?_
    change ((W.objects.ι).app (.mk (Opposite.op T))).toFunctor.IsEquivalence
    rw [Pseudofunctor.ObjectProperty.ι_app_toFunctor]
    exact ({ functor := (W.objects.prop (.mk (Opposite.op T))).ι
             inverse := { obj := fun y => ⟨y, by rw [hP]; trivial⟩
                          map := fun f => ObjectProperty.homMk f
                          map_id := fun y => rfl
                          map_comp := fun f g => rfl }
             unitIso := NatIso.ofComponents (fun y => Iso.refl _)
               (by intros; apply ObjectProperty.hom_ext; simp)
             counitIso := NatIso.ofComponents (fun y => Iso.refl _) (by intros; simp)
             functor_unitIso_comp := fun y => by simp } :
            CategoryTheory.Equivalence (W.objects.prop (.mk (Opposite.op T))).FullSubcategory
              (X.X.toSchPseudofunctor.obj (.mk (Opposite.op T)))).isEquivalence_functor
  obtain ⟨u, huEquiv, ⟨iso1⟩, ⟨iso2⟩⟩ :=
    StackOver.exists_inverse_of_isFiberwiseEquiv j hjEquiv
  refine ⟨{ piece := fun _ => W, isOpen := ?_, disjoint := ?_, covers := ?_ },
    rfl, hjEquiv, u, huEquiv, ⟨iso1⟩, ⟨iso2⟩, ?_⟩
  · intro i
    refine (representableOpenImmersion_iff _).mpr
      ⟨fun T => (W.toStackOver X).X.isGroupoid T, fun T => X.X.isGroupoid T, fun T t => ?_⟩
    let eqv (b : Scheme.{0}ᵒᵖ) :
        (CategoryTheory.Pseudofunctor.ofPresheaf.{0 + 1} (yoneda.obj T)).obj ⟨b⟩ ⥤
          Limits.CategoricalPullback (W.objects.ι.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun y =>
          { fst := ⟨(t.app ⟨b⟩).toFunctor.obj y, by rw [hP]; trivial⟩
            snd := y
            iso := Iso.refl _ }
        map := fun {y₁ y₂} k =>
          { fst := ObjectProperty.homMk ((t.app ⟨b⟩).toFunctor.map k)
            snd := k
            w := by
              erw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
              rfl }
        map_id := fun y => by
          apply Limits.CategoricalPullback.hom_ext
          · exact ObjectProperty.hom_ext _ (CategoryTheory.Functor.map_id _ _)
          · rfl
        map_comp := fun {y₁ y₂ y₃} k₁ k₂ => by
          apply Limits.CategoricalPullback.hom_ext
          · exact ObjectProperty.hom_ext _ (CategoryTheory.Functor.map_comp _ _ _)
          · rfl }
    let R : SpaceRep (W.inclusionOver X).left t :=
      { space := yoneda.obj T
        isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj T
        equiv := eqv
        isEquivalence := fun b =>
          ({ functor := eqv b
             inverse := Limits.CategoricalPullback.π₂ _ _
             unitIso := NatIso.ofComponents (fun y => Iso.refl y) (by
               intros
               erw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
               rfl)
             counitIso := NatIso.ofComponents
               (fun p => Limits.CategoricalPullback.mkIso
                 (ObjectProperty.isoMk _ p.iso.symm) (Iso.refl p.snd) (by
                   change p.iso.inv ≫ p.iso.hom = 𝟙 _ ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 p.snd)
                   rw [p.iso.inv_hom_id, CategoryTheory.Functor.map_id,
                     CategoryTheory.Category.id_comp]))
               (by
                 intro p q m
                 apply Limits.CategoricalPullback.hom_ext
                 · apply ObjectProperty.hom_ext
                   have hw : (W.objects.ι.app ⟨b⟩).toFunctor.map m.fst ≫ q.iso.hom =
                     p.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map m.snd := m.w
                   have hw' : m.fst.hom ≫ q.iso.hom =
                     p.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map m.snd := hw
                   refine (CategoryTheory.Iso.comp_inv_eq q.iso).mpr ?_
                   change (t.app ⟨b⟩).toFunctor.map m.snd =
                     (p.iso.inv ≫ m.fst.hom) ≫ q.iso.hom
                   calc (t.app ⟨b⟩).toFunctor.map m.snd
                       = 𝟙 _ ≫ (t.app ⟨b⟩).toFunctor.map m.snd :=
                         (CategoryTheory.Category.id_comp _).symm
                     _ = (p.iso.inv ≫ p.iso.hom) ≫ (t.app ⟨b⟩).toFunctor.map m.snd :=
                         by rw [p.iso.inv_hom_id]
                     _ = p.iso.inv ≫ (p.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map m.snd) :=
                         CategoryTheory.Category.assoc _ _ _
                     _ = p.iso.inv ≫ (m.fst.hom ≫ q.iso.hom) :=
                         congrArg (fun x => p.iso.inv ≫ x) hw'.symm
                     _ = (p.iso.inv ≫ m.fst.hom) ≫ q.iso.hom :=
                         (CategoryTheory.Category.assoc _ _ _).symm
                 · change m.snd ≫ 𝟙 q.snd = 𝟙 p.snd ≫ m.snd
                   rw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp])
             functor_unitIso_comp := fun y => by
               apply Limits.CategoricalPullback.hom_ext
               · apply ObjectProperty.hom_ext
                 change (t.app ⟨b⟩).toFunctor.map (𝟙 y) ≫ 𝟙 _ = 𝟙 _
                 calc (t.app ⟨b⟩).toFunctor.map (𝟙 y) ≫ 𝟙 _
                     = 𝟙 _ ≫ 𝟙 _ := congrArg (· ≫ 𝟙 _) (CategoryTheory.Functor.map_id _ _)
                   _ = 𝟙 _ := CategoryTheory.Category.comp_id _
               · change 𝟙 y ≫ 𝟙 y = 𝟙 y
                 exact CategoryTheory.Category.comp_id _ } :
            Equivalence ((CategoryTheory.Pseudofunctor.ofPresheaf.{0 + 1}
              (yoneda.obj T)).obj ⟨b⟩)
              (Limits.CategoricalPullback (W.objects.ι.app ⟨b⟩).toFunctor
                (t.app ⟨b⟩).toFunctor)).isEquivalence_functor
        naturality := fun {b b'} u =>
          NatIso.ofComponents
            (fun y =>
              Limits.CategoricalPullback.mkIso
                (ObjectProperty.isoMk _ ((Cat.Hom.toNatIso (t.naturality u.toLoc)).app y))
                (Iso.refl _)
                (by
                  simp only [TauCeti.Stack.twoFiberProduct.map, twoFibreProductCospan, eqv]
                  simp [CatCommSq.iso, Cat.Hom.toNatIso]
                  let y' : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ := y
                  change (Cat.Hom.toNatIso (t.naturality u.toLoc)).hom.app y' ≫
                      𝟙 _ ≫
                        (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
                          (𝟙 ((t.app ⟨b⟩).toFunctor.obj y')) ≫
                        (Cat.Hom.toNatIso (t.naturality u.toLoc)).inv.app y' =
                      𝟙 _ ≫
                        (t.app ⟨b'⟩).toFunctor.map
                          (𝟙 (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj y'))
                  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                    CategoryTheory.Category.id_comp, CategoryTheory.Category.id_comp]
                  erw [CategoryTheory.Category.id_comp]
                  exact (Cat.Hom.toNatIso (t.naturality u.toLoc)).hom_inv_id_app y'))
            (by
              intro y₁ y₂ k
              apply Limits.CategoricalPullback.hom_ext
              · apply ObjectProperty.hom_ext
                exact (Cat.Hom.toNatIso (t.naturality u.toLoc)).hom.naturality k
              · change ((CategoryTheory.Pseudofunctor.ofPresheaf.{0 + 1}
                    (yoneda.obj T)).map u.toLoc).toFunctor.map k ≫ 𝟙 _ =
                  𝟙 _ ≫ ((CategoryTheory.Pseudofunctor.ofPresheaf.{0 + 1}
                    (yoneda.obj T)).map u.toLoc).toFunctor.map k
                rw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]) }
    refine ⟨R, T, Iso.refl _, ?_⟩
    have hto : R.toBase = 𝟙 (yoneda.obj T) := by
      ext b x
      rfl
    change IsOpenImmersion (yoneda.preimage ((Iso.refl (yoneda.obj T)).inv ≫ R.toBase))
    rw [hto]
    simp only [Iso.refl_inv, CategoryTheory.Category.comp_id]
    rw [CategoryTheory.Functor.preimage_id]
    infer_instance
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · have hfun : (points_map_continuous (W.inclusionOver X).left).choose = W.pointsMap := by
      apply (points_map_continuous_existsUnique (W.inclusionOver X).left).unique
      · exact (points_map_continuous (W.inclusionOver X).left).choose_spec
      · have hcont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology W.toStack)
            (dmFiniteTypeProperStacks.pointsTopology X.X) W.pointsMap :=
          @Topology.IsEmbedding.continuous _ _ _
            (dmFiniteTypeProperStacks.pointsTopology W.toStack)
            (dmFiniteTypeProperStacks.pointsTopology X.X) W.pointsMap_embedding
        refine ⟨hcont, fun T t s => ?_⟩
        simp only [dmFiniteTypeProperStacks_pointOfScheme]
        exact ClosedSubstack.pointsMap_ofScheme X W T t s
    show (⋃ _ : PUnit.{1},
      Set.range (points_map_continuous (W.inclusionOver X).left).choose :
        Set (StackPoints X.X)) = Set.univ
    ext y
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨x, hx⟩ := ClosedSubstack.pointsMap_surjective_of_objects_top W hP y
    exact ⟨PUnit.unit, x, by rw [hfun]; exact hx⟩
  · let pieceMap : StackOver.Hom (W.toStackOver X) B :=
      StackOver.Hom.mk' (j.left.vcomp pOver.left) (fun T x =>
        (StackOver.Hom.str_app pOver T _).trans (StackOver.Hom.str_app j T x))
    have hEquivSq : ∀ U,
        ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (pOver.left.app ⟨U⟩).toFunctor ((Over.Hom.left (𝟙 B.toOver)).app ⟨U⟩).toFunctor
          ((W.toStackOver X).X.toSchPseudofunctor.obj ⟨U⟩)).obj
          ({ fst := (j.left.app ⟨U⟩).toFunctor
             snd := (pieceMap.left.app ⟨U⟩).toFunctor
             iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
               (Bicategory.rightUnitor (j.left ≫ pOver.left)).symm ⟨U⟩) } :
            CategoricalPullback.CatCommSqOver (pOver.left.app ⟨U⟩).toFunctor
              ((Over.Hom.left (𝟙 B.toOver)).app ⟨U⟩).toFunctor
              ((W.toStackOver X).X.toSchPseudofunctor.obj ⟨U⟩))).IsEquivalence := by
      intro U
      have hbId : (Over.Hom.left (𝟙 B.toOver)).IsFiberwiseEquiv :=
        (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2
          fun T => inferInstanceAs (CategoryTheory.Functor.id _).IsEquivalence
      have : ((Over.Hom.left (𝟙 B.toOver)).app ⟨U⟩).toFunctor.IsEquivalence :=
        (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 hbId U.unop
      have : (j.left.app ⟨U⟩).toFunctor.IsEquivalence :=
        (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 hjEquiv U.unop
      have : IsGroupoid (B.X.toSchPseudofunctor.obj ⟨U⟩) := B.X.isGroupoid U.unop
      have : (((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (pOver.left.app ⟨U⟩).toFunctor ((Over.Hom.left (𝟙 B.toOver)).app ⟨U⟩).toFunctor
          ((W.toStackOver X).X.toSchPseudofunctor.obj ⟨U⟩)).obj
          ({ fst := (j.left.app ⟨U⟩).toFunctor
             snd := (pieceMap.left.app ⟨U⟩).toFunctor
             iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
               (Bicategory.rightUnitor (j.left ≫ pOver.left)).symm ⟨U⟩) } :
            CategoricalPullback.CatCommSqOver (pOver.left.app ⟨U⟩).toFunctor
              ((Over.Hom.left (𝟙 B.toOver)).app ⟨U⟩).toFunctor
              ((W.toStackOver X).X.toSchPseudofunctor.obj ⟨U⟩))) ⋙
        CategoricalPullback.π₁ (pOver.left.app ⟨U⟩).toFunctor
          ((Over.Hom.left (𝟙 B.toOver)).app ⟨U⟩).toFunctor).IsEquivalence :=
        inferInstanceAs ((j.left.app ⟨U⟩).toFunctor.IsEquivalence)
      exact Functor.isEquivalence_of_comp_right _
        (CategoricalPullback.π₁ (pOver.left.app ⟨U⟩).toFunctor
          ((Over.Hom.left (𝟙 B.toOver)).app ⟨U⟩).toFunctor)
    refine ⟨{
      isGroupoidValued_source := fun T => X.X.isGroupoid T
      isGroupoidValued_target := fun T => B.X.isGroupoid T
      isGroupoidValued_base := fun T => B.X.isGroupoid T
      apex := (W.toStackOver X).X.toSchPseudofunctor
      fst := j.left
      snd := pieceMap.left
      comm := (Bicategory.rightUnitor _).symm
      isEquivalence := hEquivSq }, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

end HodgeAtoms.Stack

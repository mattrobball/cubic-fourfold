module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Constructible
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.lift_field_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.map_ofObj
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The image in `|Z|` of a representable open immersion `Y ⟶ Z` of stacks is open. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.generic_stabilizer_order.range_isOpen"]
theorem representableOpenImmersion_points_range_isOpen {Y Z : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom Y Z)
    (hφ : representableOpenImmersion Z.toSchPseudofunctor Y.toSchPseudofunctor φ)
    (f : dmFiniteTypeProperStacks.points Y → dmFiniteTypeProperStacks.points Z)
    (hf : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y) (s : T),
      f (dmFiniteTypeProperStacks.pointOfScheme Y T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Z T (Pseudofunctor.StrongTrans.vcomp t φ) s) :
    @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Z) (Set.range f) := by
  have hgen := points_map_ofObj φ f hf
  have hlift := representableOpenImmersion_lift_field_point φ hφ f hf
  show @IsOpen _ (StackPoints.instTopologicalSpace Z) (Set.range f)
  simp only [isOpen_iSup_iff, isOpen_coinduced]
  intro U p
  obtain ⟨-, -, hrep⟩ := hφ
  obtain ⟨R, V, e, hι⟩ := hrep U p
  set ι : V ⟶ U := yoneda.preimage (e.inv ≫ R.toBase) with hιdef
  -- isomorphic objects of `Z` give the same points
  have ofObj_iso : ∀ {T : Scheme.{u}} {z z' : Z.toSchPseudofunctor.obj ⟨op T⟩} (_ : z ≅ z')
      (s : T), StackPoints.ofObj z s = StackPoints.ofObj z' s := by
    intro T z z' i s
    apply Quot.sound
    exact ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _,
      ⟨(Z.toSchPseudofunctor.map (𝟙 (Spec (T.residueField s))).op.toLoc).toFunctor.mapIso
        ((Z.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.mapIso i)⟩⟩
  have mapComp : ∀ {A B T : Scheme.{u}} (g₁ : A ⟶ B) (g₂ : B ⟶ T)
      (z : Z.toSchPseudofunctor.obj ⟨op T⟩),
      (Z.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj
          ((Z.toSchPseudofunctor.map g₂.op.toLoc).toFunctor.obj z) ≅
        (Z.toSchPseudofunctor.map (g₁ ≫ g₂).op.toLoc).toFunctor.obj z :=
    fun g₁ g₂ z =>
      ((Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp g₂.op.toLoc g₁.op.toLoc)).app z).symm
  -- the point of `a` given by a pulled-back object is the point of `g a`
  have ofObj_map : ∀ {A T : Scheme.{u}} (g : A ⟶ T) (z : Z.toSchPseudofunctor.obj ⟨op T⟩) (a : A),
      StackPoints.ofObj ((Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj z) a =
        StackPoints.ofObj z (g a) := by
    intro A T g z a
    apply Quot.sound
    refine ⟨Spec (A.residueField a), ⟨A.residueField a, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      Spec.map (g.residueFieldMap a), ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId _)).app _ ≪≫ mapComp _ _ _ ≪≫
      eqToIso (by rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]) ≪≫
      (mapComp _ _ _).symm
  have discIso : ∀ {A : Scheme.{u}} {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨op A⟩},
      pt (yoneda.obj U) M = pt (yoneda.obj U) N → (M ≅ N) := fun h =>
    ⟨homOfEq (yoneda.obj U) h, homOfEq (yoneda.obj U) h.symm, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩
  have pnat : ∀ {A : Scheme.{u}} (g : A ⟶ U),
      (p.app ⟨op A⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (A ⟶ U)) from ⟨⟨g⟩⟩) ≅
        (Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          ((p.app ⟨op U⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) :=
    fun g => (p.app _).toFunctor.mapIso (discIso (by exact Category.comp_id g)) ≪≫
      (Cat.Hom.toNatIso (p.naturality g.op.toLoc)).app _
  have hιapp : ∀ {A : Scheme.{u}} (x : R.space.obj (op A)),
      e.hom.app (op A) x ≫ ι = R.toBase.app (op A) x := by
    intro A x
    rw [show e.hom.app (op A) x ≫ ι = (yoneda.map ι).app (op A) (e.hom.app (op A) x) from rfl,
      hιdef, Functor.map_preimage]
    simp
  have key : StackPoints.ofScheme p ⁻¹' Set.range f = Set.range ι := by
    ext s
    constructor
    · rintro ⟨ξ, hξ⟩
      let c := U.fromSpecResidueField s
      let b : Scheme.{u}ᵒᵖ := op (Spec (U.residueField s))
      let w : Z.toSchPseudofunctor.obj ⟨op (Spec (U.residueField s))⟩ :=
        (Z.toSchPseudofunctor.map c.op.toLoc).toFunctor.obj
          ((p.app ⟨op U⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
      obtain ⟨x, ⟨hx⟩⟩ := hlift (U.residueField s) w ⟨ξ, hξ⟩
      let P : Limits.CategoricalPullback (φ.app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor :=
        ⟨x, (show ULift.{u + 1} (Discrete (Spec (U.residueField s) ⟶ U)) from ⟨⟨c⟩⟩),
          hx ≪≫ (pnat c).symm⟩
      have := R.isEquivalence b
      let r := (R.equiv b).objPreimage P
      have hr : R.toBase.app b r.down.as = c :=
        hom_eq (yoneda.obj U) ((R.equiv b).objObjPreimageIso P).hom.snd
      let g : Spec (U.residueField s) ⟶ V := e.hom.app b r.down.as
      refine ⟨g (IsLocalRing.closedPoint _), ?_⟩
      have hc : g ≫ ι = c := (hιapp _).trans hr
      rw [show ι (g (IsLocalRing.closedPoint _)) = (g ≫ ι) (IsLocalRing.closedPoint _) from rfl, hc]
      exact Scheme.fromSpecResidueField_apply _ _
    · rintro ⟨v, rfl⟩
      let b : Scheme.{u}ᵒᵖ := op V
      have := R.isEquivalence b
      let r0 : R.space.obj b := e.inv.app b (𝟙 V)
      let P := (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨r0⟩⟩)
      have hsnd : pt (yoneda.obj U) P.snd = pt (yoneda.obj U)
          (show (schemeStack U).toSchPseudofunctor.obj ⟨op V⟩ from
            (show ULift.{u + 1} (Discrete (V ⟶ U)) from ⟨⟨ι⟩⟩)) := by
        have h2 : e.hom.app b r0 = 𝟙 V := by
          simp only [r0]
          rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id_app]
          rfl
        have := hιapp r0
        rw [h2, Category.id_comp] at this
        exact this.symm
      refine ⟨StackPoints.ofObj P.fst v, ?_⟩
      rw [hgen, ofObj_iso (P.iso ≪≫ (p.app ⟨b⟩).toFunctor.mapIso (discIso hsnd) ≪≫ pnat ι) v,
        ofObj_map]
      rfl
  rw [key]
  exact ι.isOpenEmbedding.isOpen_range

end HodgeAtoms.Stack.IntegralSubstack

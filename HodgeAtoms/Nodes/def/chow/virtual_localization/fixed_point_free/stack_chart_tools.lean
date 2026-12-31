module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.Basic
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.cartesian_groupoid
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry Stacks.Groupoids
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open StacksBridge
universe u

/-- An object over the spectrum of a field represents the point it assigns to each point of the
spectrum. -/
theorem ofObj_eq_mk_of_isSpecOfField {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (hT : IsSpecOfField T) (z : X.toSchPseudofunctor.obj ⟨op T⟩) (t : T) :
    StackPoints.ofObj z t = (Quot.mk _ ⟨T, hT, z⟩ : StackPoints X) := by
  rw [StackPoints.ofObj_eq_quot_mk]
  exact Quot.sound ⟨Spec (T.residueField t), ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    𝟙 _, T.fromSpecResidueField t,
    ⟨(Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨op (Spec (T.residueField t))⟩)).app _⟩⟩

/-- Composing a square over a base with a map into its corner. -/
theorem nonempty_vcomp_iso_of_isTwoCartesian {P A B C D : StackInGroupoids.{u}}
    {n : StackInGroupoids.Hom A B} {l : StackInGroupoids.Hom A C} {f : StackInGroupoids.Hom B D}
    {t : StackInGroupoids.Hom C D} (sq : IsTwoCartesian n l f t) (p : StackInGroupoids.Hom P A) :
    Nonempty (@Iso (P.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((p.vcomp n).vcomp f) ((p.vcomp l).vcomp t)) := by
  obtain ⟨sq', h₁, h₂, h₃⟩ := sq
  rw [strongTrans_vcomp_assoc, strongTrans_vcomp_assoc]
  exact ⟨Bicategory.whiskerLeftIso p (TwoCartesianSquareAt.mk sq' h₁ h₂ h₃).comm⟩

/-- A groupoid presenting the restriction of a chart to an open part of its source. -/
theorem exists_groupoid_of_open_square {S : Scheme.{u}} {U V R : Over S} (o : V ⟶ U)
    [IsOpenImmersion o.left] (a b : R ⟶ V) [Smooth a.left] [Smooth b.left] [QuasiCompact a.left]
    {Q : StackInGroupoids.{u}} (c : StackInGroupoids.Hom (schemeStack U.left) Q)
    (sq : IsTwoCartesian (schemeStackMap a.left) (schemeStackMap b.left)
      ((schemeStackMap o.left).vcomp c) ((schemeStackMap o.left).vcomp c)) :
    ∃ (G : GroupoidScheme S) (o' : G.objects ⟶ U), IsOpenImmersion o'.left ∧
      Set.range o'.left = Set.range o.left ∧ G.objects.hom = o'.left ≫ U.hom ∧
      IsTwoCartesian (schemeStackMap G.source.left) (schemeStackMap G.target.left)
        ((schemeStackMap o'.left).vcomp c) ((schemeStackMap o'.left).vcomp c) ∧
      QuasiCompact G.source.left ∧ Smooth G.source.left ∧ Smooth G.target.left := by
  obtain ⟨G, ho, ha, hs, ht⟩ := exists_groupoidScheme_of_isTwoCartesian a b _ sq
  subst ho
  subst ha
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp] at hs ht
  subst hs
  subst ht
  exact ⟨G, o, inferInstance, rfl, (Over.w o).symm, sq, inferInstance, inferInstance, inferInstance⟩

/-- The stabilizer of a groupoid of finite type over a separated scheme of objects is of
finite type. -/
theorem stabilizer_finiteType {S : Scheme.{u}} (G : GroupoidScheme S) [IsSeparated G.objects.hom]
    [LocallyOfFiniteType G.source.left] [QuasiCompact G.source.left] :
    LocallyOfFiniteType (stabilizer G).hom ∧ QuasiCompact (stabilizer G).hom := by
  have hp : (sourceTarget G).left ≫ (CartesianMonoidalCategory.snd G.objects G.objects).left =
      G.source.left :=
    (Over.comp_left _ _).symm.trans (congrArg (fun m : G.arrows ⟶ G.objects => m.left)
      (CartesianMonoidalCategory.lift_snd G.target G.source))
  have hsep : IsSeparated (CartesianMonoidalCategory.snd G.objects G.objects).left := by
    rw [Over.snd_left]
    infer_instance
  have hf : LocallyOfFiniteType (sourceTarget G).left := by
    have : LocallyOfFiniteType ((sourceTarget G).left ≫
        (CartesianMonoidalCategory.snd G.objects G.objects).left) := by rw [hp]; infer_instance
    exact locallyOfFiniteType_of_comp _ (CartesianMonoidalCategory.snd G.objects G.objects).left
  have hq : QuasiCompact (sourceTarget G).left := by
    have : QuasiCompact ((sourceTarget G).left ≫
        (CartesianMonoidalCategory.snd G.objects G.objects).left) := by rw [hp]; infer_instance
    exact QuasiCompact.of_comp _ (CartesianMonoidalCategory.snd G.objects G.objects).left
  have h := (IsPullback.of_hasPullback (sourceTarget G) (diagonal G)).map (Over.forget S)
  exact ⟨MorphismProperty.of_isPullback h hf, MorphismProperty.of_isPullback h hq⟩

/-- Precomposing with a map of stacks preserves isomorphic maps. -/
theorem nonempty_vcomp_left_iso {P A D : StackInGroupoids.{u}} (p : StackInGroupoids.Hom P A)
    {a b : StackInGroupoids.Hom A D}
    (h : Nonempty (@Iso (A.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory a b)) :
    Nonempty (@Iso (P.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (p.vcomp a) (p.vcomp b)) :=
  h.map fun e => Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) p e

/-- A chart over a base pulls back to a chart over the base along maps of schemes. -/
theorem nonempty_schemeStackMap_vcomp_iso {V W U S : Scheme.{u}} (v : V ⟶ W) (o : W ⟶ U)
    (h : U ⟶ S) {Q B : StackInGroupoids.{u}} (c : StackInGroupoids.Hom (schemeStack U) Q)
    (F : StackInGroupoids.Hom Q B) (t : StackInGroupoids.Hom (schemeStack S) B)
    (θ : Nonempty (@Iso ((schemeStack U).toSchPseudofunctor ⟶ B.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (c.vcomp F) ((schemeStackMap h).vcomp t))) :
    Nonempty (@Iso ((schemeStack V).toSchPseudofunctor ⟶ B.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (((schemeStackMap v).vcomp ((schemeStackMap o).vcomp c)).vcomp F)
      ((schemeStackMap (v ≫ o ≫ h)).vcomp t)) := by
  have h₁ : ((schemeStackMap v).vcomp ((schemeStackMap o).vcomp c)).vcomp F =
      (schemeStackMap v).vcomp ((schemeStackMap o).vcomp (c.vcomp F)) :=
    (strongTrans_vcomp_assoc _ _ _).trans
      (congrArg (fun q => (schemeStackMap v).vcomp q) (strongTrans_vcomp_assoc _ _ _))
  have h₂ : (schemeStackMap (v ≫ o ≫ h)).vcomp t =
      (schemeStackMap v).vcomp ((schemeStackMap o).vcomp ((schemeStackMap h).vcomp t)) := by
    rw [schemeStackMap_comp_eq v (o ≫ h), schemeStackMap_comp_eq o h]
    exact (strongTrans_vcomp_assoc _ _ _).trans
      (congrArg (fun q => (schemeStackMap v).vcomp q) (strongTrans_vcomp_assoc _ _ _))
  rw [h₁, h₂]
  exact nonempty_vcomp_left_iso _ (nonempty_vcomp_left_iso _ θ)

/-- A field-valued point isomorphic to the image of an object under a map of stacks has its class
in the range of the map on points. -/
theorem ofScheme_mem_range_of_iso {X Q : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Q)
    {T : Scheme.{u}} (hT : IsSpecOfField T) (c : StackInGroupoids.Hom (schemeStack T) Q)
    (q : X.toSchPseudofunctor.obj ⟨op T⟩)
    (e : (f.app ⟨op T⟩).toFunctor.obj q ≅ (c.app ⟨op T⟩).toFunctor.obj (mapObj (𝟙 T))) (x : T) :
    StackPoints.ofScheme c x ∈ Set.range (stackPointsMap f) := by
  refine ⟨Quot.mk _ ⟨T, hT, q⟩, ?_⟩
  rw [stackPointsMap_mk, StackPoints.ofScheme_eq_ofObj, ofObj_eq_mk_of_isSpecOfField hT]
  rw [mapObj_eq] at e
  exact Quot.sound ⟨T, hT, 𝟙 T, 𝟙 T, ⟨(Q.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.mapIso e⟩⟩

end HodgeAtoms.Stack

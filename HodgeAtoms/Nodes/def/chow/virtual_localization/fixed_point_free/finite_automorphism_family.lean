module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.equivariantInclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.action_cancel
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.split_torus_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.labelled_aut_scheme
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.labelled_power
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.labelled_fixed_object
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.fixed_point_over_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open StacksBridge HodgeAtoms.Nodes.«def».stack_layer.slice_extension
universe u v w z r

/-- A family of sets that maps injectively and naturally to the vertical automorphisms of a
family of labelled objects maps injectively and naturally to the points of a scheme representing
those automorphisms. -/
theorem exists_points_of_vertical_automorphisms {C : Type v} [Category.{w} C]
    {G : Cᵒᵖ ⥤ GrpCat.{r}} {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (A : CoherentGroupPresheafAction G F) (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {U : Scheme.{u}} (Z : (Over U)ᵒᵖ ⥤ A.action.Grothendieck) {E : Over U}
    (a : ∀ W : Over U, (W ⟶ E) → Aut (Z.obj (op W))) (ha : ∀ W, Function.Injective (a W))
    (hv : ∀ W t, (∃ x, a W x = t) ↔ t.asIso.hom.base.base = 𝟙 _)
    (hn : ∀ {W V : Over U} (f : V ⟶ W) (x : W ⟶ E),
      (a W x).asIso.hom ≫ Z.map f.op = Z.map f.op ≫ (a V (f ≫ x)).asIso.hom)
    (I : Over U → Type*)
    (res : ∀ (W : Over U) {V : Scheme.{u}} (g : V ⟶ W.left), I W → I (Over.mk (g ≫ W.hom)))
    (α : ∀ W : Over U, I W → Aut (Z.obj (op W))) (hα : ∀ W, Function.Injective (α W))
    (hαv : ∀ W i, (α W i).asIso.hom.base.base = 𝟙 _)
    (hαn : ∀ (W : Over U) {V : Scheme.{u}} (g : V ⟶ W.left) (i : I W),
      (α W i).asIso.hom ≫ Z.map (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W).op =
        Z.map (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W).op ≫
          (α (Over.mk (g ≫ W.hom)) (res W g i)).asIso.hom) :
    ∃ β : ∀ W : Over U, I W → (W ⟶ E), (∀ W, Function.Injective (β W)) ∧
      ∀ (W : Over U) {V : Scheme.{u}} (g : V ⟶ W.left) (i : I W),
        (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W) ≫ β W i =
          β (Over.mk (g ≫ W.hom)) (res W g i) := by
  choose β hβ using fun (W : Over U) (i : I W) => (hv W (α W i)).mpr (hαv W i)
  refine ⟨β, fun W i j h => hα W ?_, ?_⟩
  · rw [← hβ, ← hβ, h]
  · intro W V g i
    apply ha
    refine Aut.ext (Iso.ext ?_)
    refine action_groth_cancel_vertical A hF
      (Z.map (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W).op) _ _ ?_ ?_
    · exact ((hv _ _).mp ⟨_, rfl⟩).trans ((hv _ _).mp ⟨_, rfl⟩).symm
    · rw [← hn, hβ, hβ]
      exact hαn W g i

/-- A scheme with finitely many points, finite over a quasi-compact scheme of finite type over
a field, is finite over the field. -/
theorem isFinite_hom_of_finite_points {K : Type u} [Field K] {E H : Over (Spec (.of K))}
    (p : E ⟶ H) [IsFinite p.left] [LocallyOfFiniteType H.hom] [QuasiCompact H.hom]
    [Finite E.left] : IsFinite E.hom := by
  have h₁ : LocallyOfFiniteType E.hom := by rw [← Over.w p]; infer_instance
  have h₂ : QuasiCompact E.hom := by rw [← Over.w p]; infer_instance
  have h₃ : LocallyQuasiFinite E.hom := .of_finite_preimage_singleton _ fun _ => Set.toFinite _
  exact IsFinite.of_locallyQuasiFinite E.hom

/-- An object over the identity section of the total category of a coherent action is the
inclusion of a point of the fibre. -/
theorem exists_actionFiberInclusion_eq {C : Type v} [Category.{w} C]
    {G : Cᵒᵖ ⥤ GrpCat.{r}} {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (A : CoherentGroupPresheafAction G F) (U : C) (y : A.action.Grothendieck)
    (h : y.base = G.singleObjSection.toFunctor.obj (op U)) :
    ∃ x : F.obj ⟨op U⟩, (actionFiberInclusion A U).obj x = y := by
  obtain ⟨M, hM⟩ := actionFiberInclusion_lift A U ((Functor.const (Discrete PUnit.{1})).obj y) (by
    refine CategoryTheory.Functor.ext (fun _ => h) fun _ _ _ => ?_
    change 𝟙 _ = eqToHom h ≫ 𝟙 _ ≫ eqToHom h.symm
    rw [Category.id_comp, eqToHom_trans, eqToHom_refl])
  exact ⟨M.obj ⟨⟨⟩⟩, Functor.congr_obj hM ⟨⟨⟩⟩⟩

/-- Restricting the group of an action does not change the inclusion of a fibre. -/
theorem grothendieckPrecomp_actionFiberInclusion {C : Type v} [Category.{w} C]
    {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G) {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (A : CoherentGroupPresheafAction G F) (U : C) (x : F.obj ⟨op U⟩) :
    (grothendieckPrecomp (Grothendieck.map (Functor.whiskerRight ρ
      (forget₂ GrpCat MonCat ⋙ MonCat.toCat))) A.action).obj
        ((actionFiberInclusion (A.restrictGroup ρ) U).obj x) = (actionFiberInclusion A U).obj x := rfl

/-- A point of the ambient stack that is the value of an object fixed by a torus stage comes,
up to isomorphism, from the fixed stack. -/
theorem exists_fixed_lift_of_evaluate {k : Type u} [Field k] (D : TorusObstructionFixedData k)
    {U : Scheme.{u}} (b : U ⟶ Spec (.of k)) (i : TorusReparametrizations D.torus.val)
    (y : HomotopyFixedFiber i.overTarget D.space.action (Over.mk b))
    (x : D.ambient.stack.val.obj ⟨op (Over.mk b)⟩)
    (h : (HomotopyFixedFiber.evaluate i.overTarget D.space.action (Over.mk b)).obj y =
      (actionFiberInclusion D.space.action (Over.mk b)).obj x) :
    ∃ w : (StackOver.ofSlice D.fixed.stack.val D.fixed.stack.property.1
        D.fixed.stack.property.2).X.toSchPseudofunctor.obj ⟨op U⟩,
      Nonempty (((coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))
        D.fixed.stack D.fixed.action D.ambient.stack D.ambient.action
        D.equivariantInclusion).left.app ⟨op U⟩).toFunctor.obj w ≅
          (show (StackOver.ofSlice D.ambient.stack.val D.ambient.stack.property.1
            D.ambient.stack.property.2).X.toSchPseudofunctor.obj ⟨op U⟩
            from SliceExtension.mk (F := D.ambient.stack.val) b x)) := by
  let _ := (torusReparametrizations_isFiltered D.torus.property).1
  obtain ⟨z, ⟨e⟩⟩ := exists_fixed_point_over_evaluation D.fixedPresentation i b y x h
  have := D.inclusion.isEquivalence (op U)
  let w := (D.inclusion.comparison.left.app ⟨op U⟩).toFunctor.objPreimage z
  let e₁ := (D.inclusion.comparison.left.app ⟨op U⟩).toFunctor.objObjPreimageIso z
  refine ⟨w, ⟨?_⟩⟩
  let m := (D.inclusion.overEvaluation.hom.as.app ⟨op U⟩).toNatTrans.app w
  have hg : IsGroupoid ((StackOver.ofSlice D.ambient.stack.val D.ambient.stack.property.1
      D.ambient.stack.property.2).X.toSchPseudofunctor.obj ⟨op U⟩) :=
    sliceExtension_isGroupoid D.ambient.stack.property.1 U
  have hm : IsIso m := IsGroupoid.all_isIso m
  exact @asIso _ _ _ _ m hm ≪≫ (D.fixedPresentation.toOriginalOver.left.app ⟨op U⟩).toFunctor.mapIso e₁ ≪≫ e

variable {k : Type u} [Field k]

local notation "T1" => TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))

/-- The automorphisms of a family of labelled objects over an algebraically closed field are
points of a finite scheme, unless some positive power of every label lifts to an automorphism. -/
theorem finite_points_or_labelled_power (X : FppfSliceStack (Spec (.of k)))
    (hX : IsSeparatedDMFiniteType (StackOver.ofSlice X.val X.property.1 X.property.2))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T1) X.val)
    {K : Type u} [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ Spec (.of k))
    (Z : (Over (Spec (.of K)))ᵒᵖ ⥤ A.action.Grothendieck)
    (hZ : Z ⋙ Pseudofunctor.Grothendieck.forget A.action =
      (Over.map b).op ⋙ (yonedaGrp.obj T1).singleObjSection.toFunctor)
    (I : Over (Spec (.of K)) → Type*)
    (res : ∀ (W : Over (Spec (.of K))) {V : Scheme.{u}} (g : V ⟶ W.left),
      I W → I (Over.mk (g ≫ W.hom)))
    (α : ∀ W : Over (Spec (.of K)), I W → Aut (Z.obj (op W)))
    (hα : ∀ W, Function.Injective (α W))
    (hαv : ∀ W i, (α W i).asIso.hom.base.base = 𝟙 _)
    (hαn : ∀ (W : Over (Spec (.of K))) {V : Scheme.{u}} (g : V ⟶ W.left) (i : I W),
      (α W i).asIso.hom ≫ Z.map (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W).op =
        Z.map (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W).op ≫
          (α (Over.mk (g ≫ W.hom)) (res W g i)).asIso.hom) :
    (∃ (E : Over (Spec (.of K))) (_ : IsFinite E.hom)
      (β : ∀ W : Over (Spec (.of K)), I W → (W ⟶ E)), (∀ W, Function.Injective (β W)) ∧
      ∀ (W : Over (Spec (.of K))) {V : Scheme.{u}} (g : V ⟶ W.left) (i : I W),
        (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W) ≫ β W i =
          β (Over.mk (g ≫ W.hom)) (res W g i)) ∨
    ∃ (n : ℕ) (_ : 0 < n)
      (σ : ∀ W : Over (Spec (.of K)),
        (yonedaGrp.obj T1).obj (op ((Over.map b).obj W)) →* Aut (Z.obj (op W))),
      (∀ {W V : Over (Spec (.of K))} (f : V ⟶ W)
        (g : (yonedaGrp.obj T1).obj (op ((Over.map b).obj W))),
        (σ W g).asIso.hom ≫ Z.map f.op =
          Z.map f.op ≫ (σ V ((yonedaGrp.obj T1).map ((Over.map b).map f).op g)).asIso.hom) ∧
      ∀ (W : Over (Spec (.of K))) (g : (yonedaGrp.obj T1).obj (op ((Over.map b).obj W))),
        (σ W g).asIso.hom.base = eqToHom (Functor.congr_obj hZ (op W)) ≫
          singleObjSectionLabel (P := yonedaGrp.obj T1) (op ((Over.map b).obj W)) (g ^ n) ≫
          eqToHom (Functor.congr_obj hZ (op W)).symm := by
  obtain ⟨e, he⟩ := HomotopyFixedFiber.exists_split_torus_points b
  obtain ⟨E, p, a, hpf, hpu, ha, hav, han, hal⟩ := exists_labelled_aut_scheme X hX A b
    (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin 1))) e he Z hZ
  obtain hfin | h := HomotopyFixedFiber.finite_or_exists_labelled_power A X.property.1
    (Over.map b) e he Z (fun W => Functor.congr_obj hZ (op W)) p a ha hav han hal
  swap
  · exact Or.inr h
  have hE : IsFinite E.hom := isFinite_hom_of_finite_points p
  obtain ⟨β, hβ, hβn⟩ := exists_points_of_vertical_automorphisms A X.property.1 Z a ha hav han
    I res α hα hαv hαn
  exact Or.inl ⟨E, hE, β, hβ, hβn⟩

/-- A family of labelled objects for an action restricted along an isogeny from a split torus,
whose objects admit automorphisms lifting a positive power of every label, has its value over the
base in the image of an object fixed by a torus stage. -/
theorem exists_evaluate_eq_of_labelled_power {S : Scheme.{u}} {T T' : Grp (Over S)}
    (hT' : IsSplitTorusOver T') (ρ : T' ⟶ T) (hρ : TauCeti.GroupScheme.IsIsogeny ρ)
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) F) {U : Scheme.{u}} (b : U ⟶ S)
    (Z : (Over U)ᵒᵖ ⥤ (A.restrictGroup (yonedaGrp.map ρ)).action.Grothendieck)
    (hZ : Z ⋙ Pseudofunctor.Grothendieck.forget (A.restrictGroup (yonedaGrp.map ρ)).action =
      (Over.map b).op ⋙ (yonedaGrp.obj T').singleObjSection.toFunctor)
    (n : ℕ) (hn : 0 < n)
    (σ : ∀ W : Over U, (yonedaGrp.obj T').obj (op ((Over.map b).obj W)) →* Aut (Z.obj (op W)))
    (hσ : ∀ {W V : Over U} (f : V ⟶ W) (g : (yonedaGrp.obj T').obj (op ((Over.map b).obj W))),
      (σ W g).asIso.hom ≫ Z.map f.op =
        Z.map f.op ≫ (σ V ((yonedaGrp.obj T').map ((Over.map b).map f).op g)).asIso.hom)
    (hl : ∀ (W : Over U) (g : (yonedaGrp.obj T').obj (op ((Over.map b).obj W))),
      (σ W g).asIso.hom.base = eqToHom (Functor.congr_obj hZ (op W)) ≫
        singleObjSectionLabel (P := yonedaGrp.obj T') (op ((Over.map b).obj W)) (g ^ n) ≫
        eqToHom (Functor.congr_obj hZ (op W)).symm) :
    ∃ x : F.obj ⟨op (Over.mk b)⟩,
      (actionFiberInclusion (A.restrictGroup (yonedaGrp.map ρ)) (Over.mk b)).obj x =
        Z.obj (op (Over.mk (𝟙 U))) ∧
      ∃ (i : TorusReparametrizations T) (y : HomotopyFixedFiber i.overTarget A (Over.mk b)),
        (HomotopyFixedFiber.evaluate i.overTarget A (Over.mk b)).obj y =
          (actionFiberInclusion A (Over.mk b)).obj x := by
  obtain ⟨i, y, hy⟩ := HomotopyFixedFiber.exists_fixed_object_of_labelled_power hT' ρ hρ A b
    Z hZ n hn σ hσ hl
  have hmk : (Over.map b).obj (Over.mk (𝟙 U)) = Over.mk b :=
    congrArg Over.mk (Category.id_comp b)
  obtain ⟨x, hx⟩ := exists_actionFiberInclusion_eq (A.restrictGroup (yonedaGrp.map ρ)) (Over.mk b)
    (Z.obj (op (Over.mk (𝟙 _)))) ((Functor.congr_obj hZ _).trans
      (congrArg (fun V => (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op V)) hmk))
  refine ⟨x, hx, i, y, hy.trans ?_⟩
  rw [← hx]
  exact grothendieckPrecomp_actionFiberInclusion _ _ _ _

end HodgeAtoms.Stack

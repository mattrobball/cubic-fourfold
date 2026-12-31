module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_dimension_at_point
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.map_isoClass
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.exists_isoClass_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Local dimension of an algebraic space at a point is invariant under an isomorphism of
presheaves of sets. -/
theorem hasSpaceDimensionAt_of_presheaf_iso {X Y : SchemePresheaf.{u}} (e : X ≅ Y)
    {K : Type u} [Field K] [IsAlgClosed K] (ξ : X.obj (op (Spec (CommRingCat.of K)))) {b : ℕ}
    (h : HasSpaceDimensionAt X (Points.mk ⟨Spec (CommRingCat.of K),
      IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), ξ⟩) b) :
    HasSpaceDimensionAt Y (Points.mk ⟨Spec (CommRingCat.of K),
      IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K),
      e.hom.app (op (Spec (CommRingCat.of K))) ξ⟩) b := by
  obtain ⟨π, v, hv, hd⟩ := h
  let π' : EtalePresentation Y := ⟨π.U, π.a ≫ e.hom, π.isEtaleAtlas.comp_iso e⟩
  refine ⟨π', v, ?_, hd⟩
  rw [pointsMap_comp, hv, Points.map_mk]

/-- The representing algebraic space of a 2-fibre product of scheme stacks is isomorphic, as a
presheaf, to the presheaf of isomorphism classes of its fibres, with the map on points sending
a point to the class of its pullback object. -/
theorem spaceRep_space_iso_coproductFibreIsoPresheaf_formula {S T' : Scheme.{u}}
    {X : StackInGroupoids.{u}}
    (a : (schemeStack S).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (t : (schemeStack T').toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (R : SpaceRep a t) :
    ∃ e : R.space ≅ coproductFibreIsoPresheaf a t,
      ∀ (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b),
        e.hom.app b x =
          isoClass (fun {_ _} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t v)
            (fun b => twoFibreProductMapId a t b)
            (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso a t v w (v ≫ w) rfl)
            (R.objOf x) := by
  classical
  let classOf {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
      (coproductFibreIsoPresheaf a t).obj b :=
    isoClass (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t v)
      (fun b => twoFibreProductMapId a t b)
      (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso a t v w (v ≫ w) rfl) c
  let φapp (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b) :
      (coproductFibreIsoPresheaf a t).obj b :=
    classOf (R.objOf x)
  let ψapp (b : Scheme.{u}ᵒᵖ) (y : (coproductFibreIsoPresheaf a t).obj b) :
      R.space.obj b :=
    R.pointOf (coproductFibreObjOfIsoClass a t y)
  have hφψ : ∀ (b : Scheme.{u}ᵒᵖ) (y : (coproductFibreIsoPresheaf a t).obj b),
      φapp b (ψapp b y) = y := by
    intro b y
    have hiso : Nonempty (R.objOf (R.pointOf (coproductFibreObjOfIsoClass a t y)) ≅
        coproductFibreObjOfIsoClass a t y) :=
      (R.pointOf_eq_iff).mp (R.pointOf_objOf _)
    have h1 : φapp b (ψapp b y) =
        classOf (coproductFibreObjOfIsoClass a t y) :=
      (isoClass_eq_iff _ _ _).mpr hiso
    rw [h1]
    exact isoClass_coproductFibreObjOfIsoClass a t y
  have hψφ : ∀ (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b), ψapp b (φapp b x) = x := by
    intro b x
    have hclass : classOf (coproductFibreObjOfIsoClass a t (φapp b x)) = φapp b x :=
      isoClass_coproductFibreObjOfIsoClass a t (φapp b x)
    have hiso : Nonempty (coproductFibreObjOfIsoClass a t (φapp b x) ≅ R.objOf x) :=
      (isoClass_eq_iff _ _ _).mp hclass
    exact ((R.pointOf_eq_iff).mpr hiso).trans (R.pointOf_objOf x)
  have hφnat : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') (x : R.space.obj b),
      (coproductFibreIsoPresheaf a t).map w (φapp b x) =
        φapp b' ((R.space.map w) x) := by
    intro b b' w x
    have hmap : (coproductFibreIsoPresheaf a t).map w (φapp b x) =
        classOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t w).obj (R.objOf x)) :=
      map_isoClass _ _ _ w _
    rw [hmap]
    have hiso : Nonempty
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t w).obj (R.objOf x) ≅
          R.objOf ((R.space.map w) x)) := by
      apply (R.pointOf_eq_iff).mp
      rw [R.pointOf_restrict, R.pointOf_objOf, R.pointOf_objOf]
    exact (isoClass_eq_iff _ _ _).mpr hiso
  let hom : R.space ⟶ coproductFibreIsoPresheaf a t :=
    { app := fun b => TypeCat.ofHom (φapp b)
      naturality := fun {b b'} w => by
        apply ConcreteCategory.hom_ext
        intro x
        change φapp b' ((R.space.map w) x) =
          (coproductFibreIsoPresheaf a t).map w (φapp b x)
        exact (hφnat w x).symm }
  let inv : coproductFibreIsoPresheaf a t ⟶ R.space :=
    { app := fun b => TypeCat.ofHom (ψapp b)
      naturality := fun {b b'} w => by
        apply ConcreteCategory.hom_ext
        intro y
        change ψapp b' ((coproductFibreIsoPresheaf a t).map w y) =
          (R.space.map w) (ψapp b y)
        have h1 := hφnat w (ψapp b y)
        rw [hφψ b y] at h1
        rw [h1, hψφ b' (R.space.map w (ψapp b y))] }
  refine ⟨Iso.mk hom inv ?_ ?_, fun b x => rfl⟩
  · ext b y
    exact hψφ b y
  · ext b y
    exact hφψ b y

end HodgeAtoms.Stack

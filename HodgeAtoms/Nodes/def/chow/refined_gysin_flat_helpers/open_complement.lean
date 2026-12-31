module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_fields
public import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.zero_fibre

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If a closed substack is the preimage of another one, the open complements form a
2-Cartesian square. -/
theorem exists_openComplement_isTwoCartesian {B : Scheme.{u}} (X Y : StackOver B)
    (m : StackOver.Hom X Y) (C : ClosedSubstack Y.X) (C₁ : ClosedSubstack X.X)
    (h : ∀ (S : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op S⟩),
      C₁.objects.prop ⟨op S⟩ x ↔
        C.objects.prop ⟨op S⟩ ((m.left.app ⟨op S⟩).toFunctor.obj x)) :
    ∃ mU : StackOver.Hom (C₁.openComplement X).1 (C.openComplement Y).1,
      IsTwoCartesian mU.left (C₁.openComplement X).2.left (C.openComplement Y).2.left m.left := by
  let P := C.openComplementObjects Y.X
  let P₁ := C₁.openComplementObjects X.X
  have hC : ∀ S : Scheme.{u}, (C.objects.prop ⟨op S⟩).IsClosedUnderIsomorphisms := fun S =>
    C.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
  have hP : ∀ T : LocallyDiscrete Scheme.{u}ᵒᵖ, (P.prop T).IsClosedUnderIsomorphisms :=
    fun T => CategoryTheory.Pseudofunctor.ObjectProperty.IsClosedUnderIsomorphisms.isClosedUnderIsomorphisms
      T
  have hmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj T),
      P₁.prop T x ↔ P.prop T ((m.left.app T).toFunctor.obj x) := by
    intro T x
    have key : ∀ (K : Type u) [Field K] (f : Spec (.of K) ⟶ T.as.unop),
        C₁.objects.prop ⟨op (Spec (.of K))⟩ ((X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x)
          ↔ C.objects.prop ⟨op (Spec (.of K))⟩
            ((Y.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              ((m.left.app T).toFunctor.obj x)) := by
      intro K _ f
      have := hC (Spec (.of K))
      have e := (Cat.Hom.toNatIso (m.left.naturality f.op.toLoc)).app x
      refine (h _ _).trans ⟨fun hx => ?_, fun hx => ?_⟩
      · exact (C.objects.prop _).prop_of_iso e hx
      · exact (C.objects.prop _).prop_of_iso e.symm hx
    exact ⟨fun hx K _ f hf => hx K f ((key K f).2 hf),
      fun hx K _ f hf => hx K f ((key K f).1 hf)⟩
  let ι : StackInGroupoids.Hom (C.openComplement Y).1.X Y.X := (C.openComplement Y).2.left
  let ι₁ : StackInGroupoids.Hom (C₁.openComplement X).1.X X.X := (C₁.openComplement X).2.left
  let k : StackInGroupoids.Hom (C₁.openComplement X).1.X (C.openComplement Y).1.X :=
    fullsubcategoryLift P (ι₁.vcomp m.left) (fun T x => (hmem T x.obj).1 x.property)
  let cell : @Iso ((C₁.openComplement X).1.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (k.vcomp ι) (ι₁.vcomp m.left) :=
    fullsubcategoryLift_comp_ι_iso P (ι₁.vcomp m.left) (fun T x => (hmem T x.obj).1 x.property)
  have hk : k.vcomp (C.openComplement Y).1.toBase = (C₁.openComplement X).1.toBase := by
    refine HodgeAtoms.hom_schemeStack_eq_of_iso ?_
    let a : (C₁.openComplement X).1.X.toSchPseudofunctor ⟶
      (C.openComplement Y).1.X.toSchPseudofunctor := k
    let b : (C.openComplement Y).1.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := ι
    let c : Y.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor := Y.toBase
    let d : (C₁.openComplement X).1.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := ι₁
    let e : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := m.left
    have hm : e ≫ c = (show X.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor from
        X.toBase) := CategoryTheory.Over.w m
    exact (α_ a b c).symm ≪≫ Bicategory.whiskerRightIso cell c ≪≫ α_ d e c ≪≫
      Bicategory.whiskerLeftIso d (eqToIso hm)
  let mU : StackOver.Hom (C₁.openComplement X).1 (C.openComplement Y).1 :=
    CategoryTheory.Over.homMk k hk
  refine ⟨mU, isTwoCartesian_of_lift_isEquivalence k ι₁ ι m.left cell (fun T => ?_)⟩
  let L := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ι m.left k ι₁ cell).app ⟨T⟩).toFunctor
  have hfaith : L.Faithful := ⟨fun {x y f g} hfg => by
    apply ObjectProperty.hom_ext
    exact congrArg (fun τ => τ.snd) hfg⟩
  have hfull : L.Full := ⟨fun {x y} φ => by
    refine ⟨ObjectProperty.homMk φ.snd, ?_⟩
    refine CategoricalPullback.hom_ext ?_ rfl
    apply ObjectProperty.hom_ext
    exact (cancel_mono (L.obj y).iso.hom).1
      ((L.map (X := x) (Y := y) (ObjectProperty.homMk φ.snd)).w.trans φ.w.symm)⟩
  have hess : L.EssSurj := ⟨fun z => by
    have : (P.prop ⟨T⟩).IsClosedUnderIsomorphisms := hP ⟨T⟩
    have hx : P₁.prop ⟨T⟩ z.snd :=
      (hmem ⟨T⟩ z.snd).2 ((P.prop _).prop_of_iso z.iso z.fst.property)
    let x : (C₁.openComplement X).1.X.toSchPseudofunctor.obj ⟨T⟩ := ⟨z.snd, hx⟩
    let e₁ : (L.obj x).fst ≅ z.fst :=
      ObjectProperty.isoMk _ ((L.obj x).iso ≪≫ z.iso.symm)
    refine ⟨x, ⟨CategoricalPullback.mkIso e₁ (Iso.refl z.snd) ?_⟩⟩
    change ((L.obj x).iso.hom ≫ z.iso.inv) ≫ z.iso.hom =
      (L.obj x).iso.hom ≫ (m.left.app ⟨T⟩).toFunctor.map (𝟙 z.snd)
    exact (Category.assoc _ _ _).trans
      (congrArg _ (z.iso.inv_hom_id.trans (CategoryTheory.Functor.map_id _ _).symm))⟩
  exact { faithful := hfaith, full := hfull, essSurj := hess }

/-- A parameter-preserving map of deformation spaces restricts to a map of open complements
whose inclusion square is 2-Cartesian. -/
theorem exists_openComplement_map_deformation {K : Type u} [Field K]
    {W W₁ Z Z₁ : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} {w₁ : StackOver.Hom W₁ Z₁}
    (D : StackDeformationSpace w) (D₁ : StackDeformationSpace w₁)
    (m : StackOver.Hom D₁.total D.total)
    (hm : m.left.vcomp D.parameter = D₁.parameter) :
    ∃ v : StackOver.Hom (D₁.zero.openComplement D₁.total).1
        (D.zero.openComplement D.total).1,
      IsTwoCartesian v.left (D₁.zero.openComplement D₁.total).2.left
        (D.zero.openComplement D.total).2.left m.left := by
  refine exists_openComplement_isTwoCartesian D₁.total D.total m D.zero D₁.zero ?_
  intro T x
  have hz := zero_fibre_eq_inverseImage D D₁ m hm
  change D₁.zero.objects.prop ⟨op T⟩ x ↔
    D.zero.objects.prop ⟨op T⟩ ((m.left.app ⟨op T⟩).toFunctor.obj x)
  rw [hz]
  exact ClosedSubstack.mem_inverseImage_iff D.zero m.left ⟨op T⟩ x

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.mono_lift
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.two_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option autoImplicit false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)
/-- The value of a map of stacks at an object. -/
local notation "val(" f "," T "," x ")" => (Pseudofunctor.StrongTrans.app f ⟨op T⟩).toFunctor.obj x

/-- Isomorphic maps have isomorphic values. -/
theorem nonempty_value_iso {A B : StackInGroupoids.{0}} {f g : StackInGroupoids.Hom A B}
    (e : Nonempty (@Iso (A.toSchPseudofunctor ⟶ B.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory f g))
    (T : Scheme.{0}) (x : A.toSchPseudofunctor.obj ⟨op T⟩) : Nonempty (val(f,T,x) ≅ val(g,T,x)) := by
  obtain ⟨e⟩ := e
  exact ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op T⟩)).app x⟩

/-- Two closed immersions with the same points are equivalent. -/
theorem exists_equiv_of_closedImmersion {A B X : StackOver S₀} (a : StackOver.Hom A X) (b : StackOver.Hom B X)
    (ha : IsClosedImmersion a.left) (hb : IsClosedImmersion b.left)
    (h : ∀ (T : Scheme.{0}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      (∃ y : A.X.toSchPseudofunctor.obj ⟨op T⟩, Nonempty (val(a.left,T,y) ≅ x)) ↔
        ∃ y : B.X.toSchPseudofunctor.obj ⟨op T⟩, Nonempty (val(b.left,T,y) ≅ x)) :
    ∃ e : StackOver.Hom A B, e.left.IsFiberwiseEquiv ∧ Cell(A,X; e.left.vcomp b.left, a.left) := by
  obtain ⟨e, he⟩ := exists_factor_closedImmersion b hb a
    (fun T x => (h T _).1 ⟨x, ⟨Iso.refl _⟩⟩)
  refine ⟨e, (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun T => ?_, he⟩
  obtain ⟨a₁, a₂⟩ := isClosedImmersion_fibrewise_fullyFaithful a.left ha T
  obtain ⟨b₁, b₂⟩ := isClosedImmersion_fibrewise_fullyFaithful b.left hb T
  obtain ⟨c⟩ := he
  let c' : (e.left.app ⟨op T⟩).toFunctor ⋙ (b.left.app ⟨op T⟩).toFunctor ≅ (a.left.app ⟨op T⟩).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c ⟨op T⟩)
  have hf : ((e.left.app ⟨op T⟩).toFunctor ⋙ (b.left.app ⟨op T⟩).toFunctor).Faithful := Functor.Faithful.of_iso c'.symm
  have hF : ((e.left.app ⟨op T⟩).toFunctor ⋙ (b.left.app ⟨op T⟩).toFunctor).Full := Functor.Full.of_iso c'.symm
  have f₁ : (e.left.app ⟨op T⟩).toFunctor.Faithful := Functor.Faithful.of_comp _ (b.left.app ⟨op T⟩).toFunctor
  have f₂ : (e.left.app ⟨op T⟩).toFunctor.Full :=
    Functor.Full.of_comp_faithful (e.left.app ⟨op T⟩).toFunctor (b.left.app ⟨op T⟩).toFunctor
  have f₃ : (e.left.app ⟨op T⟩).toFunctor.EssSurj := ⟨fun y => by
    obtain ⟨x, ⟨k⟩⟩ := (h T _).2 ⟨y, ⟨Iso.refl _⟩⟩
    exact ⟨x, ⟨(b.left.app ⟨op T⟩).toFunctor.preimageIso (c'.app x ≪≫ k)⟩⟩⟩
  exact { }

/-- **The locus where two sections agree.** Let `z` and `τ` be sections of a map `f : P ⟶ X`, with `τ` closed, and
let `v : S ⟶ X` be a closed immersion whose points are the points at which `z` and `τ` are isomorphic. Then `S` is
the fibre product of `z` and `τ`. -/
theorem isTwoCartesian_of_sections_agree {P X S : StackOver S₀} (f : StackOver.Hom P X) (z τ : StackOver.Hom X P)
    (hτ : IsClosedImmersion τ.left) (ez : Cell(X,X; z.left.vcomp f.left, 𝟙 X.X.toSchPseudofunctor))
    (eτ : Cell(X,X; τ.left.vcomp f.left, 𝟙 X.X.toSchPseudofunctor)) (v : StackOver.Hom S X)
    (hv : IsClosedImmersion v.left)
    (h : ∀ (T : Scheme.{0}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      (∃ y : S.X.toSchPseudofunctor.obj ⟨op T⟩, Nonempty (val(v.left,T,y) ≅ x)) ↔
        Nonempty (val(z.left,T,x) ≅ val(τ.left,T,x))) :
    IsTwoCartesian v.left v.left z.left τ.left := by
  let W := StackOver.twoFibreProduct z τ
  have sq := twoFibreProduct_cartesian z τ
  have heq : StackInGroupoids.Hom.IsFiberwiseEquiv (X := X.X) (Y := X.X) (𝟙 X.X.toSchPseudofunctor) :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun T => inferInstanceAs (𝟭 _ : _ ⥤ _).IsEquivalence
  have key : ∀ (T : Scheme.{0}) (y : X.X.toSchPseudofunctor.obj ⟨op T⟩) (y' : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      Nonempty (val(z.left,T,y) ≅ val(τ.left,T,y')) → Nonempty (y ≅ y') := by
    rintro T y y' ⟨k⟩
    obtain ⟨a⟩ := nonempty_value_iso (f := z.left.vcomp f.left) (g := 𝟙 X.X.toSchPseudofunctor) ez T y
    obtain ⟨b⟩ := nonempty_value_iso (f := τ.left.vcomp f.left) (g := 𝟙 X.X.toSchPseudofunctor) eτ T y'
    exact ⟨a.symm ≪≫ (f.left.app ⟨op T⟩).toFunctor.mapIso k ≪≫ b⟩
  obtain ⟨e, he, c⟩ := exists_equiv_of_closedImmersion v (StackOver.twoFibreProductFst z τ) hv
    (isClosedImmersion_twoFibreProductFst τ z hτ) (fun T x => (h T x).trans ⟨fun ⟨k⟩ =>
      ⟨(show TauCeti.Stack.twoFiberProduct.Fiber.{1, 0} z.left τ.left (op T) from ⟨x, x, k⟩), ⟨Iso.refl _⟩⟩, by
      rintro ⟨y, ⟨k⟩⟩
      let y₁ : TauCeti.Stack.twoFiberProduct.Fiber.{1, 0} z.left τ.left (op T) := y
      obtain ⟨l⟩ := key T y₁.fst y₁.snd ⟨y₁.iso⟩
      let k' : y₁.fst ≅ x := k
      exact ⟨(z.left.app ⟨op T⟩).toFunctor.mapIso k'.symm ≪≫ y₁.iso ≪≫
        (τ.left.app ⟨op T⟩).toFunctor.mapIso (l.symm ≪≫ k')⟩⟩)
  obtain ⟨g⟩ := nonempty_iso_of_two_sections (B := SchPseudofunctor.{0}) (q := e.left)
    (p := e.left ≫ (StackOver.twoFibreProductFst z τ).left)
    (g := (StackOver.twoFibreProductFst z τ).left ≫ z.left) (h := (StackOver.twoFibreProductSnd z τ).left)
    (z := z.left) (τ := τ.left) (f := f.left) ⟨(α_ _ _ _).symm⟩
    ((IsTwoCartesian.twoCell sq).map fun k => Bicategory.rightUnitor _ ≪≫ k) ez eτ
  obtain ⟨c⟩ := c
  let c₂ : @Iso _ Pseudofunctor.StrongTrans.homCategory (e.left.vcomp (StackOver.twoFibreProductSnd z τ).left)
      (v.left.vcomp (𝟙 X.X.toSchPseudofunctor)) :=
    g ≪≫ c ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) v.left).symm
  have sq' := isTwoCartesian_of_isFiberwiseEquiv (t := e.left) (l := v.left)
    (r := (StackOver.twoFibreProductSnd z τ).left) (b := 𝟙 X.X.toSchPseudofunctor) he heq c₂.hom.as
    (fun U => by rw [← Pseudofunctor.StrongTrans.isoApp_hom]; infer_instance)
  exact isTwoCartesian_of_iso_top_bot c (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) τ.left)
    (isTwoCartesian_paste_left sq sq' rfl rfl)

end HodgeAtoms.Stack

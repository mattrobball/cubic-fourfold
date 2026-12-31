module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
import HodgeAtoms.Nodes.«def».stack_layer.fibered_category_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.fibered_category_pseudofunctor_public.fiberedCategory_hasPseudofunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_fibre_essentially_small
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import Mathlib.CategoryTheory.Groupoid
import StacksCore.CategoryTheory.FiberedInGroupoidsEquiv
import StacksFrontier.AlgebraicGeometry.Stacks.EssentiallySmallSite
import StacksFrontier.CategoryTheory.Sites.Pretopology.AsSmallSite

public section

open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

universe v w z

/-- The chosen small model of the fibre of `p` over `b`, from its essential smallness in
universe 0. -/
noncomputable def fiberModelEquiv {C : Type 1} [Category.{v} C] {E : Type w} [Category.{z} E] {p : E ⥤ C}
    (h : ∀ b, EssentiallySmall.{0} (p.Fiber b)) (b : C) :
    p.Fiber b ≌ @SmallModel _ _ (h b) :=
  @equivSmallModel _ _ (h b)

/-- An object of the small total category over `C`: a base object of `C` together with an
object of the small model of the fibre over it. -/
structure fiberSmallTotal {C : Type 1} [Category.{v} C] {E : Type w} [Category.{z} E]
    (p : E ⥤ C) (h : ∀ b, EssentiallySmall.{0} (p.Fiber b)) : Type 1 where
  /-- The base object in `C`. -/
  base : C
  /-- The object of the small model of the fibre over `base`. -/
  model : @SmallModel _ _ (h base)

/-- The total object of `E` represented by an object of the small total category: the object
of the fibre chosen by the inverse of the small-model equivalence, taken in `E`. -/
noncomputable abbrev fiberSmallTotalVal {C : Type 1} [Category.{v} C] {E : Type w} [Category.{z} E] {p : E ⥤ C}
    (h : ∀ b, EssentiallySmall.{0} (p.Fiber b)) (a : fiberSmallTotal p h) : E :=
  ((fiberModelEquiv h a.base).inverse.obj a.model).val

/-- The category structure on the small total category: a morphism is a morphism in `E`
between the represented total objects, together with a base morphism it lifts. Composition
and identities are those of `E`. -/
noncomputable instance fiberSmallTotalCategory {C : Type 1} [Category.{v} C] {E : Type w} [Category.{z} E]
    (p : E ⥤ C) (h : ∀ b, EssentiallySmall.{0} (p.Fiber b)) :
    Category.{z} (fiberSmallTotal p h) where
  Hom a b := { ψ : fiberSmallTotalVal h a ⟶ fiberSmallTotalVal h b //
    ∃ f : a.base ⟶ b.base, p.IsHomLift f ψ }
  id a := ⟨𝟙 _, 𝟙 a.base, IsHomLift.id ((fiberModelEquiv h a.base).inverse.obj a.model).property⟩
  comp φ ψ := ⟨φ.val ≫ ψ.val, φ.property.choose ≫ ψ.property.choose, by
    haveI := φ.property.choose_spec
    haveI := ψ.property.choose_spec
    exact IsHomLift.comp p _ _ _ _⟩
  id_comp φ := Subtype.ext (Category.id_comp _)
  comp_id φ := Subtype.ext (Category.comp_id _)
  assoc φ ψ χ := Subtype.ext (Category.assoc _ _ _)

/-- The functor from the small total category to `E` sending an object to the total object it
represents and a morphism to its underlying morphism in `E`. -/
noncomputable def fiberSmallTotalToTotal {C : Type 1} [Category.{v} C] {E : Type w}
    [Category.{z} E] {p : E ⥤ C} (h : ∀ b, EssentiallySmall.{0} (p.Fiber b)) :
    fiberSmallTotal p h ⥤ E where
  obj a := fiberSmallTotalVal h a
  map φ := φ.val
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The projection from the small total category to `C`, sending an object to its base and a
morphism to a chosen base morphism it lifts. -/
noncomputable def fiberSmallTotalProj {C : Type 1} [Category.{v} C] {E : Type w}
    [Category.{z} E] {p : E ⥤ C} (h : ∀ b, EssentiallySmall.{0} (p.Fiber b)) :
    fiberSmallTotal p h ⥤ C where
  obj a := a.base
  map φ := φ.property.choose
  map_id a := by
    haveI := (Subtype.property (𝟙 a)).choose_spec
    have hfac := IsHomLift.fac p (Subtype.property (𝟙 a)).choose (Subtype.val (𝟙 a))
    have hval : Subtype.val (𝟙 a) = 𝟙 (fiberSmallTotalVal h a) := rfl
    simpa [hval] using hfac
  map_comp {a b c} φ ψ := by
    haveI h1 := (φ ≫ ψ).property.choose_spec
    haveI h2 : p.IsHomLift (φ.property.choose ≫ ψ.property.choose) (φ.val ≫ ψ.val) := by
      haveI := φ.property.choose_spec
      haveI := ψ.property.choose_spec
      exact IsHomLift.comp p _ _ _ _
    have e1 := IsHomLift.fac p (φ ≫ ψ).property.choose (φ.val ≫ ψ.val)
    have e2 := IsHomLift.fac p (φ.property.choose ≫ ψ.property.choose) (φ.val ≫ ψ.val)
    rw [e1, e2]

/-- The functor from `E` to the small total category sending an object to its base and its
small-model object, and a morphism to its transports across the unit isomorphisms of the
fibre small-model equivalences. -/
noncomputable def fiberSmallTotalFromTotal {C : Type 1} [Category.{v} C] {E : Type w}
    [Category.{z} E] {p : E ⥤ C} (h : ∀ b, EssentiallySmall.{0} (p.Fiber b)) :
    E ⥤ fiberSmallTotal p h where
  obj Z := ⟨p.obj Z, (fiberModelEquiv h (p.obj Z)).functor.obj (Functor.Fiber.mk rfl)⟩
  map {Z Z'} ψ := ⟨Functor.Fiber.fiberInclusion.map
        ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl)) ≫ ψ ≫
      Functor.Fiber.fiberInclusion.map
        ((fiberModelEquiv h (p.obj Z')).unitIso.hom.app (Functor.Fiber.mk rfl)), p.map ψ, by
    have i1 : p.IsHomLift (𝟙 (p.obj Z)) (Functor.Fiber.fiberInclusion.map
        ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl))) := inferInstance
    have i4 : p.IsHomLift (𝟙 (p.obj Z')) (Functor.Fiber.fiberInclusion.map
        ((fiberModelEquiv h (p.obj Z')).unitIso.hom.app (Functor.Fiber.mk rfl))) := inferInstance
    have i2 : p.IsHomLift (p.map ψ) ψ := Functor.IsHomLift.map ψ
    haveI := i1
    haveI := i4
    haveI := i2
    have h1 : p.IsHomLift (𝟙 (p.obj Z) ≫ p.map ψ)
        (Functor.Fiber.fiberInclusion.map
          ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl)) ≫ ψ) :=
      @IsHomLift.comp _ _ _ _ p _ _ _ _ _ _ (𝟙 (p.obj Z)) (p.map ψ)
        (Functor.Fiber.fiberInclusion.map
          ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl))) ψ i1 i2
    haveI := h1
    have h2 : p.IsHomLift ((𝟙 (p.obj Z) ≫ p.map ψ) ≫ 𝟙 (p.obj Z'))
        ((Functor.Fiber.fiberInclusion.map
          ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl)) ≫ ψ) ≫
        Functor.Fiber.fiberInclusion.map
          ((fiberModelEquiv h (p.obj Z')).unitIso.hom.app (Functor.Fiber.mk rfl))) :=
      @IsHomLift.comp _ _ _ _ p _ _ _ _ _ _ (𝟙 (p.obj Z) ≫ p.map ψ) (𝟙 (p.obj Z'))
        (Functor.Fiber.fiberInclusion.map
          ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl)) ≫ ψ)
        (Functor.Fiber.fiberInclusion.map
          ((fiberModelEquiv h (p.obj Z')).unitIso.hom.app (Functor.Fiber.mk rfl))) h1 i4
    simp only [Category.id_comp, Category.comp_id] at h2
    exact (Category.assoc
      (Functor.Fiber.fiberInclusion.map
        ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl))) ψ
      (Functor.Fiber.fiberInclusion.map
        ((fiberModelEquiv h (p.obj Z')).unitIso.hom.app (Functor.Fiber.mk rfl)))).symm ▸ h2⟩
  map_id Z := by
    apply Subtype.ext
    show (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z, (fiberModelEquiv h (p.obj Z)).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z) ≫ 𝟙 Z ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z)).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z ⟶ fiberSmallTotalVal h ⟨p.obj Z, (fiberModelEquiv h (p.obj Z)).functor.obj (Functor.Fiber.mk rfl)⟩) = 𝟙 (fiberSmallTotalVal h ⟨p.obj Z, (fiberModelEquiv h (p.obj Z)).functor.obj (Functor.Fiber.mk rfl)⟩)
    have hh := ((fiberModelEquiv h (p.obj Z)).unitIso.app (Functor.Fiber.mk rfl)).inv_hom_id
    simp only [Iso.app_inv, Iso.app_hom] at hh
    exact ((congrArg (fun x : Z ⟶ fiberSmallTotalVal h ⟨p.obj Z, (fiberModelEquiv h (p.obj Z)).functor.obj (Functor.Fiber.mk rfl)⟩ => (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z, (fiberModelEquiv h (p.obj Z)).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z) ≫ x) (Category.id_comp (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z)).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z ⟶ fiberSmallTotalVal h ⟨p.obj Z, (fiberModelEquiv h (p.obj Z)).functor.obj (Functor.Fiber.mk rfl)⟩))).trans
      (Functor.map_comp _ _ _).symm).trans
      ((congrArg Functor.Fiber.fiberInclusion.map hh).trans (CategoryTheory.Functor.map_id _ _))
  map_comp {Z Z' Z''} ψ ψ' := by
    apply Subtype.ext
    show (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z, (fiberModelEquiv h (p.obj Z)).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z) ≫ (ψ ≫ ψ') ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z'')).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z'' ⟶ fiberSmallTotalVal h ⟨p.obj Z'', (fiberModelEquiv h (p.obj Z'')).functor.obj (Functor.Fiber.mk rfl)⟩) =
      ((Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z, (fiberModelEquiv h (p.obj Z)).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z) ≫ ψ ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z')).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z' ⟶ fiberSmallTotalVal h ⟨p.obj Z', (fiberModelEquiv h (p.obj Z')).functor.obj (Functor.Fiber.mk rfl)⟩)) ≫ ((Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z')).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z', (fiberModelEquiv h (p.obj Z')).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z') ≫ ψ' ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z'')).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z'' ⟶ fiberSmallTotalVal h ⟨p.obj Z'', (fiberModelEquiv h (p.obj Z'')).functor.obj (Functor.Fiber.mk rfl)⟩))
    have hpair : (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z')).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z' ⟶ fiberSmallTotalVal h ⟨p.obj Z', (fiberModelEquiv h (p.obj Z')).functor.obj (Functor.Fiber.mk rfl)⟩) ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z')).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z', (fiberModelEquiv h (p.obj Z')).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z') = 𝟙 Z' := by
      have hh := ((fiberModelEquiv h (p.obj Z')).unitIso.app (Functor.Fiber.mk rfl)).hom_inv_id
      simp only [Iso.app_hom, Iso.app_inv] at hh
      rw [← Functor.map_comp, hh, CategoryTheory.Functor.map_id]
      rfl
    calc (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z, (fiberModelEquiv h (p.obj Z)).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z) ≫ (ψ ≫ ψ') ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z'')).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z'' ⟶ fiberSmallTotalVal h ⟨p.obj Z'', (fiberModelEquiv h (p.obj Z'')).functor.obj (Functor.Fiber.mk rfl)⟩)
        = (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z, (fiberModelEquiv h (p.obj Z)).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z) ≫ ψ ≫ ψ' ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z'')).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z'' ⟶ fiberSmallTotalVal h ⟨p.obj Z'', (fiberModelEquiv h (p.obj Z'')).functor.obj (Functor.Fiber.mk rfl)⟩) := congrArg _ (Category.assoc ψ ψ' _)
      _ = (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z, (fiberModelEquiv h (p.obj Z)).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z) ≫ ψ ≫ (𝟙 _ ≫ ψ') ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z'')).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z'' ⟶ fiberSmallTotalVal h ⟨p.obj Z'', (fiberModelEquiv h (p.obj Z'')).functor.obj (Functor.Fiber.mk rfl)⟩) :=
          by simp only [Category.id_comp]
      _ = (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z, (fiberModelEquiv h (p.obj Z)).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z) ≫ ψ ≫ (((Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z')).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z' ⟶ fiberSmallTotalVal h ⟨p.obj Z', (fiberModelEquiv h (p.obj Z')).functor.obj (Functor.Fiber.mk rfl)⟩) ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z')).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z', (fiberModelEquiv h (p.obj Z')).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z')) ≫ ψ') ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z'')).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z'' ⟶ fiberSmallTotalVal h ⟨p.obj Z'', (fiberModelEquiv h (p.obj Z'')).functor.obj (Functor.Fiber.mk rfl)⟩) :=
          by simp only [← hpair]; try rfl
      _ = ((Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z, (fiberModelEquiv h (p.obj Z)).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z) ≫ ψ ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z')).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z' ⟶ fiberSmallTotalVal h ⟨p.obj Z', (fiberModelEquiv h (p.obj Z')).functor.obj (Functor.Fiber.mk rfl)⟩)) ≫ ((Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z')).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z', (fiberModelEquiv h (p.obj Z')).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z') ≫ ψ' ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z'')).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z'' ⟶ fiberSmallTotalVal h ⟨p.obj Z'', (fiberModelEquiv h (p.obj Z'')).functor.obj (Functor.Fiber.mk rfl)⟩)) :=
          (congrArg (fun x => (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z, (fiberModelEquiv h (p.obj Z)).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z) ≫ ψ ≫ x) (Category.assoc ((Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z')).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z' ⟶ fiberSmallTotalVal h ⟨p.obj Z', (fiberModelEquiv h (p.obj Z')).functor.obj (Functor.Fiber.mk rfl)⟩) ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z')).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z', (fiberModelEquiv h (p.obj Z')).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z')) ψ' (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z'')).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z'' ⟶ fiberSmallTotalVal h ⟨p.obj Z'', (fiberModelEquiv h (p.obj Z'')).functor.obj (Functor.Fiber.mk rfl)⟩))).trans
            ((congrArg (fun x => (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z, (fiberModelEquiv h (p.obj Z)).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z) ≫ ψ ≫ x) (Category.assoc (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z')).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z' ⟶ fiberSmallTotalVal h ⟨p.obj Z', (fiberModelEquiv h (p.obj Z')).functor.obj (Functor.Fiber.mk rfl)⟩) (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z')).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z', (fiberModelEquiv h (p.obj Z')).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z') (ψ' ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z'')).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z'' ⟶ fiberSmallTotalVal h ⟨p.obj Z'', (fiberModelEquiv h (p.obj Z'')).functor.obj (Functor.Fiber.mk rfl)⟩)))).trans
            ((Category.assoc (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z, (fiberModelEquiv h (p.obj Z)).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z) ψ ((Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z')).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z' ⟶ fiberSmallTotalVal h ⟨p.obj Z', (fiberModelEquiv h (p.obj Z')).functor.obj (Functor.Fiber.mk rfl)⟩) ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z')).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z', (fiberModelEquiv h (p.obj Z')).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z') ≫ (ψ' ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z'')).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z'' ⟶ fiberSmallTotalVal h ⟨p.obj Z'', (fiberModelEquiv h (p.obj Z'')).functor.obj (Functor.Fiber.mk rfl)⟩)))).symm.trans
            ((Category.assoc ((Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z, (fiberModelEquiv h (p.obj Z)).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z) ≫ ψ) (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z')).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z' ⟶ fiberSmallTotalVal h ⟨p.obj Z', (fiberModelEquiv h (p.obj Z')).functor.obj (Functor.Fiber.mk rfl)⟩) ((Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z')).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z', (fiberModelEquiv h (p.obj Z')).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z') ≫ (ψ' ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z'')).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z'' ⟶ fiberSmallTotalVal h ⟨p.obj Z'', (fiberModelEquiv h (p.obj Z'')).functor.obj (Functor.Fiber.mk rfl)⟩)))).symm.trans
            (congrArg (· ≫ ((Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z')).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z', (fiberModelEquiv h (p.obj Z')).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z') ≫ (ψ' ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z'')).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z'' ⟶ fiberSmallTotalVal h ⟨p.obj Z'', (fiberModelEquiv h (p.obj Z'')).functor.obj (Functor.Fiber.mk rfl)⟩)))) (Category.assoc (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z, (fiberModelEquiv h (p.obj Z)).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z) ψ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z')).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z' ⟶ fiberSmallTotalVal h ⟨p.obj Z', (fiberModelEquiv h (p.obj Z')).functor.obj (Functor.Fiber.mk rfl)⟩))))))

/-- The equivalence between the small total category of `p` and `E` itself. -/
noncomputable def fiberSmallTotalEquiv {C : Type 1} [Category.{v} C] {E : Type w}
    [Category.{z} E] {p : E ⥤ C} (h : ∀ b, EssentiallySmall.{0} (p.Fiber b)) :
    fiberSmallTotal p h ≌ E where
  functor := fiberSmallTotalToTotal h
  inverse := fiberSmallTotalFromTotal h
  unitIso := NatIso.ofComponents (fun a =>
    { hom := ⟨Functor.Fiber.fiberInclusion.map
          ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h a))).unitIso.hom.app
            (Functor.Fiber.mk rfl)),
        eqToHom (((fiberModelEquiv h a.base).inverse.obj a.model).property).symm, by
        haveI : p.IsHomLift (𝟙 (p.obj (fiberSmallTotalVal h a)))
            (Functor.Fiber.fiberInclusion.map
              ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h a))).unitIso.hom.app
                (Functor.Fiber.mk rfl))) := inferInstance
        refine IsHomLift.of_fac' p _ _
          ((fiberModelEquiv h a.base).inverse.obj a.model).property ?_ ?_
        · exact ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h a))).inverse.obj
            ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h a))).functor.obj
              (Functor.Fiber.mk rfl))).property
        · have hfac := IsHomLift.fac' p (𝟙 (p.obj (fiberSmallTotalVal h a)))
            (Functor.Fiber.fiberInclusion.map
              ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h a))).unitIso.hom.app
                (Functor.Fiber.mk rfl)))
          exact hfac.trans ((congrArg (fun x => eqToHom _ ≫ x) (Category.id_comp _)).trans
            ((eqToHom_trans _ _).trans
            ((congrArg eqToHom (Subsingleton.elim _ _)).trans
            ((eqToHom_trans _ _).symm.trans
              (congrArg (fun x => eqToHom _ ≫ x) (eqToHom_trans _ _).symm)))))⟩
      inv := ⟨Functor.Fiber.fiberInclusion.map
          ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h a))).unitIso.inv.app
            (Functor.Fiber.mk rfl)),
        eqToHom (((fiberModelEquiv h a.base).inverse.obj a.model).property), by
        haveI : p.IsHomLift (𝟙 (p.obj (fiberSmallTotalVal h a)))
            (Functor.Fiber.fiberInclusion.map
              ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h a))).unitIso.inv.app
                (Functor.Fiber.mk rfl))) := inferInstance
        refine IsHomLift.of_fac' p _ _
          ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h a))).inverse.obj
            ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h a))).functor.obj
              (Functor.Fiber.mk rfl))).property ?_ ?_
        · exact ((fiberModelEquiv h a.base).inverse.obj a.model).property
        · have hfac := IsHomLift.fac' p (𝟙 (p.obj (fiberSmallTotalVal h a)))
            (Functor.Fiber.fiberInclusion.map
              ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h a))).unitIso.inv.app
                (Functor.Fiber.mk rfl)))
          exact hfac.trans ((congrArg (fun x => eqToHom _ ≫ x) (Category.id_comp _)).trans
            ((eqToHom_trans _ _).trans
            ((congrArg eqToHom (Subsingleton.elim _ _)).trans
            ((eqToHom_trans _ _).symm.trans
              (congrArg (fun x => eqToHom _ ≫ x) (eqToHom_trans _ _).symm)))))⟩
      hom_inv_id := by
        apply Subtype.ext
        show (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h a))).unitIso.hom.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h a ⟶ fiberSmallTotalVal h ((fiberSmallTotalFromTotal h).obj (fiberSmallTotalVal h a))) ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h a))).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ((fiberSmallTotalFromTotal h).obj (fiberSmallTotalVal h a)) ⟶ fiberSmallTotalVal h a) = 𝟙 (fiberSmallTotalVal h a)
        have hh := ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h a))).unitIso.app
          (Functor.Fiber.mk rfl)).hom_inv_id
        simp only [Iso.app_hom, Iso.app_inv] at hh
        rw [← Functor.map_comp, hh, CategoryTheory.Functor.map_id]
        rfl
      inv_hom_id := by
        apply Subtype.ext
        show (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h a))).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ((fiberSmallTotalFromTotal h).obj (fiberSmallTotalVal h a)) ⟶ fiberSmallTotalVal h a) ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h a))).unitIso.hom.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h a ⟶ fiberSmallTotalVal h ((fiberSmallTotalFromTotal h).obj (fiberSmallTotalVal h a))) =
          𝟙 (fiberSmallTotalVal h ((fiberSmallTotalFromTotal h).obj (fiberSmallTotalVal h a)))
        have hh := ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h a))).unitIso.app
          (Functor.Fiber.mk rfl)).inv_hom_id
        simp only [Iso.app_inv, Iso.app_hom] at hh
        rw [← Functor.map_comp, hh, CategoryTheory.Functor.map_id]
        rfl }) (by
    intro a b φ
    apply Subtype.ext
    show φ.val ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h b))).unitIso.hom.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h b ⟶ fiberSmallTotalVal h ((fiberSmallTotalFromTotal h).obj (fiberSmallTotalVal h b))) = (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h a))).unitIso.hom.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h a ⟶ fiberSmallTotalVal h ((fiberSmallTotalFromTotal h).obj (fiberSmallTotalVal h a))) ≫ ((Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h a))).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ((fiberSmallTotalFromTotal h).obj (fiberSmallTotalVal h a)) ⟶ fiberSmallTotalVal h a) ≫ φ.val ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h b))).unitIso.hom.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h b ⟶ fiberSmallTotalVal h ((fiberSmallTotalFromTotal h).obj (fiberSmallTotalVal h b))))
    have hpair : (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h a))).unitIso.hom.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h a ⟶ fiberSmallTotalVal h ((fiberSmallTotalFromTotal h).obj (fiberSmallTotalVal h a))) ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h a))).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ((fiberSmallTotalFromTotal h).obj (fiberSmallTotalVal h a)) ⟶ fiberSmallTotalVal h a) = 𝟙 _ := by
      have hh := ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h a))).unitIso.app
        (Functor.Fiber.mk rfl)).hom_inv_id
      simp only [Iso.app_hom, Iso.app_inv] at hh
      rw [← Functor.map_comp, hh, CategoryTheory.Functor.map_id]
    exact ((Category.id_comp _).symm.trans (congrArg (· ≫ φ.val ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h b))).unitIso.hom.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h b ⟶ fiberSmallTotalVal h ((fiberSmallTotalFromTotal h).obj (fiberSmallTotalVal h b)))) hpair.symm)).trans (Category.assoc (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h a))).unitIso.hom.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h a ⟶ fiberSmallTotalVal h ((fiberSmallTotalFromTotal h).obj (fiberSmallTotalVal h a))) (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h a))).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ((fiberSmallTotalFromTotal h).obj (fiberSmallTotalVal h a)) ⟶ fiberSmallTotalVal h a) (φ.val ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h b))).unitIso.hom.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h b ⟶ fiberSmallTotalVal h ((fiberSmallTotalFromTotal h).obj (fiberSmallTotalVal h b))))))
  counitIso := NatIso.ofComponents (fun Z =>
    (Functor.Fiber.fiberInclusion.mapIso
      ((fiberModelEquiv h (p.obj Z)).unitIso.app (Functor.Fiber.mk rfl))).symm) (by
    intro Z Z' ψ
    show ((Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z, (fiberModelEquiv h (p.obj Z)).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z) ≫ ψ ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z')).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z' ⟶ fiberSmallTotalVal h ⟨p.obj Z', (fiberModelEquiv h (p.obj Z')).functor.obj (Functor.Fiber.mk rfl)⟩)) ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z')).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z', (fiberModelEquiv h (p.obj Z')).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z') = (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z, (fiberModelEquiv h (p.obj Z)).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z) ≫ ψ
    have hpair : (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z')).unitIso.hom.app (Functor.Fiber.mk rfl)) : Z' ⟶ fiberSmallTotalVal h ⟨p.obj Z', (fiberModelEquiv h (p.obj Z')).functor.obj (Functor.Fiber.mk rfl)⟩) ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z')).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z', (fiberModelEquiv h (p.obj Z')).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z') = 𝟙 _ := by
      have hh := ((fiberModelEquiv h (p.obj Z')).unitIso.app (Functor.Fiber.mk rfl)).hom_inv_id
      simp only [Iso.app_hom, Iso.app_inv] at hh
      rw [← Functor.map_comp, hh, CategoryTheory.Functor.map_id]
    exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).trans
      ((congrArg (fun x => (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z, (fiberModelEquiv h (p.obj Z)).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z) ≫ ψ ≫ x) hpair).trans
        (congrArg (fun x => (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj Z)).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ⟨p.obj Z, (fiberModelEquiv h (p.obj Z)).functor.obj (Functor.Fiber.mk rfl)⟩ ⟶ Z) ≫ x) (Category.comp_id ψ))))
  functor_unitIso_comp X := by
    show (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h X))).unitIso.hom.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h X ⟶ fiberSmallTotalVal h ((fiberSmallTotalFromTotal h).obj (fiberSmallTotalVal h X))) ≫ (Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h X))).unitIso.inv.app (Functor.Fiber.mk rfl)) : fiberSmallTotalVal h ((fiberSmallTotalFromTotal h).obj (fiberSmallTotalVal h X)) ⟶ fiberSmallTotalVal h X) = 𝟙 (fiberSmallTotalVal h X)
    have hh := ((fiberModelEquiv h (p.obj (fiberSmallTotalVal h X))).unitIso.app
      (Functor.Fiber.mk rfl)).hom_inv_id
    simp only [Iso.app_hom, Iso.app_inv] at hh
    rw [← Functor.map_comp, hh, CategoryTheory.Functor.map_id]
    rfl
/-- The functor from the small total category to `E`, followed by `p`, is the projection to
`C`: the represented object of a small-total object lies over its base. -/
theorem fiberSmallTotalEquiv_functor_comp_proj {C : Type 1} [Category.{v} C] {E : Type w}
    [Category.{z} E] {p : E ⥤ C} (h : ∀ b, EssentiallySmall.{0} (p.Fiber b)) :
    (fiberSmallTotalEquiv h).functor ⋙ p = fiberSmallTotalProj h := by
  apply CategoryTheory.Functor.ext
  · intro a b φ
    haveI := φ.property.choose_spec
    have hfac := IsHomLift.fac' p φ.property.choose φ.val
    simp only [fiberSmallTotalEquiv, fiberSmallTotalToTotal, fiberSmallTotalProj, Functor.comp_map]
    rw [hfac]; try rfl
  · intro a
    exact ((fiberModelEquiv h a.base).inverse.obj a.model).property

/-- The projection from the small total category of a fibred functor `p` with essentially
small fibres in universe 0 is fibred: cartesian lifts are the transports of cartesian lifts
in `E` across the fibre small-model unit isomorphisms. -/
theorem fiberSmallTotalProj_isFibered {C : Type 1} [Category.{v} C] {E : Type w}
    [Category.{z} E] {p : E ⥤ C} [p.IsFibered]
    (h : ∀ b, EssentiallySmall.{0} (p.Fiber b)) : (fiberSmallTotalProj h).IsFibered := by
  have projLift_of : ∀ {x y : fiberSmallTotal p h} (θ : x ⟶ y) (gθ : x.base ⟶ y.base),
      p.IsHomLift gθ θ.val → (fiberSmallTotalProj h).IsHomLift gθ θ := by
    intro x y θ gθ hθ
    haveI := θ.property.choose_spec
    haveI := hθ
    refine IsHomLift.of_fac' (fiberSmallTotalProj h) gθ θ rfl rfl ?_
    have e1 := IsHomLift.fac p gθ θ.val
    have e2 := IsHomLift.fac p θ.property.choose θ.val
    have hchoose : θ.property.choose = gθ := by
      rw [e2, e1]; try rfl
    show (fiberSmallTotalProj h).map θ = eqToHom rfl ≫ gθ ≫ eqToHom rfl
    rw [show (fiberSmallTotalProj h).map θ = θ.property.choose from rfl, hchoose]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; try rfl
  apply Functor.IsFibered.of_exists_isStronglyCartesian
  intro a R f
  change R ⟶ a.base at f
  obtain ⟨z, φ₀, hφ₀⟩ := IsPreFibered.exists_isCartesian p
    ((fiberModelEquiv h a.base).inverse.obj a.model).property f
  haveI := hφ₀
  haveI : p.IsStronglyCartesian f φ₀ := inferInstance
  have hzR : p.obj z = R := IsHomLift.domain_eq p f φ₀
  have iUnitInv : p.IsHomLift (𝟙 R) (Functor.Fiber.fiberInclusion.map
      ((fiberModelEquiv h R).unitIso.inv.app (Functor.Fiber.mk hzR))) := inferInstance
  haveI := iUnitInv
  have i5 : p.IsHomLift f φ₀ := hφ₀.toIsHomLift
  have hlift : p.IsHomLift f (Functor.Fiber.fiberInclusion.map
        ((fiberModelEquiv h R).unitIso.inv.app (Functor.Fiber.mk hzR)) ≫ φ₀) := by
    simpa using @IsHomLift.comp _ _ _ _ p _ _ _ _ _ _ (𝟙 R) f
      (Functor.Fiber.fiberInclusion.map
        ((fiberModelEquiv h R).unitIso.inv.app (Functor.Fiber.mk hzR))) φ₀ inferInstance i5
  have hψlift : (fiberSmallTotalProj h).IsHomLift f
      (⟨Functor.Fiber.fiberInclusion.map
        ((fiberModelEquiv h R).unitIso.inv.app (Functor.Fiber.mk hzR)) ≫ φ₀, f, hlift⟩ :
        (⟨R, (fiberModelEquiv h R).functor.obj (Functor.Fiber.mk hzR)⟩ :
          fiberSmallTotal p h) ⟶ a) := projLift_of (⟨Functor.Fiber.fiberInclusion.map
        ((fiberModelEquiv h R).unitIso.inv.app (Functor.Fiber.mk hzR)) ≫ φ₀, f, hlift⟩ :
        (⟨R, (fiberModelEquiv h R).functor.obj (Functor.Fiber.mk hzR)⟩ :
          fiberSmallTotal p h) ⟶ a) f hlift
  haveI := hψlift
  refine ⟨⟨R, (fiberModelEquiv h R).functor.obj (Functor.Fiber.mk hzR)⟩,
    ⟨Functor.Fiber.fiberInclusion.map
        ((fiberModelEquiv h R).unitIso.inv.app (Functor.Fiber.mk hzR)) ≫ φ₀, f, hlift⟩,
    { toIsHomLift := hψlift, universal_property' := ?_ }⟩
  intro a' g φ' hφ'
  have hprojmap : g ≫ f = (fiberSmallTotalProj h).map φ' :=
    IsHomLift.eq_of_isHomLift (fiberSmallTotalProj h) (g ≫ f) φ'
  have hlτ : p.IsHomLift (g ≫ f) φ'.val := hprojmap.symm ▸ φ'.property.choose_spec
  set g' := eqToHom ((fiberModelEquiv h a'.base).inverse.obj a'.model).property ≫ g with hg'
  have h1 : p.IsHomLift (eqToHom ((fiberModelEquiv h a'.base).inverse.obj a'.model).property)
      (𝟙 (fiberSmallTotalVal h a')) := by
    refine IsHomLift.of_fac' p _ _ rfl ((fiberModelEquiv h a'.base).inverse.obj a'.model).property ?_
    calc p.map (𝟙 (fiberSmallTotalVal h a')) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
      _ = eqToHom ((fiberModelEquiv h a'.base).inverse.obj a'.model).property ≫ eqToHom (((fiberModelEquiv h a'.base).inverse.obj a'.model).property).symm :=
          (congrArg eqToHom (Subsingleton.elim (rfl : p.obj (fiberSmallTotalVal h a') =
            p.obj (fiberSmallTotalVal h a')) (((fiberModelEquiv h a'.base).inverse.obj a'.model).property.trans (((fiberModelEquiv h a'.base).inverse.obj a'.model).property).symm))).symm.trans
            (eqToHom_trans ((fiberModelEquiv h a'.base).inverse.obj a'.model).property (((fiberModelEquiv h a'.base).inverse.obj a'.model).property).symm).symm
      _ = eqToHom rfl ≫ eqToHom ((fiberModelEquiv h a'.base).inverse.obj a'.model).property ≫ eqToHom (((fiberModelEquiv h a'.base).inverse.obj a'.model).property).symm := (Category.id_comp _).symm
  have h1s : p.IsHomLift (eqToHom (((fiberModelEquiv h a'.base).inverse.obj a'.model).property).symm)
      (𝟙 (fiberSmallTotalVal h a')) := by
    refine IsHomLift.of_fac' p _ _ ((fiberModelEquiv h a'.base).inverse.obj a'.model).property rfl ?_
    calc p.map (𝟙 (fiberSmallTotalVal h a')) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
      _ = eqToHom ((fiberModelEquiv h a'.base).inverse.obj a'.model).property ≫ eqToHom (((fiberModelEquiv h a'.base).inverse.obj a'.model).property).symm :=
          (congrArg eqToHom (Subsingleton.elim (rfl : p.obj (fiberSmallTotalVal h a') =
            p.obj (fiberSmallTotalVal h a')) (((fiberModelEquiv h a'.base).inverse.obj a'.model).property.trans (((fiberModelEquiv h a'.base).inverse.obj a'.model).property).symm))).symm.trans
            (eqToHom_trans ((fiberModelEquiv h a'.base).inverse.obj a'.model).property (((fiberModelEquiv h a'.base).inverse.obj a'.model).property).symm).symm
      _ = (eqToHom ((fiberModelEquiv h a'.base).inverse.obj a'.model).property ≫ eqToHom (((fiberModelEquiv h a'.base).inverse.obj a'.model).property).symm) ≫ eqToHom rfl := (Category.comp_id _).symm
      _ = eqToHom ((fiberModelEquiv h a'.base).inverse.obj a'.model).property ≫ eqToHom (((fiberModelEquiv h a'.base).inverse.obj a'.model).property).symm ≫ eqToHom rfl := Category.assoc _ _ _
  have hlτ' : p.IsHomLift (g' ≫ f) φ'.val := by
    haveI := h1
    haveI := hlτ
    have hcomp := @IsHomLift.comp _ _ _ _ p _ _ _ _ _ _
      (eqToHom ((fiberModelEquiv h a'.base).inverse.obj a'.model).property) (g ≫ f) (𝟙 (fiberSmallTotalVal h a')) φ'.val h1 hlτ
    exact (Category.assoc (eqToHom ((fiberModelEquiv h a'.base).inverse.obj a'.model).property) g f).symm ▸ ((Category.id_comp φ'.val) ▸ hcomp)
  haveI := hlτ'
  obtain ⟨χ₀, ⟨hχ₀lift, hχ₀fac⟩, hχ₀uniq⟩ :=
    CategoryTheory.Functor.IsStronglyCartesian.universal_property' (p := p) (f := f) (φ := φ₀) g' φ'.val
  have iUnitHom : p.IsHomLift (𝟙 R) (Functor.Fiber.fiberInclusion.map
      ((fiberModelEquiv h R).unitIso.hom.app (Functor.Fiber.mk hzR))) := inferInstance
  haveI := iUnitHom
  have hliftχ : p.IsHomLift g (χ₀ ≫ Functor.Fiber.fiberInclusion.map
      ((fiberModelEquiv h R).unitIso.hom.app (Functor.Fiber.mk hzR))) := by
    haveI := hχ₀lift
    have hcomp1 : p.IsHomLift g' (χ₀ ≫ Functor.Fiber.fiberInclusion.map
        ((fiberModelEquiv h R).unitIso.hom.app (Functor.Fiber.mk hzR))) :=
      (Category.comp_id g') ▸ @IsHomLift.comp _ _ _ _ p _ _ _ _ _ _ g' (𝟙 R) χ₀
        (Functor.Fiber.fiberInclusion.map
          ((fiberModelEquiv h R).unitIso.hom.app (Functor.Fiber.mk hzR))) hχ₀lift iUnitHom
    haveI := hcomp1
    haveI := h1s
    have hcomp2 := @IsHomLift.comp _ _ _ _ p _ _ _ _ _ _
      (eqToHom (((fiberModelEquiv h a'.base).inverse.obj a'.model).property).symm) g' (𝟙 (fiberSmallTotalVal h a')) _ h1s hcomp1
    have eqBase : eqToHom (((fiberModelEquiv h a'.base).inverse.obj a'.model).property).symm ≫ g' = g :=
      (Category.assoc (eqToHom (((fiberModelEquiv h a'.base).inverse.obj a'.model).property).symm) (eqToHom ((fiberModelEquiv h a'.base).inverse.obj a'.model).property) g).symm.trans
        ((congrArg (fun t : a'.base ⟶ a'.base => t ≫ g)
          (eqToHom_trans (((fiberModelEquiv h a'.base).inverse.obj a'.model).property).symm ((fiberModelEquiv h a'.base).inverse.obj a'.model).property)).trans
        ((congrArg (fun t : a'.base ⟶ a'.base => t ≫ g)
          (congrArg eqToHom (Subsingleton.elim ((((fiberModelEquiv h a'.base).inverse.obj a'.model).property).symm.trans ((fiberModelEquiv h a'.base).inverse.obj a'.model).property) (rfl : a'.base = a'.base)))).trans
        (Category.id_comp g)))
    exact eqBase.symm ▸ ((Category.id_comp (χ₀ ≫ Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h R).unitIso.hom.app (Functor.Fiber.mk hzR)))) ▸ hcomp2)
  have hh := ((fiberModelEquiv h R).unitIso.app (Functor.Fiber.mk hzR)).hom_inv_id
  simp only [Iso.app_hom, Iso.app_inv] at hh
  have hpair : Functor.Fiber.fiberInclusion.map
        ((fiberModelEquiv h R).unitIso.hom.app (Functor.Fiber.mk hzR)) ≫
      Functor.Fiber.fiberInclusion.map
        ((fiberModelEquiv h R).unitIso.inv.app (Functor.Fiber.mk hzR)) = 𝟙 _ := by
    rw [← Functor.map_comp, hh, CategoryTheory.Functor.map_id]
  refine ⟨⟨χ₀ ≫ Functor.Fiber.fiberInclusion.map
      ((fiberModelEquiv h R).unitIso.hom.app (Functor.Fiber.mk hzR)), g, hliftχ⟩,
    ⟨projLift_of (⟨χ₀ ≫ Functor.Fiber.fiberInclusion.map
        ((fiberModelEquiv h R).unitIso.hom.app (Functor.Fiber.mk hzR)), g, hliftχ⟩ :
        a' ⟶ ⟨R, (fiberModelEquiv h R).functor.obj (Functor.Fiber.mk hzR)⟩) g hliftχ, ?_⟩, ?_⟩
  · apply Subtype.ext
    show (χ₀ ≫ Functor.Fiber.fiberInclusion.map
        ((fiberModelEquiv h R).unitIso.hom.app (Functor.Fiber.mk hzR))) ≫
        (Functor.Fiber.fiberInclusion.map
          ((fiberModelEquiv h R).unitIso.inv.app (Functor.Fiber.mk hzR)) ≫ φ₀) = φ'.val
    calc (χ₀ ≫ Functor.Fiber.fiberInclusion.map
          ((fiberModelEquiv h R).unitIso.hom.app (Functor.Fiber.mk hzR))) ≫
          (Functor.Fiber.fiberInclusion.map
            ((fiberModelEquiv h R).unitIso.inv.app (Functor.Fiber.mk hzR)) ≫ φ₀)
        = χ₀ ≫ ((Functor.Fiber.fiberInclusion.map
            ((fiberModelEquiv h R).unitIso.hom.app (Functor.Fiber.mk hzR)) ≫
          Functor.Fiber.fiberInclusion.map
            ((fiberModelEquiv h R).unitIso.inv.app (Functor.Fiber.mk hzR))) ≫ φ₀) :=
          (Category.assoc χ₀ (Functor.Fiber.fiberInclusion.map
              ((fiberModelEquiv h R).unitIso.hom.app (Functor.Fiber.mk hzR)))
            (Functor.Fiber.fiberInclusion.map
              ((fiberModelEquiv h R).unitIso.inv.app (Functor.Fiber.mk hzR)) ≫ φ₀)).trans
            (congrArg (fun t => χ₀ ≫ t)
              (Category.assoc (Functor.Fiber.fiberInclusion.map
                ((fiberModelEquiv h R).unitIso.hom.app (Functor.Fiber.mk hzR)))
                (Functor.Fiber.fiberInclusion.map
                  ((fiberModelEquiv h R).unitIso.inv.app (Functor.Fiber.mk hzR))) φ₀).symm)
      _ = χ₀ ≫ φ₀ :=
          congrArg (fun t => χ₀ ≫ t) ((congrArg (· ≫ φ₀) hpair).trans (Category.id_comp φ₀))
      _ = φ'.val := hχ₀fac
  · intro χ' hχ'
    obtain ⟨hχ'lift, hχ'fac⟩ := hχ'
    haveI := hχ'lift
    have hχ'proj : g = (fiberSmallTotalProj h).map χ' :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ (fiberSmallTotalProj h) a'
        ⟨R, (fiberModelEquiv h R).functor.obj (Functor.Fiber.mk hzR)⟩ g χ' hχ'lift
    have hlχ' : p.IsHomLift g χ'.val := hχ'proj ▸ χ'.property.choose_spec
    have hlχ'z : p.IsHomLift g' (χ'.val ≫ Functor.Fiber.fiberInclusion.map
        ((fiberModelEquiv h R).unitIso.inv.app (Functor.Fiber.mk hzR))) := by
      haveI := hlχ'
      have hcomp1 : p.IsHomLift g (χ'.val ≫ Functor.Fiber.fiberInclusion.map
          ((fiberModelEquiv h R).unitIso.inv.app (Functor.Fiber.mk hzR))) :=
        (Category.comp_id g) ▸ @IsHomLift.comp _ _ _ _ p _ _ _ _ _ _ g (𝟙 R) χ'.val
          (Functor.Fiber.fiberInclusion.map
            ((fiberModelEquiv h R).unitIso.inv.app (Functor.Fiber.mk hzR))) hlχ' iUnitInv
      haveI := hcomp1
      haveI := h1
      have hcomp2 := @IsHomLift.comp _ _ _ _ p _ _ _ _ _ _
        (eqToHom ((fiberModelEquiv h a'.base).inverse.obj a'.model).property) g (𝟙 (fiberSmallTotalVal h a')) _ h1 hcomp1
      exact hg'.symm ▸ ((Category.id_comp (χ'.val ≫ Functor.Fiber.fiberInclusion.map ((fiberModelEquiv h R).unitIso.inv.app (Functor.Fiber.mk hzR)))) ▸ hcomp2)
    have hχ'zfac : (χ'.val ≫ Functor.Fiber.fiberInclusion.map
        ((fiberModelEquiv h R).unitIso.inv.app (Functor.Fiber.mk hzR))) ≫ φ₀ = φ'.val := by
      have hval : χ'.val ≫ (Functor.Fiber.fiberInclusion.map
          ((fiberModelEquiv h R).unitIso.inv.app (Functor.Fiber.mk hzR)) ≫ φ₀) = φ'.val :=
        congrArg Subtype.val hχ'fac
      calc (χ'.val ≫ Functor.Fiber.fiberInclusion.map
            ((fiberModelEquiv h R).unitIso.inv.app (Functor.Fiber.mk hzR))) ≫ φ₀
          = χ'.val ≫ (Functor.Fiber.fiberInclusion.map
              ((fiberModelEquiv h R).unitIso.inv.app (Functor.Fiber.mk hzR)) ≫ φ₀) :=
            Category.assoc _ _ _
        _ = φ'.val := hval
    have heq0 : χ'.val ≫ Functor.Fiber.fiberInclusion.map
        ((fiberModelEquiv h R).unitIso.inv.app (Functor.Fiber.mk hzR)) = χ₀ :=
      hχ₀uniq _ ⟨hlχ'z, hχ'zfac⟩
    apply Subtype.ext
    show χ'.val = χ₀ ≫ Functor.Fiber.fiberInclusion.map
      ((fiberModelEquiv h R).unitIso.hom.app (Functor.Fiber.mk hzR))
    have hpair2 : Functor.Fiber.fiberInclusion.map
          ((fiberModelEquiv h R).unitIso.inv.app (Functor.Fiber.mk hzR)) ≫
        Functor.Fiber.fiberInclusion.map
          ((fiberModelEquiv h R).unitIso.hom.app (Functor.Fiber.mk hzR)) =
      𝟙 (fiberSmallTotalVal h ⟨R, (fiberModelEquiv h R).functor.obj (Functor.Fiber.mk hzR)⟩) := by
      have hh2 := ((fiberModelEquiv h R).unitIso.app (Functor.Fiber.mk hzR)).inv_hom_id
      simp only [Iso.app_inv, Iso.app_hom] at hh2
      rw [← CategoryTheory.Functor.map_comp, hh2, CategoryTheory.Functor.map_id]
      rfl
    exact ((Category.comp_id χ'.val).symm.trans
      (congrArg (fun t => χ'.val ≫ t) hpair2.symm)).trans
      ((Category.assoc χ'.val (Functor.Fiber.fiberInclusion.map
          ((fiberModelEquiv h R).unitIso.inv.app (Functor.Fiber.mk hzR)))
        (Functor.Fiber.fiberInclusion.map
          ((fiberModelEquiv h R).unitIso.hom.app (Functor.Fiber.mk hzR)))).symm.trans
      (congrArg (· ≫ _) heq0))

/-- The strict fibres of the projection from the small total category are locally small in
universe 0, since they inject into the hom sets of the small fibres in `E`. -/
theorem fiberSmallTotalProj_locallySmallFiber {C : Type 1} [Category.{v} C] {E : Type w}
    [Category.{z} E] {p : E ⥤ C} (h : ∀ b, EssentiallySmall.{0} (p.Fiber b)) (b : C) :
    LocallySmall.{0} ((fiberSmallTotalProj h).Fiber b) := by
  constructor
  intro x y
  haveI := h b
  haveI : LocallySmall.{0} (p.Fiber b) := inferInstance
  haveI : Small.{0}
      ((Functor.Fiber.mk (((fiberModelEquiv h x.val.base).inverse.obj x.val.model).property.trans
          x.property) : p.Fiber b) ⟶
        (Functor.Fiber.mk (((fiberModelEquiv h y.val.base).inverse.obj y.val.model).property.trans
          y.property) : p.Fiber b)) :=
    LocallySmall.hom_small _ _
  refine small_of_injective (f := fun φ : x ⟶ y =>
    (⟨φ.val.val, by
      haveI := φ.property
      have hfacproj := IsHomLift.fac' (fiberSmallTotalProj h) (𝟙 b) φ.val
      refine IsHomLift.of_fac' p (𝟙 b) φ.val.val
        (((fiberModelEquiv h x.val.base).inverse.obj x.val.model).property.trans x.property)
        (((fiberModelEquiv h y.val.base).inverse.obj y.val.model).property.trans y.property) ?_
      haveI := φ.val.property.choose_spec
      have e1 := IsHomLift.fac' p φ.val.property.choose φ.val.val
      have hchoose2 : φ.val.property.choose =
          eqToHom x.property ≫ 𝟙 b ≫ eqToHom y.property.symm := hfacproj
      calc p.map φ.val.val = eqToHom _ ≫ φ.val.property.choose ≫ eqToHom _ := e1
        _ = eqToHom _ ≫ (eqToHom x.property ≫ 𝟙 b ≫ eqToHom y.property.symm) ≫ eqToHom _ :=
            congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) hchoose2
        _ = eqToHom _ ≫ 𝟙 b ≫ eqToHom _ :=
((congrArg (fun t => eqToHom _ ≫ (eqToHom _ ≫ t) ≫ eqToHom _) (Category.id_comp _)).trans
            ((congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) (eqToHom_trans _ _)).trans
            ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ eqToHom _) (eqToHom_trans _ _)).trans
            ((eqToHom_trans _ _).trans
            ((congrArg eqToHom (Subsingleton.elim _ _)).trans
            ((eqToHom_trans _ _).symm.trans
            (congrArg (fun t => eqToHom _ ≫ t) (Category.id_comp _).symm))))))))
⟩ :
      (Functor.Fiber.mk (((fiberModelEquiv h x.val.base).inverse.obj x.val.model).property.trans
          x.property) : p.Fiber b) ⟶
        (Functor.Fiber.mk (((fiberModelEquiv h y.val.base).inverse.obj y.val.model).property.trans
          y.property) : p.Fiber b))) ?_
  intro φ ψ hφψ
  apply Subtype.ext
  apply Subtype.ext
  have hval : φ.val.val = ψ.val.val := congrArg (fun θ : (Functor.Fiber.mk (((fiberModelEquiv h x.val.base).inverse.obj x.val.model).property.trans x.property) : p.Fiber b) ⟶ (Functor.Fiber.mk (((fiberModelEquiv h y.val.base).inverse.obj y.val.model).property.trans y.property) : p.Fiber b) => θ.val) hφψ
  exact hval

/-- A fibred functor with essentially small fibres in universe 0 has a small total category
in universe 1, fibred over the same base, equivalent to the original total category strictly
over the base. -/
theorem fiberedCategory_smallTotalModel {C : Type 1} [Category.{v} C] {E : Type w}
    [Category.{z} E] {p : E ⥤ C} [p.IsFibered]
    (h : ∀ b, EssentiallySmall.{0} (p.Fiber b)) :
    ∃ (E₁ : Type 1) (_ : Category.{z} E₁) (p₁ : E₁ ⥤ C) (e₁ : E₁ ≌ E),
      p₁.IsFibered ∧ (∀ b, LocallySmall.{0} (p₁.Fiber b)) ∧ e₁.functor ⋙ p = p₁ :=
  ⟨fiberSmallTotal p h, inferInstance, fiberSmallTotalProj h, fiberSmallTotalEquiv h,
    fiberSmallTotalProj_isFibered h, fiberSmallTotalProj_locallySmallFiber h,
    fiberSmallTotalEquiv_functor_comp_proj h⟩

/-- The small slice model and the total-category equivalence over the base for the
derived-dual Picard stack of any derived object `E` whose total projection has essentially small
fibres in universe 0. -/
theorem dualPicardTotalModelDataOfFibreSmall
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hfibre : ∀ U : Over S, EssentiallySmall.{0}
      ((Pseudofunctor.CoGrothendieck.forget (dmStackDualPicard F hF hStk site hDM v E) ⋙
        AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F).Fiber U)) :
    let P := dmStackDualPicard F hF hStk site hDM v E
    ∃ (G : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
      (e : G.CoGrothendieck ≌ P.CoGrothendieck),
      e.functor ⋙ (Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down ⋙
          Pseudofunctor.CoGrothendieck.forget F) =
        Pseudofunctor.CoGrothendieck.forget G := by
  intro P
  let p : P.CoGrothendieck ⥤ Over S :=
    Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down ⋙
      Pseudofunctor.CoGrothendieck.forget F
  have hdownFib : (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤
      Pseudofunctor.CoGrothendieck F).IsFibered := by
    haveI : (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤
        Pseudofunctor.CoGrothendieck F).Faithful := inferInstance
    apply Functor.IsFibered.of_exists_isStronglyCartesian
    intro a R f
    let φ : AsSmall.up.obj R ⟶ a := ⟨f⟩
    have hφmap : AsSmall.down.map φ = f := rfl
    haveI : AsSmall.down.IsHomLift f φ :=
      IsHomLift.of_fac' AsSmall.down f φ (AsSmall.up_obj_down.{0, 1, 1} R) rfl
        (by
          show AsSmall.down.map φ =
            eqToHom (show R = R from AsSmall.up_obj_down.{0, 1, 1} R) ≫ f ≫
              eqToHom (rfl : AsSmall.down.obj a = AsSmall.down.obj a).symm
          rw [eqToHom_refl _ (show R = R from AsSmall.up_obj_down.{0, 1, 1} R)]
          simp only [hφmap, eqToHom_refl, Category.id_comp, Category.comp_id]
          rfl)
    refine ⟨AsSmall.up.obj R, φ, { universal_property' := ?_ }⟩
    intro a' g φ' hφ'
    let χ : a' ⟶ AsSmall.up.obj R := ⟨g⟩
    have hχmap : AsSmall.down.map χ = g := rfl
    have hχlift : AsSmall.down.IsHomLift g χ :=
      IsHomLift.of_fac' AsSmall.down g χ rfl (AsSmall.up_obj_down.{0, 1, 1} R)
        (by
          show AsSmall.down.map χ =
            eqToHom (rfl : AsSmall.down.obj a' = AsSmall.down.obj a') ≫ g ≫
              eqToHom (show R = R from (AsSmall.up_obj_down.{0, 1, 1} R).symm)
          rw [eqToHom_refl _ (show R = R from (AsSmall.up_obj_down.{0, 1, 1} R).symm)]
          simp only [hχmap, eqToHom_refl, Category.id_comp, Category.comp_id]
          rfl)
    refine ⟨χ, ⟨hχlift, ?_⟩, ?_⟩
    · apply AsSmall.down.map_injective
      have hfac' := IsHomLift.fac' AsSmall.down (g ≫ f) φ'
      rw [AsSmall.down.map_comp, hχmap, hφmap, hfac',
        eqToHom_refl _ (IsHomLift.domain_eq AsSmall.down (g ≫ f) φ'),
        eqToHom_refl _ (IsHomLift.codomain_eq AsSmall.down (g ≫ f) φ').symm,
        Category.id_comp, Category.comp_id]
      rfl
    · intro τ hτ
      haveI := hτ.1
      apply AsSmall.down.map_injective
      have hfac' := IsHomLift.fac' AsSmall.down g τ
      rw [hχmap, hfac', eqToHom_refl _ (IsHomLift.domain_eq AsSmall.down g τ)]
      show 𝟙 _ ≫ g ≫
          eqToHom (show R = R from (IsHomLift.codomain_eq AsSmall.down g τ).symm) = g
      rw [eqToHom_refl _ (show R = R from (IsHomLift.codomain_eq AsSmall.down g τ).symm)]
      simp
  have hqFib : p.IsFibered := by
    letI := hdownFib
    haveI : (AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F).IsFibered :=
      isFibered_comp _ _
    exact isFibered_comp _ _
  letI := hqFib
  have hloc : ∀ U : Over S, LocallySmall.{0} (p.Fiber U) := fun U => by
    haveI := hfibre U
    exact inferInstance
  obtain ⟨E₁, _, p₁, e₁, hp₁fib, hloc₁, he₁⟩ := fiberedCategory_smallTotalModel hfibre
  haveI := hp₁fib
  obtain ⟨G, e, he⟩ := fiberedCategory_hasPseudofunctor p₁ hloc₁
  refine ⟨G, e.trans e₁, ?_⟩
  show (e.functor ⋙ e₁.functor) ⋙ p = Pseudofunctor.CoGrothendieck.forget G
  exact (Functor.assoc e.functor e₁.functor p).trans ((congrArg (fun x : E₁ ⥤ Over S => e.functor ⋙ x) he₁).trans he)

/-- Step of `dual_picard_total_model`: the small slice model and the total-category
equivalence over the base, without the groupoid, stack and morphism conclusions. -/
@[blueprint "dual_picard_total_model_data"]
theorem dualPicardTotalModelData
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hE : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hDM E) :
    let P := dmStackDualPicard F hF hStk site hDM v E
    ∃ (G : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
      (e : G.CoGrothendieck ≌ P.CoGrothendieck),
      e.functor ⋙ (Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down ⋙
          Pseudofunctor.CoGrothendieck.forget F) =
        Pseudofunctor.CoGrothendieck.forget G := by
  exact dualPicardTotalModelDataOfFibreSmall F hF hStk site hDM v E
    (fun U => dualPicardFibreEssentiallySmall F hF hStk site hDM v E hE U)

end HodgeAtoms

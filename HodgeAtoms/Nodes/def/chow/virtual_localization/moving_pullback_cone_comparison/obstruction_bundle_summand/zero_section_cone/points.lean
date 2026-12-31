module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_projections
import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.zero_section_cone.standard_section

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {k : Type} [Field k] {M : StackOver (Spec (CommRingCat.of k))} (hM : IsSeparatedDMFiniteType M)
  {r s : ℕ} {E₁ E₂ : StackFiniteLocallyFreeModule M.X}
  (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 r E₁)
  (V₂ : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 s E₂)
  (V₁₂ : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 (r + s) (stackFiniteLocallyFree_biprod E₁ E₂))

/-- The standard universal section at the first projection of a point is the first component of the
universal section. -/
theorem universal_sectionProductFst_heq
    (h : ∀ {Y : StackInGroupoids.{0}} (f : Y.toSchPseudofunctor ⟶ V₁.total.toSchPseudofunctor)
      (y : Y.toSchPseudofunctor.CoGrothendieck), HEq (V₁.universal.1 (op ((map f).obj y)))
        (cartesianBundleSectionStack_sec (bundleSectionSheaf M.X E₁) f y))
    (y : V₁₂.total.toSchPseudofunctor.CoGrothendieck) :
    HEq (V₁.universal.1 (op ((map (sectionProductFst (V₁ := V₁) (V₁₂ := V₁₂) hM).left).obj y)))
      ((stackFiniteLocallyFree_biprod_fst E₁ E₂).val.app (op ((map V₁₂.proj).obj y)) (V₁₂.universal.1 (op y))) := by
  have hb : (map (bundleProj hM.1 V₁₂).left).obj y =
      cartesianBundleSectionStack_base (bundleSectionSheaf M.X E₁)
        (sectionProductFstLift (V₁ := V₁) (V₁₂ := V₁₂) hM) y := by
    rw [cartesianBundleSectionStack_base_eq, ← sectionProductFst_left_eq_lift_pub]
    exact congrArg (fun q => (map q).obj y) (sectionProductFst_proj hM).symm
  have hf := sectionProductFstLift_sec_formula (V₁ := V₁) (V₁₂ := V₁₂) hM y hb
  rw [sectionProductFst_left_eq_lift_pub]
  refine (h _ y).trans (HEq.trans ?_ (heq_of_eq hf))
  exact (cast_heq _ _).symm.trans (presheaf_map_eqToHom_heq _ _ _).symm

/-- The standard universal section at the second projection of a point is the second component of the
universal section. -/
theorem universal_sectionProductSnd_heq
    (h : ∀ {Y : StackInGroupoids.{0}} (f : Y.toSchPseudofunctor ⟶ V₂.total.toSchPseudofunctor)
      (y : Y.toSchPseudofunctor.CoGrothendieck), HEq (V₂.universal.1 (op ((map f).obj y)))
        (cartesianBundleSectionStack_sec (bundleSectionSheaf M.X E₂) f y))
    (y : V₁₂.total.toSchPseudofunctor.CoGrothendieck) :
    HEq (V₂.universal.1 (op ((map (sectionProductSnd (V₂ := V₂) (V₁₂ := V₁₂) hM).left).obj y)))
      ((stackFiniteLocallyFree_biprod_snd E₁ E₂).val.app (op ((map V₁₂.proj).obj y)) (V₁₂.universal.1 (op y))) := by
  have hb : (map (bundleProj hM.1 V₁₂).left).obj y =
      cartesianBundleSectionStack_base (bundleSectionSheaf M.X E₂)
        (sectionProductSndLift (V₂ := V₂) (V₁₂ := V₁₂) hM) y := by
    rw [cartesianBundleSectionStack_base_eq, ← sectionProductSnd_left_eq_lift_pub]
    exact congrArg (fun q => (map q).obj y) (sectionProductSnd_proj hM).symm
  have hf := sectionProductSndLift_sec_formula (V₂ := V₂) (V₁₂ := V₁₂) hM y hb
  rw [sectionProductSnd_left_eq_lift_pub]
  refine (h _ y).trans (HEq.trans ?_ (heq_of_eq hf))
  exact (cast_heq _ _).symm.trans (presheaf_map_eqToHom_heq _ _ _).symm

/-- The universal section vanishes at a point isomorphic to one of the zero section. -/
theorem universal_eq_zero_of_iso {X : StackInGroupoids.{0}} {hX : IsDeligneMumford X} {n : ℕ}
    {E : StackFiniteLocallyFreeModule X} (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX n E)
    {T : Scheme.{0}} (x : X.toSchPseudofunctor.obj ⟨op T⟩) (y : V.total.toSchPseudofunctor.obj ⟨op T⟩)
    (e : y ≅ (V.zero.app ⟨op T⟩).toFunctor.obj x) :
    V.universal.1 (op (⟨T, y⟩ : V.total.toSchPseudofunctor.CoGrothendieck)) =
      (0 : E.carrier.val.obj (op ((map V.proj).obj ⟨T, y⟩))) := by
  let θ : (⟨T, y⟩ : V.total.toSchPseudofunctor.CoGrothendieck) ⟶
      (map V.zero).obj (⟨T, x⟩ : X.toSchPseudofunctor.CoGrothendieck) :=
    (Pseudofunctor.CoGrothendieck.ι V.total.toSchPseudofunctor T).map e.hom
  have h := V.universal.2 θ.op
  rw [V.zero_universal] at h
  exact h.symm.trans (map_zero (E.carrier.val.map ((map V.proj).map θ).op).hom)

/-- Let one closed substack of the total space of a sum be cut out by the condition for the first
component together with the vanishing of the second. Then its preimage under the zero section of the second
factor is the closed substack cut out by the condition for the first, and all its points are images. -/
theorem closedSubstack_zeroSection
    (h₁ : ∀ {Y : StackInGroupoids.{0}} (f : Y.toSchPseudofunctor ⟶ V₁.total.toSchPseudofunctor)
      (y : Y.toSchPseudofunctor.CoGrothendieck), HEq (V₁.universal.1 (op ((map f).obj y)))
        (cartesianBundleSectionStack_sec (bundleSectionSheaf M.X E₁) f y))
    (h₂ : ∀ {Y : StackInGroupoids.{0}} (f : Y.toSchPseudofunctor ⟶ V₂.total.toSchPseudofunctor)
      (y : Y.toSchPseudofunctor.CoGrothendieck), HEq (V₂.universal.1 (op ((map f).obj y)))
        (cartesianBundleSectionStack_sec (bundleSectionSheaf M.X E₂) f y))
    (z : StackOver.Hom (bundleTotalSpace hM.1 V₁) (bundleTotalSpace hM.1 V₁₂))
    (e₁ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (bundleTotalSpace hM.1 V₁).X.toSchPseudofunctor)
      (G := (bundleTotalSpace hM.1 V₁).X.toSchPseudofunctor))
      (z.left.vcomp (sectionProductFst (V₁ := V₁) (V₁₂ := V₁₂) hM).left)
      (𝟙 (bundleTotalSpace hM.1 V₁).X.toSchPseudofunctor)))
    (e₂ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (bundleTotalSpace hM.1 V₁).X.toSchPseudofunctor)
      (G := (bundleTotalSpace hM.1 V₂).X.toSchPseudofunctor))
      (z.left.vcomp (sectionProductSnd (V₂ := V₂) (V₁₂ := V₁₂) hM).left)
      ((bundleProj hM.1 V₁).left.vcomp V₂.zero)))
    (sq : IsTwoCartesian (bundleProj hM.1 V₁).left z.left V₂.zero
      (sectionProductSnd (V₂ := V₂) (V₁₂ := V₁₂) hM).left)
    (C : ClosedSubstack V₁.total) (C' : ClosedSubstack V₁₂.total)
    (P : ∀ x : M.X.toSchPseudofunctor.CoGrothendieck, E₁.carrier.val.obj (op x) → Prop)
    (P' : ∀ x : M.X.toSchPseudofunctor.CoGrothendieck,
      (stackFiniteLocallyFree_biprod E₁ E₂).carrier.val.obj (op x) → Prop)
    (hP : ∀ x m, P' x m ↔ P x ((stackFiniteLocallyFree_biprod_fst E₁ E₂).val.app (op x) m) ∧
      (stackFiniteLocallyFree_biprod_snd E₁ E₂).val.app (op x) m = 0)
    (hC : ∀ y : V₁.total.toSchPseudofunctor.CoGrothendieck, C.objects.prop ⟨op y.base⟩ y.fiber ↔
      P ((map V₁.proj).obj y) (V₁.universal.1 (op y)))
    (hC' : ∀ y : V₁₂.total.toSchPseudofunctor.CoGrothendieck, C'.objects.prop ⟨op y.base⟩ y.fiber ↔
      P' ((map V₁₂.proj).obj y) (V₁₂.universal.1 (op y))) :
    C'.inverseImage z.left = C ∧
      ∀ T y, C'.objects.prop T y → ∃ x, Nonempty ((z.left.app T).toFunctor.obj x ≅ y) := by
  let f := (sectionProductFst (V₁ := V₁) (V₁₂ := V₁₂) hM).left
  let g := (sectionProductSnd (V₂ := V₂) (V₁₂ := V₁₂) hM).left
  have congrP : ∀ {x x' : M.X.toSchPseudofunctor.CoGrothendieck} (_ : x = x')
      {m : E₁.carrier.val.obj (op x)} {m' : E₁.carrier.val.obj (op x')} (_ : HEq m m'), P x m ↔ P x' m' := by
    rintro x _ rfl m m' h
    rw [eq_of_heq h]
  have congr0 : ∀ {x x' : M.X.toSchPseudofunctor.CoGrothendieck} (_ : x = x')
      {m : E₂.carrier.val.obj (op x)} {m' : E₂.carrier.val.obj (op x')} (_ : HEq m m'), m = 0 ↔ m' = 0 := by
    rintro x _ rfl m m' h
    rw [eq_of_heq h]
  have key : ∀ y : V₁₂.total.toSchPseudofunctor.CoGrothendieck, C'.objects.prop ⟨op y.base⟩ y.fiber ↔
      C.objects.prop ⟨op y.base⟩ ((f.app ⟨op y.base⟩).toFunctor.obj y.fiber) ∧
        V₂.universal.1 (op ((map g).obj y)) =
          (0 : E₂.carrier.val.obj (op ((map V₂.proj).obj ((map g).obj y)))) := by
    intro y
    have p₁ : (map V₁.proj).obj ((map f).obj y) = (map V₁₂.proj).obj y :=
      congrArg (fun q => (map q).obj y) (sectionProductFst_proj hM)
    have p₂ : (map V₂.proj).obj ((map g).obj y) = (map V₁₂.proj).obj y :=
      congrArg (fun q => (map q).obj y) (sectionProductSnd_proj hM)
    refine (hC' y).trans ((hP _ _).trans (and_congr ?_ ?_))
    · exact (congrP p₁ (universal_sectionProductFst_heq hM V₁ V₁₂ h₁ y)).symm.trans (hC ((map f).obj y)).symm
    · exact (congr0 p₂ (universal_sectionProductSnd_heq hM V₂ V₁₂ h₂ y)).symm
  constructor
  · have hz : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : V₁.total.toSchPseudofunctor.obj T),
        (C'.inverseImage z.left).objects.prop T x ↔ C.objects.prop T x := by
      intro T x
      obtain ⟨e₁⟩ := e₁
      obtain ⟨e₂⟩ := e₂
      let a₁ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁ T)).app x
      let a₂ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₂ T)).app x
      have := C.isClosedUnderIsomorphisms
      refine (ClosedSubstack.mem_inverseImage_iff _ _ T x).trans
        ((key ⟨T.as.unop, (z.left.app T).toFunctor.obj x⟩).trans ?_)
      refine (and_iff_left ?_).trans ((C.objects.prop T).prop_iff_of_iso a₁)
      exact universal_eq_zero_of_iso V₂ ((V₁.proj.app T).toFunctor.obj x) _ a₂
    exact le_antisymm (ClosedSubstack.le_iff.mpr fun T x => (hz T x).mp)
      (ClosedSubstack.le_iff.mpr fun T x => (hz T x).mpr)
  · intro T y hy
    have h0 := ((key ⟨T.as.unop, y⟩).mp hy).2
    obtain ⟨i⟩ := nonempty_iso_zero_of_universal_eq_zero V₂ _ h0
    obtain ⟨a, -, ha⟩ := sq.exists_obj_of_iso _ y i
    exact ⟨a, ha⟩

end HodgeAtoms.Stack

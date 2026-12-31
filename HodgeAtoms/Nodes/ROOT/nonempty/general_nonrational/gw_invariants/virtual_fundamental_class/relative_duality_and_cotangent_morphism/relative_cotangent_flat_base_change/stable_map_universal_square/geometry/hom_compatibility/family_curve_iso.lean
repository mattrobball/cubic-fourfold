module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_natural
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.total_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_natural.api
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square

/-! # Two families of marked maps with the same curves

If two families of marked maps over a stack, possibly to different targets, have isomorphic curves,
then the two maps to the stack of marked curves are isomorphic. -/

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

/-- Let `b₁` and `b₂` send marked maps to families of curves, with the total space of the curve of
the marked map as total space. Two families of marked maps `Ψ₁` and `Ψ₂` over the same stack whose
curves are isomorphic by `κ`, naturally, over the base and with the same markings, have isomorphic
families of curves, by an isomorphism which is `κ` on total spaces. -/
theorem exists_familyCurve_iso {n : ℕ} {S₁ Y₁ S₂ Y₂ : Scheme.{0}} {s₁ : Y₁ ⟶ S₁} {s₂ : Y₂ ⟶ S₂}
    (P₁ : (markedMapSlicePseudofunctor s₁ n).ObjectProperty) [P₁.IsClosedUnderMapObj]
    (P₂ : (markedMapSlicePseudofunctor s₂ n).ObjectProperty) [P₂.IsClosedUnderMapObj]
    (b₁ : sliceExtension P₁.fullsubcategory ⟶ markedCurveStack n)
    (b₂ : sliceExtension P₂.fullsubcategory ⟶ markedCurveStack n)
    (τ₁ : ∀ x : (sliceExtension P₁.fullsubcategory).CoGrothendieck,
      (MarkedCurveSections.familyOf (T := x.base)
        (fib[b₁,⟨op x.base⟩].obj x.fiber)).space.left.obj ≅
        yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total)
    (hτ₁ : ∀ (x y : (sliceExtension P₁.fullsubcategory).CoGrothendieck) (f : x ⟶ y),
      markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map b₁).map f) ≫ (τ₁ y).hom =
        (τ₁ x).hom ≫ yoneda.map (markedMapTotalCurveMap P₁
          ((sliceExtensionTotalComparison P₁.fullsubcategory).map f)))
    (hb₁ : ∀ x : (sliceExtension P₁.fullsubcategory).CoGrothendieck,
      (τ₁ x).hom ≫ yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.toBase ≫ eqToHom x.fiber.2) =
        (MarkedCurveSections.familyOf (T := x.base)
          (fib[b₁,⟨op x.base⟩].obj x.fiber)).space.hom.hom)
    (hm₁ : ∀ (x : (sliceExtension P₁.fullsubcategory).CoGrothendieck) (i : Fin n),
      yoneda.map (eqToHom x.fiber.2) ≫ ((MarkedCurveSections.familyOf (T := x.base)
          (fib[b₁,⟨op x.base⟩].obj x.fiber)).marking i).hom ≫ (τ₁ x).hom =
        yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.marking i))
    (τ₂ : ∀ x : (sliceExtension P₂.fullsubcategory).CoGrothendieck,
      (MarkedCurveSections.familyOf (T := x.base)
        (fib[b₂,⟨op x.base⟩].obj x.fiber)).space.left.obj ≅
        yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total)
    (hτ₂ : ∀ (x y : (sliceExtension P₂.fullsubcategory).CoGrothendieck) (f : x ⟶ y),
      markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map b₂).map f) ≫ (τ₂ y).hom =
        (τ₂ x).hom ≫ yoneda.map (markedMapTotalCurveMap P₂
          ((sliceExtensionTotalComparison P₂.fullsubcategory).map f)))
    (hb₂ : ∀ x : (sliceExtension P₂.fullsubcategory).CoGrothendieck,
      (τ₂ x).hom ≫ yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.toBase ≫ eqToHom x.fiber.2) =
        (MarkedCurveSections.familyOf (T := x.base)
          (fib[b₂,⟨op x.base⟩].obj x.fiber)).space.hom.hom)
    (hm₂ : ∀ (x : (sliceExtension P₂.fullsubcategory).CoGrothendieck) (i : Fin n),
      yoneda.map (eqToHom x.fiber.2) ≫ ((MarkedCurveSections.familyOf (T := x.base)
          (fib[b₂,⟨op x.base⟩].obj x.fiber)).marking i).hom ≫ (τ₂ x).hom =
        yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.marking i))
    {C : SchPseudofunctor.{0}}
    (Ψ₁ : C ⟶ sliceExtension P₁.fullsubcategory) (Ψ₂ : C ⟶ sliceExtension P₂.fullsubcategory)
    (h₁ : ∀ x, ((Pseudofunctor.CoGrothendieck.map Ψ₁ ⋙
      sliceExtensionTotalComparison P₁.fullsubcategory).obj x).base.left = x.base)
    (h₂ : ∀ x, ((Pseudofunctor.CoGrothendieck.map Ψ₂ ⋙
      sliceExtensionTotalComparison P₂.fullsubcategory).obj x).base.left = x.base)
    (κ : ∀ x, ((Pseudofunctor.CoGrothendieck.map Ψ₁ ⋙
        sliceExtensionTotalComparison P₁.fullsubcategory).obj x).fiber.obj.of.obj.curve.total ≅
      ((Pseudofunctor.CoGrothendieck.map Ψ₂ ⋙
        sliceExtensionTotalComparison P₂.fullsubcategory).obj x).fiber.obj.of.obj.curve.total)
    (hκ : MarkedMapTotalCurveNatural P₁ P₂ _ _ κ)
    (hκb : ∀ x, (κ x).hom ≫ ((Pseudofunctor.CoGrothendieck.map Ψ₂ ⋙
        sliceExtensionTotalComparison P₂.fullsubcategory).obj x).fiber.obj.of.obj.curve.toBase =
      ((Pseudofunctor.CoGrothendieck.map Ψ₁ ⋙
        sliceExtensionTotalComparison P₁.fullsubcategory).obj x).fiber.obj.of.obj.curve.toBase ≫
          eqToHom ((h₁ x).trans (h₂ x).symm))
    (hκm : ∀ x i, ((Pseudofunctor.CoGrothendieck.map Ψ₁ ⋙
        sliceExtensionTotalComparison P₁.fullsubcategory).obj x).fiber.obj.of.obj.curve.marking i ≫
          (κ x).hom = eqToHom ((h₁ x).trans (h₂ x).symm) ≫
      ((Pseudofunctor.CoGrothendieck.map Ψ₂ ⋙
        sliceExtensionTotalComparison P₂.fullsubcategory).obj x).fiber.obj.of.obj.curve.marking i) :
    ∃ w : Ψ₁ ≫ b₁ ≅ Ψ₂ ≫ b₂, ∀ (T : Scheme.{0}) (y : C.obj ⟨op T⟩),
      (MarkedCurveSections.familyHom (T := T)
          ((w.hom.as.app ⟨op T⟩).toNatTrans.app y)).left.hom ≫
          (τ₂ ⟨T, fib[Ψ₂,⟨op T⟩].obj y⟩).hom =
        (τ₁ ⟨T, fib[Ψ₁,⟨op T⟩].obj y⟩).hom ≫ yoneda.map (κ ⟨T, y⟩).hom := by
  let M₁ := Pseudofunctor.CoGrothendieck.map Ψ₁
  let M₂ := Pseudofunctor.CoGrothendieck.map Ψ₂
  let W₁ := Pseudofunctor.CoGrothendieck.map (Ψ₁ ≫ b₁)
  let W₂ := Pseudofunctor.CoGrothendieck.map (Ψ₂ ≫ b₂)
  -- The isomorphism of total spaces.
  let φ (x : C.CoGrothendieck) := τ₁ (M₁.obj x) ≪≫ yoneda.mapIso (κ x) ≪≫ (τ₂ (M₂.obj x)).symm
  have hφ (x : C.CoGrothendieck) : (φ x).hom ≫ (τ₂ (M₂.obj x)).hom =
      (τ₁ (M₁.obj x)).hom ≫ yoneda.map (κ x).hom := by
    simp only [φ, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hi (x : C.CoGrothendieck) : ∃ i : W₁.obj x ≅ W₂.obj x,
      i.hom.base = 𝟙 x.base ∧ markedCurveTotalMap i.hom = (φ x).hom := by
    refine exists_iso_of_markedCurve_total_iso (x := W₁.obj x) (y := W₂.obj x) rfl (φ x) ?_ ?_
    · change (φ x).hom ≫ (MarkedCurveSections.familyOf (T := x.base)
          (fib[b₂,⟨op x.base⟩].obj (M₂.obj x).fiber)).space.hom.hom =
        (MarkedCurveSections.familyOf (T := x.base)
          (fib[b₁,⟨op x.base⟩].obj (M₁.obj x).fiber)).space.hom.hom ≫ yoneda.map (𝟙 x.base)
      refine Eq.trans ?_ ((congrArg (_ ≫ ·) (yoneda.map_id x.base)).trans (Category.comp_id _)).symm
      refine (congrArg (_ ≫ ·) (hb₂ (M₂.obj x)).symm).trans ?_
      refine Eq.trans ?_ (hb₁ (M₁.obj x))
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hφ x)).trans ?_)
      refine (Category.assoc _ _ _).trans (congrArg ((τ₁ (M₁.obj x)).hom ≫ ·) ?_)
      refine (yoneda.map_comp _ _).symm.trans (congrArg yoneda.map ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hκb x)).trans ?_)
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      exact eqToHom_trans _ _
    · intro i
      change ((MarkedCurveSections.familyOf (T := x.base)
          (fib[b₁,⟨op x.base⟩].obj (M₁.obj x).fiber)).marking i).hom ≫ (φ x).hom =
        yoneda.map (𝟙 x.base) ≫ ((MarkedCurveSections.familyOf (T := x.base)
          (fib[b₂,⟨op x.base⟩].obj (M₂.obj x).fiber)).marking i).hom
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
      refine (cancel_epi (yoneda.map (eqToHom (M₁.obj x).fiber.2))).mp ?_
      refine (cancel_mono (τ₂ (M₂.obj x)).hom).mp ?_
      rw [Category.assoc, Category.assoc, hφ]
      refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hm₁ (M₁.obj x) i)).trans ?_)
      refine (yoneda.map_comp _ _).symm.trans ((congrArg yoneda.map (hκm x i)).trans ?_)
      refine (yoneda.map_comp _ _).trans ?_
      refine (congrArg (_ ≫ ·) (hm₂ (M₂.obj x) i).symm).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine congrArg (· ≫ _) ?_
      refine (yoneda.map_comp _ _).symm.trans (congrArg yoneda.map ?_)
      exact eqToHom_trans _ _
  choose i hib hit using hi
  -- It is natural.
  have hW₁ {x y : C.CoGrothendieck} (f : x ⟶ y) :
      W₁.map f = (Pseudofunctor.CoGrothendieck.map b₁).map (M₁.map f) :=
    (CategoryTheory.Functor.congr_hom (Pseudofunctor.CoGrothendieck.map_comp_eq Ψ₁ b₁) f).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have hW₂ {x y : C.CoGrothendieck} (f : x ⟶ y) :
      W₂.map f = (Pseudofunctor.CoGrothendieck.map b₂).map (M₂.map f) :=
    (CategoryTheory.Functor.congr_hom (Pseudofunctor.CoGrothendieck.map_comp_eq Ψ₂ b₂) f).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  let η : W₁ ≅ W₂ := NatIso.ofComponents i (by
    intro x y f
    refine markedCurveTotalMap_ext _ _ ?_ ?_
    · change f.base ≫ (i y).hom.base = (i x).hom.base ≫ f.base
      rw [hib, hib]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · rw [markedCurveTotalMap_comp, markedCurveTotalMap_comp, hit, hit, hW₁, hW₂]
      refine (cancel_mono (τ₂ (M₂.obj y)).hom).mp ?_
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hφ y)).trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (hτ₂ _ _ (M₂.map f))).symm
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hτ₁ _ _ (M₁.map f))).trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine Eq.trans ?_ (congrArg (· ≫ _) (hφ x)).symm
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine congrArg (_ ≫ ·) ?_
      refine (yoneda.map_comp _ _).symm.trans (Eq.trans ?_ (yoneda.map_comp _ _))
      exact congrArg yoneda.map ((markedMapTotalCurveNatural_iff P₁ P₂ _ _ κ).1 hκ x y f))
  obtain ⟨w, hw⟩ := exists_strongTransIso_of_total (Ψ₁ ≫ b₁) (Ψ₂ ≫ b₂) η hib
  refine ⟨w, fun T y => ?_⟩
  have h := (markedCurveTotalMap_ι (T := T) ((w.hom.as.app ⟨op T⟩).toNatTrans.app y)).symm.trans
    ((congrArg markedCurveTotalMap (hw T y)).trans (hit ⟨T, y⟩))
  exact (congrArg (· ≫ _) h).trans (hφ ⟨T, y⟩)

end HodgeAtoms.Stack

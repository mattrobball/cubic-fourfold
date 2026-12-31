module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.total_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_total_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

/-! # The value of a family of marked maps at a point, after a change of test scheme

A point of the universal curve over a family of marked maps to `Y` has a value in `Y`. The value of
the restricted point is the restriction of the value. The proof works in the total categories,
where sections, families and curves of marked maps are natural in all arrows. -/

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

/-- The extra section of a family of curves is natural in all arrows of the total category of the
universal curve. -/
theorem universalCurve_section_totalMap {n : ℕ}
    {x y : (universalPrestableCurve.{0} n).data.curve.CoGrothendieck} (f : x ⟶ y) :
    x.fiber.val.section_.hom ≫ markedCurveTotalMap
        ((Pseudofunctor.CoGrothendieck.map
          (universalPrestableCurve.{0} n).data.projection).map f) =
      yoneda.map f.base ≫ y.fiber.val.section_.hom := by
  have h1 : ((Pseudofunctor.CoGrothendieck.map
      (universalPrestableCurve.{0} n).data.projection).map f).fiber = f.fiber.hom :=
    Category.comp_id _
  have hs : x.fiber.val.section_.hom ≫
      (MarkedCurveSections.familyHom (T := x.base) f.fiber.hom).left.hom =
      (((universalPrestableCurve.{0} n).data.curve.map f.base.op.toLoc).toFunctor.obj
        y.fiber).val.section_.hom :=
    congrArg (fun s => s.section_.hom) f.fiber.map_val
  rw [markedCurveTotalMap_def]
  refine (congrArg (fun k => _ ≫ (MarkedCurveSections.familyHom (T := x.base) k).left.hom ≫ _)
    h1).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hs).trans ?_)
  exact SplitEpi.pullback_section_fst _ _

/-- A 2-cell between two maps to the stack of marked curves is natural on total spaces, for all
arrows of the total category. -/
theorem markedCurveTotalMap_cell {n : ℕ} {M : SchPseudofunctor.{0}} {F G : M ⟶ markedCurveStack.{0} n}
    (α : F ⟶ G) {x y : M.CoGrothendieck} (k : x ⟶ y) :
    markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map F).map k) ≫
        (MarkedCurveSections.familyHom (T := y.base)
          ((α.as.app ⟨op y.base⟩).toNatTrans.app y.fiber)).left.hom =
      (MarkedCurveSections.familyHom (T := x.base)
          ((α.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)).left.hom ≫
        markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map G).map k) := by
  have h := congrArg markedCurveTotalMap (coGrothendieck_map_modification_naturality F G α k)
  rw [markedCurveTotalMap_comp, markedCurveTotalMap_comp] at h
  refine (congrArg (_ ≫ ·) (markedCurveTotalMap_ι _).symm).trans (h.trans ?_)
  exact congrArg (· ≫ _) (markedCurveTotalMap_ι _)

/-- The 2-cell which identifies the curve of a point of a fibre product with the curve of the
family of maps, with its components. -/
theorem exists_pointCell {U M N B C K D : SchPseudofunctor.{0}} (m : U ⟶ M) (s : U ⟶ C)
    (Φ : M ⟶ N) (p : N ⟶ B) (q : C ⟶ B) (i : m ≫ Φ ≫ p ≅ s ≫ q) (b : B ⟶ D) (c : C ⟶ K)
    (pr : K ⟶ D) (e : q ≫ b ≅ c ≫ pr) :
    ∃ α : (s ≫ c) ≫ pr ⟶ (m ≫ Φ) ≫ p ≫ b, ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : U.obj V),
      (α.as.app V).toNatTrans.app x =
        (e.inv.as.app V).toNatTrans.app (fib[s,V].obj x) ≫
          fib[b,V].map ((i.inv.as.app V).toNatTrans.app x) := by
  refine ⟨(α_ s c pr).hom ≫ s ◁ e.inv ≫ (α_ s q b).inv ≫ i.inv ▷ b ≫
    (α_ m (Φ ≫ p) b).hom ≫ m ◁ (α_ Φ p b).hom ≫ (α_ m Φ (p ≫ b)).inv, fun V x => ?_⟩
  refine (Category.id_comp _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.id_comp _).trans ?_
  refine (congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)
  exact (Category.id_comp _).trans (Category.id_comp _)

/-- Four squares joined: a section, a change of family, an identification and a value. -/
theorem comp_eq_of_four_squares {C : Type*} [Category C] {A A' B B' D D' E E' Z : C}
    (s : A ⟶ B) (s' : A' ⟶ B') (f : A ⟶ A') (T : B ⟶ B') (a : B ⟶ D) (a' : B' ⟶ D')
    (U : D ⟶ D') (t : D ⟶ E) (t' : D' ⟶ E') (m : E ⟶ E') (v : E ⟶ Z) (v' : E' ⟶ Z)
    (h1 : s ≫ T = f ≫ s') (h2 : T ≫ a' = a ≫ U) (h3 : U ≫ t' = t ≫ m) (h4 : v = m ≫ v') :
    s ≫ a ≫ t ≫ v = f ≫ s' ≫ a' ≫ t' ≫ v' := by
  rw [h4, ← Category.assoc t, ← h3, Category.assoc, ← Category.assoc a, ← h2, Category.assoc,
    ← Category.assoc s, h1, Category.assoc]

/-- The naturality of a 2-cell between composite maps to the stack of marked curves, with the
functors on total categories applied one after the other. -/
theorem markedCurveTotalMap_cell_comp {n : ℕ} {M N N' : SchPseudofunctor.{0}} (a : M ⟶ N)
    (b : N ⟶ markedCurveStack.{0} n) (c : M ⟶ N') (d : N' ⟶ markedCurveStack.{0} n)
    (α : a ≫ b ⟶ c ≫ d) {x y : M.CoGrothendieck} (k : x ⟶ y) :
    markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map b).map
          ((Pseudofunctor.CoGrothendieck.map a).map k)) ≫
        (MarkedCurveSections.familyHom (T := y.base)
          ((α.as.app ⟨op y.base⟩).toNatTrans.app y.fiber)).left.hom =
      (MarkedCurveSections.familyHom (T := x.base)
          ((α.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)).left.hom ≫
        markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map d).map
          ((Pseudofunctor.CoGrothendieck.map c).map k)) := by
  rw [← coGrothendieck_map_comp_map, ← coGrothendieck_map_comp_map]
  exact markedCurveTotalMap_cell α k

variable {S Y : Scheme.{0}} {sY : Y ⟶ S} {n : ℕ}
  (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]

/-- The map to `Y` of a family of marked maps is natural in all arrows of the slice stack. -/
theorem curvePoint_map_naturality
    {x y : (sliceExtension P.fullsubcategory).CoGrothendieck} (g : x ⟶ y) :
    yoneda.map (x.fiber.1.fiber.obj.of.obj.map ≫ pullback.fst sY x.fiber.1.base.hom) =
      yoneda.map (markedMapTotalCurveMap P
        ((sliceExtensionTotalComparison P.fullsubcategory).map g)) ≫
        yoneda.map (y.fiber.1.fiber.obj.of.obj.map ≫ pullback.fst sY y.fiber.1.base.hom) :=
  (congrArg yoneda.map (markedMapTotalCurveMap_comm P
    ((sliceExtensionTotalComparison P.fullsubcategory).map g)).2.2.symm).trans
      (yoneda.map_comp _ _)

/-- A point of the universal curve over a family of marked maps has a value in `Y`, natural in all
arrows of the total category of the points. -/
theorem curvePoint_value_naturality {U : SchPseudofunctor.{0}}
    (k : U ⟶ (universalPrestableCurve.{0} n).data.curve) (ψ : U ⟶ sliceExtension P.fullsubcategory)
    (r : sliceExtension P.fullsubcategory ⟶ markedCurveStack.{0} n)
    (α : k ≫ (universalPrestableCurve.{0} n).data.projection ⟶ ψ ≫ r)
    (τ : ∀ x : (sliceExtension P.fullsubcategory).CoGrothendieck,
      (MarkedCurveSections.familyOf (T := x.base)
        (fib[r,⟨op x.base⟩].obj x.fiber)).space.left.obj ≅
        yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total)
    (hτ : ∀ (x y : (sliceExtension P.fullsubcategory).CoGrothendieck) (f : x ⟶ y),
      markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map r).map f) ≫ (τ y).hom =
        (τ x).hom ≫ yoneda.map (markedMapTotalCurveMap P
          ((sliceExtensionTotalComparison P.fullsubcategory).map f)))
    {x y : U.CoGrothendieck} (f : x ⟶ y) :
    (fib[k,⟨op x.base⟩].obj x.fiber).val.section_.hom ≫
        (MarkedCurveSections.familyHom (T := x.base)
          ((α.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)).left.hom ≫
        (τ ⟨x.base, fib[ψ,⟨op x.base⟩].obj x.fiber⟩).hom ≫
        yoneda.map ((fib[ψ,⟨op x.base⟩].obj x.fiber).1.fiber.obj.of.obj.map ≫
          pullback.fst sY (fib[ψ,⟨op x.base⟩].obj x.fiber).1.base.hom) =
      yoneda.map f.base ≫ (fib[k,⟨op y.base⟩].obj y.fiber).val.section_.hom ≫
        (MarkedCurveSections.familyHom (T := y.base)
          ((α.as.app ⟨op y.base⟩).toNatTrans.app y.fiber)).left.hom ≫
        (τ ⟨y.base, fib[ψ,⟨op y.base⟩].obj y.fiber⟩).hom ≫
        yoneda.map ((fib[ψ,⟨op y.base⟩].obj y.fiber).1.fiber.obj.of.obj.map ≫
          pullback.fst sY (fib[ψ,⟨op y.base⟩].obj y.fiber).1.base.hom) := by
  exact comp_eq_of_four_squares _ _ _ _ _ _ _ _ _ _ _ _
    (universalCurve_section_totalMap ((Pseudofunctor.CoGrothendieck.map k).map f))
    (markedCurveTotalMap_cell_comp k (universalPrestableCurve.{0} n).data.projection ψ r α f)
    (hτ _ _ ((Pseudofunctor.CoGrothendieck.map ψ).map f))
    (curvePoint_map_naturality P ((Pseudofunctor.CoGrothendieck.map ψ).map f))

/-- Let `Φ` be a family of marked maps over `M`, and let `C ⟶ B` be a change of base of the
universal curve. The value at a point of the fibre product of `M` and `C` is compatible with a
change of the test scheme. -/
theorem curvePoint_value_pullback {M B C : SchPseudofunctor.{0}}
    (Φ : M ⟶ sliceExtension P.fullsubcategory) (p : sliceExtension P.fullsubcategory ⟶ B)
    (q : C ⟶ B) (b : B ⟶ markedCurveStack.{0} n)
    (c : C ⟶ (universalPrestableCurve.{0} n).data.curve)
    (e : q ≫ b ≅ c ≫ (universalPrestableCurve.{0} n).data.projection)
    (τ : ∀ x : (sliceExtension P.fullsubcategory).CoGrothendieck,
      (MarkedCurveSections.familyOf (T := x.base)
        (fib[p ≫ b,⟨op x.base⟩].obj x.fiber)).space.left.obj ≅
        yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total)
    (hτ : ∀ (x y : (sliceExtension P.fullsubcategory).CoGrothendieck) (f : x ⟶ y),
      markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map (p ≫ b)).map f) ≫ (τ y).hom =
        (τ x).hom ≫ yoneda.map (markedMapTotalCurveMap P
          ((sliceExtensionTotalComparison P.fullsubcategory).map f)))
    {V W : LocallyDiscrete Scheme.{0}ᵒᵖ} (v : V ⟶ W)
    (x : (TauCeti.Stack.twoFiberProduct (Φ ≫ p) q).obj V)
    (x' : (TauCeti.Stack.twoFiberProduct (Φ ≫ p) q).obj W)
    (hx' : x' = ((TauCeti.Stack.twoFiberProduct (Φ ≫ p) q).map v).toFunctor.obj x) :
    (fib[c,W].obj x'.snd).val.section_.hom ≫
        (MarkedCurveSections.familyHom (T := W.as.unop)
          ((e.inv.as.app W).toNatTrans.app x'.snd ≫ fib[b,W].map x'.iso.inv)).left.hom ≫
        (τ ⟨W.as.unop, fib[Φ,W].obj x'.fst⟩).hom ≫
        yoneda.map ((fib[Φ,W].obj x'.fst).1.fiber.obj.of.obj.map ≫
          pullback.fst sY (fib[Φ,W].obj x'.fst).1.base.hom) =
      yoneda.map v.as.unop ≫ (fib[c,V].obj x.snd).val.section_.hom ≫
        (MarkedCurveSections.familyHom (T := V.as.unop)
          ((e.inv.as.app V).toNatTrans.app x.snd ≫ fib[b,V].map x.iso.inv)).left.hom ≫
        (τ ⟨V.as.unop, fib[Φ,V].obj x.fst⟩).hom ≫
        yoneda.map ((fib[Φ,V].obj x.fst).1.fiber.obj.of.obj.map ≫
          pullback.fst sY (fib[Φ,V].obj x.fst).1.base.hom) := by
  let U := TauCeti.Stack.twoFiberProduct (Φ ≫ p) q
  obtain ⟨α, hα⟩ := exists_pointCell (TauCeti.Stack.twoFiberProduct.fst (Φ ≫ p) q)
    (TauCeti.Stack.twoFiberProduct.snd (Φ ≫ p) q) Φ p q
    (TauCeti.Stack.twoFiberProduct.iso (Φ ≫ p) q) b c
    (universalPrestableCurve.{0} n).data.projection e
  have h := curvePoint_value_naturality P (TauCeti.Stack.twoFiberProduct.snd (Φ ≫ p) q ≫ c)
    (TauCeti.Stack.twoFiberProduct.fst (Φ ≫ p) q ≫ Φ) (p ≫ b) α τ hτ
    (x := (⟨W.as.unop, x'⟩ : U.CoGrothendieck)) (y := (⟨V.as.unop, x⟩ : U.CoGrothendieck))
    ⟨v.as.unop, eqToHom hx'⟩
  rw [hα, hα] at h
  exact h

end HodgeAtoms

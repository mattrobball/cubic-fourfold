module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.classifier_agreement
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.kernel_classifier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.kernel_agreement
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.kernel_eval
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans MonObj MonoidalCategory
open CartesianMonoidalCategory
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

/-- The comparison on the total spaces of the two stable-map families
identifies the kernel transport with the prescribed action on curves. -/
theorem mixedFamilyKernel {C Z D : SchPseudofunctor.{0}}
    {S : Scheme.{0}} {H U X B : Over S} [GrpObj H] [ModObj H U] [ModObj H X]
    {π : U ⟶ B} {Y : Over B.left} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (h : IsAlgebraicAssociatedBundle γ[H,U] γ[H,X] π Y cover) {n : ℕ}
    (P : (markedMapSlicePseudofunctor X.hom n).ObjectProperty) [P.IsClosedUnderMapObj]
    (Q : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [Q.IsClosedUnderMapObj]
    (r₀ : sliceExtension Q.fullsubcategory ⟶ markedCurveStack.{0} n)
    (τ₃ : ∀ x : (sliceExtension Q.fullsubcategory).CoGrothendieck,
      (familyOf (T := x.base) (fib[r₀,⟨op x.base⟩].obj x.fiber)).space.left.obj ≅
        yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total)
    (hτ₃ : ∀ (x y : (sliceExtension Q.fullsubcategory).CoGrothendieck) (f : x ⟶ y),
      markedCurveTotalMap ((map r₀).map f) ≫ (τ₃ y).hom = (τ₃ x).hom ≫
        yoneda.map (markedMapTotalCurveMap Q ((sliceExtensionTotalComparison Q.fullsubcategory).map f)))
    (Φ : Z ⟶ sliceExtension Q.fullsubcategory) :
    let r := Φ ≫ r₀
    let M := sliceExtension P.fullsubcategory
    ∀ (q : C ⟶ Z) (p : C ⟶ M) (g : M ⟶ D) (d : D ⟶ markedCurveStack.{0} n)
      (w : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := C) (G := markedCurveStack.{0} n))
        (q.vcomp r) (p.vcomp (g.vcomp d))),
    let m := map (q ≫ Φ)
    let ξ := fun x => ((map p).obj x).fiber.1.fiber.obj.of.obj
    let ζ := fun x => (m.obj x).fiber.1.fiber.obj.of.obj
    let L := fun x : M.CoGrothendieck => familyOf (T := x.base) (fib[g ≫ d,⟨op x.base⟩].obj x.fiber)
    ∀ (τ : ∀ x, (L x).space.left.obj ≅ yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total)
      (_hτ : ∀ (x y : M.CoGrothendieck) (f : x ⟶ y),
        markedCurveTotalMap ((map (g ≫ d)).map f) ≫ (τ y).hom =
          (τ x).hom ≫ yoneda.map (markedMapTotalCurveMap P
            ((sliceExtensionTotalComparison P.fullsubcategory).map f)))
      (_hb : ∀ x, (τ x).hom ≫ yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.toBase ≫
          eqToHom x.fiber.2) = (L x).space.hom.hom)
      (_hm : ∀ x i, yoneda.map (eqToHom x.fiber.2) ≫ ((L x).marking i).hom ≫ (τ x).hom =
        yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.marking i)),
    let A := fun x : C.CoGrothendieck => L ((map p).obj x)
    let ev := fun x : C.CoGrothendieck =>
      let y := (map p).obj x
      (τ y).hom ≫ yoneda.map (y.fiber.1.fiber.obj.of.obj.map ≫ pullback.fst X.hom y.fiber.1.base.hom)
    let R := TauCeti.Stack.twoFiberProduct q q
    let a := TauCeti.Stack.twoFiberProduct.fst q q
    let b := TauCeti.Stack.twoFiberProduct.snd q q
    let F := map a ⋙ map p
    let δ := fun x : C.CoGrothendieck => (⟨x.base,⟨x.fiber,x.fiber,Iso.refl _⟩⟩ : R.CoGrothendieck)
    ∀ (t : (b ≫ p) ≫ g ≅ (a ≫ p) ≫ g)
      (_diag : ∀ x, cellAt t.hom ⟨op (δ x).base⟩ (δ x).fiber = 𝟙 _)
      (_rig : ∀ σ : F ⟶ F, (∀ x, (σ.app x).base = 𝟙 _) →
        (∀ x, σ.app (δ x) = 𝟙 _) → ∀ x, σ.app x = 𝟙 _)
      (u : ∀ x : C.CoGrothendieck, x.base ⟶ U.left)
      (κ : ∀ x, (ζ x).curve.total ⟶ (ξ x).curve.total)
      (j : ∀ x, (ξ x).curve.total ⟶ (U ⊗ X).left)
      (_hw : ∀ x : C.CoGrothendieck,
        (familyHom (T := x.base) (cellAt w.hom ⟨op x.base⟩ x.fiber)).left.hom ≫
          (τ ((map p).obj x)).hom = (τ₃ (m.obj x)).hom ≫ yoneda.map (κ x))
      (_ju : ∀ x, j x ≫ (fst U X).left = (ξ x).curve.toBase ≫ eqToHom ((map p).obj x).fiber.2 ≫ u x)
      (_jx : ∀ x, j x ≫ (snd U X).left = (ξ x).map ≫ pullback.fst X.hom ((map p).obj x).fiber.1.base.hom)
      (_jy : ∀ x, (ζ x).map ≫ pullback.fst Y.hom (m.obj x).fiber.1.base.hom =
        κ x ≫ j x ≫ cover.left),
    ∀ (_test : ∀ x : R.CoGrothendieck,
      let V := LocallyDiscrete.mk (op x.base)
      let i := (map a).obj x
      let k := (map b).obj x
      ∃ (s : x.base ⟶ S) (z : Over.mk s ⟶ H) (v : Over.mk s ⟶ U),
        u i = v.left ∧ u k = (z • v).left ∧
        ∀ σ : yoneda.obj x.base ⟶ (A i).space.left.obj, σ ≫ (A i).space.hom.hom = 𝟙 _ →
          ∀ y : Over.mk s ⟶ X, σ ≫ ev i = yoneda.map y.left →
            σ ≫ (familyHom (T := x.base) (fib[d,V].map (cellAt t.inv V x.fiber))).left.hom ≫
              ev k = yoneda.map (z • y).left),
    ∀ V (x : R.obj V), fib[d,V].map (cellAt t.inv V x) =
      cellAt w.inv V x.fst ≫ fib[r,V].map x.iso.hom ≫ cellAt w.hom V x.snd := by
  intro r M q p g d w m ξ ζ L τ hτ hb hm A ev R a b F δ t diag rig u κ j hw ju jx jy test
  let s := fun x => (τ ((map p).obj x)).hom
  refine mixedKernelClassifier h P q p g d r w τ hτ hb hm t diag rig u
    (fun x => s x ≫ yoneda.map (j x)) ?_ ?_ ?_
  · intro x
    refine (Category.assoc _ _ _).trans ?_
    rw [← yoneda.map_comp, ju, ← Category.assoc, yoneda.map_comp]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hb ((map p).obj x)))
  · intro x
    refine (Category.assoc _ _ _).trans ?_
    rw [← yoneda.map_comp, jx]
  · intro x
    refine ⟨?_, test x⟩
    exact mixedKernelEvaluation Q r₀ τ₃ hτ₃ q Φ (p ≫ g ≫ d) w cover.left
      (fun y => (ξ y).curve.total) s κ j hw jy x.base x.fiber.fst x.fiber.snd x.fiber.iso.hom

end HodgeAtoms.Stack

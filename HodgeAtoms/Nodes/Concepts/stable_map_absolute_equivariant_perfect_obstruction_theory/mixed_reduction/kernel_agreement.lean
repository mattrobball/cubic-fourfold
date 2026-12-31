module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.classifier_agreement
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.kernel_classifier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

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

/-- The identification with a mixed family intertwines the kernel pair arrow
and the action on the original classifier. The two lift parameters are
related by the group element used to transport sections. -/
theorem mixedKernelClassifier {C Z D : SchPseudofunctor.{0}}
    {S : Scheme.{0}} {H U X B : Over S} [GrpObj H] [ModObj H U] [ModObj H X]
    {π : U ⟶ B} {Y : Over B.left} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (h : IsAlgebraicAssociatedBundle γ[H,U] γ[H,X] π Y cover) {n : ℕ}
    (P : (markedMapSlicePseudofunctor X.hom n).ObjectProperty) [P.IsClosedUnderMapObj] :
    let M := sliceExtension P.fullsubcategory
    ∀ (q : C ⟶ Z) (p : C ⟶ M) (g : M ⟶ D) (d : D ⟶ markedCurveStack.{0} n)
      (r : Z ⟶ markedCurveStack.{0} n) (w : q ≫ r ≅ p ≫ g ≫ d),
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
      (j : ∀ x, (A x).space.left.obj ⟶ yoneda.obj (U ⊗ X).left)
      (_ju : ∀ x, j x ≫ yoneda.map (fst U X).left = (A x).space.hom.hom ≫ yoneda.map (u x))
      (_jx : ∀ x, j x ≫ yoneda.map (snd U X).left = ev x),
    ∀ (_test : ∀ x : R.CoGrothendieck,
      let V := LocallyDiscrete.mk (op x.base)
      let i := (map a).obj x
      let k := (map b).obj x
      let l := cellAt w.inv V x.fiber.fst ≫ fib[r,V].map x.fiber.iso.hom ≫ cellAt w.hom V x.fiber.snd
      (familyHom (T := x.base) l).left.hom ≫ j k ≫ yoneda.map cover.left =
        j i ≫ yoneda.map cover.left ∧
      ∃ (s : x.base ⟶ S) (z : Over.mk s ⟶ H) (v : Over.mk s ⟶ U),
        u i = v.left ∧ u k = (z • v).left ∧
        ∀ σ : yoneda.obj x.base ⟶ (A i).space.left.obj, σ ≫ (A i).space.hom.hom = 𝟙 _ →
          ∀ y : Over.mk s ⟶ X, σ ≫ ev i = yoneda.map y.left →
            σ ≫ (familyHom (T := x.base) (fib[d,V].map (cellAt t.inv V x.fiber))).left.hom ≫
              ev k = yoneda.map (z • y).left),
    ∀ V (x : R.obj V), fib[d,V].map (cellAt t.inv V x) =
      cellAt w.inv V x.fst ≫ fib[r,V].map x.iso.hom ≫ cellAt w.hom V x.snd := by
  intro M q p g d r w L τ hτ hb hm A ev R a b F δ t diag rig u j ju jx test
  obtain ⟨β, hβ, hδ⟩ := kernelClassifierTransport q r p g d w
  let α := Bicategory.whiskerRightIso t.symm d
  have agree := mixedActionClassifierAgreement h P F δ rig (((a ≫ p) ≫ g) ≫ d)
    (((b ≫ p) ≫ g) ≫ d) (fun x => τ (F.obj x)) (by
      intro x y f
      rw [coGrothendieck_map_comp_map, coGrothendieck_map_comp_map,
        coGrothendieck_map_comp_map]
      rw [← coGrothendieck_map_comp_map g d]
      exact hτ _ _ (F.map f)) (fun x => (F.obj x).fiber.2)
    (fun x => hb (F.obj x)) (fun x => hm (F.obj x)) α β
  refine fun V x => Eq.trans (agree ?_ ?_ ⟨V.as.unop,x⟩) (hβ V x)
  · intro x
    obtain ⟨hf,s,z,v,hi,hk,he⟩ := test x
    let i := (map a).obj x
    let k := (map b).obj x
    refine ⟨s,z,v,j i,j k,ev k,?_,?_,jx i,jx k,?_,he⟩
    · exact (ju i).trans (congrArg (fun l => (A i).space.hom.hom ≫ yoneda.map l) hi)
    · exact (ju k).trans (congrArg (fun l => (A k).space.hom.hom ≫ yoneda.map l) hk)
    · rw [hβ]
      exact hf
  · intro x
    refine Eq.trans ?_ (hδ ⟨op x.base⟩ x.fiber).symm
    have inv : cellAt t.inv ⟨op (δ x).base⟩ (δ x).fiber = 𝟙 _ := by
      have e := congrArg (fun m => cellAt m ⟨op (δ x).base⟩ (δ x).fiber) t.inv_hom_id
      change cellAt t.inv _ _ ≫ cellAt t.hom _ _ = 𝟙 _ at e
      rw [diag] at e
      exact (Category.comp_id _).symm.trans e
    exact (congrArg fib[d,⟨op x.base⟩].map inv).trans (CategoryTheory.Functor.map_id _ _)

end HodgeAtoms.Stack

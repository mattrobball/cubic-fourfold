module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.classifier_agreement
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.kernel_classifier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.kernel_agreement
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.kernel_eval
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.action_kernel
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.family_kernel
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

/-- On an overlap the given action on the universal stable map induces the
same identification of prestable curves as the mixed-family comparison. -/
theorem mixedChartClassifier {C Z : SchPseudofunctor.{0}} {D E : StackInGroupoids.{0}}
    {S : Scheme.{0}} (T : Grp (Over S)) {U X B : Over S} [ModObj T.X U] [ModObj T.X X]
    {π : U ⟶ B} {Y : Over B.left} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (h : IsAlgebraicAssociatedBundle γ[T.X,U] γ[T.X,X] π Y cover) {n : ℕ}
    (P : (markedMapSlicePseudofunctor X.hom n).ObjectProperty) [P.IsClosedUnderMapObj]
    (Q : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [Q.IsClosedUnderMapObj]
    (r₀ : sliceExtension Q.fullsubcategory ⟶ markedCurveStack.{0} n)
    (τ₃ : ∀ x : (sliceExtension Q.fullsubcategory).CoGrothendieck,
      (familyOf (T := x.base) (fib[r₀,⟨op x.base⟩].obj x.fiber)).space.left.obj ≅
        yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total)
    (hτ₃ : ∀ (x y : (sliceExtension Q.fullsubcategory).CoGrothendieck) (f : x ⟶ y),
      markedCurveTotalMap ((map r₀).map f) ≫ (τ₃ y).hom = (τ₃ x).hom ≫
        yoneda.map (markedMapTotalCurveMap Q ((sliceExtensionTotalComparison Q.fullsubcategory).map f)))
    (Φ : Z ⟶ sliceExtension Q.fullsubcategory)
    (hG : ∀ V : (Over S)ᵒᵖ, IsGroupoid (P.fullsubcategory.obj ⟨V⟩))
    (hS : P.fullsubcategory.IsStack (Scheme.fppfTopology.over S)) :
    let N := StackOver.ofSlice P.fullsubcategory hG hS
    let r := Φ ≫ r₀
    let M := sliceExtension P.fullsubcategory
    ∀ (q : C ⟶ Z) (p : C ⟶ M) (g : M ⟶ D.toSchPseudofunctor) (d : D.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
      (w : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := C) (G := markedCurveStack.{0} n))
        (q.vcomp r) (p.vcomp (g.vcomp d))),
    let m := map (q ≫ Φ)
    let ξ := fun x => ((map p).obj x).fiber.1.fiber.obj.of.obj
    let ζ := fun x => (m.obj x).fiber.1.fiber.obj.of.obj
    let L := fun x : M.CoGrothendieck => familyOf (T := x.base) (fib[g.vcomp d,⟨op x.base⟩].obj x.fiber)
    ∀ (τ : ∀ x, (L x).space.left.obj ≅ yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total)
      (_hτ : ∀ (x y : M.CoGrothendieck) (f : x ⟶ y),
        markedCurveTotalMap ((map (g ≫ d)).map f) ≫ (τ y).hom =
          (τ x).hom ≫ yoneda.map (markedMapTotalCurveMap P
            ((sliceExtensionTotalComparison P.fullsubcategory).map f)))
      (_hb : ∀ x, (τ x).hom ≫ yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.toBase ≫
          eqToHom x.fiber.2) = (L x).space.hom.hom)
      (_hm : ∀ x i, yoneda.map (eqToHom x.fiber.2) ≫ ((L x).marking i).hom ≫ (τ x).hom =
        yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.marking i)),
    ∀ (s : StackInGroupoids.Hom D (schemeStack S))
      (c : E.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
      (q₁ : StackInGroupoids.Hom E D)
      (e : q₁ ≫ d ≅ c ≫ (universalPrestableCurve.{0} n).data.projection)
      (_hD : ∀ V, (fib[d,V].prod' fib[s,V]).IsEquivalence)
      (_hE : ∀ V, (fib[c,V].prod' (fib[q₁,V] ⋙ fib[s,V])).IsEquivalence)
      (r₁ : StackInGroupoids.Hom N.X D)
      (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := N.X.toSchPseudofunctor) (G := D.toSchPseudofunctor)) g r₁)
      (act : DmStackGroupAction (G := T.X) N.X N.toBase)
      (hi : act.smul.vcomp r₁ = (groupSchemeActionProjectionPseudofunctor T.X N).vcomp r₁)
      (K : TwoFiberProductActionPackage (M := N) (B := D) (C := E) g r₁ q₁ ψ act hi)
      (F₁ : StackInGroupoids.Hom (twoFibreProductStack (X := N.X) g q₁) (schemeStack X.left))
      (_mF : EquivariantDmStackMorphism (G := T.X) (twoFibreProductStack (X := N.X) g q₁) (schemeStack X.left)
        ((TauCeti.Stack.twoFiberProduct.fst g q₁).vcomp N.toBase)
        (schemeStackMap X.hom) F₁ K.action (schemeTargetAction T X).choose)
      (_hF : ∀ (W : Scheme.{0}) (x : M.obj ⟨op W⟩) (y : E.toSchPseudofunctor.obj ⟨op W⟩)
        (i : fib[g,⟨op W⟩].obj x ≅ fib[q₁,⟨op W⟩].obj y),
        (fib[F₁,⟨op W⟩].obj ⟨x,y,i⟩).down.as =
          yoneda.preimage ((fib[c,⟨op W⟩].obj y).val.section_.hom ≫
            (familyHom (T := W) (cellAt e.inv ⟨op W⟩ y ≫ fib[d,⟨op W⟩].map i.inv)).left.hom ≫
              (τ ⟨W,x⟩).hom) ≫ x.1.fiber.obj.of.obj.map ≫ pullback.fst X.hom x.1.base.hom),
    let R := TauCeti.Stack.twoFiberProduct q q
    let a := TauCeti.Stack.twoFiberProduct.fst q q
    let b := TauCeti.Stack.twoFiberProduct.snd q q
    let F := map a ⋙ map p
    let δ := fun x : C.CoGrothendieck => (⟨x.base,⟨x.fiber,x.fiber,Iso.refl _⟩⟩ : R.CoGrothendieck)
    ∀ (tr : R ⟶ (groupSchemeActionProduct T.X N).X.toSchPseudofunctor)
      (l : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := R) (G := M)) (b.vcomp p) (tr.vcomp act.smul))
      (_ht : tr.vcomp (groupSchemeActionProjectionPseudofunctor T.X N) = a.vcomp p)
      (_diag : ∀ V (x : C.obj V), ∃ h, cellAt l.hom V ⟨x,x,Iso.refl _⟩ = eqToHom h)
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
    (∀ x : R.CoGrothendieck,
      ∃ (s : x.base ⟶ S) (z : Over.mk s ⟶ T.X) (v : Over.mk s ⟶ U),
        (fib[tr,⟨op x.base⟩].obj x.fiber).fst.down.as = z.left ∧
        u ((map a).obj x) = v.left ∧ u ((map b).obj x) = (z • v).left) →
    ∃ t : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := R) (G := D.toSchPseudofunctor)) ((b.vcomp p).vcomp g) ((a.vcomp p).vcomp g), ∀ V (x : R.obj V),
      let z := fib[tr,V].obj x
      let i := fib[p,V].obj x.fst
      (∀ h : fib[r₁,V].obj (fib[act.smul,V].obj z) = fib[r₁,V].obj i,
        cellAt t.hom V x = fib[g,V].map (cellAt l.hom V x) ≫
          cellAt ψ.hom V (fib[act.smul,V].obj z) ≫ eqToHom h ≫ cellAt ψ.inv V i) ∧
      fib[d,V].map (cellAt t.inv V x) =
        cellAt w.inv V x.fst ≫ fib[r,V].map x.iso.hom ≫ cellAt w.hom V x.snd := by
  intro N r M q p g d w m ξ ζ L τ hτ hb hm s c q₁ e hD hE r₁ ψ act hi K F₁ mF hF
    R a b F δ tr l ht diag rig u κ j hw ju jx jy coords
  obtain ⟨t, ht'⟩ := actionKernelClassifier T X K F₁ mF d s c e (a ≫ p) (b ≫ p) tr l ht
  have hd (x : C.CoGrothendieck) : cellAt t.hom ⟨op (δ x).base⟩ (δ x).fiber = 𝟙 _ := by
    obtain ⟨j, hj⟩ := diag ⟨op x.base⟩ x.fiber
    exact (ht' x.base (δ x).fiber).2.1 rfl j hj
  have hcmp := mixedFamilyKernel h P Q r₀ τ₃ hτ₃ Φ q p g d w τ hτ hb hm t hd rig u κ j hw ju jx jy
  refine ⟨t, fun V x => ⟨(ht' V.as.unop x).1, ?_⟩⟩
  refine hcmp ?_ V x
  intro y
  obtain ⟨k,z,v,hz,hi',hk⟩ := coords y
  refine ⟨k,z,v,hi',hk,fun σ hσ w hw => ?_⟩
  refine (ht' y.base y.fiber).2.2 (hD _) (hE _)
    (fun x => (τ ⟨y.base,x⟩).hom ≫ yoneda.map
      (x.1.fiber.obj.of.obj.map ≫ pullback.fst X.hom x.1.base.hom)) ?_ σ hσ z w hz hw
  intro x' y' i
  rw [hF, yoneda.map_comp, yoneda.map_preimage, Category.assoc, Category.assoc]

end HodgeAtoms.Stack

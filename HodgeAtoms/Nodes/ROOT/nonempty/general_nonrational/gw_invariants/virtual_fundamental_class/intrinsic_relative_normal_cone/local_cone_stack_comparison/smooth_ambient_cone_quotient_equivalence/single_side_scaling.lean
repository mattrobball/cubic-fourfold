module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_scalar_section_scale_point

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones CategoricalPullback CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "RelativeLine" X:arg => Over.mk (𝔸(PUnit.{1}; X) ↘ X)
local notation "Act" m:arg v:arg c:arg => Limits.prod.lift v c ≫ m

section SchemeGradedScalingHelpers

variable {X : Scheme.{0}} (H : Over X) (scale : RelativeLine X ⨯ H ⟶ H)

/-- The canonical isomorphism from a tensor product to the categorical product in `Over X`,
built from the two projections by the universal properties of both products. -/
private def tensorProdIso (L R : Over X) : L ⊗ R ≅ L ⨯ R where
  hom := Limits.prod.lift (SemiCartesianMonoidalCategory.fst L R)
    (SemiCartesianMonoidalCategory.snd L R)
  inv := CartesianMonoidalCategory.lift Limits.prod.fst Limits.prod.snd
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Limits.prod.lift_fst,
        Category.id_comp]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Limits.prod.lift_snd,
        Category.id_comp]
  inv_hom_id := by
    apply Limits.prod.hom_ext
    · rw [Category.assoc, Limits.prod.lift_fst, CartesianMonoidalCategory.lift_fst,
        Category.id_comp]
    · rw [Category.assoc, Limits.prod.lift_snd, CartesianMonoidalCategory.lift_snd,
        Category.id_comp]

/-- The scaling morphism `scale`, transported along `tensorProdIso` to a morphism from the
tensor product of the relative affine line with `H`. -/
private abbrev scaleTensor : (AffineSpace PUnit.{1} X).asOver X ⊗ H ⟶ H :=
  (tensorProdIso (RelativeLine X) H).hom ≫ scale

/-- For a slice morphism `c : T ⟶ H` over `X`, `RepresentedCone.scalePoint` at the
underlying `T`-point agrees with the slice scaling action at the affine-line point with
coordinate `r`. -/
private lemma scalePoint_over (T : Over X) (r : Γ(T.left, ⊤)) (c : T ⟶ H) :
    RepresentedCone.scalePoint H (scaleTensor H scale) T.left r c.left =
      (Act scale (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
        (AffineSpace.homOfVector_over _ _)) c).left := by
  let T₀ : Over X := Over.mk (c.left ≫ H.hom)
  let e : T₀ ⟶ T := Over.homMk (𝟙 T.left) (by
    change 𝟙 T.left ≫ T.hom = c.left ≫ H.hom
    rw [Category.id_comp, Over.w c])
  have hpoint :
      (Over.homMk (AffineSpace.homOfVector T₀.hom (fun _ : PUnit.{1} => r))
        (AffineSpace.homOfVector_over _ _) : T₀ ⟶ RelativeLine X) =
        (AffineSpace.homAsOverEquiv (n := PUnit.{1}) T₀).symm (fun _ => r) := by
    ext1
    change AffineSpace.homOfVector T₀.hom (fun _ : PUnit.{1} => r) = _
    rw [AffineSpace.homAsOverEquiv_symm_apply_left]
  have hline :
      (Over.homMk (AffineSpace.homOfVector T₀.hom (fun _ : PUnit.{1} => r))
        (AffineSpace.homOfVector_over _ _) : T₀ ⟶ RelativeLine X) =
        e ≫ Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
          (AffineSpace.homOfVector_over _ _) := by
    ext1
    change AffineSpace.homOfVector T₀.hom _ = 𝟙 T.left ≫ AffineSpace.homOfVector T.hom _
    rw [Category.id_comp]
    exact congrArg (fun g => AffineSpace.homOfVector g (fun _ : PUnit.{1} => r)) (Over.w c)
  have hc : (Over.homMk c.left rfl : T₀ ⟶ H) = e ≫ c := by
    ext1
    change c.left = 𝟙 T.left ≫ c.left
    rw [Category.id_comp]
  have hkey :
      CartesianMonoidalCategory.lift
          (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
            (AffineSpace.homOfVector_over _ _) : T ⟶ RelativeLine X) c ≫
        (tensorProdIso (RelativeLine X) H).hom =
      Limits.prod.lift
        (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
          (AffineSpace.homOfVector_over _ _) : T ⟶ RelativeLine X) c := by
    apply Limits.prod.hom_ext
    · change (CartesianMonoidalCategory.lift _ c ≫
          Limits.prod.lift (SemiCartesianMonoidalCategory.fst (RelativeLine X) H)
            (SemiCartesianMonoidalCategory.snd (RelativeLine X) H)) ≫ Limits.prod.fst = _
      rw [Category.assoc, Limits.prod.lift_fst, CartesianMonoidalCategory.lift_fst,
        Limits.prod.lift_fst]
    · change (CartesianMonoidalCategory.lift _ c ≫
          Limits.prod.lift (SemiCartesianMonoidalCategory.fst (RelativeLine X) H)
            (SemiCartesianMonoidalCategory.snd (RelativeLine X) H)) ≫ Limits.prod.snd = _
      rw [Category.assoc, Limits.prod.lift_snd, CartesianMonoidalCategory.lift_snd,
        Limits.prod.lift_snd]
  have hE :
      CartesianMonoidalCategory.lift
          (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
            (AffineSpace.homOfVector_over _ _) : T ⟶ RelativeLine X) c ≫ scaleTensor H scale =
        Limits.prod.lift
          (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
            (AffineSpace.homOfVector_over _ _) : T ⟶ RelativeLine X) c ≫ scale := by
    rw [show scaleTensor H scale = (tensorProdIso (RelativeLine X) H).hom ≫ scale from rfl,
      ← Category.assoc, hkey]
  change (CartesianMonoidalCategory.lift
      ((AffineSpace.homAsOverEquiv (n := PUnit.{1}) T₀).symm (fun _ => r))
      (Over.homMk c.left rfl) ≫ scaleTensor H scale).left = _
  have hcomp : CartesianMonoidalCategory.lift
        ((AffineSpace.homAsOverEquiv (n := PUnit.{1}) T₀).symm (fun _ => r))
        (Over.homMk c.left rfl) ≫ scaleTensor H scale =
      e ≫ (Limits.prod.lift
        (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
          (AffineSpace.homOfVector_over _ _) : T ⟶ RelativeLine X) c ≫ scale) := by
    calc CartesianMonoidalCategory.lift
          ((AffineSpace.homAsOverEquiv (n := PUnit.{1}) T₀).symm (fun _ => r))
          (Over.homMk c.left rfl) ≫ scaleTensor H scale
        = CartesianMonoidalCategory.lift
            (Over.homMk (AffineSpace.homOfVector T₀.hom (fun _ : PUnit.{1} => r))
              (AffineSpace.homOfVector_over _ _) : T₀ ⟶ RelativeLine X)
            (Over.homMk c.left rfl) ≫ scaleTensor H scale :=
          congrArg (fun a : T₀ ⟶ RelativeLine X =>
            CartesianMonoidalCategory.lift a (Over.homMk c.left rfl) ≫ scaleTensor H scale)
            hpoint.symm
      _ = CartesianMonoidalCategory.lift
            (e ≫ (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
              (AffineSpace.homOfVector_over _ _) : T ⟶ RelativeLine X))
            (e ≫ c) ≫ scaleTensor H scale := by rw [hline, hc]
      _ = (e ≫ CartesianMonoidalCategory.lift
            (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
              (AffineSpace.homOfVector_over _ _) : T ⟶ RelativeLine X) c) ≫
            scaleTensor H scale :=
          congrArg (· ≫ scaleTensor H scale)
            (CartesianMonoidalCategory.comp_lift e
              (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
                (AffineSpace.homOfVector_over _ _) : T ⟶ RelativeLine X) c).symm
      _ = e ≫ (CartesianMonoidalCategory.lift
            (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
              (AffineSpace.homOfVector_over _ _) : T ⟶ RelativeLine X) c ≫
            scaleTensor H scale) := Category.assoc _ _ _
      _ = e ≫ (Limits.prod.lift
            (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
              (AffineSpace.homOfVector_over _ _) : T ⟶ RelativeLine X) c ≫ scale) :=
          congrArg (e ≫ ·) hE
  exact (congrArg Over.Hom.left hcomp).trans (by
    rw [Over.comp_left]
    exact Category.id_comp _)

private def schemeStackNatIso {T : Scheme.{0}} {C : Type*} [Category* C]
    {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    {F G : C ⥤ (schemeStack T).toSchPseudofunctor.obj V}
    (h : ∀ x, schemeStackObj (F.obj x) = schemeStackObj (G.obj x)) : F ≅ G :=
  NatIso.ofComponents (fun x => schemeStack_iso_mk (h x))
    (fun _ => schemeStack_hom_subsingleton V _ _ _ _)

/-- Transparent renaming of `RepresentedCone.stackScaling` at the identity of `X`, for
readability in `schemeGradedScaling`. -/
private abbrev schemeScalingActTrans :
    actionDomain (schemeStack X) (schemeStack H.left) (schemeStackMap H.hom)
      (schemeStackMap (𝟙 X)) ⟶ (schemeStack H.left).toSchPseudofunctor :=
  RepresentedCone.stackScaling (𝟙 X) H (scaleTensor H scale)

/-- The scaling morphism lies over `X`: on each test scheme both composites have the same
underlying morphism, so the isomorphism is the canonical one between maps to a scheme stack. -/
private def schemeScalingActOver :
    schemeScalingActTrans H scale ≫ schemeStackMap H.hom ≅
      TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
          (schemeStackMap (AffineSpace PUnit.{1} X ↘ X)) (schemeStackMap (𝟙 X)))
        (schemeStackMap H.hom) ≫ schemeStackMap H.hom :=
  schemeStackStrongTransIso fun V x => by
    let c : V.as.unop ⟶ H.left := x.snd.down.as
    let r := x.fst.fst.down.as.appTop (AffineSpace.coord X PUnit.unit)
    let a := (AffineSpace.homAsOverEquiv (n := PUnit.{1}) (Over.mk (c ≫ H.hom))).symm (fun _ => r)
    change (CartesianMonoidalCategory.lift a (Over.homMk c rfl) ≫ scaleTensor H scale).left ≫
      H.hom = c ≫ H.hom
    exact Over.w (CartesianMonoidalCategory.lift a (Over.homMk c rfl) ≫ scaleTensor H scale)

private lemma schemeStack_coherentComparisons {X Y : Scheme.{0}} (p : Y ⟶ X)
    (zeroSection : (schemeStack X).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor)
    (zeroSection_over : zeroSection ≫ schemeStackMap p ≅ 𝟙 (schemeStack X).toSchPseudofunctor)
    (action : actionDomain (schemeStack X) (schemeStack Y) (schemeStackMap p) (schemeStackMap (𝟙 X)) ⟶
      (schemeStack Y).toSchPseudofunctor)
    (action_over : action ≫ schemeStackMap p ≅
      TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
          (schemeStackMap (AffineSpace PUnit.{1} X ↘ X)) (schemeStackMap (𝟙 X)))
        (schemeStackMap p) ≫ schemeStackMap p)
    (unitIso : ∀ T : Scheme.{0},
      𝟭 ((schemeStack Y).toSchPseudofunctor.obj ⟨op T⟩) ≅
        scalarSectionOnTest (schemeStackMap p) (schemeStackMap (𝟙 X)) T 1 ⋙
          (action.app ⟨op T⟩).toFunctor)
    (zeroIso : ∀ T : Scheme.{0},
      scalarSectionOnTest (schemeStackMap p) (schemeStackMap (𝟙 X)) T 0 ⋙
          (action.app ⟨op T⟩).toFunctor ≅
        ((schemeStackMap p).app ⟨op T⟩).toFunctor ⋙ (zeroSection.app ⟨op T⟩).toFunctor)
    (assocIso : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)),
      scalarSectionOnTest (schemeStackMap p) (schemeStackMap (𝟙 X)) T (s * t) ⋙
          (action.app ⟨op T⟩).toFunctor ≅
        (scalarSectionOnTest (schemeStackMap p) (schemeStackMap (𝟙 X)) T t ⋙
          (action.app ⟨op T⟩).toFunctor) ⋙
          scalarSectionOnTest (schemeStackMap p) (schemeStackMap (𝟙 X)) T s ⋙
            (action.app ⟨op T⟩).toFunctor)
    (restrictSection : ∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
      ((schemeStack Y).toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙
          scalarSectionOnTest (schemeStackMap p) (schemeStackMap (𝟙 X)) T' (f.appTop s) ≅
        scalarSectionOnTest (schemeStackMap p) (schemeStackMap (𝟙 X)) T s ⋙
          ((actionDomain (schemeStack X) (schemeStack Y) (schemeStackMap p)
            (schemeStackMap (𝟙 X))).map f.op.toLoc).toFunctor) :
    coherentComparisons (schemeStack X) (schemeStack Y) (schemeStackMap p) (schemeStackMap (𝟙 X))
      zeroSection zeroSection_over action action_over unitIso zeroIso assocIso restrictSection := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T z; exact schemeStack_hom_subsingleton ⟨op T⟩ _ _ _ _
  · intro T z; exact schemeStack_hom_subsingleton ⟨op T⟩ _ _ _ _
  · intro T s t z; exact schemeStack_hom_subsingleton ⟨op T⟩ _ _ _ _
  · intro T s z; exact schemeStack_hom_subsingleton ⟨op T⟩ _ _ _ _
  · intro T s z; exact schemeStack_hom_subsingleton ⟨op T⟩ _ _ _ _
  · intro T
    exact actionFunctorPentagon_thin _ _
      (fun f g => schemeStack_hom_subsingleton ⟨op T⟩ _ _ f g)
  · intro T T' f s z; exact schemeStack_hom_subsingleton ⟨op T'⟩ _ _ _ _
  · intro T T' f z; exact schemeStack_hom_subsingleton ⟨op T'⟩ _ _ _ _
  · intro T T' f z; exact schemeStack_hom_subsingleton ⟨op T'⟩ _ _ _ _
  · intro T T' f s t z; exact schemeStack_hom_subsingleton ⟨op T'⟩ _ _ _ _

end SchemeGradedScalingHelpers

/-- Construct a `PointedContractingA1Action` on `schemeStack H.left` from a vertex
`zero : Over.mk (𝟙 X) ⟶ H` and a scaling map `scale : RelativeLine X ⨯ H ⟶ H` satisfying
unit, zero, and multiplicative associativity laws on `Over X`-points. -/
def schemeGradedScaling {X : Scheme.{0}} (H : Over X)
    (zero : Over.mk (𝟙 X) ⟶ H)
    (scale : RelativeLine X ⨯ H ⟶ H)
    (hOne : ∀ (T : Over X) (c : T ⟶ H),
      Act scale (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => (1 : Γ(T.left, ⊤))))
        (AffineSpace.homOfVector_over _ _)) c = c)
    (hZero : ∀ (T : Over X) (c : T ⟶ H),
      Act scale (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => (0 : Γ(T.left, ⊤))))
        (AffineSpace.homOfVector_over _ _)) c =
        (Over.mkIdTerminal (X := X)).from T ≫ zero)
    (hMul : ∀ (T : Over X) (r t : Γ(T.left, ⊤)) (c : T ⟶ H),
      Act scale (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r * t))
        (AffineSpace.homOfVector_over _ _)) c =
      Act scale (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
        (AffineSpace.homOfVector_over _ _))
        (Act scale (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => t))
          (AffineSpace.homOfVector_over _ _)) c)) :
    { A : PointedContractingA1Action (schemeStack X) (schemeStack H.left)
        (schemeStackMap H.hom) (schemeStackMap (𝟙 X)) //
      A.zeroSection = schemeStackMap zero.left ∧
      ∀ (T : Over X) (r : Γ(T.left, ⊤)) (c : T ⟶ H),
        (A.m T.left r).obj (show (schemeStack H.left).toSchPseudofunctor.obj ⟨op T.left⟩ from ⟨⟨c.left⟩⟩) =
          ⟨⟨(Act scale (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
            (AffineSpace.homOfVector_over _ _)) c).left⟩⟩ } := by
  let Z : StackOver.{0} X := ⟨schemeStack H.left, schemeStackMap H.hom⟩
  let zOver : schemeStackMap zero.left ≫ schemeStackMap H.hom ≅ 𝟙 (schemeStack X).toSchPseudofunctor :=
    schemeStackStrongTransIso fun V x => by
      change (schemeStackObj x ≫ zero.left) ≫ H.hom = schemeStackObj x
      have hw : zero.left ≫ H.hom = 𝟙 X := Over.w zero
      rw [Category.assoc, hw, Category.comp_id]
  let uIso : ∀ T : Scheme.{0},
      𝟭 ((schemeStack H.left).toSchPseudofunctor.obj ⟨op T⟩) ≅
        scalarSectionOnTest (schemeStackMap H.hom) (schemeStackMap (𝟙 X)) T 1 ⋙
          ((schemeScalingActTrans H scale).app ⟨op T⟩).toFunctor :=
    fun T => schemeStackNatIso fun x => by
      rcases x with ⟨⟨c₀⟩⟩
      change c₀ =
        ((scalarSectionOnTest (schemeStackMap H.hom) (schemeStackMap (𝟙 X)) T 1 ⋙
          ((RepresentedCone.stackScaling (𝟙 X) H (scaleTensor H scale)).app ⟨op T⟩).toFunctor).obj
            ⟨⟨c₀⟩⟩).down.as
      exact (congrArg Over.Hom.left (hOne (Over.mk (c₀ ≫ H.hom)) (Over.homMk c₀ rfl))).symm.trans
        ((scalePoint_over H scale (Over.mk (c₀ ≫ H.hom)) (1 : Γ(T, ⊤)) (Over.homMk c₀ rfl)).symm.trans
          (scalarSectionScalePoint (𝟙 X) H (scaleTensor H scale) (1 : Γ(T, ⊤)) ⟨⟨c₀⟩⟩).symm)
  let zIso : ∀ T : Scheme.{0},
      scalarSectionOnTest (schemeStackMap H.hom) (schemeStackMap (𝟙 X)) T 0 ⋙
          ((schemeScalingActTrans H scale).app ⟨op T⟩).toFunctor ≅
        ((schemeStackMap H.hom).app ⟨op T⟩).toFunctor ⋙
          ((schemeStackMap zero.left).app ⟨op T⟩).toFunctor :=
    fun T => schemeStackNatIso fun x => by
      rcases x with ⟨⟨c₀⟩⟩
      change ((scalarSectionOnTest (schemeStackMap H.hom) (schemeStackMap (𝟙 X)) T 0 ⋙
          ((RepresentedCone.stackScaling (𝟙 X) H (scaleTensor H scale)).app ⟨op T⟩).toFunctor).obj
            ⟨⟨c₀⟩⟩).down.as =
        (c₀ ≫ H.hom) ≫ zero.left
      refine (scalarSectionScalePoint (𝟙 X) H (scaleTensor H scale) (0 : Γ(T, ⊤)) ⟨⟨c₀⟩⟩).trans
        ((scalePoint_over H scale (Over.mk (c₀ ≫ H.hom)) (0 : Γ(T, ⊤)) (Over.homMk c₀ rfl)).trans
          ((congrArg Over.Hom.left (hZero (Over.mk (c₀ ≫ H.hom)) (Over.homMk c₀ rfl))).trans ?_))
      rw [Over.comp_left, Over.mkIdTerminal_from_left]
      rfl
  let aIso : ∀ (T : Scheme.{0}) (r t : Γ(T, ⊤)),
      scalarSectionOnTest (schemeStackMap H.hom) (schemeStackMap (𝟙 X)) T (r * t) ⋙
          ((schemeScalingActTrans H scale).app ⟨op T⟩).toFunctor ≅
        (scalarSectionOnTest (schemeStackMap H.hom) (schemeStackMap (𝟙 X)) T t ⋙
          ((schemeScalingActTrans H scale).app ⟨op T⟩).toFunctor) ⋙
          scalarSectionOnTest (schemeStackMap H.hom) (schemeStackMap (𝟙 X)) T r ⋙
            ((schemeScalingActTrans H scale).app ⟨op T⟩).toFunctor :=
    fun T r t => schemeStackNatIso fun x => by
      rcases x with ⟨⟨c₀⟩⟩
      let T₀ : Over X := Over.mk (c₀ ≫ H.hom)
      let c : T₀ ⟶ H := Over.homMk c₀ rfl
      let ct := Act scale (Over.homMk (AffineSpace.homOfVector T₀.hom (fun _ : PUnit.{1} => t))
        (AffineSpace.homOfVector_over _ _)) c
      change ((scalarSectionOnTest (schemeStackMap H.hom) (schemeStackMap (𝟙 X)) T (r * t) ⋙
            ((RepresentedCone.stackScaling (𝟙 X) H (scaleTensor H scale)).app ⟨op T⟩).toFunctor).obj
              ⟨⟨c₀⟩⟩).down.as =
          ((scalarSectionOnTest (schemeStackMap H.hom) (schemeStackMap (𝟙 X)) T r ⋙
            ((RepresentedCone.stackScaling (𝟙 X) H (scaleTensor H scale)).app ⟨op T⟩).toFunctor).obj
              ⟨⟨((scalarSectionOnTest (schemeStackMap H.hom) (schemeStackMap (𝟙 X)) T t ⋙
                ((RepresentedCone.stackScaling (𝟙 X) H (scaleTensor H scale)).app ⟨op T⟩).toFunctor).obj
                  ⟨⟨c₀⟩⟩).down.as⟩⟩).down.as
      have h1 := scalarSectionScalePoint (𝟙 X) H (scaleTensor H scale) (r * t) ⟨⟨c₀⟩⟩
      have h2 := scalarSectionScalePoint (𝟙 X) H (scaleTensor H scale) t ⟨⟨c₀⟩⟩
      have h3 := scalarSectionScalePoint (𝟙 X) H (scaleTensor H scale) r
        ⟨⟨((scalarSectionOnTest (schemeStackMap H.hom) (schemeStackMap (𝟙 X)) T t ⋙
          ((RepresentedCone.stackScaling (𝟙 X) H (scaleTensor H scale)).app ⟨op T⟩).toFunctor).obj
            ⟨⟨c₀⟩⟩).down.as⟩⟩
      have hbridge : RepresentedCone.scalePoint H (scaleTensor H scale) T (r * t) c₀ =
          RepresentedCone.scalePoint H (scaleTensor H scale) T r
            (RepresentedCone.scalePoint H (scaleTensor H scale) T t c₀) :=
        (scalePoint_over H scale T₀ (r * t) c).trans
          ((congrArg Over.Hom.left (hMul T₀ r t c)).trans
            ((scalePoint_over H scale T₀ r ct).symm.trans
              (congrArg (RepresentedCone.scalePoint H (scaleTensor H scale) T r)
                (scalePoint_over H scale T₀ t c).symm)))
      exact h1.trans (hbridge.trans
        ((congrArg (RepresentedCone.scalePoint H (scaleTensor H scale) T r) h2).symm.trans h3.symm))
  let A : PointedContractingA1Action (schemeStack X) (schemeStack H.left)
      (schemeStackMap H.hom) (schemeStackMap (𝟙 X)) := {
    zeroSection := schemeStackMap zero.left
    zeroSection_over := zOver
    action := schemeScalingActTrans H scale
    action_over := schemeScalingActOver H scale
    unitIso := uIso
    zeroIso := zIso
    assocIso := aIso
    restrictSection := fun f s => restrictSectionOfStackOver Z f s
    coherence := schemeStack_coherentComparisons H.hom
      (schemeStackMap zero.left) zOver
      (schemeScalingActTrans H scale) (schemeScalingActOver H scale)
      uIso zIso aIso (fun f s => restrictSectionOfStackOver Z f s) }
  refine ⟨A, rfl, fun T r c => ?_⟩
  change (⟨⟨((scalarSectionOnTest (schemeStackMap H.hom) (schemeStackMap (𝟙 X)) T.left r ⋙
      ((RepresentedCone.stackScaling (𝟙 X) H (scaleTensor H scale)).app ⟨op T.left⟩).toFunctor).obj
        ⟨⟨c.left⟩⟩).down.as⟩⟩ : (schemeStack H.left).toSchPseudofunctor.obj ⟨op T.left⟩) = _
  exact congrArg (fun q => (⟨⟨q⟩⟩ : (schemeStack H.left).toSchPseudofunctor.obj ⟨op T.left⟩))
    ((scalarSectionScalePoint (𝟙 X) H (scaleTensor H scale) r ⟨⟨c.left⟩⟩).trans
      (scalePoint_over H scale T r c))

end HodgeAtoms.Stack.SmoothAmbientConeQuotient

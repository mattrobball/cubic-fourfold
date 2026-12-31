module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

/-- The stack over `S` attached to a scheme over `S`. -/
def schemeStackOver {S : Scheme.{u}} (X : Over S) : StackOver S :=
  ⟨schemeStack X.left, schemeStackMap X.hom⟩

/-- The product of two schemes over `S`. -/
def overProd {S : Scheme.{u}} (P Q : Over S) : Over S :=
  Over.mk (pullback.fst P.hom Q.hom ≫ P.hom)

/-- The fibre functor of the strict pairing into the 2-fibre product of scheme stacks is an
equivalence on every test scheme (the universal property of the scheme pullback). -/
theorem schemeStackPullbackPair_isFiberwiseEquiv {S : Scheme.{u}} {Y T₀ : Scheme.{u}}
    (y : Y ⟶ S) (t : T₀ ⟶ S) :
    (schemeStackPullbackPair (f := schemeStackMap y) (g := schemeStackMap t)
      (schemeStackMap (pullback.fst y t)) (schemeStackMap (pullback.snd y t))
      (by rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq]
          exact congrArg schemeStackMap pullback.condition)).IsFiberwiseEquiv := by
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T
  let P := pullback y t
  let f := schemeStackMap y
  let g := schemeStackMap t
  let A := schemeStackMap (pullback.fst y t)
  let B := schemeStackMap (pullback.snd y t)
  let h : Pseudofunctor.StrongTrans.vcomp A f = Pseudofunctor.StrongTrans.vcomp B g := by
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq]
    exact congrArg schemeStackMap pullback.condition
  let φ := schemeStackPullbackPair A B h
  let F : (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩ ⥤
      (twoFibreProductStack f g).toSchPseudofunctor.obj ⟨op T⟩ :=
    (φ.app ⟨op T⟩).toFunctor
  let sourceObj := (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩
  let targetObj := (twoFibreProductStack f g).toSchPseudofunctor.obj ⟨op T⟩
  have hsrcDisc : IsDiscrete sourceObj := by
    change IsDiscrete ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
      (yoneda.obj P)).obj ⟨op T⟩)
    infer_instance
  have hYdisc : IsDiscrete ((schemeStack Y).toSchPseudofunctor.obj ⟨op T⟩) := by
    change IsDiscrete ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
      (yoneda.obj Y)).obj ⟨op T⟩)
    infer_instance
  have hTdisc : IsDiscrete ((schemeStack T₀).toSchPseudofunctor.obj ⟨op T⟩) := by
    change IsDiscrete ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
      (yoneda.obj T₀)).obj ⟨op T⟩)
    infer_instance
  have hSdisc : IsDiscrete ((schemeStack S).toSchPseudofunctor.obj ⟨op T⟩) := by
    change IsDiscrete ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
      (yoneda.obj S)).obj ⟨op T⟩)
    infer_instance
  have : IsDiscrete targetObj := by
    refine { subsingleton := ?_, eq_of_hom := ?_ }
    · intro x y
      refine ⟨fun a b => ?_⟩
      exact CategoricalPullback.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    · intro x y a
      have h1 : x.fst = y.fst := IsDiscrete.eq_of_hom a.fst
      have h2 : x.snd = y.snd := IsDiscrete.eq_of_hom a.snd
      rcases x with ⟨xf, xs, xi⟩
      rcases y with ⟨yf, ys, yi⟩
      dsimp only at h1 h2
      subst h1
      subst h2
      have hiso : xi = yi := by
        apply Iso.ext
        exact Subsingleton.elim _ _
      subst hiso
      rfl
  let invObj : targetObj → sourceObj := fun x =>
    ⟨⟨pullback.lift x.fst.down.as x.snd.down.as (by
      have hx := CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom
        (X := (op T)) x.iso.hom
      have hfy : ((f.app ⟨op T⟩).toFunctor.obj x.fst).down.as = x.fst.down.as ≫ y := by
        change CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (op T)
          (((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map y)).app ⟨op T⟩).toFunctor.obj
            x.fst) = _
        rw [CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]
        simp only [CategoryTheory.yoneda_map_app, CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv]
        rfl
      have hgt : ((g.app ⟨op T⟩).toFunctor.obj x.snd).down.as = x.snd.down.as ≫ t := by
        change CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (op T)
          (((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map t)).app ⟨op T⟩).toFunctor.obj
            x.snd) = _
        rw [CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]
        simp only [CategoryTheory.yoneda_map_app, CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv]
        rfl
      exact hfy.symm.trans (hx.trans hgt))⟩⟩
  have hFst : ∀ (u : sourceObj), (F.obj u).fst =
      ULift.up (Discrete.mk (u.down.as ≫ pullback.fst y t)) := by
    intro u
    rfl
  have hSnd : ∀ (u : sourceObj), (F.obj u).snd =
      ULift.up (Discrete.mk (u.down.as ≫ pullback.snd y t)) := by
    intro u
    rfl
  have hFGF : ∀ (u : sourceObj), invObj (F.obj u) = u := by
    intro u
    apply ULift.ext
    apply Discrete.ext
    change pullback.lift ((F.obj u).fst.down.as) ((F.obj u).snd.down.as) _ = u.down.as
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      simpa using congrArg (fun z : ULift (Discrete (T ⟶ Y)) => z.down.as) (hFst u)
    · rw [pullback.lift_snd]
      simpa using congrArg (fun z : ULift (Discrete (T ⟶ T₀)) => z.down.as) (hSnd u)
  have hFobj_inv : ∀ (x : targetObj), F.obj (invObj x) ≅ x := by
    intro x
    rcases x with ⟨xf, xs, xi⟩
    rcases xf with ⟨⟨xf⟩⟩
    rcases xs with ⟨⟨xs⟩⟩
    let x' : targetObj :=
      ⟨ULift.up (Discrete.mk xf), ULift.up (Discrete.mk xs), xi⟩
    refine CategoricalPullback.mkIso ?_ ?_ ?_
    · refine eqToIso ?_
      apply ULift.ext
      apply Discrete.ext
      rw [hFst (invObj x')]
      change pullback.lift xf xs _ ≫ pullback.fst y t = xf
      exact pullback.lift_fst _ _ _
    · refine eqToIso ?_
      apply ULift.ext
      apply Discrete.ext
      rw [hSnd (invObj x')]
      change pullback.lift xf xs _ ≫ pullback.snd y t = xs
      exact pullback.lift_snd _ _ _
    · exact Subsingleton.elim _ _
  let G : targetObj ⥤ sourceObj :=
    { obj := invObj
      map := fun {x y} f => by
        have hxy : x = y := IsDiscrete.eq_of_hom f
        subst hxy
        exact 𝟙 (invObj x)
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  refine Functor.IsEquivalence.mk' G ?_ ?_
  · exact NatIso.ofComponents (fun u => eqToIso (hFGF u).symm)
      (fun _ => Subsingleton.elim _ _)
  · exact NatIso.ofComponents (fun x => hFobj_inv x)
      (fun _ => Subsingleton.elim _ _)

/-- Construct a morphism of stacks over `S` from an underlying strong transformation together
with an isomorphism of its composite with the target structure map to the source structure map. -/
def stackOverHomOfIso {S : Scheme.{u}} {X Y : StackOver S}
    (f : StackInGroupoids.Hom X.X Y.X)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := X.X.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      (f.vcomp Y.toBase) X.toBase) : StackOver.Hom X Y :=
  Over.homMk (U := StackOver.toOver X) (V := StackOver.toOver Y) f
    (HodgeAtoms.hom_schemeStack_eq_of_iso e)

/-- Swapping the two factors of a 2-fibre product of stacks over `S` is a fibre-wise
equivalence over `S` that exchanges the two projections up to 2-isomorphism. -/
theorem exists_twoFibreProduct_swap {S : Scheme.{u}} (X Y : StackOver S) :
    ∃ e : StackOver.Hom
      (StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL Y))
      (StackOver.twoFibreProduct (toBaseHomL Y) (toBaseHomL X)),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp (StackOver.twoFibreProductFst (toBaseHomL Y) (toBaseHomL X)).left)
        (StackOver.twoFibreProductSnd (toBaseHomL X) (toBaseHomL Y)).left) ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp (StackOver.twoFibreProductSnd (toBaseHomL Y) (toBaseHomL X)).left)
        (StackOver.twoFibreProductFst (toBaseHomL X) (toBaseHomL Y)).left) := by
  let f := (toBaseHomL X).left
  let g := (toBaseHomL Y).left
  let swap := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} f g
  have hf : f = X.toBase := toBaseHomL_left X
  have hg : g = Y.toBase := toBaseHomL_left Y
  let τ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := TauCeti.Stack.twoFiberProduct.{u + 1, u} f g)
      (G := (schemeStack S).toSchPseudofunctor))
      (swap.vcomp ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g f).vcomp Y.toBase))
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g).vcomp X.toBase) :=
    Bicategory.whiskerLeftIso swap
        (Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g f)
          (eqToIso hg.symm)) ≪≫
      (Bicategory.associator swap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g f) g).symm ≪≫
      Bicategory.whiskerRightIso
        (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} f g) g ≪≫
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f g).symm ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) (eqToIso hf)
  refine ⟨stackOverHomOfIso swap τ, ?_, ?_, ?_⟩
  · refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T => ?_
    change (swap.app ⟨op T⟩).toFunctor.IsEquivalence
    exact TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} f g ⟨op T⟩
  · exact ⟨TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} f g⟩
  · exact ⟨TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} f g⟩

/-- Replacing the second factor of a 2-fibre product over `S` by a fibre-wise equivalent stack
gives a fibre-wise equivalent product compatible with both projections. -/
theorem exists_twoFibreProduct_replace_snd {S : Scheme.{u}} {X Y Y' : StackOver S}
    (e : StackOver.Hom Y Y') (he : e.left.IsFiberwiseEquiv) :
    ∃ ψ : StackOver.Hom
      (StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL Y))
      (StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL Y')),
      ψ.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (ψ.left.vcomp (StackOver.twoFibreProductFst (toBaseHomL X) (toBaseHomL Y')).left)
        (StackOver.twoFibreProductFst (toBaseHomL X) (toBaseHomL Y)).left) ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (ψ.left.vcomp (StackOver.twoFibreProductSnd (toBaseHomL X) (toBaseHomL Y')).left)
        ((StackOver.twoFibreProductSnd (toBaseHomL X) (toBaseHomL Y)).left.vcomp e.left)) := by
  let f := (toBaseHomL X).left
  let g := (toBaseHomL Y).left
  let g' := (toBaseHomL Y').left
  have htri : g = e.left.vcomp g' := by
    change (toBaseHomL Y).left = e.left.vcomp (toBaseHomL Y').left
    rw [toBaseHomL_left, toBaseHomL_left]
    exact (Over.w e).symm
  let etri : @Iso _ Pseudofunctor.StrongTrans.homCategory g (e.left.vcomp g') := eqToIso htri
  let mr := TauCeti.Stack.twoFiberProduct.mapRight.{u + 1, u} f e.left etri
  let τ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := TauCeti.Stack.twoFiberProduct.{u + 1, u} f g)
      (G := (schemeStack S).toSchPseudofunctor))
      (mr.vcomp ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g').vcomp X.toBase))
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g).vcomp X.toBase) :=
    (Bicategory.associator mr (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g') X.toBase).symm ≪≫
      Bicategory.whiskerRightIso
        (TauCeti.Stack.twoFiberProduct.mapRightCompFst.{u + 1, u} f e.left etri) X.toBase
  refine ⟨stackOverHomOfIso mr τ, ?_, ?_, ?_⟩
  · refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T => ?_
    have : ((e.left).app ⟨op T⟩).toFunctor.IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).mp he T
    exact TauCeti.Stack.twoFiberProduct.isEquivalence_mapRight_app.{u + 1, u} f e.left etri ⟨op T⟩
  · exact ⟨TauCeti.Stack.twoFiberProduct.mapRightCompFst.{u + 1, u} f e.left etri⟩
  · exact ⟨TauCeti.Stack.twoFiberProduct.mapRightCompSnd.{u + 1, u} f e.left etri⟩

/-- Replacing the first factor of a 2-fibre product over `S` by a fibre-wise equivalent stack
gives a fibre-wise equivalent product compatible with both projections. -/
theorem exists_twoFibreProduct_replace_fst {S : Scheme.{u}} {X X' Y : StackOver S}
    (e : StackOver.Hom X X') (he : e.left.IsFiberwiseEquiv) :
    ∃ ψ : StackOver.Hom
      (StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL Y))
      (StackOver.twoFibreProduct (toBaseHomL X') (toBaseHomL Y)),
      ψ.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (ψ.left.vcomp (StackOver.twoFibreProductFst (toBaseHomL X') (toBaseHomL Y)).left)
        ((StackOver.twoFibreProductFst (toBaseHomL X) (toBaseHomL Y)).left.vcomp e.left)) ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (ψ.left.vcomp (StackOver.twoFibreProductSnd (toBaseHomL X') (toBaseHomL Y)).left)
        (StackOver.twoFibreProductSnd (toBaseHomL X) (toBaseHomL Y)).left) := by
  obtain ⟨s1, hs1, ⟨hs1Fst⟩, ⟨hs1Snd⟩⟩ := exists_twoFibreProduct_swap X Y
  obtain ⟨mr, hmr, ⟨hmrFst⟩, ⟨hmrSnd⟩⟩ := exists_twoFibreProduct_replace_snd (X := Y) e he
  obtain ⟨s2, hs2, ⟨hs2Fst⟩, ⟨hs2Snd⟩⟩ := exists_twoFibreProduct_swap Y X'
  let f : StackInGroupoids.Hom
      (StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL Y)).X
      (StackOver.twoFibreProduct (toBaseHomL X') (toBaseHomL Y)).X :=
    (s1.left.vcomp mr.left).vcomp s2.left
  have hstr : ∀ (T : Scheme.{u})
      (x : (StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL Y)).X.toSchPseudofunctor.obj
        ⟨op T⟩),
      (StackOver.twoFibreProduct (toBaseHomL X') (toBaseHomL Y)).str
          ((f.app ⟨op T⟩).toFunctor.obj x) =
        (StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL Y)).str x := by
    intro T x
    change (StackOver.twoFibreProduct (toBaseHomL X') (toBaseHomL Y)).str
        ((s2.left.app ⟨op T⟩).toFunctor.obj
          ((mr.left.app ⟨op T⟩).toFunctor.obj
            ((s1.left.app ⟨op T⟩).toFunctor.obj x))) = _
    rw [StackOver.Hom.str_app s2, StackOver.Hom.str_app mr, StackOver.Hom.str_app s1]
  let ψ : StackOver.Hom
      (StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL Y))
      (StackOver.twoFibreProduct (toBaseHomL X') (toBaseHomL Y)) :=
    StackOver.Hom.mk' f hstr
  have hψleft : ψ.left = (s1.left.vcomp mr.left).vcomp s2.left := rfl
  let u1 : (StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL Y)).X.toSchPseudofunctor ⟶
      (StackOver.twoFibreProduct (toBaseHomL Y) (toBaseHomL X)).X.toSchPseudofunctor := s1.left
  let u2 : (StackOver.twoFibreProduct (toBaseHomL Y) (toBaseHomL X)).X.toSchPseudofunctor ⟶
      (StackOver.twoFibreProduct (toBaseHomL Y) (toBaseHomL X')).X.toSchPseudofunctor := mr.left
  let u3 : (StackOver.twoFibreProduct (toBaseHomL Y) (toBaseHomL X')).X.toSchPseudofunctor ⟶
      (StackOver.twoFibreProduct (toBaseHomL X') (toBaseHomL Y)).X.toSchPseudofunctor := s2.left
  let pfstXY : (StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL Y)).X.toSchPseudofunctor ⟶
      X.X.toSchPseudofunctor :=
    (StackOver.twoFibreProductFst (toBaseHomL X) (toBaseHomL Y)).left
  let psndXY : (StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL Y)).X.toSchPseudofunctor ⟶
      Y.X.toSchPseudofunctor :=
    (StackOver.twoFibreProductSnd (toBaseHomL X) (toBaseHomL Y)).left
  let pfstYX : (StackOver.twoFibreProduct (toBaseHomL Y) (toBaseHomL X)).X.toSchPseudofunctor ⟶
      Y.X.toSchPseudofunctor :=
    (StackOver.twoFibreProductFst (toBaseHomL Y) (toBaseHomL X)).left
  let psndYX : (StackOver.twoFibreProduct (toBaseHomL Y) (toBaseHomL X)).X.toSchPseudofunctor ⟶
      X.X.toSchPseudofunctor :=
    (StackOver.twoFibreProductSnd (toBaseHomL Y) (toBaseHomL X)).left
  let pfstYX' : (StackOver.twoFibreProduct (toBaseHomL Y) (toBaseHomL X')).X.toSchPseudofunctor ⟶
      Y.X.toSchPseudofunctor :=
    (StackOver.twoFibreProductFst (toBaseHomL Y) (toBaseHomL X')).left
  let psndYX' : (StackOver.twoFibreProduct (toBaseHomL Y) (toBaseHomL X')).X.toSchPseudofunctor ⟶
      X'.X.toSchPseudofunctor :=
    (StackOver.twoFibreProductSnd (toBaseHomL Y) (toBaseHomL X')).left
  let pfstX'Y : (StackOver.twoFibreProduct (toBaseHomL X') (toBaseHomL Y)).X.toSchPseudofunctor ⟶
      X'.X.toSchPseudofunctor :=
    (StackOver.twoFibreProductFst (toBaseHomL X') (toBaseHomL Y)).left
  let psndX'Y : (StackOver.twoFibreProduct (toBaseHomL X') (toBaseHomL Y)).X.toSchPseudofunctor ⟶
      Y.X.toSchPseudofunctor :=
    (StackOver.twoFibreProductSnd (toBaseHomL X') (toBaseHomL Y)).left
  let ue : X.X.toSchPseudofunctor ⟶ X'.X.toSchPseudofunctor := e.left
  have hs1Fst' : u1 ≫ pfstYX ≅ psndXY := hs1Fst
  have hs1Snd' : u1 ≫ psndYX ≅ pfstXY := hs1Snd
  have hmrFst' : u2 ≫ pfstYX' ≅ pfstYX := hmrFst
  have hmrSnd' : u2 ≫ psndYX' ≅ psndYX ≫ ue := hmrSnd
  have hs2Fst' : u3 ≫ pfstX'Y ≅ psndYX' := hs2Fst
  have hs2Snd' : u3 ≫ psndX'Y ≅ pfstYX' := hs2Snd
  refine ⟨ψ, ?_, ?_, ?_⟩
  · rw [hψleft]
    exact (hs1.comp hmr).comp hs2
  · rw [hψleft]
    exact ⟨Bicategory.associator (u1 ≫ u2) u3 pfstX'Y ≪≫
      Bicategory.whiskerLeftIso (u1 ≫ u2) hs2Fst' ≪≫
      Bicategory.associator u1 u2 psndYX' ≪≫
      Bicategory.whiskerLeftIso u1 hmrSnd' ≪≫
      (Bicategory.associator u1 psndYX ue).symm ≪≫
      Bicategory.whiskerRightIso hs1Snd' ue⟩
  · rw [hψleft]
    exact ⟨Bicategory.associator (u1 ≫ u2) u3 psndX'Y ≪≫
      Bicategory.whiskerLeftIso (u1 ≫ u2) hs2Snd' ≪≫
      Bicategory.associator u1 u2 pfstYX' ≪≫
      Bicategory.whiskerLeftIso u1 hmrFst' ≪≫
      hs1Fst'⟩

/-- Rebracketing a triple 2-fibre product over `S` gives a fibre-wise equivalence over `S`
compatible with the projection to the third factor. -/
theorem exists_twoFibreProduct_rebracket {S : Scheme.{u}} (X Y Z : StackOver S) :
    ∃ e : StackOver.Hom
      (StackOver.twoFibreProduct
        (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL Y)))
        (toBaseHomL Z))
      (StackOver.twoFibreProduct
        (toBaseHomL X)
        (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL Y) (toBaseHomL Z)))),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp
          ((StackOver.twoFibreProductSnd (toBaseHomL X)
              (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL Y) (toBaseHomL Z)))).left.vcomp
            (StackOver.twoFibreProductSnd (toBaseHomL Y) (toBaseHomL Z)).left))
        (StackOver.twoFibreProductSnd
          (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL Y)))
          (toBaseHomL Z)).left) := by
  have aux : ∀
      (fX : X.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) (_ : fX = X.toBase)
      (fY : Y.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) (_ : fY = Y.toBase)
      (fZ : Z.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) (_ : fZ = Z.toBase)
      (fXY : (twoFibreProductStack fX fY).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
      (_ : fXY = (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fX fY).vcomp fX)
      (fYZ : (twoFibreProductStack fY fZ).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
      (_ : fYZ = (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fY fZ).vcomp fY),
      ∃ (e : StackInGroupoids.Hom (twoFibreProductStack fXY fZ) (twoFibreProductStack fX fYZ)),
        e.vcomp ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fX fYZ).vcomp X.toBase) =
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fXY fZ).vcomp
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fX fY).vcomp X.toBase) ∧
        e.IsFiberwiseEquiv ∧
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (e.vcomp ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fX fYZ).vcomp
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fY fZ)))
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fXY fZ)) := by
    intro fX hfX fY hfY fZ hfZ fXY hfXY fYZ hfYZ
    subst hfX; subst hfY; subst hfZ; subst hfXY; subst hfYZ
    obtain ⟨⟨e, eF, -, eE, -, -, -⟩, -⟩ :=
      HodgeAtoms.Stack.twoFibreProduct_rebracket.{u, u + 1, u, u + 1}
        X.toBase Y.toBase Z.toBase
    let f := X.toBase
    let g := Y.toBase
    let k := Z.toBase
    let fstR := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f
      (Pseudofunctor.StrongTrans.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g k) g)
    let fstL := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (Pseudofunctor.StrongTrans.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) f) k
    let fstXY := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
    let τ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (Pseudofunctor.StrongTrans.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) f) k)
        (G := (schemeStack S).toSchPseudofunctor))
        (e.hom.vcomp (fstR.vcomp f)) (fstL.vcomp (fstXY.vcomp f)) :=
      (Bicategory.associator e.hom fstR f).symm ≪≫
        Bicategory.whiskerRightIso eF f ≪≫
        Bicategory.associator fstL fstXY f
    refine ⟨e.hom, HodgeAtoms.hom_schemeStack_eq_of_iso τ, ?_, ⟨eE⟩⟩
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    exact Bicategory.Equivalence.isEquivalence_hom_app e
      (⟨op T⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ)
  have hfXY : (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL Y))).left =
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (toBaseHomL X).left (toBaseHomL Y).left).vcomp
        (toBaseHomL X).left := by
    rw [toBaseHomL_left]
    change (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (toBaseHomL X).left
      (toBaseHomL Y).left).vcomp X.toBase = _
    rw [toBaseHomL_left]
  have hfYZ : (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL Y) (toBaseHomL Z))).left =
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (toBaseHomL Y).left (toBaseHomL Z).left).vcomp
        (toBaseHomL Y).left := by
    rw [toBaseHomL_left]
    change (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (toBaseHomL Y).left
      (toBaseHomL Z).left).vcomp Y.toBase = _
    rw [toBaseHomL_left]
  obtain ⟨e, hw, heq, ⟨hproj⟩⟩ := aux
    (toBaseHomL X).left (toBaseHomL_left X)
    (toBaseHomL Y).left (toBaseHomL_left Y)
    (toBaseHomL Z).left (toBaseHomL_left Z)
    (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL X) (toBaseHomL Y))).left hfXY
    (toBaseHomL (StackOver.twoFibreProduct (toBaseHomL Y) (toBaseHomL Z))).left hfYZ
  refine ⟨Over.homMk e hw, heq, ⟨hproj⟩⟩

section OverProducts

open CategoryTheory.Limits

attribute [local instance] Over.ConstructProducts.over_binaryProduct_of_pullback

/-- The explicit scheme pullback product of two objects of `Over S` is their binary product. -/
noncomputable def overProdIsoProd {S : Scheme.{u}} (P Q : Over S) :
    overProd P Q ≅ P ⨯ Q := by
  let hl : (overProd P Q).left ≅ (P ⨯ Q).left :=
    (Over.prodLeftIsoPullback P Q).symm
  refine Over.isoMk hl ?_
  rw [← Over.w (prod.fst (X := P) (Y := Q)), ← Category.assoc]
  dsimp only [hl, Iso.symm_hom]
  rw [Over.prodLeftIsoPullback_inv_fst]
  rfl

/-- Congruence of `overProd` in its second argument. -/
noncomputable def overProdCongr {S : Scheme.{u}} (P : Over S) {Q Q' : Over S} (e : Q ≅ Q') :
    overProd P Q ≅ overProd P Q' :=
  overProdIsoProd P Q ≪≫ prod.mapIso (Iso.refl P) e ≪≫ (overProdIsoProd P Q').symm

/-- Splitting a product over `Option I` off a constant family in `Over S`. -/
noncomputable def piConstOptionIso {S : Scheme.{u}} (P : Over S) (I : Type u)
    [HasProduct (fun _ : Option I => P)] [HasProduct (fun _ : I => P)] :
    (∏ᶜ fun _ : Option I => P) ≅ overProd P (∏ᶜ fun _ : I => P) := by
  let A : Over S := ∏ᶜ fun _ : Option I => P
  let B : Over S := ∏ᶜ fun _ : I => P
  let π0 : A ⟶ P := Pi.π (fun _ : Option I => P) none
  let πSome : ∀ i : I, A ⟶ P := fun i => Pi.π (fun _ : Option I => P) (some i)
  let πB : A ⟶ B := Pi.lift πSome
  let projP : overProd P B ⟶ P :=
    Over.homMk (f := pullback.fst P.hom B.hom) rfl
  let projB : overProd P B ⟶ B :=
    Over.homMk (f := pullback.snd P.hom B.hom) (by
      change pullback.snd P.hom B.hom ≫ B.hom = pullback.fst P.hom B.hom ≫ P.hom
      exact pullback.condition.symm)
  let hom : A ⟶ overProd P B :=
    Over.homMk (f := pullback.lift π0.left πB.left (by
      rw [Over.w π0, Over.w πB])) (by
        change pullback.lift π0.left πB.left _ ≫ pullback.fst P.hom B.hom ≫ P.hom = A.hom
        rw [← Category.assoc, pullback.lift_fst, Over.w π0])
  let inv : overProd P B ⟶ A :=
    Pi.lift (fun o : Option I => match o with
      | none => projP
      | some i => projB ≫ Pi.π (fun _ : I => P) i)
  have hHomP : hom ≫ projP = π0 := by
    apply Over.OverMorphism.ext
    change (pullback.lift π0.left πB.left _ ≫ pullback.fst P.hom B.hom) = π0.left
    rw [pullback.lift_fst]
  have hHomB : hom ≫ projB = πB := by
    apply Over.OverMorphism.ext
    change (pullback.lift π0.left πB.left _ ≫ pullback.snd P.hom B.hom) = πB.left
    rw [pullback.lift_snd]
  have hInvP : inv ≫ π0 = projP := by
    change (Pi.lift _ : overProd P B ⟶ A) ≫ Pi.π (fun _ : Option I => P) none = projP
    exact Pi.lift_comp_π _ none
  have hInvSome : ∀ i : I, inv ≫ πSome i = projB ≫ Pi.π (fun _ : I => P) i := by
    intro i
    change (Pi.lift _ : overProd P B ⟶ A) ≫ Pi.π (fun _ : Option I => P) (some i) = _
    exact Pi.lift_comp_π _ (some i)
  have hInvB : inv ≫ πB = projB := by
    apply Pi.hom_ext
    intro i
    calc (inv ≫ πB) ≫ Pi.π (fun _ : I => P) i
        = inv ≫ (πB ≫ Pi.π (fun _ : I => P) i) := by rw [Category.assoc]
      _ = inv ≫ πSome i := by
          dsimp only [πB]
          rw [Pi.lift_comp_π]
      _ = projB ≫ Pi.π (fun _ : I => P) i := hInvSome i
  refine ⟨hom, inv, ?_, ?_⟩
  · apply Pi.hom_ext
    intro o
    cases o with
    | none =>
        calc (hom ≫ inv) ≫ π0 = hom ≫ (inv ≫ π0) := by rw [Category.assoc]
          _ = hom ≫ projP := by rw [hInvP]
          _ = π0 := hHomP
          _ = (𝟙 A) ≫ π0 := by rw [Category.id_comp]
    | some i =>
        calc (hom ≫ inv) ≫ πSome i = hom ≫ (inv ≫ πSome i) := by rw [Category.assoc]
          _ = hom ≫ (projB ≫ Pi.π (fun _ : I => P) i) := by rw [hInvSome i]
          _ = (hom ≫ projB) ≫ Pi.π (fun _ : I => P) i := by rw [Category.assoc]
          _ = πB ≫ Pi.π (fun _ : I => P) i := by rw [hHomB]
          _ = πSome i := by
              dsimp only [πB]
              rw [Pi.lift_comp_π]
          _ = (𝟙 A) ≫ πSome i := by rw [Category.id_comp]
  · let e := overProdIsoProd P B
    have heP : e.hom ≫ prod.fst (X := P) (Y := B) = projP := by
      apply Over.OverMorphism.ext
      change (Over.prodLeftIsoPullback P B).inv ≫ (prod.fst (X := P) (Y := B)).left =
        pullback.fst P.hom B.hom
      exact Over.prodLeftIsoPullback_inv_fst P B
    have heB : e.hom ≫ prod.snd (X := P) (Y := B) = projB := by
      apply Over.OverMorphism.ext
      change (Over.prodLeftIsoPullback P B).inv ≫ (prod.snd (X := P) (Y := B)).left =
        pullback.snd P.hom B.hom
      exact Over.prodLeftIsoPullback_inv_snd P B
    have hright : (inv ≫ hom) ≫ e.hom = e.hom := by
      apply prod.hom_ext
      · calc ((inv ≫ hom) ≫ e.hom) ≫ prod.fst
            = inv ≫ hom ≫ (e.hom ≫ prod.fst) := by simp only [Category.assoc]
          _ = inv ≫ hom ≫ projP := by rw [heP]
          _ = inv ≫ π0 := by rw [hHomP]
          _ = projP := hInvP
          _ = e.hom ≫ prod.fst := by rw [heP]
      · calc ((inv ≫ hom) ≫ e.hom) ≫ prod.snd
            = inv ≫ hom ≫ (e.hom ≫ prod.snd) := by simp only [Category.assoc]
          _ = inv ≫ hom ≫ projB := by rw [heB]
          _ = inv ≫ πB := by rw [hHomB]
          _ = projB := hInvB
          _ = e.hom ≫ prod.snd := by rw [heB]
    have := congrArg (fun f => f ≫ e.inv) hright
    simpa only [Category.assoc, e.hom_inv_id, Category.comp_id, Category.id_comp] using this

/-- Splitting a product over `ULift (Fin (r + 1))` off a constant family in `Over S`. -/
noncomputable def piConstFinSuccIso {S : Scheme.{u}} (P : Over S) (r : ℕ) :
    (∏ᶜ fun _ : ULift.{u} (Fin (r + 1)) => P) ≅
      overProd P (∏ᶜ fun _ : ULift.{u} (Fin r) => P) := by
  let eIdx : ULift.{u} (Fin (r + 1)) ≃ Option (ULift.{u} (Fin r)) :=
    (Equiv.ulift.trans (finSuccEquiv r)).trans
      (Equiv.optionCongr Equiv.ulift.symm)
  exact (Pi.whiskerEquiv eIdx (fun _ => Iso.refl P)) ≪≫
    piConstOptionIso P (ULift.{u} (Fin r))

/-- The empty product of a constant family in `Over S` is terminal. -/
noncomputable def piConstEmptyIso {S : Scheme.{u}} (P : Over S)
    [HasProduct (fun _ : ULift.{u} (Fin 0) => P)] :
    (∏ᶜ fun _ : ULift.{u} (Fin 0) => P) ≅ Over.mk (𝟙 S) := by
  let A : Over S := ∏ᶜ fun _ : ULift.{u} (Fin 0) => P
  let toTerm : A ⟶ Over.mk (𝟙 S) :=
    Over.homMk (f := A.hom) (by simp)
  let fromTerm : Over.mk (𝟙 S) ⟶ A :=
    Pi.lift (fun i => i.down.elim0)
  refine ⟨toTerm, fromTerm, ?_, ?_⟩
  · apply Pi.hom_ext
    intro i
    exact i.down.elim0
  · apply Over.OverMorphism.ext
    have h := Over.w (fromTerm ≫ toTerm)
    simpa using h

/-- The recursive explicit product of copies of `P` over `S`. -/
def constOverProd {S : Scheme.{u}} (P : Over S) : ℕ → Over S
  | 0 => Over.mk (𝟙 S)
  | r + 1 => overProd P (constOverProd P r)

/-- The constant product over `ULift (Fin r)` is the recursive explicit product. -/
noncomputable def piConstFinIso {S : Scheme.{u}} (P : Over S) :
    ∀ r : ℕ, (∏ᶜ fun _ : ULift.{u} (Fin r) => P) ≅ constOverProd P r
  | 0 => piConstEmptyIso P
  | r + 1 => piConstFinSuccIso P r ≪≫ overProdCongr P (piConstFinIso P r)

end OverProducts

/-- The fibre-wise equivalence between the stack of a scheme pullback and the 2-fibre product
of the scheme stacks, as a morphism of stacks over `S`. -/
theorem exists_schemeStackOverPullbackMap {S : Scheme.{u}} (P Q : Over S) :
    ∃ e : StackOver.Hom (schemeStackOver (overProd P Q))
      (StackOver.twoFibreProduct (toBaseHomL (schemeStackOver P))
        (toBaseHomL (schemeStackOver Q))), e.left.IsFiberwiseEquiv := by
  have aux : ∀
      (fP : (schemeStackOver P).X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
      (_ : fP = schemeStackMap P.hom)
      (fQ : (schemeStackOver Q).X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
      (_ : fQ = schemeStackMap Q.hom),
      ∃ (e : StackInGroupoids.Hom (schemeStackOver (overProd P Q)).X (twoFibreProductStack fP fQ)),
        e.vcomp ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fP fQ).vcomp (schemeStackOver P).toBase) =
          (schemeStackOver (overProd P Q)).toBase ∧
        e.IsFiberwiseEquiv := by
    intro fP hfP fQ hfQ
    subst hfP; subst hfQ
    let A := schemeStackMap (pullback.fst P.hom Q.hom)
    let B := schemeStackMap (pullback.snd P.hom Q.hom)
    let h : Pseudofunctor.StrongTrans.vcomp A (schemeStackMap P.hom) =
        Pseudofunctor.StrongTrans.vcomp B (schemeStackMap Q.hom) := by
      rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq]
      exact congrArg schemeStackMap pullback.condition
    let φ := schemeStackPullbackPair A B h
    have hw : φ.vcomp ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (schemeStackMap P.hom) (schemeStackMap Q.hom)).vcomp (schemeStackOver P).toBase) =
        (schemeStackOver (overProd P Q)).toBase := by
      apply strongTrans_eq_of_pt (P := yoneda.obj S)
      intro T x
      change (((φ.app ⟨op T⟩).toFunctor.obj x).fst.down.as) ≫ P.hom =
        x.down.as ≫ (pullback.fst P.hom Q.hom ≫ P.hom)
      have hφfst : ((φ.app ⟨op T⟩).toFunctor.obj x).fst =
          ULift.up (Discrete.mk (x.down.as ≫ pullback.fst P.hom Q.hom)) := rfl
      rw [hφfst]
      change (x.down.as ≫ pullback.fst P.hom Q.hom) ≫ P.hom =
        x.down.as ≫ (pullback.fst P.hom Q.hom ≫ P.hom)
      rw [Category.assoc]
    exact ⟨φ, hw, schemeStackPullbackPair_isFiberwiseEquiv P.hom Q.hom⟩
  obtain ⟨e, hw, heq⟩ := aux
    (toBaseHomL (schemeStackOver P)).left (toBaseHomL_left (schemeStackOver P))
    (toBaseHomL (schemeStackOver Q)).left (toBaseHomL_left (schemeStackOver Q))
  exact ⟨Over.homMk e hw, heq⟩

end HodgeAtoms.Stack

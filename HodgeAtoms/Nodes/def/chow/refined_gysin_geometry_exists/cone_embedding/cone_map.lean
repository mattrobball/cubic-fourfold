module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».chow.deformation_space.zero_section
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.cone_embedding.fibre_functor
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.mono_lift
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # The pulled-back cone in the pulled-back deformation space -/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- The components of the 2-cell pasted from the cells of three squares. -/
private theorem pasteCell_app {N C W Y' Y Z D : SchPseudofunctor.{u}} (t : N ⟶ C) (pr : N ⟶ W)
    (ζ : C ⟶ Y') (I : Y' ⟶ Y) (J : C ⟶ D) (Q : D ⟶ Y) (w : W ⟶ Z) (s : W ⟶ Y') (G : Z ⟶ Y)
    (kN : t ≫ ζ ≅ pr ≫ s) (kW : w ≫ G ≅ s ≫ I) (γ : ζ ≫ I ≅ J ≫ Q)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (n : N.obj b) :
    ((α_ pr w G ≪≫ Bicategory.whiskerLeftIso pr kW ≪≫ (α_ pr s I).symm ≪≫
        Bicategory.whiskerRightIso kN.symm I ≪≫ α_ t ζ I ≪≫ Bicategory.whiskerLeftIso t γ ≪≫
        (α_ t J Q).symm).hom.as.app b).toNatTrans.app n =
      (kW.hom.as.app b).toNatTrans.app ((pr.app b).toFunctor.obj n) ≫
        (I.app b).toFunctor.map ((kN.inv.as.app b).toNatTrans.app n) ≫
          (γ.hom.as.app b).toNatTrans.app ((t.app b).toFunctor.obj n) := by
  change 𝟙 _ ≫ (kW.hom.as.app b).toNatTrans.app ((pr.app b).toFunctor.obj n) ≫ 𝟙 _ ≫
    (I.app b).toFunctor.map ((kN.inv.as.app b).toNatTrans.app n) ≫ 𝟙 _ ≫
      (γ.hom.as.app b).toNatTrans.app ((t.app b).toFunctor.obj n) ≫ 𝟙 _ = _
  simp only [Category.id_comp]
  exact congrArg (fun k => (kW.hom.as.app b).toNatTrans.app ((pr.app b).toFunctor.obj n) ≫
    (I.app b).toFunctor.map ((kN.inv.as.app b).toNatTrans.app n) ≫ k) (Category.comp_id _)

/-- Pasting the 2-cells of a square and of a triangle over a common base. -/
theorem nonempty_paste_base {N C P D A B' : SchPseudofunctor.{u}} (t : N ⟶ C) (c : C ⟶ B')
    (z : B' ⟶ A) (j : C ⟶ D) (p : D ⟶ A) (k : c ≫ z ≅ j ≫ p) (v : N ⟶ P) (s : P ⟶ D)
    (e : v ≫ s ≅ t ≫ j) : Nonempty ((t ≫ c) ≫ z ≅ v ≫ (s ≫ p)) :=
  ⟨α_ t c z ≪≫ Bicategory.whiskerLeftIso t k ≪≫ (α_ t j p).symm ≪≫
    Bicategory.whiskerRightIso e.symm p ≪≫ α_ v s p⟩

/-- Pasting two triangles over a common base. -/
private theorem nonempty_paste_over {N P W Z B : SchPseudofunctor.{u}} (v : N ⟶ P) (p : P ⟶ Z)
    (z : Z ⟶ B) (q : N ⟶ W) (w : W ⟶ Z) (e : v ≫ p ≅ q ≫ w) :
    Nonempty (v ≫ (p ≫ z) ≅ q ≫ (w ≫ z)) :=
  ⟨(α_ v p z).symm ≪≫ Bicategory.whiskerRightIso e z ≪≫ α_ q w z⟩

/-- Let `N = C ×_{Y'} W`, `W = Z ×_Y Y'`, and let `C ⟶ D` lie over `Y' ⟶ Y`, with `C ⟶ D` and `Y' ⟶ Y`
fibrewise fully faithful. The induced map `N ⟶ Z ×_Y D` is fibrewise fully faithful, and an object of
`Z ×_Y D` whose component in `D` comes from `C` comes from `N`. -/
private theorem exists_pullback_map {N C Y' Y Z D : StackInGroupoids.{u}}
    (ζ : StackInGroupoids.Hom C Y') (I : StackInGroupoids.Hom Y' Y) (J : StackInGroupoids.Hom C D)
    (Q : StackInGroupoids.Hom D Y) (G : StackInGroupoids.Hom Z Y)
    (γ : @Iso (C.toSchPseudofunctor ⟶ Y.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (ζ.vcomp I) (J.vcomp Q))
    (hI : ∀ S : Scheme.{u}, (I.app ⟨op S⟩).toFunctor.Faithful ∧ (I.app ⟨op S⟩).toFunctor.Full)
    (hJ : ∀ S : Scheme.{u}, (J.app ⟨op S⟩).toFunctor.Faithful ∧ (J.app ⟨op S⟩).toFunctor.Full)
    (t : StackInGroupoids.Hom N C) (pr : StackInGroupoids.Hom N (twoFibreProductStack G I))
    (hN : IsTwoCartesian t pr ζ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} G I)) :
    ∃ v : StackInGroupoids.Hom N (twoFibreProductStack G Q),
      Nonempty (@Iso (N.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (v.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} G Q))
        (pr.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} G I))) ∧
      Nonempty (@Iso (N.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (v.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} G Q)) (t.vcomp J)) ∧
      (∀ S : Scheme.{u}, (v.app ⟨op S⟩).toFunctor.Faithful ∧ (v.app ⟨op S⟩).toFunctor.Full) ∧
      ∀ (S : Scheme.{u}) (x : (twoFibreProductStack G Q).toSchPseudofunctor.obj ⟨op S⟩)
        (c : C.toSchPseudofunctor.obj ⟨op S⟩),
        Nonempty ((J.app ⟨op S⟩).toFunctor.obj c ≅
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} G Q).app ⟨op S⟩).toFunctor.obj x) →
        ∃ n, Nonempty ((v.app ⟨op S⟩).toFunctor.obj n ≅ x) := by
  obtain ⟨kN, hE⟩ := hN.exists_lift_isEquivalence
  let ζ' : C.toSchPseudofunctor ⟶ Y'.toSchPseudofunctor := ζ
  let I' : Y'.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := I
  let J' : C.toSchPseudofunctor ⟶ D.toSchPseudofunctor := J
  let Q' : D.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := Q
  let G' : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := G
  let W : SchPseudofunctor.{u} := (twoFibreProductStack G I).toSchPseudofunctor
  let t' : N.toSchPseudofunctor ⟶ C.toSchPseudofunctor := t
  let pr' : N.toSchPseudofunctor ⟶ W := pr
  let w : W ⟶ Z.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} G I
  let s : W ⟶ Y'.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} G I
  let kW : w ≫ G' ≅ s ≫ I' := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} G I
  let kN' : t' ≫ ζ' ≅ pr' ≫ s := kN
  let γ' : ζ' ≫ I' ≅ J' ≫ Q' := γ
  let σ : (pr' ≫ w) ≫ G' ≅ (t' ≫ J') ≫ Q' := α_ pr' w G' ≪≫ Bicategory.whiskerLeftIso pr' kW ≪≫
    (α_ pr' s I').symm ≪≫ Bicategory.whiskerRightIso kN'.symm I' ≪≫ α_ t' ζ' I' ≪≫
      Bicategory.whiskerLeftIso t' γ' ≪≫ (α_ t' J' Q').symm
  let v : N.toSchPseudofunctor ⟶ (twoFibreProductStack G Q).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} G' Q' (pr' ≫ w) (t' ≫ J') σ
  have key : ∀ S : Scheme.{u}, ((v.app ⟨op S⟩).toFunctor.Full ∧ (v.app ⟨op S⟩).toFunctor.Faithful) ∧
      ∀ (x : (twoFibreProductStack G Q).toSchPseudofunctor.obj ⟨op S⟩)
        (c : C.toSchPseudofunctor.obj ⟨op S⟩) (_ : (J'.app ⟨op S⟩).toFunctor.obj c ≅
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} G Q).app ⟨op S⟩).toFunctor.obj x),
        ∃ n, Nonempty ((v.app ⟨op S⟩).toFunctor.obj n ≅ x) := by
    intro S
    let b : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op S⟩
    have : (I'.app b).toFunctor.Faithful := (hI S).1
    have : (I'.app b).toFunctor.Full := (hI S).2
    have : (J'.app b).toFunctor.Faithful := (hJ S).1
    have : (J'.app b).toFunctor.Full := (hJ S).2
    let γb : (ζ' ≫ I').app b ≅ (J' ≫ Q').app b := ⟨γ'.hom.as.app b, γ'.inv.as.app b,
      congrArg (fun m => m.as.app b) γ'.hom_inv_id, congrArg (fun m => m.as.app b) γ'.inv_hom_id⟩
    let kNb : (t' ≫ ζ').app b ≅ (pr' ≫ s).app b := ⟨kN'.hom.as.app b, kN'.inv.as.app b,
      congrArg (fun m => m.as.app b) kN'.hom_inv_id, congrArg (fun m => m.as.app b) kN'.inv_hom_id⟩
    let p₁ : (twoFibreProductStack G Q).toSchPseudofunctor ⟶ Z.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} G Q
    let p₂ : (twoFibreProductStack G Q).toSchPseudofunctor ⟶ D.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} G Q
    have hWsq : IsPullbackSquare (G'.app b).toFunctor (I'.app b).toFunctor (w.app b).toFunctor
        (s.app b).toFunctor (fun x => CategoricalPullback.iso x) :=
      IsPullbackSquare.of_isEquivalence
        (𝟭 (CategoricalPullback (G'.app b).toFunctor (I'.app b).toFunctor))
    have hPsq : IsPullbackSquare (G'.app b).toFunctor (Q'.app b).toFunctor (p₁.app b).toFunctor
        (p₂.app b).toFunctor (fun x => CategoricalPullback.iso x) :=
      IsPullbackSquare.of_isEquivalence
        (𝟭 (CategoricalPullback (G'.app b).toFunctor (Q'.app b).toFunctor))
    have hNsq : IsPullbackSquare (ζ'.app b).toFunctor (s.app b).toFunctor (t'.app b).toFunctor
        (pr'.app b).toFunctor (fun n => (Cat.Hom.toNatIso kNb).app n) :=
      @IsPullbackSquare.of_isEquivalence _ _ _ _ _ _ _ _ (ζ'.app b).toFunctor (s.app b).toFunctor
        ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ζ' s t' pr' kN').app b).toFunctor (hE (op S))
    have hγ : ∀ {c c' : C.toSchPseudofunctor.obj b} (f : c ⟶ c'),
        (I'.app b).toFunctor.map ((ζ'.app b).toFunctor.map f) ≫
          ((Cat.Hom.toNatIso γb).app c').hom =
        ((Cat.Hom.toNatIso γb).app c).hom ≫
          (Q'.app b).toFunctor.map ((J'.app b).toFunctor.map f) :=
      fun f => (Cat.Hom.toNatIso γb).hom.naturality f
    have hσ := pasteCell_app t' pr' ζ' I' J' Q' w s G' kN' kW γ' b
    have h₀ : ∀ n : N.toSchPseudofunctor.obj b,
        (G'.app b).toFunctor.map (𝟙 (((pr' ≫ w).app b).toFunctor.obj n)) ≫
            (CategoricalPullback.iso ((v.app b).toFunctor.obj n)).hom =
          (kW.hom.as.app b).toNatTrans.app ((pr'.app b).toFunctor.obj n) ≫
            (I'.app b).toFunctor.map ((kN'.inv.as.app b).toNatTrans.app n) ≫
              (γ'.hom.as.app b).toNatTrans.app ((t'.app b).toFunctor.obj n) ≫
                (Q'.app b).toFunctor.map (𝟙 (((t' ≫ J').app b).toFunctor.obj n)) := by
      intro n
      refine ((congrArg (fun k => k ≫ _) ((G'.app b).toFunctor.map_id _)).trans
        (Category.id_comp _)).trans ((hσ n).trans ?_)
      exact congrArg (fun k => (kW.hom.as.app b).toNatTrans.app ((pr'.app b).toFunctor.obj n) ≫
        (I'.app b).toFunctor.map ((kN'.inv.as.app b).toNatTrans.app n) ≫ k)
        ((congrArg (fun k => _ ≫ k) ((Q'.app b).toFunctor.map_id _)).trans (Category.comp_id _)).symm
    refine ⟨?_, fun x c d => ?_⟩
    · exact fullyFaithful_of_pullback_squares (V := (v.app b).toFunctor)
        (I := (I'.app b).toFunctor) (J := (J'.app b).toFunctor)
        (tN := (t'.app b).toFunctor) (pr := (pr'.app b).toFunctor) (w := (w.app b).toFunctor)
        (s := (s.app b).toFunctor) (p₁ := (p₁.app b).toFunctor) (p₂ := (p₂.app b).toFunctor)
        (γ := fun c => (Cat.Hom.toNatIso γb).app c) (kN := fun n => (Cat.Hom.toNatIso kNb).app n)
        (kW := fun x => CategoricalPullback.iso x) (kP := fun x => CategoricalPullback.iso x)
        (e₁ := fun n => Iso.refl (((pr' ≫ w).app b).toFunctor.obj n))
        (e₂ := fun n => Iso.refl (((t' ≫ J').app b).toFunctor.obj n)) hγ hNsq hWsq hPsq
        (fun f => (Category.comp_id _).trans (Category.id_comp _).symm)
        (fun f => (Category.comp_id _).trans (Category.id_comp _).symm) h₀
    · exact exists_iso_of_pullback_squares (V := (v.app b).toFunctor)
        (I := (I'.app b).toFunctor) (J := (J'.app b).toFunctor)
        (tN := (t'.app b).toFunctor) (pr := (pr'.app b).toFunctor) (w := (w.app b).toFunctor)
        (s := (s.app b).toFunctor) (p₁ := (p₁.app b).toFunctor) (p₂ := (p₂.app b).toFunctor)
        (γ := fun c => (Cat.Hom.toNatIso γb).app c) (kN := fun n => (Cat.Hom.toNatIso kNb).app n)
        (kW := fun x => CategoricalPullback.iso x) (kP := fun x => CategoricalPullback.iso x)
        (e₁ := fun n => Iso.refl (((pr' ≫ w).app b).toFunctor.obj n))
        (e₂ := fun n => Iso.refl (((t' ≫ J').app b).toFunctor.obj n))
        (fun f => ((twoFibreProductStack G Q).isGroupoid S).all_isIso f) hγ hNsq hWsq hPsq
        h₀ x c d
  exact ⟨v, ⟨TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} G' Q' (pr' ≫ w) (t' ≫ J') σ⟩,
    ⟨TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} G' Q' (pr' ≫ w) (t' ≫ J') σ⟩,
    fun S => ⟨(key S).1.2, (key S).1.1⟩, fun S x c ⟨d⟩ => (key S).2 x c d⟩

/-- An object of a deformation space whose parameter is zero comes from the zero fibre. -/
theorem StackDeformationSpace.exists_zero_lift {B : Scheme.{u}} {W Z : StackOver B}
    {w : StackOver.Hom W Z} (D : StackDeformationSpace w) (T : Scheme.{u})
    (y : D.total.X.toSchPseudofunctor.obj ⟨op T⟩) (a : (schemeStack B).toSchPseudofunctor.obj ⟨op T⟩)
    (h : Nonempty (((schemeStackMap (AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 B) fun _ => 0)).app
      ⟨op T⟩).toFunctor.obj a ≅ (D.parameter.app ⟨op T⟩).toFunctor.obj y)) :
    ∃ c : (D.zero.toStackOver D.total).X.toSchPseudofunctor.obj ⟨op T⟩,
      Nonempty (((D.zero.inclusionOver D.total).left.app ⟨op T⟩).toFunctor.obj c ≅ y) := by
  obtain ⟨k, hk⟩ := D.zero_isFibre.exists_lift_isEquivalence
  obtain ⟨l⟩ := h
  have hsq := @IsPullbackSquare.of_isEquivalence _ _ _ _ _ _ _ _ _ _
    ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (schemeStackMap
      (AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 B) fun _ => 0)) D.parameter
      (D.zero.toStackOver D.total).toBase (D.zero.inclusionOver D.total).left k).app
        ⟨op T⟩).toFunctor (hk (op T))
  obtain ⟨c, -, d, -⟩ := hsq.ess a y l
  exact ⟨c, ⟨d⟩⟩

/-- Let `D₀` be a deformation of `i : Y' ⟶ Y` with zero fibre `C₀`, and `N` the pullback of `C₀` to
`W = Z ×_Y Y'`. Then `N` is the closed substack of `Z ×_Y D₀` where the parameter vanishes. -/
theorem exists_coneMap {S : Scheme.{u}} {Y' Y Z N : StackOver S} (i : StackOver.Hom Y' Y)
    (g : StackOver.Hom Z Y) (D₀ : StackDeformationSpace i)
    (t : StackOver.Hom N (D₀.zero.toStackOver D₀.total))
    (pr : StackOver.Hom N (StackOver.twoFibreProduct g i))
    (hN : IsTwoCartesian t.left pr.left D₀.zeroProjection.left (StackOver.twoFibreProductSnd g i).left) :
    ∃ v : StackOver.Hom N (StackOver.twoFibreProduct g D₀.projection), IsClosedImmersion v.left ∧
      Nonempty (@Iso (N.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (v.left.vcomp (StackOver.twoFibreProductFst g D₀.projection).left)
        (pr.left.vcomp (StackOver.twoFibreProductFst g i).left)) ∧
      Nonempty (@Iso (N.X.toSchPseudofunctor ⟶ D₀.total.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (v.left.vcomp (StackOver.twoFibreProductSnd g D₀.projection).left)
        (t.left.vcomp (D₀.zero.inclusionOver D₀.total).left)) ∧
      ∀ (T : Scheme.{u})
        (x : (StackOver.twoFibreProduct g D₀.projection).X.toSchPseudofunctor.obj ⟨op T⟩)
        (c : (D₀.zero.toStackOver D₀.total).X.toSchPseudofunctor.obj ⟨op T⟩),
        Nonempty (((D₀.zero.inclusionOver D₀.total).left.app ⟨op T⟩).toFunctor.obj c ≅
          ((StackOver.twoFibreProductSnd g D₀.projection).left.app ⟨op T⟩).toFunctor.obj x) →
        ∃ n, Nonempty ((v.left.app ⟨op T⟩).toFunctor.obj n ≅ x) := by
  obtain ⟨γ⟩ := D₀.zeroProjection_comm
  obtain ⟨k₀⟩ := D₀.zero_isFibre.twoCell
  have hJc : IsClosedImmersion (D₀.zero.inclusionOver D₀.total).left := D₀.zero.isClosedImmersion
  obtain ⟨v, ⟨e₁⟩, ⟨e₂⟩, hff, hess⟩ := exists_pullback_map D₀.zeroProjection.left i.left
    (D₀.zero.inclusionOver D₀.total).left D₀.projection.left g.left γ
    (isClosedImmersion_fibrewise_fullyFaithful i.left D₀.centreClosed)
    (isClosedImmersion_fibrewise_fullyFaithful _ hJc) t.left pr.left hN
  have hv : v.vcomp (StackOver.twoFibreProduct g D₀.projection).toBase = N.toBase := by
    obtain ⟨e⟩ := nonempty_paste_over v _ Z.toBase pr.left _ e₁
    exact (hom_schemeStack_eq_of_iso e).trans (Over.w pr)
  let z := AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 S) fun _ => 0
  have hz : AlgebraicGeometry.IsClosedImmersion z := isClosedImmersion_affineLine_zeroSection S
  let p : StackInGroupoids.Hom (StackOver.twoFibreProduct g D₀.projection).X
      (schemeStack 𝔸(PUnit.{u + 1}; S)) :=
    (StackOver.twoFibreProductSnd g D₀.projection).left.vcomp D₀.parameter
  have hr : N.toBase.vcomp (schemeStackMap z) = v.vcomp p := by
    obtain ⟨e⟩ := nonempty_paste_base t.left (D₀.zero.toStackOver D₀.total).toBase (schemeStackMap z)
      (D₀.zero.inclusionOver D₀.total).left D₀.parameter k₀ v _ e₂
    exact (congrArg (fun k : StackInGroupoids.Hom N.X (schemeStack S) => k.vcomp (schemeStackMap z))
      (Over.w t)).symm.trans (hom_schemeStack_eq_of_iso e)
  have hcart : IsTwoCartesian N.toBase v (schemeStackMap z) p := by
    refine isTwoCartesian_of_mono_fibre z p v hff N.toBase hr fun T x a ha => ?_
    obtain ⟨c, hc⟩ := D₀.exists_zero_lift T
      (((StackOver.twoFibreProductSnd g D₀.projection).left.app ⟨op T⟩).toFunctor.obj x) ⟨⟨a⟩⟩
      ⟨eqToIso (congrArg (fun k => (⟨⟨k⟩⟩ : (schemeStack
        𝔸(PUnit.{u + 1}; S)).toSchPseudofunctor.obj ⟨op T⟩)) ha)⟩
    exact hess T x c hc
  refine ⟨Over.homMk v hv, ?_, ⟨e₁⟩, ⟨e₂⟩, hess⟩
  exact (isClosedImmersion_iff_isRepresentableWith v).2
    (isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap hcart)
      ((isClosedImmersion_iff_isRepresentableWith _).1 (schemeStackMap_isClosedImmersion z)))

end HodgeAtoms.Stack

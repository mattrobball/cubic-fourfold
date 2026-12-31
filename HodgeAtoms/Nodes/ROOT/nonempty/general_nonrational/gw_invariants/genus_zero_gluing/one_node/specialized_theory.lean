module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_change_of_first_factor_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.Concepts.relative_perfect_obstruction_theory_base_change
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Symmetry
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] CategoryTheory.uliftCategory

/-- **The specialized theory.** Let `E` be an obstruction theory of `X` over a smooth base `B`, let
`t : B ⟶ T` and let `i : T' ⟶ T` be a regular closed immersion whose pullback `B'` to `B` is smooth of the
expected dimension. Then the pullback of `X` has an obstruction theory over `B'` whose complex is the
pullback of that of `E` and whose class is the refined Gysin pullback of the class of `E`. -/
theorem exists_specializedTheory {K : Type} [Field K]
    {X B T' T : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ c : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hT' : IsSeparatedDMFiniteType T')
    (hT : IsSeparatedDMFiniteType T) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (t : StackOver.Hom B T) (i : StackOver.Hom T' T)
    (test : StackOver.Hom X T) (_ : test.left = p.left.vcomp t.left)
    (hi : IsStackRegularClosedImmersionOfCodimension c i.left)
    (E : RelativePerfectObstructionTheory (X := X.X) (Y := B.X) p.left hX.1 hB.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (hB' : SmoothAlgebraicStackOfDimension (StackOver.twoFibreProduct t i) (b - (c : ℤ))) :
    let X' := StackOver.twoFibreProduct test i
    let g : StackInGroupoids.Hom X'.X X.X := (StackOver.twoFibreProductFst test i).left
    let hX' : IsSeparatedDMFiniteType X' := twoFibreProduct_dmFiniteType hT' hT hX i test
    ∃ (p' : StackOver.Hom X' (StackOver.twoFibreProduct t i))
      (F : RelativePerfectObstructionTheory (X := X'.X) (Y := (StackOver.twoFibreProduct t i).X)
        p'.left hX'.1 hB'.1)
      (hF : BehrendFantechiConeWitness (E := F) hX' hB' p' r₁ r₀),
      Nonempty ((g ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
        p'.left ≫ (StackOver.twoFibreProductFst t i).left) ∧
      Nonempty ((p'.left ≫ (StackOver.twoFibreProductSnd t i).left :
          X'.X.toSchPseudofunctor ⟶ T'.X.toSchPseudofunctor) ≅
        (StackOver.twoFibreProductSnd test i).left) ∧
      Nonempty ((dmStackDerivedPullback g hX.1 hX'.1).obj (DerivedCategory.Q.obj E.resolution) ≅
        DerivedCategory.Q.obj F.resolution) ∧
      rationalChowReindex (X := X'.X)
        (show b + (r₀ : ℤ) - r₁ - c = (b - c) + r₀ - r₁ by omega)
        (refinedGysin hT' hT hX i test c hi _ (behrendFantechiVirtualClass hX hB p E hE)) =
        behrendFantechiVirtualClass hX' hB' p' F hF := by
  have htest : test = @CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t := by
    obtain ⟨l, hl, hw⟩ := test
    congr 1
    exact Subsingleton.elim _ _
  subst htest
  intro X' g hX'
  have θf : Iso (C := (X.X.toSchPseudofunctor ⟶ T.X.toSchPseudofunctor))
      (p.left ≫ t.left)
      (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t).left := Iso.refl _
  let θ : @Iso (X'.X.toSchPseudofunctor ⟶ T.X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory (F := X'.X.toSchPseudofunctor)
        (G := T.X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp
        ((@CategoryStruct.comp _ _ X'.toOver X.toOver B.toOver (StackOver.twoFibreProductFst (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i) p).left) t.left)
      (Pseudofunctor.StrongTrans.vcomp
        (StackOver.twoFibreProductSnd (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i).left i.left) :=
    (α_ (TauCeti.Stack.twoFiberProduct.fst (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t).left i.left) p.left t.left) ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t).left i.left) θf ≪≫
      twoFibreProductComm (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t).left i.left
  let lift := StackOver.twoFibreProductLiftWithCells t i
    (@CategoryStruct.comp _ _ X'.toOver X.toOver B.toOver (StackOver.twoFibreProductFst (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i) p) (StackOver.twoFibreProductSnd (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i) θ
  let p' : StackOver.Hom X' (StackOver.twoFibreProduct t i) := lift.1
  let e₁ := lift.2.1
  let e₂ := lift.2.2
  have hcomm := StackOver.twoFibreProductLiftWithCells_comm t i _ _ θ
  have hcart := twoFibreProduct_changeOfFirstFactor_isTwoCartesian (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t).left t.left
    i.left p.left θf p'.left e₁ e₂ hcomm
  obtain ⟨sq, hapex, hfst, hsnd⟩ := hcart
  let sq' : TwoCartesianSquare p.left (StackOver.twoFibreProductFst t i).left :=
    { isGroupoidValued_source := sq.isGroupoidValued_base
      isGroupoidValued_target := sq.isGroupoidValued_target
      isGroupoidValued_base := sq.isGroupoidValued_source
      apex := sq.apex
      fst := sq.snd
      snd := sq.fst
      comm := sq.comm.symm
      isEquivalence := by
        intro b
        have hswapEquiv : (CategoricalPullback.swap
            ((TauCeti.Stack.twoFiberProduct.fst t.left i.left).app ⟨b⟩).toFunctor
            (p.left.app ⟨b⟩).toFunctor).IsEquivalence :=
          CategoricalPullback.isEquivalence_swap _ _
        let Rb := ((TauCeti.Stack.twoFiberProduct.fst t.left i.left).app ⟨b⟩).toFunctor
        let Bb := (p.left.app ⟨b⟩).toFunctor
        let Ab := sq.apex.obj ⟨b⟩
        let rightFun :=
          (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback Rb Bb Ab).obj
            { fst := (sq.fst.app ⟨b⟩).toFunctor
              snd := (sq.snd.app ⟨b⟩).toFunctor
              iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sq.comm ⟨b⟩) }
        let leftFun :=
          (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback Bb Rb Ab).obj
            { fst := (sq.snd.app ⟨b⟩).toFunctor
              snd := (sq.fst.app ⟨b⟩).toFunctor
              iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sq.comm.symm ⟨b⟩) }
        have hright : rightFun.IsEquivalence := sq.isEquivalence b
        let swapFun : ↑Ab ⥤ CategoricalPullback Bb Rb := {
          obj x := ⟨(rightFun.obj x).snd, (rightFun.obj x).fst, (rightFun.obj x).iso.symm⟩
          map f := ⟨(rightFun.map f).snd, (rightFun.map f).fst, (rightFun.map f).w'⟩
          map_id x := by
            apply CategoricalPullback.hom_ext <;> simp [rightFun.map_id]
          map_comp {x y z} f g := by
            apply CategoricalPullback.hom_ext <;> simp [rightFun.map_comp]
        }
        have hfun : rightFun ⋙ CategoricalPullback.swap Rb Bb = swapFun :=
          Functor.hext
            (fun x => CategoricalPullback.swap_obj Rb Bb (rightFun.obj x))
            (fun _ _ f => by
              rw [Functor.comp_map]
              exact CategoricalPullback.swap_map_heq Rb Bb (rightFun.map f))
        have hLeft : leftFun ≅ swapFun :=
          NatIso.ofComponents
            (fun x =>
              CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
                show Bb.map (Iso.refl _).hom ≫
                    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sq.comm ⟨b⟩)).inv.app x =
                  (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sq.comm.symm ⟨b⟩)).hom.app x ≫
                    Rb.map (Iso.refl _).hom
                rw [Cat.Hom.toNatIso_inv, Cat.Hom.toNatIso_hom]
                simp [Pseudofunctor.StrongTrans.isoApp_hom,
                  Pseudofunctor.StrongTrans.isoApp_inv, Iso.symm_hom, Iso.refl_hom,
                  Category.id_comp]
                exact (Category.comp_id _).symm))
            (by
              intro x y f
              apply CategoricalPullback.hom_ext
              · rw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst]
                dsimp only [CategoricalPullback.mkIso, swapFun]
                rw [Iso.refl_hom, Iso.refl_hom]
                erw [Category.comp_id, Category.id_comp]
                erw [CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_fst,
                  CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_snd]
              · rw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd]
                dsimp only [CategoricalPullback.mkIso, swapFun]
                rw [Iso.refl_hom, Iso.refl_hom]
                erw [Category.comp_id, Category.id_comp]
                erw [CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_snd,
                  CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_fst])
        exact Functor.isEquivalence_of_iso (hLeft ≪≫ eqToIso hfun.symm).symm }
  have hapex' : sq'.apex = sq.apex := rfl
  have hfst' : HEq sq'.fst sq.snd := HEq.rfl
  have hsnd' : HEq sq'.snd sq.fst := HEq.rfl
  have hcomm' : HEq sq'.comm sq.comm.symm := HEq.rfl
  have hapex2 : sq'.apex = X'.X.toSchPseudofunctor := hapex'.trans hapex
  have hf : HEq sq'.fst g := hfst'.trans hsnd
  have hs : HEq sq'.snd p'.left := hsnd'.trans hfst
  have hf' : cast (congrArg (· ⟶ X.X.toSchPseudofunctor) hapex2) sq'.fst = g :=
    eq_of_heq ((cast_heq _ sq'.fst).trans hf)
  have hs' : cast (congrArg (· ⟶ (StackOver.twoFibreProduct t i).X.toSchPseudofunctor) hapex2)
      sq'.snd = p'.left :=
    eq_of_heq ((cast_heq _ sq'.snd).trans hs)
  have hnat : ∀ {F F' M E : SchPseudofunctor} (h : F = F')
      {a' : F' ⟶ M} {c : M ⟶ E},
      cast (congrArg (· ⟶ E) h.symm) (a' ≫ c) =
      cast (congrArg (· ⟶ M) h.symm) a' ≫ c := by
    intro F F' M E h a' c
    subst h
    rfl
  have hcastsymm : ∀ {F F' M : SchPseudofunctor} (h : F = F') (a : F ⟶ M),
      cast (congrArg (· ⟶ M) h).symm (cast (congrArg (· ⟶ M) h) a) = a := by
    intro F F' M h a
    cases h
    rfl
  have ha1 : sq'.fst ≫ p.left =
      cast (congrArg (· ⟶ B.X.toSchPseudofunctor) hapex2.symm) (g ≫ p.left) := by
    rw [hnat hapex2, ← hf']
    exact congrArg (fun x : sq'.apex ⟶ X.X.toSchPseudofunctor => x ≫ p.left)
      (hcastsymm hapex2 sq'.fst).symm
  have ha2 : sq'.snd ≫ (StackOver.twoFibreProductFst t i).left =
      cast (congrArg (· ⟶ B.X.toSchPseudofunctor) hapex2.symm)
        (p'.left ≫ (StackOver.twoFibreProductFst t i).left) := by
    rw [hnat hapex2, ← hs']
    exact congrArg
      (fun x : sq'.apex ⟶ (StackOver.twoFibreProduct t i).X.toSchPseudofunctor =>
        x ≫ (StackOver.twoFibreProductFst t i).left)
      (hcastsymm hapex2 sq'.snd).symm
  have hIsoType : ∀ {F F' : SchPseudofunctor} (h : F = F')
      {a : F ⟶ B.X.toSchPseudofunctor} {b : F ⟶ B.X.toSchPseudofunctor}
      {a' : F' ⟶ B.X.toSchPseudofunctor} {b' : F' ⟶ B.X.toSchPseudofunctor},
      a = cast (congrArg (· ⟶ B.X.toSchPseudofunctor) h.symm) a' →
      b = cast (congrArg (· ⟶ B.X.toSchPseudofunctor) h.symm) b' →
      (Iso (C := (F ⟶ B.X.toSchPseudofunctor)) a b) =
        (Iso (C := (F' ⟶ B.X.toSchPseudofunctor)) a' b') := by
    intro F F' h a b a' b' ha hb
    subst h
    subst ha
    subst hb
    rfl
  have htype : (Iso (C := (sq'.apex ⟶ B.X.toSchPseudofunctor)) (sq'.fst ≫ p.left)
        (sq'.snd ≫ (StackOver.twoFibreProductFst t i).left)) =
      (Iso (C := (X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)) (g ≫ p.left)
        (p'.left ≫ (StackOver.twoFibreProductFst t i).left)) :=
    hIsoType hapex2 ha1 ha2
  let e : (g ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      p'.left ≫ (StackOver.twoFibreProductFst t i).left := cast htype sq'.comm
  have hecomm : HEq sq'.comm e := (cast_heq htype sq'.comm).symm
  have cartesian : IsObstructionBaseChangeSquare p p'
      (StackOver.twoFibreProductFst (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i) (StackOver.twoFibreProductFst t i) e :=
    ⟨sq', hapex2, hf, hs, hecomm⟩
  obtain ⟨A', -⟩ := hB'.2.1
  let P' : RelativeDmCotangentPresentation p'.left :=
    RelativeDmCotangentPresentation.ofSmoothAtlas (f := p'.left) hX'.1 hB'.1 A'
  obtain ⟨F, -, hcompat, hranks⟩ := E.exists_compatibleBaseChange (p' := p'.left)
    (hX' := hX'.1) (hB' := hB'.1) g (StackOver.twoFibreProductFst t i).left e sq'
    hapex2 hf hs hecomm P'
  have hrF : F.HasRanks r₁ r₀ := hranks r₁ r₀ hE.geometry.ranks
  obtain ⟨hF⟩ := relativeBehrendFantechiConePresentation hX' hB' p' F
    (F.coneHypotheses_of_hasRanks hX' hB' p' hrF)
  have hcompat2 := hcompat
  obtain ⟨isoC, -⟩ := hcompat2
  exact ⟨p', F, hF, ⟨e⟩, ⟨e₂⟩, ⟨isoC⟩,
    behrendFantechiVirtualClass_regularSpecialization hX hT' hT hB p t i hi E hE
      hB' p' e cartesian F hcompat hF⟩

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The field point `p : κ' ⟶ V` lifts to the pulled-back presentation `P`: the two
2-cartesian squares lift the `W'` point determined by the restricted `xκ` and by `j`
(they agree in `A` by `hj`), and then the `P` point lying over `p` (by `hp`). -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_open_data_point_lift"]
theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openData_pointLift
    (W : StackInGroupoids.{u})
    (V : Scheme.{u})
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (VA : Scheme.{u})
    (a : yoneda.obj VA ⟶ A.obj)
    (W' : StackInGroupoids.{u}) (fst : StackInGroupoids.Hom W' W)
    (snd : StackInGroupoids.Hom W' (schemeStack VA))
    (hCart : HodgeAtoms.Stack.IsTwoCartesian fst snd h
      (HodgeAtoms.Stack.ofPresheafHom a))
    (κ : Scheme.{u}) (hκ : IsSpecOfField κ)
    (xκ : W.toSchPseudofunctor.obj ⟨op κ⟩)
    (κ' : Scheme.{u}) (hκ' : IsSpecOfField κ') (r : κ' ⟶ κ) (j : κ' ⟶ VA) (p : κ' ⟶ V)
    (hj : pt A.obj ((h.app ⟨op κ'⟩).toFunctor.obj
        ((W.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj xκ)) = a.app (op κ') j)
    (hp : Nonempty
      ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)).vcomp v).app ⟨op κ'⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 κ'))) ≅
        (W.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj xκ))
    (P : Scheme.{u}) (pV : P ⟶ V) (pW' : StackInGroupoids.Hom (schemeStack P) W')
    (hP : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack V) pW'
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)) fst v) :
    ∃ zP : κ' ⟶ P, zP ≫ pV = p := by
  classical
  -- The restricted `W` point, and the `VA` and `V` points, at `κ'`.
  set x' := (W.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj xκ with hx'
  set yVA := ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map j)).app ⟨op κ'⟩).toFunctor.obj
    (ULift.up (Discrete.mk (𝟙 κ'))) with hyVA
  set yV := ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)).app ⟨op κ'⟩).toFunctor.obj
    (ULift.up (Discrete.mk (𝟙 κ'))) with hyV
  -- Generic lift from a 2-cartesian square at `κ'`: the comparison functor to the
  -- categorical pullback is an equivalence, hence essentially surjective.
  have key : ∀ {A' B' C' D' : StackInGroupoids.{u}}
      {top : StackInGroupoids.Hom A' B'} {left : StackInGroupoids.Hom A' C'}
      {right : StackInGroupoids.Hom B' D'} {bottom : StackInGroupoids.Hom C' D'},
      HodgeAtoms.Stack.IsTwoCartesian top left right bottom →
      ∀ (xf : B'.toSchPseudofunctor.obj ⟨op κ'⟩) (xg : C'.toSchPseudofunctor.obj ⟨op κ'⟩),
      Nonempty (((right.app ⟨op κ'⟩).toFunctor.obj xf) ≅
        ((bottom.app ⟨op κ'⟩).toFunctor.obj xg)) →
      ∃ w : A'.toSchPseudofunctor.obj ⟨op κ'⟩,
        Nonempty (((top.app ⟨op κ'⟩).toFunctor.obj w) ≅ xf) ∧
        Nonempty (((left.app ⟨op κ'⟩).toFunctor.obj w) ≅ xg) := by
    intro A' B' C' D' top left right bottom hsq xf xg hAx
    have hextract : ∀ (P : SchPseudofunctor.{u}) (k : P ⟶ B'.toSchPseudofunctor)
        (l : P ⟶ C'.toSchPseudofunctor) (sq : TwoCartesianSquare right bottom)
        (ha : sq.apex = P) (hf : HEq sq.fst k) (hl : HEq sq.snd l),
        ∃ w : P.obj ⟨op κ'⟩, Nonempty (((k.app ⟨op κ'⟩).toFunctor.obj w) ≅ xf) ∧
          Nonempty (((l.app ⟨op κ'⟩).toFunctor.obj w) ≅ xg) := by
      intro P k l sq ha hf hl
      subst P
      cases eq_of_heq hf
      cases eq_of_heq hl
      obtain ⟨isoA⟩ := hAx
      obtain ⟨w, ⟨iw⟩⟩ := (sq.isEquivalence (op κ')).essSurj.mem_essImage
        ({ fst := xf, snd := xg, iso := isoA } : CategoryTheory.Limits.CategoricalPullback
          ((right.app ⟨op κ'⟩).toFunctor) ((bottom.app ⟨op κ'⟩).toFunctor))
      refine ⟨w, ⟨?_⟩, ⟨?_⟩⟩
      · exact (CategoryTheory.Limits.CategoricalPullback.π₁ _ _).mapIso iw
      · exact (CategoryTheory.Limits.CategoricalPullback.π₂ _ _).mapIso iw
    obtain ⟨sq, ha, hf, hs⟩ := hsq
    exact hextract _ top left sq ha hf hs
  -- `hp`, rewritten with the composite application unfolded to `v` applied to `yV`.
  have hp' : Nonempty ((v.app ⟨op κ'⟩).toFunctor.obj yV ≅ x') := hp
  -- The two `A` points agree, by `hj`.
  have hAeq : (h.app ⟨op κ'⟩).toFunctor.obj x' =
      ((HodgeAtoms.Stack.ofPresheafHom a).app ⟨op κ'⟩).toFunctor.obj yVA := by
    refine (Pseudofunctor.ofPresheaf.objEquiv (op κ') (P := A.obj)).apply_eq_iff_eq.mp ?_
    rw [hyVA]
    simp only [Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]
    exact hj
  -- First lift: a `W'` point over `x'` and `yVA`, from the 2-cartesian square `hCart`.
  have step1 : ∃ w' : W'.toSchPseudofunctor.obj ⟨op κ'⟩,
      Nonempty (((fst.app ⟨op κ'⟩).toFunctor.obj w') ≅ x') ∧
      Nonempty (((snd.app ⟨op κ'⟩).toFunctor.obj w') ≅ yVA) :=
    key hCart x' yVA ⟨eqToIso hAeq⟩
  obtain ⟨w', ⟨i1⟩, ⟨i2⟩⟩ := step1
  obtain ⟨ihp⟩ := hp'
  -- Second lift: a `P` point over `w'` and `yV`, from the 2-cartesian square `hP`.
  obtain ⟨z, -, ⟨i3⟩⟩ := key hP w' yV ⟨i1 ≪≫ ihp.symm⟩
  refine ⟨pt (yoneda.obj P) z, ?_⟩
  have hpt := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) (X := op κ') i3.hom
  rw [hyV] at hpt
  exact hpt

end HodgeAtoms.Stack

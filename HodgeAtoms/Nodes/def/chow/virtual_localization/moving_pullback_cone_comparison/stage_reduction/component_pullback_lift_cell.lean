module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Every commutativity cell of a 2-Cartesian square whose right leg is fibrewise
fully faithful has comparison functor an equivalence on every test scheme (not only
the cell supplied by the square). -/
theorem isEquivalence_lift_of_isTwoCartesian_cell {A B C D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (hsq : IsTwoCartesian top left right bottom)
    (hFF : ∀ b : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ,
      (right.app b).toFunctor.Full ∧ (right.app b).toFunctor.Faithful)
    (cell : @Iso (A.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (top.vcomp right) (left.vcomp bottom)) :
    ∀ b : AlgebraicGeometry.Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
        right bottom top left cell).app ⟨b⟩).toFunctor.IsEquivalence := by
  obtain ⟨cell0, h0⟩ := hsq.exists_lift_isEquivalence
  intro b
  have : (right.app ⟨b⟩).toFunctor.Full := (hFF ⟨b⟩).1
  have : (right.app ⟨b⟩).toFunctor.Faithful := (hFF ⟨b⟩).2
  set L := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
    right bottom top left cell).app ⟨b⟩).toFunctor with hLdef
  set L0 := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
    right bottom top left cell0).app ⟨b⟩).toFunctor with hL0def
  have hL0 : L0.IsEquivalence := h0 b
  have := hL0
  -- The reflected automorphism of `top` at each object, via the pullback isos.
  let αhom : ∀ x : A.toSchPseudofunctor.obj ⟨b⟩,
      (top.app ⟨b⟩).toFunctor.obj x ⟶ (top.app ⟨b⟩).toFunctor.obj x :=
    fun x => (right.app ⟨b⟩).toFunctor.preimage
      ((L.obj x).iso.hom ≫ (L0.obj x).iso.inv)
  let αinv : ∀ x : A.toSchPseudofunctor.obj ⟨b⟩,
      (top.app ⟨b⟩).toFunctor.obj x ⟶ (top.app ⟨b⟩).toFunctor.obj x :=
    fun x => (right.app ⟨b⟩).toFunctor.preimage
      ((L0.obj x).iso.hom ≫ (L.obj x).iso.inv)
  have hfαhom : ∀ x, (right.app ⟨b⟩).toFunctor.map (αhom x) =
      (L.obj x).iso.hom ≫ (L0.obj x).iso.inv :=
    fun x => (right.app ⟨b⟩).toFunctor.map_preimage _
  have hfαinv : ∀ x, (right.app ⟨b⟩).toFunctor.map (αinv x) =
      (L0.obj x).iso.hom ≫ (L.obj x).iso.inv :=
    fun x => (right.app ⟨b⟩).toFunctor.map_preimage _
  have hαhom_inv : ∀ x, αhom x ≫ αinv x = 𝟙 _ := by
    intro x
    apply (right.app ⟨b⟩).toFunctor.map_injective
    rw [CategoryTheory.Functor.map_comp, hfαhom, hfαinv, CategoryTheory.Functor.map_id]
    calc ((L.obj x).iso.hom ≫ (L0.obj x).iso.inv) ≫
          ((L0.obj x).iso.hom ≫ (L.obj x).iso.inv)
        = (L.obj x).iso.hom ≫
            ((L0.obj x).iso.inv ≫ ((L0.obj x).iso.hom ≫ (L.obj x).iso.inv)) :=
          Category.assoc _ _ _
      _ = (L.obj x).iso.hom ≫
            (((L0.obj x).iso.inv ≫ (L0.obj x).iso.hom) ≫ (L.obj x).iso.inv) :=
          congrArg ((L.obj x).iso.hom ≫ ·) (Category.assoc _ _ _).symm
      _ = (L.obj x).iso.hom ≫ (𝟙 _ ≫ (L.obj x).iso.inv) :=
          congrArg (fun t => (L.obj x).iso.hom ≫ (t ≫ (L.obj x).iso.inv))
            (L0.obj x).iso.inv_hom_id
      _ = (L.obj x).iso.hom ≫ (L.obj x).iso.inv :=
          congrArg ((L.obj x).iso.hom ≫ ·) (Category.id_comp _)
      _ = 𝟙 _ := (L.obj x).iso.hom_inv_id
  have hαinv_hom : ∀ x, αinv x ≫ αhom x = 𝟙 _ := by
    intro x
    apply (right.app ⟨b⟩).toFunctor.map_injective
    rw [CategoryTheory.Functor.map_comp, hfαinv, hfαhom, CategoryTheory.Functor.map_id]
    calc ((L0.obj x).iso.hom ≫ (L.obj x).iso.inv) ≫
          ((L.obj x).iso.hom ≫ (L0.obj x).iso.inv)
        = (L0.obj x).iso.hom ≫
            ((L.obj x).iso.inv ≫ ((L.obj x).iso.hom ≫ (L0.obj x).iso.inv)) :=
          Category.assoc _ _ _
      _ = (L0.obj x).iso.hom ≫
            (((L.obj x).iso.inv ≫ (L.obj x).iso.hom) ≫ (L0.obj x).iso.inv) :=
          congrArg ((L0.obj x).iso.hom ≫ ·) (Category.assoc _ _ _).symm
      _ = (L0.obj x).iso.hom ≫ (𝟙 _ ≫ (L0.obj x).iso.inv) :=
          congrArg (fun t => (L0.obj x).iso.hom ≫ (t ≫ (L0.obj x).iso.inv))
            (L.obj x).iso.inv_hom_id
      _ = (L0.obj x).iso.hom ≫ (L0.obj x).iso.inv :=
          congrArg ((L0.obj x).iso.hom ≫ ·) (Category.id_comp _)
      _ = 𝟙 _ := (L0.obj x).iso.hom_inv_id
  have hnα : ∀ {x y : A.toSchPseudofunctor.obj ⟨b⟩} (φ : x ⟶ y),
      αhom x ≫ (top.app ⟨b⟩).toFunctor.map φ =
        (top.app ⟨b⟩).toFunctor.map φ ≫ αhom y := by
    intro x y φ
    apply (right.app ⟨b⟩).toFunctor.map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hfαhom, hfαhom]
    have e1 : (right.app ⟨b⟩).toFunctor.map ((top.app ⟨b⟩).toFunctor.map φ) ≫
          (L.obj y).iso.hom =
        (L.obj x).iso.hom ≫
          (bottom.app ⟨b⟩).toFunctor.map ((left.app ⟨b⟩).toFunctor.map φ) :=
      (L.map φ).w
    have e0 : (right.app ⟨b⟩).toFunctor.map ((top.app ⟨b⟩).toFunctor.map φ) ≫
          (L0.obj y).iso.hom =
        (L0.obj x).iso.hom ≫
          (bottom.app ⟨b⟩).toFunctor.map ((left.app ⟨b⟩).toFunctor.map φ) :=
      (L0.map φ).w
    have : IsIso ((L0.obj y).iso.hom) :=
      ⟨(L0.obj y).iso.inv, (L0.obj y).iso.hom_inv_id, (L0.obj y).iso.inv_hom_id⟩
    have key : (L0.obj x).iso.inv ≫
          (right.app ⟨b⟩).toFunctor.map ((top.app ⟨b⟩).toFunctor.map φ) =
        (bottom.app ⟨b⟩).toFunctor.map ((left.app ⟨b⟩).toFunctor.map φ) ≫
          (L0.obj y).iso.inv := by
      apply (cancel_mono ((L0.obj y).iso.hom)).mp
      have s1 : (L0.obj x).iso.inv ≫
            ((L0.obj x).iso.hom ≫
              (bottom.app ⟨b⟩).toFunctor.map ((left.app ⟨b⟩).toFunctor.map φ)) =
          (bottom.app ⟨b⟩).toFunctor.map ((left.app ⟨b⟩).toFunctor.map φ) :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (bottom.app ⟨b⟩).toFunctor.map ((left.app ⟨b⟩).toFunctor.map φ))
            (L0.obj x).iso.inv_hom_id).trans (Category.id_comp _))
      have s2 : (bottom.app ⟨b⟩).toFunctor.map ((left.app ⟨b⟩).toFunctor.map φ) =
          ((bottom.app ⟨b⟩).toFunctor.map ((left.app ⟨b⟩).toFunctor.map φ) ≫
            (L0.obj y).iso.inv) ≫ (L0.obj y).iso.hom :=
        ((Category.assoc _ _ _).trans
          ((congrArg ((bottom.app ⟨b⟩).toFunctor.map ((left.app ⟨b⟩).toFunctor.map φ) ≫ ·)
            (L0.obj y).iso.inv_hom_id).trans (Category.comp_id _))).symm
      exact (Category.assoc _ _ _).trans
        ((congrArg ((L0.obj x).iso.inv ≫ ·) e0).trans (s1.trans s2))
    exact (Category.assoc _ _ _).trans ((congrArg ((L.obj x).iso.hom ≫ ·) key).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (L0.obj y).iso.inv) e1.symm).trans
        (Category.assoc _ _ _))))
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro x y φ ψ h
    have h1 := congrArg Limits.CategoricalPullback.Hom.fst h
    have h2 := congrArg Limits.CategoricalPullback.Hom.snd h
    apply L0.map_injective
    apply Limits.CategoricalPullback.hom_ext
    · exact h1
    · exact h2
  · intro x y m
    have hm : (right.app ⟨b⟩).toFunctor.map m.fst ≫ (L.obj y).iso.hom =
        (L.obj x).iso.hom ≫ (bottom.app ⟨b⟩).toFunctor.map m.snd := m.w
    let m0 : L0.obj x ⟶ L0.obj y :=
      ⟨αinv x ≫ m.fst ≫ αhom y, m.snd, by
        have step2 : ((L.obj y).iso.hom ≫ (L0.obj y).iso.inv) ≫ (L0.obj y).iso.hom =
            (L.obj y).iso.hom :=
          (Category.assoc _ _ _).trans
            ((congrArg ((L.obj y).iso.hom ≫ ·) (L0.obj y).iso.inv_hom_id).trans
              (Category.comp_id _))
        have step1 : (right.app ⟨b⟩).toFunctor.map (αinv x ≫ m.fst ≫ αhom y) ≫
              (L0.obj y).iso.hom =
            ((((L0.obj x).iso.hom ≫ (L.obj x).iso.inv) ≫
                (right.app ⟨b⟩).toFunctor.map m.fst) ≫
              ((L.obj y).iso.hom ≫ (L0.obj y).iso.inv)) ≫ (L0.obj y).iso.hom :=
          (congrArg (· ≫ (L0.obj y).iso.hom)
            ((CategoryTheory.Functor.map_comp _ _ _).trans
              ((congrArg ((right.app ⟨b⟩).toFunctor.map (αinv x) ≫ ·)
                (CategoryTheory.Functor.map_comp _ _ _)).trans
                ((congrArg ((right.app ⟨b⟩).toFunctor.map (αinv x) ≫ ·)
                      (congrArg ((right.app ⟨b⟩).toFunctor.map m.fst ≫ ·) (hfαhom y))).trans
                  (congrArg (· ≫ ((right.app ⟨b⟩).toFunctor.map m.fst ≫
                      ((L.obj y).iso.hom ≫ (L0.obj y).iso.inv))) (hfαinv x)))))).trans
            (congrArg (· ≫ (L0.obj y).iso.hom) (Category.assoc _ _ _).symm)
        exact step1.trans ((Category.assoc _ _ _).trans
          ((congrArg ((((L0.obj x).iso.hom ≫ (L.obj x).iso.inv) ≫
                (right.app ⟨b⟩).toFunctor.map m.fst) ≫ ·) step2).trans
            ((Category.assoc _ _ _).trans ((congrArg (((L0.obj x).iso.hom ≫
                  (L.obj x).iso.inv) ≫ ·) hm).trans ((Category.assoc _ _ _).trans
              ((congrArg ((L0.obj x).iso.hom ≫ ·) (Category.assoc _ _ _).symm).trans
                (congrArg ((L0.obj x).iso.hom ≫ ·)
                  ((congrArg (· ≫ (bottom.app ⟨b⟩).toFunctor.map m.snd)
                    (L.obj x).iso.inv_hom_id).trans (Category.id_comp _)))))))))⟩
    obtain ⟨φ', hφ'⟩ := L0.map_surjective m0
    have hf1 : (top.app ⟨b⟩).toFunctor.map φ' = m.fst := by
      have h1 : (top.app ⟨b⟩).toFunctor.map φ' = αinv x ≫ m.fst ≫ αhom y :=
        congrArg Limits.CategoricalPullback.Hom.fst hφ'
      have hnat := hnα φ'
      have : IsIso (αhom y) := ⟨αinv y, hαhom_inv y, hαinv_hom y⟩
      apply (cancel_mono (αhom y)).mp
      exact hnat.symm.trans ((congrArg (αhom x ≫ ·) h1).trans
        ((Category.assoc (αhom x) (αinv x) (m.fst ≫ αhom y)).symm.trans
          ((congrArg (· ≫ (m.fst ≫ αhom y)) (hαhom_inv x)).trans (Category.id_comp _))))
    have hf2 : (left.app ⟨b⟩).toFunctor.map φ' = m.snd :=
      congrArg Limits.CategoricalPullback.Hom.snd hφ'
    refine ⟨φ', ?_⟩
    apply Limits.CategoricalPullback.hom_ext
    · exact hf1
    · exact hf2
  · intro z
    let x := L0.objPreimage z
    let κ := L0.objObjPreimageIso z
    have κhw : (right.app ⟨b⟩).toFunctor.map κ.hom.fst ≫ z.iso.hom =
        (L0.obj x).iso.hom ≫ (bottom.app ⟨b⟩).toFunctor.map κ.hom.snd := κ.hom.w
    have hfκ : κ.hom.fst ≫ κ.inv.fst = 𝟙 _ :=
      congrArg Limits.CategoricalPullback.Hom.fst κ.hom_inv_id
    have hfκi : κ.inv.fst ≫ κ.hom.fst = 𝟙 _ :=
      congrArg Limits.CategoricalPullback.Hom.fst κ.inv_hom_id
    have hsκ : κ.hom.snd ≫ κ.inv.snd = 𝟙 _ :=
      congrArg Limits.CategoricalPullback.Hom.snd κ.hom_inv_id
    have hsκi : κ.inv.snd ≫ κ.hom.snd = 𝟙 _ :=
      congrArg Limits.CategoricalPullback.Hom.snd κ.inv_hom_id
    let κ1 : (top.app ⟨b⟩).toFunctor.obj x ≅ z.fst :=
      ⟨αhom x ≫ κ.hom.fst, κ.inv.fst ≫ αinv x, by
        calc (αhom x ≫ κ.hom.fst) ≫ (κ.inv.fst ≫ αinv x)
            = αhom x ≫ (κ.hom.fst ≫ (κ.inv.fst ≫ αinv x)) := Category.assoc _ _ _
          _ = αhom x ≫ ((κ.hom.fst ≫ κ.inv.fst) ≫ αinv x) :=
              congrArg (αhom x ≫ ·) (Category.assoc _ _ _).symm
          _ = αhom x ≫ αinv x :=
              congrArg (αhom x ≫ ·) ((congrArg (· ≫ αinv x) hfκ).trans (Category.id_comp _))
          _ = 𝟙 _ := hαhom_inv x, by
        calc (κ.inv.fst ≫ αinv x) ≫ (αhom x ≫ κ.hom.fst)
            = κ.inv.fst ≫ (αinv x ≫ (αhom x ≫ κ.hom.fst)) := Category.assoc _ _ _
          _ = κ.inv.fst ≫ ((αinv x ≫ αhom x) ≫ κ.hom.fst) :=
              congrArg (κ.inv.fst ≫ ·) (Category.assoc _ _ _).symm
          _ = κ.inv.fst ≫ κ.hom.fst :=
              congrArg (κ.inv.fst ≫ ·) ((congrArg (· ≫ κ.hom.fst) (hαinv_hom x)).trans
                (Category.id_comp _))
          _ = 𝟙 _ := hfκi⟩
    let κ2 : (left.app ⟨b⟩).toFunctor.obj x ≅ z.snd :=
      ⟨κ.hom.snd, κ.inv.snd, hsκ, hsκi⟩
    refine ⟨x, ⟨Limits.CategoricalPullback.mkIso κ1 κ2 ?_⟩⟩
    exact (((congrArg (· ≫ z.iso.hom) (CategoryTheory.Functor.map_comp _ _ _)).trans
        (Category.assoc _ _ _) :
        ((right.app ⟨b⟩).toFunctor.map (αhom x ≫ κ.hom.fst) ≫ z.iso.hom) =
          (right.app ⟨b⟩).toFunctor.map (αhom x) ≫
            ((right.app ⟨b⟩).toFunctor.map κ.hom.fst ≫ z.iso.hom)).trans
      ((congrArg ((right.app ⟨b⟩).toFunctor.map (αhom x) ≫ ·) κhw).trans
        ((congrArg (· ≫ ((L0.obj x).iso.hom ≫
              (bottom.app ⟨b⟩).toFunctor.map κ.hom.snd)) (hfαhom x)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (bottom.app ⟨b⟩).toFunctor.map κ.hom.snd)
                (Category.assoc _ _ _)).trans
              ((congrArg (fun t => ((L.obj x).iso.hom ≫ t) ≫
                    (bottom.app ⟨b⟩).toFunctor.map κ.hom.snd) (L0.obj x).iso.inv_hom_id).trans
                (congrArg (· ≫ (bottom.app ⟨b⟩).toFunctor.map κ.hom.snd)
                  (Category.comp_id _))))))))

end HodgeAtoms.Stack

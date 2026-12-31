module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.prestable_extra_mark_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.projectionOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.family_hom_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A familywise contraction respecting isomorphisms and base change lifts to the
universal-curve fibre products over the given marked family. The comparison of the
two projections has identity components. -/
theorem forgettingProjectionContraction
    (S : Scheme.{0}) (n : ℕ)
    (i : (universalPrestableCurve.{0} n).over S ⟶ prestableCurveStack (n + 1) S) :
    let C := (universalPrestableCurve.{0} n).over S
    let oldFamily (T : Over S) (x : C.obj ⟨op T⟩) :=
      MarkedCurveSections.familyOf x.obj
    let newFamily (T : Over S) (x : C.obj ⟨op T⟩) :=
      MarkedCurveSections.familyOf ((i.app ⟨op T⟩).toFunctor.obj x)
    ∀ r : ∀ (T : Over S) (x : C.obj ⟨op T⟩),
        (newFamily T x).space ⟶ (oldFamily T x).space,
      (∀ (T : Over S) (x y : C.obj ⟨op T⟩) (a : x ⟶ y),
        MarkedCurveSections.familyHom ((i.app ⟨op T⟩).toFunctor.map a) ≫ r T y =
          r T x ≫ MarkedCurveSections.familyHom a.hom) →
      (∀ (T U : Over S) (f : U ⟶ T) (x : C.obj ⟨op T⟩),
        let z := (C.map f.op.toLoc).toFunctor.obj x
        let a := (i.naturality f.op.toLoc).inv.toNatTrans.app x
        (MarkedCurveSections.familyHom a).left.hom ≫ (r U z).left.hom ≫
            pullback.fst (oldFamily T x).space.hom.hom (yoneda.map f.left) =
          pullback.fst (newFamily T x).space.hom.hom (yoneda.map f.left) ≫
            (r T x).left.hom) →
    let C' := (universalPrestableCurve.{0} (n + 1)).over S
    let π := (universalPrestableCurve.{0} n).projectionOver S
    let π' := (universalPrestableCurve.{0} (n + 1)).projectionOver S
    ∃ (rho0 : TauCeti.Stack.twoFiberProduct.{1, 0} π' i ⟶
        TauCeti.Stack.twoFiberProduct.{1, 0} π π),
      ∃ (proj : rho0 ≫ TauCeti.Stack.twoFiberProduct.fst π π ≅
        TauCeti.Stack.twoFiberProduct.snd π' i),
      (∀ (T : Over S) (x' : C'.obj ⟨op T⟩) (y : C.obj ⟨op T⟩)
        (e : (π'.app ⟨op T⟩).toFunctor.obj x' ≅ (i.app ⟨op T⟩).toFunctor.obj y),
        let T₀ : Scheme.{0} :=
          unop ((Over.forget S).op.toPseudofunctor.obj
            (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)).as
        let A := (rho0.app ⟨op T⟩).toFunctor.obj (⟨x', y, e⟩ : _)
        A.fst = y ∧ A.snd.obj = y.obj ∧
          HEq A.iso (Iso.refl y.obj) ∧
          HEq ((proj.hom.as.app ⟨op T⟩).toNatTrans.app (⟨x', y, e⟩ : _)) (𝟙 y) ∧
          HEq A.snd.val.section_
            (((MarkedCurveSections.sections (n + 1) T₀).map e.hom x'.val).section_ ≫
              (r T y).left)) := by
  classical
  dsimp only
  intro r hr1 hr2
  let C : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1} :=
    (universalPrestableCurve.{0} n).over S
  let C' : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1} :=
    (universalPrestableCurve.{0} (n + 1)).over S
  let B : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1} :=
    prestableCurveStack n S
  let B' : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1} :=
    prestableCurveStack (n + 1) S
  let π : C ⟶ B := (universalPrestableCurve.{0} n).projectionOver S
  let π' : C' ⟶ B' := (universalPrestableCurve.{0} (n + 1)).projectionOver S
  have pullback_section_restrict :
      ∀ {W W' : Scheme.{0}} (ψ : W' ⟶ W) {m : ℕ}
        {X Y : MarkedCurveSections.Family m W} (e : X ⟶ Y)
        (sX : SplitEpi (MarkedCurveSections.familyOf X).space.hom),
        let sY : SplitEpi (MarkedCurveSections.familyOf Y).space.hom :=
          (MarkedCurveSections.sections m W).map e sX
        let xh : SplitEpi (MarkedCurveSections.familyOf X).space.hom.hom :=
          ⟨sX.section_.hom, congrArg (·.hom) sX.id⟩
        let yh : SplitEpi (MarkedCurveSections.familyOf Y).space.hom.hom :=
          ⟨sY.section_.hom, congrArg (·.hom) sY.id⟩
        (xh.pullback (yoneda.map ψ)).section_ ≫
            (MarkedCurveSections.familyHom
              (((markedCurveStack.{0} m).map ψ.op.toLoc).toFunctor.map e)).left.hom =
          (yh.pullback (yoneda.map ψ)).section_ := by
    intro W W' ψ m X Y e sX sY xh yh
    let t := (xh.pullback (yoneda.map ψ)).section_ ≫
      (MarkedCurveSections.familyHom
        (((markedCurveStack.{0} m).map ψ.op.toLoc).toFunctor.map e)).left.hom
    refine SplitEpi.eq_pullback_section yh (yoneda.map ψ) t ?_ ?_
    · -- first projection
      have hrest := familyHom_restrict_fst.{0} m ψ e
      have hpb := SplitEpi.pullback_section_fst xh (yoneda.map ψ)
      have hydef : sX.section_.hom ≫ (MarkedCurveSections.familyHom e).left.hom =
          sY.section_.hom := by
        rfl
      calc t ≫ Limits.pullback.fst (MarkedCurveSections.familyOf Y).space.hom.hom
              (yoneda.map ψ)
          = (xh.pullback (yoneda.map ψ)).section_ ≫
              ((MarkedCurveSections.familyHom
                (((markedCurveStack.{0} m).map ψ.op.toLoc).toFunctor.map e)).left.hom ≫
                Limits.pullback.fst (MarkedCurveSections.familyOf Y).space.hom.hom
                  (yoneda.map ψ)) := Category.assoc _ _ _
        _ = (xh.pullback (yoneda.map ψ)).section_ ≫
              (Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom
                (yoneda.map ψ) ≫ (MarkedCurveSections.familyHom e).left.hom) := by
              rw [hrest]
        _ = ((xh.pullback (yoneda.map ψ)).section_ ≫
              Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom
                (yoneda.map ψ)) ≫ (MarkedCurveSections.familyHom e).left.hom :=
              (Category.assoc _ _ _).symm
        _ = (yoneda.map ψ ≫ xh.section_) ≫ (MarkedCurveSections.familyHom e).left.hom := by
              rw [hpb]
        _ = yoneda.map ψ ≫ sY.section_.hom := by
              rw [Category.assoc]
              exact congrArg (yoneda.map ψ ≫ ·) hydef
    · -- second projection
      have hyhom : (MarkedCurveSections.familyHom e).left.hom ≫
          (MarkedCurveSections.familyOf Y).space.hom.hom =
          (MarkedCurveSections.familyOf X).space.hom.hom :=
        congrArg (·.hom) (Over.w (MarkedCurveSections.familyHom e))
      have hresthom : (MarkedCurveSections.familyHom
            (((markedCurveStack.{0} m).map ψ.op.toLoc).toFunctor.map e)).left.hom ≫
          (MarkedCurveSections.familyOf
            (((markedCurveStack.{0} m).map ψ.op.toLoc).toFunctor.obj Y)).space.hom.hom =
          (MarkedCurveSections.familyOf
            (((markedCurveStack.{0} m).map ψ.op.toLoc).toFunctor.obj X)).space.hom.hom := by
        have h := congrArg (fun u => u.hom)
          (Over.w (MarkedCurveSections.familyHom
            (((markedCurveStack.{0} m).map ψ.op.toLoc).toFunctor.map e)))
        simpa only [CategoryTheory.ObjectProperty.FullSubcategory.comp_hom] using h
      calc t ≫ Limits.pullback.snd (MarkedCurveSections.familyOf Y).space.hom.hom
              (yoneda.map ψ)
          = (xh.pullback (yoneda.map ψ)).section_ ≫
              ((MarkedCurveSections.familyHom
                (((markedCurveStack.{0} m).map ψ.op.toLoc).toFunctor.map e)).left.hom ≫
                (MarkedCurveSections.familyOf
                  (((markedCurveStack.{0} m).map ψ.op.toLoc).toFunctor.obj Y)).space.hom.hom) := by
              simp only [t, Category.assoc]
              rfl
        _ = (xh.pullback (yoneda.map ψ)).section_ ≫
              (MarkedCurveSections.familyOf
                (((markedCurveStack.{0} m).map ψ.op.toLoc).toFunctor.obj X)).space.hom.hom := by
              rw [hresthom]
        _ = 𝟙 (yoneda.obj W') := (xh.pullback (yoneda.map ψ)).id
  let K : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1} :=
    TauCeti.Stack.twoFiberProduct.{1, 0} π' i
  let L : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1} :=
    TauCeti.Stack.twoFiberProduct.{1, 0} π π
  let contractedSplit : ∀ (T : Over S) (x' : C'.obj ⟨op T⟩) (y : C.obj ⟨op T⟩)
      (e : (π'.app ⟨op T⟩).toFunctor.obj x' ≅ (i.app ⟨op T⟩).toFunctor.obj y),
      SplitEpi (MarkedCurveSections.familyOf y.obj).space.hom :=
    fun T x' y e =>
      { section_ :=
          ((MarkedCurveSections.sections (n + 1) T.left).map e.hom x'.val).section_ ≫
            (r T y).left
        id := by
          rw [Category.assoc]
          rw [show (r T y).left ≫ (MarkedCurveSections.familyOf y.obj).space.hom =
              (MarkedCurveSections.familyOf ((i.app ⟨op T⟩).toFunctor.obj y)).space.hom from
              Over.w (r T y)]
          exact ((MarkedCurveSections.sections (n + 1) T.left).map e.hom x'.val).id }
  let contractedObj : ∀ (T : Over S) (x' : C'.obj ⟨op T⟩) (y : C.obj ⟨op T⟩)
      (e : (π'.app ⟨op T⟩).toFunctor.obj x' ≅ (i.app ⟨op T⟩).toFunctor.obj y),
      C.obj ⟨op T⟩ :=
    fun T x' y e =>
      Functor.elementsMk (MarkedCurveSections.sections n T.left) y.obj
        (contractedSplit T x' y e)
  let contractedHom : ∀ (T : Over S)
      {x'₁ x'₂ : C'.obj ⟨op T⟩} {y₁ y₂ : C.obj ⟨op T⟩}
      {e₁ : (π'.app ⟨op T⟩).toFunctor.obj x'₁ ≅ (i.app ⟨op T⟩).toFunctor.obj y₁}
      {e₂ : (π'.app ⟨op T⟩).toFunctor.obj x'₂ ≅ (i.app ⟨op T⟩).toFunctor.obj y₂}
      (f₁ : x'₁ ⟶ x'₂) (g : y₁ ⟶ y₂),
      ((π'.app ⟨op T⟩).toFunctor.map f₁ ≫ e₂.hom =
        e₁.hom ≫ (i.app ⟨op T⟩).toFunctor.map g) →
      ((contractedObj T x'₁ y₁ e₁) ⟶ (contractedObj T x'₂ y₂ e₂)) :=
    fun T x'₁ x'₂ y₁ y₂ e₁ e₂ f₁ g w => by
      refine ⟨g.hom, ?_⟩
      apply SplitEpi.ext
      let trans₁ := (MarkedCurveSections.sections (n + 1) T.left).map e₁.hom x'₁.val
      let trans₂ := (MarkedCurveSections.sections (n + 1) T.left).map e₂.hom x'₂.val
      have hsec : trans₂.section_ =
          trans₁.section_ ≫ (MarkedCurveSections.familyHom
            ((i.app ⟨op T⟩).toFunctor.map g)).left := by
        have hw := congrArg
          (fun m => (MarkedCurveSections.sections (n + 1) T.left).map m x'₁.val) w
        have hL : (MarkedCurveSections.sections (n + 1) T.left).map
              ((π'.app ⟨op T⟩).toFunctor.map f₁ ≫ e₂.hom) x'₁.val = trans₂ := by
          rw [Functor.map_comp]
          have hf1 : (MarkedCurveSections.sections (n + 1) T.left).map
              ((π'.app ⟨op T⟩).toFunctor.map f₁) x'₁.val = x'₂.val := f₁.map_val
          change (MarkedCurveSections.sections (n + 1) T.left).map e₂.hom
            ((MarkedCurveSections.sections (n + 1) T.left).map
              ((π'.app ⟨op T⟩).toFunctor.map f₁) x'₁.val) = trans₂
          rw [hf1]
        have hR : (MarkedCurveSections.sections (n + 1) T.left).map
              (e₁.hom ≫ (i.app ⟨op T⟩).toFunctor.map g) x'₁.val =
            (MarkedCurveSections.sections (n + 1) T.left).map
              ((i.app ⟨op T⟩).toFunctor.map g) trans₁ := by
          rw [Functor.map_comp]
          rfl
        have h := congrArg SplitEpi.section_ hw
        have hsec0 : trans₂.section_ =
            (((MarkedCurveSections.sections (n + 1) T.left).map
              ((i.app ⟨op T⟩).toFunctor.map g) trans₁).section_) :=
          (congrArg SplitEpi.section_ hL).symm.trans
            (h.trans (congrArg SplitEpi.section_ hR))
        exact hsec0
      have hnat : (r T y₁).left ≫
            (MarkedCurveSections.familyHom g.hom).left =
          (MarkedCurveSections.familyHom
            ((i.app ⟨op T⟩).toFunctor.map g)).left ≫ (r T y₂).left := by
        have h := congrArg (fun m : (MarkedCurveSections.familyOf
            ((i.app ⟨op T⟩).toFunctor.obj y₁)).space ⟶
            (MarkedCurveSections.familyOf y₂.obj).space => m.left)
          (hr1 T y₁ y₂ g)
        exact h.symm
      change ((trans₁.section_ ≫ (r T y₁).left) ≫
        (MarkedCurveSections.familyHom g.hom).left) =
          trans₂.section_ ≫ (r T y₂).left
      rw [Category.assoc, hnat, ← Category.assoc, ← hsec]
  let rhoApp : ∀ (T : LocallyDiscrete (Over S)ᵒᵖ), K.obj T ⟶ L.obj T :=
    fun T => by
      rcases T with ⟨T⟩
      rcases T with ⟨T⟩
      let F : K.obj ⟨op T⟩ ⥤ L.obj ⟨op T⟩ :=
        { obj := fun A =>
            ⟨A.snd, contractedObj T A.fst A.snd A.iso, Iso.refl _⟩
          map := fun f => by
            refine ⟨f.snd, contractedHom T f.fst f.snd f.w, ?_⟩
            simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
            rfl
          map_id := fun A => by
            apply CategoricalPullback.hom_ext
            · rfl
            · apply Functor.Elements.hom_ext
              rfl
          map_comp := fun f g => by
            apply CategoricalPullback.hom_ext
            · rfl
            · apply Functor.Elements.hom_ext
              rfl }
      exact F.toCatHom
  let rhoComp : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b) (A : K.obj a),
      { e : ((rhoApp b).toFunctor.obj ((K.map f).toFunctor.obj A) ≅
              (L.map f).toFunctor.obj ((rhoApp a).toFunctor.obj A)) //
        ((e.hom).fst = 𝟙 _ ∧ ((e.hom).snd).hom = 𝟙 _) } := by
        intro a b f A
        rcases a with ⟨⟨T⟩⟩
        rcases b with ⟨⟨U⟩⟩
        let A_b : K.obj ⟨op U⟩ := (K.map f).toFunctor.obj A
        let zsrc : L.obj ⟨op U⟩ := (rhoApp ⟨op U⟩).toFunctor.obj A_b
        let ztgt : L.obj ⟨op U⟩ :=
          (L.map f).toFunctor.obj ((rhoApp ⟨op T⟩).toFunctor.obj A)
        refine ⟨CategoricalPullback.mkIso (Iso.refl zsrc.fst)
          (Functor.Elements.isoMk (Iso.refl zsrc.snd.obj) ?_) ?_, ?_⟩
        · dsimp only [zsrc, ztgt, A_b]
          simp only [Iso.refl_hom]
          let sec := MarkedCurveSections.sections n
            (unop ((Over.forget S).op.toPseudofunctor.obj
              (⟨op U⟩ : LocallyDiscrete (Over S)ᵒᵖ)).as)
          have hmid : sec.map (𝟙 ((rhoApp ⟨op U⟩).toFunctor.obj
              ((K.map f).toFunctor.obj A)).snd.obj) =
              𝟙 (sec.obj ((rhoApp ⟨op U⟩).toFunctor.obj
                ((K.map f).toFunctor.obj A)).snd.obj) :=
            sec.map_id _
          rw [hmid]
          change ((rhoApp ⟨op U⟩).toFunctor.obj ((K.map f).toFunctor.obj A)).snd.val =
            ((L.map f).toFunctor.obj ((rhoApp ⟨op T⟩).toFunctor.obj A)).snd.val
          let h : U ⟶ T := f.as.unop
          let ψ : U.left ⟶ T.left := h.left
          let A_b : CategoricalPullback (π'.app ⟨op U⟩).toFunctor (i.app ⟨op U⟩).toFunctor :=
            (K.map f).toFunctor.obj A
          let x'_b : C'.obj ⟨op U⟩ := (C'.map f).toFunctor.obj A.fst
          let y_b : C.obj ⟨op U⟩ := (C.map f).toFunctor.obj A.snd
          let z_a : C.obj ⟨op T⟩ := contractedObj T A.fst A.snd A.iso
          apply SplitEpi.ext
          apply CategoryTheory.ObjectProperty.hom_ext
          change (contractedSplit U x'_b y_b A_b.iso).section_.hom =
            ((C.map f).toFunctor.obj z_a).val.section_.hom
          let trans_a := (MarkedCurveSections.sections (n + 1) T.left).map A.iso.hom A.fst.val
          let htrans_a : SplitEpi (MarkedCurveSections.familyOf
              ((i.app ⟨op T⟩).toFunctor.obj A.snd)).space.hom.hom :=
            ⟨trans_a.section_.hom, congrArg (·.hom) trans_a.id⟩
          let hsplit : SplitEpi (MarkedCurveSections.familyOf A.snd.obj).space.hom.hom :=
            ⟨z_a.val.section_.hom, congrArg (·.hom) z_a.val.id⟩
          have hR : ((C.map f).toFunctor.obj z_a).val.section_.hom =
              (hsplit.pullback (yoneda.map ψ)).section_ := rfl
          let a_iso := (i.naturality h.op.toLoc).inv.toNatTrans.app A.snd
          let trans_b := (MarkedCurveSections.sections (n + 1) U.left).map
            A_b.iso.hom A_b.fst.val
          have htrans_b : trans_b.section_.hom =
              (htrans_a.pullback (yoneda.map ψ)).section_ ≫
                (MarkedCurveSections.familyHom a_iso).left.hom := by
            let e1 := ((Cat.Hom.toNatIso (π'.naturality f)).app A.fst).hom
            let e2 := (B'.map f).toFunctor.map A.iso.hom
            have he_b : A_b.iso.hom = e1 ≫ e2 ≫ a_iso := by
              dsimp only [A_b, K, e1, e2, a_iso]
              rw [TauCeti.Stack.twoFiberProduct.map_obj_iso',
                TauCeti.Stack.twoFiberProduct.mapIso_hom]
              rfl
            have hsec : trans_b.section_.hom =
                A_b.fst.val.section_.hom ≫
                  (MarkedCurveSections.familyHom e1).left.hom ≫
                  (MarkedCurveSections.familyHom e2).left.hom ≫
                  (MarkedCurveSections.familyHom a_iso).left.hom := by
              change A_b.fst.val.section_.hom ≫
                (MarkedCurveSections.familyHom A_b.iso.hom).left.hom = _
              rw [he_b, familyHom_comp_left_hom, familyHom_comp_left_hom]
            have he1 : e1 = 𝟙 A_b.fst.obj := rfl
            have he1fam : (MarkedCurveSections.familyHom e1).left.hom =
                𝟙 (MarkedCurveSections.familyOf A_b.fst.obj).space.left.obj := by
              rw [he1]
              have h := ((ShrinkHoms.inverse ((markedCurveFamilies.{0} (n + 1)).obj
                ⟨op U.left⟩)).map_id A_b.fst.obj)
              exact congrArg (fun φ => φ.hom.iso.hom.1.left.hom) h
            let xh0 : SplitEpi (MarkedCurveSections.familyOf A.fst.obj).space.hom.hom :=
              ⟨A.fst.val.section_.hom, congrArg (·.hom) A.fst.val.id⟩
            have hxbs : A_b.fst.val.section_.hom =
                (xh0.pullback (yoneda.map h.left)).section_ := rfl
            have hpb := pullback_section_restrict (m := n + 1) ψ A.iso.hom A.fst.val
            have he2 : e2 = (((markedCurveStack.{0} (n + 1)).map ψ.op.toLoc).toFunctor.map
                A.iso.hom) := rfl
            have hfam_e2 : (MarkedCurveSections.familyHom e2).left.hom =
                (MarkedCurveSections.familyHom
                  (((markedCurveStack.{0} (n + 1)).map ψ.op.toLoc).toFunctor.map
                    A.iso.hom)).left.hom := by
              rw [he2]
              rfl
            simp only [he1fam, Category.id_comp] at hsec
            have hpb2 : A_b.fst.val.section_.hom ≫
                  (MarkedCurveSections.familyHom e2).left.hom =
                (htrans_a.pullback (yoneda.map ψ)).section_ := by
              rw [hxbs, hfam_e2]
              exact hpb
            have hstep := congrArg (fun φ => φ ≫
              (MarkedCurveSections.familyHom a_iso).left.hom) hpb2
            exact hsec.trans ((Category.assoc _ _ _).symm.trans hstep)
          have hfst : (contractedSplit U x'_b y_b A_b.iso).section_.hom ≫
                pullback.fst (MarkedCurveSections.familyOf A.snd.obj).space.hom.hom
                  (yoneda.map ψ) =
              yoneda.map ψ ≫ hsplit.section_ := by
            change (trans_b.section_.hom ≫ (r U A_b.snd).left.hom) ≫
                pullback.fst (MarkedCurveSections.familyOf A.snd.obj).space.hom.hom
                  (yoneda.map ψ) = _
            rw [Category.assoc, htrans_b, Category.assoc]
            have hr' : (Over.Hom.left (MarkedCurveSections.familyHom a_iso)).hom ≫
                  (Over.Hom.left (r U (((C).map h.op.toLoc).toFunctor.obj A.snd))).hom ≫
                  pullback.fst (MarkedCurveSections.familyOf A.snd.obj).space.hom.hom
                    (yoneda.map ψ) =
                pullback.fst (MarkedCurveSections.familyOf
                    ((i.app ⟨op T⟩).toFunctor.obj A.snd)).space.hom.hom
                  (yoneda.map ψ) ≫ (r T A.snd).left.hom := by
              have hrr := hr2 T U h A.snd
              dsimp only at hrr
              simpa only [ψ] using hrr
            change (htrans_a.pullback (yoneda.map ψ)).section_ ≫
              (Over.Hom.left (MarkedCurveSections.familyHom a_iso)).hom ≫
              (Over.Hom.left
                (r U (((C).map h.op.toLoc).toFunctor.obj A.snd))).hom ≫
              pullback.fst (MarkedCurveSections.familyOf A.snd.obj).space.hom.hom
                (yoneda.map ψ) =
              yoneda.map ψ ≫ hsplit.section_
            rw [hr']
            rw [← Category.assoc (htrans_a.pullback (yoneda.map ψ)).section_]
            rw [SplitEpi.pullback_section_fst htrans_a (yoneda.map ψ)]
            rw [Category.assoc]
            congr 1
          have hsnd : (contractedSplit U x'_b y_b A_b.iso).section_.hom ≫
                pullback.snd (MarkedCurveSections.familyOf A.snd.obj).space.hom.hom
                  (yoneda.map ψ) = 𝟙 (yoneda.obj U.left) := by
            have hspace : (MarkedCurveSections.familyOf y_b.obj).space.hom.hom =
                pullback.snd (MarkedCurveSections.familyOf A.snd.obj).space.hom.hom
                  (yoneda.map ψ) := rfl
            have h := congrArg (fun m => m.hom)
              (contractedSplit U x'_b y_b A_b.iso).id
            rw [CategoryTheory.ObjectProperty.FullSubcategory.comp_hom,
              CategoryTheory.ObjectProperty.FullSubcategory.id_hom] at h
            rw [hspace] at h
            exact h
          exact (SplitEpi.eq_pullback_section hsplit (yoneda.map ψ)
            (contractedSplit U x'_b y_b A_b.iso).section_.hom hfst hsnd).trans hR.symm
        · have hztgt :
              ((L.map f).toFunctor.obj
                ((rhoApp ⟨op T⟩).toFunctor.obj A)).iso.hom =
              𝟙 ((π.app ⟨op U⟩).toFunctor.obj
                ((rhoApp ⟨op U⟩).toFunctor.obj A_b).fst) := by
            change ((L.map f).toFunctor.obj
              ((rhoApp ⟨op T⟩).toFunctor.obj A)).iso.hom = _
            dsimp only [L]
            rw [TauCeti.Stack.twoFiberProduct.map_obj_iso']
            rw [TauCeti.Stack.twoFiberProduct.mapIso_hom]
            have h1 : (π.naturality f.as.toLoc).hom.toNatTrans.app
                  ((rhoApp ⟨op T⟩).toFunctor.obj A).fst =
                𝟙 ((C.map f).toFunctor.obj ((rhoApp ⟨op T⟩).toFunctor.obj A).fst).obj :=
              rfl
            have h2 : (B.map f.as.toLoc).toFunctor.map
                  ((rhoApp ⟨op T⟩).toFunctor.obj A).iso.hom =
                𝟙 ((C.map f).toFunctor.obj ((rhoApp ⟨op T⟩).toFunctor.obj A).snd).obj := by
              change (B.map f.as.toLoc).toFunctor.map
                  (𝟙 ((rhoApp ⟨op T⟩).toFunctor.obj A).fst.obj) = _
              exact (B.map f.as.toLoc).toFunctor.map_id _
            have h3 : (π.naturality f.as.toLoc).inv.toNatTrans.app
                  ((rhoApp ⟨op T⟩).toFunctor.obj A).snd =
                𝟙 ((C.map f).toFunctor.obj ((rhoApp ⟨op T⟩).toFunctor.obj A).snd).obj :=
              rfl
            rw [h1, h2, h3]
            let X0 := ((C.map f).toFunctor.obj
              ((rhoApp ⟨op T⟩).toFunctor.obj A).snd).obj
            change (𝟙 X0 ≫ 𝟙 X0 ≫ 𝟙 X0) = 𝟙 X0
            calc (𝟙 X0 ≫ 𝟙 X0 ≫ 𝟙 X0)
                = (𝟙 X0 ≫ 𝟙 X0) :=
                    Category.id_comp (X := X0) (Y := X0)
                      (f := (𝟙 X0 ≫ 𝟙 X0 : X0 ⟶ X0))
              _ = 𝟙 X0 :=
                    Category.comp_id (X := X0) (Y := X0)
                      (f := (𝟙 X0 : X0 ⟶ X0))
          dsimp only [zsrc, A_b]
          rw [hztgt]
          simp only [Iso.refl_hom]
          rfl
        · constructor
          · rfl
          · rfl
  let rhoNat : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      K.map f ≫ rhoApp b ≅ rhoApp a ≫ L.map f := by
        intro a b f
        refine Cat.Hom.isoMk (NatIso.ofComponents (fun A => (rhoComp f A).1) ?_)
        · intro A B g
          apply CategoricalPullback.hom_ext
          · apply Functor.Elements.hom_ext
            change ((((C.map f).toFunctor.map g.snd).hom)) ≫
                (𝟙 ((C.map f).toFunctor.obj B.snd).obj : _) =
              𝟙 ((C.map f).toFunctor.obj A.snd).obj ≫
                ((((C.map f).toFunctor.map g.snd).hom))
            exact (Category.comp_id _).trans (Category.id_comp _).symm
          · apply Functor.Elements.hom_ext
            change ((((C.map f).toFunctor.map g.snd).hom)) ≫
                (𝟙 ((C.map f).toFunctor.obj B.snd).obj : _) =
              𝟙 ((C.map f).toFunctor.obj A.snd).obj ≫
                ((((C.map f).toFunctor.map g.snd).hom))
            exact (Category.comp_id _).trans (Category.id_comp _).symm
  have rhoNat_fst : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b)
      (A : K.obj a),
      ((rhoNat f).hom.toNatTrans.app A).fst = 𝟙 _ := by
    intro a b f A
    exact (rhoComp f A).2.1
  have rhoNat_snd_hom : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b)
      (A : K.obj a),
      (((rhoNat f).hom.toNatTrans.app A).snd).hom = 𝟙 _ := by
    intro a b f A
    exact (rhoComp f A).2.2
  have rhoApp_facts : ∀ (T : LocallyDiscrete (Over S)ᵒᵖ),
      (∀ A : K.obj T, ((rhoApp T).toFunctor.obj A).fst = A.snd) ∧
      (∀ {A B : K.obj T} (f : A ⟶ B),
        ((rhoApp T).toFunctor.map f).fst = f.snd) ∧
      (∀ {A B : K.obj T} (f : A ⟶ B),
        (((rhoApp T).toFunctor.map f).snd).hom = (f.snd).hom) := by
    intro T
    rcases T with ⟨⟨T⟩⟩
    exact ⟨fun A => rfl, fun {A B} f => rfl, fun {A B} f => rfl⟩
  have rhoApp_obj_fst : ∀ (T : LocallyDiscrete (Over S)ᵒᵖ)
      (A : K.obj T),
      ((rhoApp T).toFunctor.obj A).fst = A.snd :=
    fun T A => (rhoApp_facts T).1 A
  have rhoApp_map_fst : ∀ (T : LocallyDiscrete (Over S)ᵒᵖ)
      {A B : K.obj T} (f : A ⟶ B),
      ((rhoApp T).toFunctor.map f).fst = f.snd :=
    fun T {A B} f => (rhoApp_facts T).2.1 (A := A) (B := B) f
  have rhoApp_map_snd_hom : ∀ (T : LocallyDiscrete (Over S)ᵒᵖ)
      {A B : K.obj T} (f : A ⟶ B),
      (((rhoApp T).toFunctor.map f).snd).hom = (f.snd).hom :=
    fun T {A B} f => (rhoApp_facts T).2.2 (A := A) (B := B) f
  have C_map_hom : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b)
      {X Y : C.obj a} (φ : X ⟶ Y),
      (((C.map f).toFunctor.map φ).hom) =
        (((markedCurveStack.{0} n).map f.as.unop.left.op.toLoc).toFunctor.map
          φ.hom) := by
    intro a b f X Y φ
    rfl
  have MCS_map_id : ∀ {X Y : LocallyDiscrete Scheme.{0}ᵒᵖ}
      (h : X ⟶ Y) (Z : (markedCurveStack.{0} n).obj X),
      (((markedCurveStack.{0} n).map h).toFunctor.map (𝟙 Z : Z ⟶ Z)) =
        𝟙 (((markedCurveStack.{0} n).map h).toFunctor.obj Z) := by
    intro X Y h Z
    exact CategoryTheory.Functor.map_id _ _
  have L_comp_fst : ∀ {a : LocallyDiscrete (Over S)ᵒᵖ}
      {X Y Z : L.obj a} (f : X ⟶ Y) (g : Y ⟶ Z),
      (f ≫ g).fst = f.fst ≫ g.fst := by
    intro a X Y Z f g
    exact CategoricalPullback.comp_fst f g
  have L_comp_snd : ∀ {a : LocallyDiscrete (Over S)ᵒᵖ}
      {X Y Z : L.obj a} (f : X ⟶ Y) (g : Y ⟶ Z),
      (f ≫ g).snd = f.snd ≫ g.snd := by
    intro a X Y Z f g
    exact CategoricalPullback.comp_snd f g
  have C_obj_comp_hom : ∀ {a : LocallyDiscrete (Over S)ᵒᵖ}
      {X Y Z : C.obj a} (f : X ⟶ Y) (g : Y ⟶ Z),
      (f ≫ g).hom = f.hom ≫ g.hom := by
    intro a X Y Z f g
    exact Functor.Elements.comp_hom f g
  have C_obj_id_hom : ∀ {a : LocallyDiscrete (Over S)ᵒᵖ}
      (X : C.obj a), (𝟙 X : X ⟶ X).hom = 𝟙 X.obj := by
    intro a X
    exact Functor.Elements.id_hom X
  have Family_comp_id : ∀ {T : Scheme.{0}}
      {X Y : MarkedCurveSections.Family n T} (f : X ⟶ Y),
      f ≫ 𝟙 Y = f := by
    intro T X Y f
    exact Category.comp_id f
  have Family_id_comp : ∀ {T : Scheme.{0}}
      {X Y : MarkedCurveSections.Family n T} (f : X ⟶ Y),
      𝟙 X ≫ f = f := by
    intro T X Y f
    exact Category.id_comp f
  have K_mapId_fst : ∀ (a : LocallyDiscrete (Over S)ᵒᵖ) (x : K.obj a),
      (((K.mapId a).hom.toNatTrans.app x).fst) =
        (C'.mapId a).hom.toNatTrans.app x.fst := by
    intro a x
    have h := TauCeti.Stack.twoFiberProduct.mapId'_hom_app_fst
      (α := π') (β := i) (f := 𝟙 a) rfl x
    simpa only [K, Pseudofunctor.mapId'_eq_mapId] using h
  have K_mapId_snd : ∀ (a : LocallyDiscrete (Over S)ᵒᵖ) (x : K.obj a),
      (((K.mapId a).hom.toNatTrans.app x).snd) =
        (C.mapId a).hom.toNatTrans.app x.snd := by
    intro a x
    have h := TauCeti.Stack.twoFiberProduct.mapId'_hom_app_snd
      (α := π') (β := i) (f := 𝟙 a) rfl x
    simpa only [K, Pseudofunctor.mapId'_eq_mapId] using h
  have L_mapId_fst : ∀ (a : LocallyDiscrete (Over S)ᵒᵖ) (x : L.obj a),
      (((L.mapId a).hom.toNatTrans.app x).fst) =
        (C.mapId a).hom.toNatTrans.app x.fst := by
    intro a x
    have h := TauCeti.Stack.twoFiberProduct.mapId'_hom_app_fst
      (α := π) (β := π) (f := 𝟙 a) rfl x
    simpa only [L, Pseudofunctor.mapId'_eq_mapId] using h
  have L_mapId_snd : ∀ (a : LocallyDiscrete (Over S)ᵒᵖ) (x : L.obj a),
      (((L.mapId a).hom.toNatTrans.app x).snd) =
        (C.mapId a).hom.toNatTrans.app x.snd := by
    intro a x
    have h := TauCeti.Stack.twoFiberProduct.mapId'_hom_app_snd
      (α := π) (β := π) (f := 𝟙 a) rfl x
    simpa only [L, Pseudofunctor.mapId'_eq_mapId] using h
  have K_mapComp_fst : ∀ {a b c : LocallyDiscrete (Over S)ᵒᵖ}
      (f : a ⟶ b) (g : b ⟶ c) (x : K.obj a),
      (((K.mapComp f g).hom.toNatTrans.app x).fst) =
        (C'.mapComp f g).hom.toNatTrans.app x.fst := by
    intro a b c f g x
    have h := TauCeti.Stack.twoFiberProduct.mapComp'_hom_app_fst
      (α := π') (β := i) f g (f ≫ g) rfl x
    simpa only [K, Pseudofunctor.mapComp'_eq_mapComp] using h
  have K_mapComp_snd : ∀ {a b c : LocallyDiscrete (Over S)ᵒᵖ}
      (f : a ⟶ b) (g : b ⟶ c) (x : K.obj a),
      (((K.mapComp f g).hom.toNatTrans.app x).snd) =
        (C.mapComp f g).hom.toNatTrans.app x.snd := by
    intro a b c f g x
    have h := TauCeti.Stack.twoFiberProduct.mapComp'_hom_app_snd (α := π') (β := i)
      f g (f ≫ g) rfl x
    simpa only [K, Pseudofunctor.mapComp'_eq_mapComp] using h
  have L_mapComp_fst : ∀ {a b c : LocallyDiscrete (Over S)ᵒᵖ}
      (f : a ⟶ b) (g : b ⟶ c) (x : L.obj a),
      (((L.mapComp f g).hom.toNatTrans.app x).fst) =
        (C.mapComp f g).hom.toNatTrans.app x.fst := by
    intro a b c f g x
    have h := TauCeti.Stack.twoFiberProduct.mapComp'_hom_app_fst (α := π) (β := π)
      f g (f ≫ g) rfl x
    simpa only [L, Pseudofunctor.mapComp'_eq_mapComp] using h
  have L_mapComp_snd : ∀ {a b c : LocallyDiscrete (Over S)ᵒᵖ}
      (f : a ⟶ b) (g : b ⟶ c) (x : L.obj a),
      (((L.mapComp f g).hom.toNatTrans.app x).snd) =
        (C.mapComp f g).hom.toNatTrans.app x.snd := by
    intro a b c f g x
    have h := TauCeti.Stack.twoFiberProduct.mapComp'_hom_app_snd (α := π) (β := π)
      f g (f ≫ g) rfl x
    simpa only [L, Pseudofunctor.mapComp'_eq_mapComp] using h
  let rho0 : K ⟶ L :=
    { app := rhoApp
      naturality := fun {a b} f => rhoNat f
      naturality_naturality := by
        intro a b f g η
        have e := LocallyDiscrete.eq_of_hom η
        subst g
        have hη : η = 𝟙 f := Subsingleton.elim _ _
        subst η
        simp
      naturality_id := by
        intro a
        refine Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv
          (rhoNat (𝟙 a)).hom (K.mapId a).hom (L.mapId a).hom ?_
        intro A
        apply CategoricalPullback.hom_ext
        · apply Functor.Elements.hom_ext
          simp only [L_comp_fst,
            rhoNat_fst, Category.id_comp,
            L_mapId_fst, rhoApp_map_fst, K_mapId_snd]
          rfl
        · apply Functor.Elements.hom_ext
          simp only [L_comp_snd, C_obj_comp_hom, rhoNat_snd_hom,
            Category.id_comp,
            L_mapId_snd, rhoApp_map_snd_hom, K_mapId_snd]
          rfl
      naturality_comp := by
        intro a b c f g
        rcases a with ⟨⟨T⟩⟩
        refine Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators
          (rhoNat f).hom (rhoNat g).hom (rhoNat (f ≫ g)).hom
          (K.mapComp f g).hom (L.mapComp f g).hom ?_
        intro A
        apply CategoricalPullback.hom_ext
        · apply Functor.Elements.hom_ext
          simp only [L_comp_fst, C_obj_comp_hom,
            rhoNat_fst, C_obj_id_hom,
            L_mapComp_fst, K_mapComp_snd, rhoApp_map_fst,
            L, TauCeti.Stack.twoFiberProduct.map_map_fst', C_map_hom]
          simp
          exact (Category.comp_id
            (((C.mapComp f g).hom.toNatTrans.app A.snd).hom)).symm
        · apply Functor.Elements.hom_ext
          simp only [L_comp_snd, C_obj_comp_hom, rhoNat_snd_hom,
            Family_id_comp,
            L_mapComp_snd, K_mapComp_snd, rhoApp_map_snd_hom,
            L, TauCeti.Stack.twoFiberProduct.map_map_snd']
          rw [C_map_hom g (((rhoNat f).hom.toNatTrans.app A).snd)]
          simp only [rhoNat_snd_hom]
          simp
          exact (Category.comp_id
            (((C.mapComp f g).hom.toNatTrans.app A.snd).hom)).symm }
  let proj : rho0 ≫ TauCeti.Stack.twoFiberProduct.fst π π ≅
      TauCeti.Stack.twoFiberProduct.snd π' i :=
    Pseudofunctor.StrongTrans.isoMk
      (fun X => Iso.refl ((TauCeti.Stack.twoFiberProduct.snd π' i).app X)) (by
    intro a b f
    ext A
    change 𝟙 _ ≫ 𝟙 _ =
      (𝟙 _ ≫ ((rhoNat f).hom.toNatTrans.app A).fst ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
        (C.map f).toFunctor.map (𝟙 _)
    rw [rhoNat_fst, CategoryTheory.Functor.map_id]
    simp
    rfl)
  refine ⟨rho0, proj, ?_⟩
  intro T x' y e
  exact ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- A familywise contraction respecting isomorphisms and base change lifts to the
universal-curve fibre products over the given marked family. The comparison of the
two projections has identity components. -/
theorem exists_prestableStackContractionOver
    (S : Scheme.{0}) (n : ℕ)
    (i : (universalPrestableCurve.{0} n).over S ⟶ prestableCurveStack (n + 1) S) :
    let C := (universalPrestableCurve.{0} n).over S
    let oldFamily (T : Over S) (x : C.obj ⟨op T⟩) :=
      MarkedCurveSections.familyOf x.obj
    let newFamily (T : Over S) (x : C.obj ⟨op T⟩) :=
      MarkedCurveSections.familyOf ((i.app ⟨op T⟩).toFunctor.obj x)
    ∀ r : ∀ (T : Over S) (x : C.obj ⟨op T⟩),
        (newFamily T x).space ⟶ (oldFamily T x).space,
      (∀ (T : Over S) (x y : C.obj ⟨op T⟩) (a : x ⟶ y),
        MarkedCurveSections.familyHom ((i.app ⟨op T⟩).toFunctor.map a) ≫ r T y =
          r T x ≫ MarkedCurveSections.familyHom a.hom) →
      (∀ (T U : Over S) (f : U ⟶ T) (x : C.obj ⟨op T⟩),
        let z := (C.map f.op.toLoc).toFunctor.obj x
        let a := (i.naturality f.op.toLoc).inv.toNatTrans.app x
        (MarkedCurveSections.familyHom a).left.hom ≫ (r U z).left.hom ≫
            pullback.fst (oldFamily T x).space.hom.hom (yoneda.map f.left) =
          pullback.fst (newFamily T x).space.hom.hom (yoneda.map f.left) ≫
            (r T x).left.hom) →
    let C' := (universalPrestableCurve.{0} (n + 1)).over S
    let π := (universalPrestableCurve.{0} n).projectionOver S
    let π' := (universalPrestableCurve.{0} (n + 1)).projectionOver S
    ∃ (rho0 : TauCeti.Stack.twoFiberProduct.{1, 0} π' i ⟶
        TauCeti.Stack.twoFiberProduct.{1, 0} π π),
      Nonempty (rho0 ≫ TauCeti.Stack.twoFiberProduct.fst π π ≅
        TauCeti.Stack.twoFiberProduct.snd π' i) ∧
      (∀ (T : Over S) (x' : C'.obj ⟨op T⟩) (y : C.obj ⟨op T⟩)
        (e : (π'.app ⟨op T⟩).toFunctor.obj x' ≅ (i.app ⟨op T⟩).toFunctor.obj y),
        let T₀ : Scheme.{0} :=
          unop ((Over.forget S).op.toPseudofunctor.obj
            (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)).as
        let A := (rho0.app ⟨op T⟩).toFunctor.obj (⟨x', y, e⟩ : _)
        A.fst = y ∧ A.snd.obj = y.obj ∧
          HEq A.snd.val.section_
            (((MarkedCurveSections.sections (n + 1) T₀).map e.hom x'.val).section_ ≫
              (r T y).left)) := by
  intro C oldFamily newFamily r hr1 hr2 C' π π'
  obtain ⟨ρ, proj, h⟩ := forgettingProjectionContraction S n i r hr1 hr2
  refine ⟨ρ, ⟨proj⟩, ?_⟩
  intro T x' y e
  obtain ⟨h₁, h₂, _, _, h₃⟩ := h T x' y e
  exact ⟨h₁, h₂, h₃⟩

end HodgeAtoms.Stack

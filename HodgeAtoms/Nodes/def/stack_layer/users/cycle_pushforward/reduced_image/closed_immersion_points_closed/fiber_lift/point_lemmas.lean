module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.yoneda_equiv_inverse_obj
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.closed_inclusion_proper
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Points of a stack given by morphisms from a scheme stack whose objects at the identity
are isomorphic agree. -/
private lemma ofScheme_eq_of_obj_iso {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    {p p' : StackInGroupoids.Hom (schemeStack T) X}
    (e : (p.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩ ≅ (p'.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)
    (t : T) :
    StackPoints.ofScheme p t = StackPoints.ofScheme p' t := by
  rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj]
  exact coarseGenericPoint_eq_of_iso _ _ e t

/-- A morphism of presheaves representable by closed immersions of schemes is represented
by a scheme over the target representable presheaf: pull back along the identity. -/
private lemma exists_scheme_of_presheaf_closedImmersion {A : Scheme.{u}ᵒᵖ ⥤ Type u}
    {U : Scheme.{u}} {φ : A ⟶ yoneda.obj U}
    (hφ : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion φ) :
    ∃ (Z : Scheme.{u}) (j : Z ⟶ U) (e : yoneda.obj Z ≅ A),
      AlgebraicGeometry.IsClosedImmersion j ∧ e.hom ≫ φ = yoneda.map j := by
  let hrep := hφ.rep
  let Z := hrep.pullback (𝟙 (yoneda.obj U))
  let j := hrep.snd (𝟙 (yoneda.obj U))
  have hpb := hrep.isPullback (𝟙 (yoneda.obj U))
  have hfist : IsIso (hrep.fst (𝟙 (yoneda.obj U))) := hpb.isIso_fst_of_isIso
  exact ⟨Z, j, asIso (hrep.fst (𝟙 (yoneda.obj U))), hφ.property_snd (𝟙 (yoneda.obj U)),
    by rw [asIso_hom, hpb.w, Category.comp_id]⟩

/-- The scheme base change of a closed immersion represents the point map of the
2-fibre product, with both projections agreeing on points. -/
@[blueprint "reduced_image.closed_immersion_points_closed.fiber_lift.projections"]
theorem IsClosedImmersion.fiberPointFactorization_projections
    {X Y : StackInGroupoids.{u}} (i : StackInGroupoids.Hom X Y)
    (hi : IsClosedImmersion i) (U : Scheme.{u})
    (q : StackInGroupoids.Hom (schemeStack U) Y)
    (f : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hf : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      f (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T
          (Pseudofunctor.StrongTrans.vcomp t i) s) :
    let W := twoFibreProductStack i q
    let π₁ : StackInGroupoids.Hom W X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i q
    let π₂ : StackInGroupoids.Hom W (schemeStack U) := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i q
    let g : StackPoints W → StackPoints X := stackPointsMap π₁
    let g₂ : StackPoints W → StackPoints (schemeStack U) := stackPointsMap π₂
    ∃ (Z : Scheme.{u}) (j : Z ⟶ U) (ψ : Z ≃ₜ StackPoints W),
      AlgebraicGeometry.IsClosedImmersion j ∧
      (∀ z : Z, f (g (ψ z)) =
        dmFiniteTypeProperStacks.pointOfScheme Y U q (j z)) ∧
      (∀ z : Z, g₂ (ψ z) = StackPoints.ofScheme (𝟙 (schemeStack U)) (j z)) := by
  classical
  obtain ⟨R, hR⟩ := hi.2.2 U q
  obtain ⟨Z, j, e, hj, he⟩ := exists_scheme_of_presheaf_closedImmersion hR
  have hFieldSub : ∀ {L : Scheme.{u}}, IsSpecOfField L → Subsingleton L ∧ Nonempty L := by
    intro L hL
    obtain ⟨K, hK, ⟨eK⟩⟩ := hL
    let _ := hK.toField
    let eK : L ≅ Spec (CommRingCat.of K) := eK
    refine ⟨⟨fun x y => ?_⟩, ⟨eK.inv default⟩⟩
    rw [← Scheme.hom_inv_apply eK x, ← Scheme.hom_inv_apply eK y,
      Subsingleton.elim (eK.hom x) (eK.hom y)]
  have subDisc : ∀ {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩} (p q : x ⟶ y), p = q := by
    intro F b x y p q
    rcases p with ⟨p⟩
    rfl
  have hpt_eq : ∀ {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩},
      pt F x = pt F y → x = y := by
    intro F b x y h
    rcases x with ⟨⟨fx⟩⟩
    rcases y with ⟨⟨fy⟩⟩
    exact congrArg (fun g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (F.obj b)))) h
  have hthin : ∀ (b : Scheme.{u}ᵒᵖ)
      {c₁ c₂ : CategoricalPullback (i.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor}
      (k₁ k₂ : c₁ ⟶ c₂), k₁ = k₂ := by
    intro b c₁ c₂ k₁ k₂
    have := R.isEquivalence b
    exact (R.equiv b).asEquivalence.inverse.map_injective (subDisc _ _)
  let eMap := HodgeAtoms.Stack.ofPresheafHom e.hom
  let φ : StackInGroupoids.Hom (schemeStack Z) (twoFibreProductStack i q) :=
    { app b := ((eMap.app b).toFunctor ⋙ R.equiv b.as).toCatHom
      naturality {a b} u := Cat.Hom.isoMk
        ((CategoryTheory.Functor.associator _ _ _).symm ≪≫
          CategoryTheory.Functor.isoWhiskerRight (Cat.Hom.toNatIso (eMap.naturality u))
            (R.equiv b.as) ≪≫
          CategoryTheory.Functor.associator _ _ _ ≪≫
          CategoryTheory.Functor.isoWhiskerLeft (eMap.app a).toFunctor (R.naturality u.as))
      naturality_naturality {a b u v} η := by
        obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
        ext x
        exact hthin b.as _ _
      naturality_id a := by
        ext x
        exact hthin a.as _ _
      naturality_comp {a b c} u v := by
        ext x
        exact hthin c.as _ _ }
  let aROf (V : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack V) (twoFibreProductStack i q)) :
      yoneda.obj V ⟶ R.space :=
    { app b := TypeCat.ofHom fun g =>
        have := R.isEquivalence b
        pt R.space ((R.equiv b).asEquivalence.inverse.obj
          ((p.app ⟨b⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (b.unop ⟶ V)) from ⟨⟨g⟩⟩)))
      naturality b b' u := by
        ext g
        have := R.isEquivalence b
        have := R.isEquivalence b'
        let x : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩ := ⟨⟨g⟩⟩
        let r := (R.equiv b).asEquivalence.inverse.obj ((p.app ⟨b⟩).toFunctor.obj x)
        let r' := (R.equiv b').asEquivalence.inverse.obj ((p.app ⟨b'⟩).toFunctor.obj ⟨⟨u.unop ≫ g⟩⟩)
        have h1 : (R.equiv b').obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map u.toLoc).toFunctor.obj r) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} i q u).obj ((R.equiv b).obj r) :=
          (R.naturality u).app r
        have h2 : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} i q u).obj ((R.equiv b).obj r) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} i q u).obj ((p.app ⟨b⟩).toFunctor.obj x) :=
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} i q u).mapIso ((R.equiv b).asEquivalence.counitIso.app _)
        have h3 : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} i q u).obj ((p.app ⟨b⟩).toFunctor.obj x) ≅
            (p.app ⟨b'⟩).toFunctor.obj ⟨⟨u.unop ≫ g⟩⟩ :=
          ((Cat.Hom.toNatIso (p.naturality u.toLoc)).app x).symm
        have h4 : (p.app ⟨b'⟩).toFunctor.obj ⟨⟨u.unop ≫ g⟩⟩ ≅ (R.equiv b').obj r' :=
          ((R.equiv b').asEquivalence.counitIso.app _).symm
        exact (hom_eq R.space ((R.equiv b').preimage (h1 ≪≫ h2 ≪≫ h3 ≪≫ h4).hom)).symm }
  let toFun : Z → StackPoints (twoFibreProductStack i q) := StackPoints.ofScheme φ
  let invFun : StackPoints (twoFibreProductStack i q) → Z := fun z =>
    Quot.liftOn z
      (fun fp =>
        have := R.isEquivalence (op fp.S)
        let f : fp.S ⟶ Z :=
          e.inv.app (op fp.S) (pt R.space ((R.equiv (op fp.S)).asEquivalence.inverse.obj fp.x))
        f (Classical.choice (hFieldSub fp.isSpecOfField).2))
      (by
        rintro a b ⟨L, hL, mi, mk, ⟨iso⟩⟩
        have := R.isEquivalence (op a.S)
        have := R.isEquivalence (op b.S)
        have := R.isEquivalence (op L)
        let ptL : L := Classical.choice (hFieldSub hL).2
        have hi : mi ptL = Classical.choice (hFieldSub a.isSpecOfField).2 := (hFieldSub a.isSpecOfField).1.elim _ _
        have hk : mk ptL = Classical.choice (hFieldSub b.isSpecOfField).2 := (hFieldSub b.isSpecOfField).1.elim _ _
        let ra := (R.equiv (op a.S)).asEquivalence.inverse.obj a.x
        let rb := (R.equiv (op b.S)).asEquivalence.inverse.obj b.x
        have h1 : (R.equiv (op L)).obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map mi.op.toLoc).toFunctor.obj ra) ≅
            (R.equiv (op L)).obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map mk.op.toLoc).toFunctor.obj rb) :=
          (R.naturality mi.op).app ra ≪≫
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} i q mi.op).mapIso ((R.equiv (op a.S)).asEquivalence.counitIso.app a.x) ≪≫
            iso ≪≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} i q mk.op).mapIso ((R.equiv (op b.S)).asEquivalence.counitIso.app b.x)).symm ≪≫
            ((R.naturality mk.op).app rb).symm
        have hR : R.space.map mi.op (pt R.space ra) = R.space.map mk.op (pt R.space rb) :=
          hom_eq R.space ((R.equiv (op L)).preimage h1.hom)
        let fa : a.S ⟶ Z := e.inv.app (op a.S) (pt R.space ra)
        let fb : b.S ⟶ Z := e.inv.app (op b.S) (pt R.space rb)
        have hf : mi ≫ fa = mk ≫ fb := by
          have hnat1 : e.inv.app (op L) (R.space.map mi.op (pt R.space ra)) = mi ≫ fa :=
            e.inv.naturality_apply mi.op (pt R.space ra)
          have hnat2 : e.inv.app (op L) (R.space.map mk.op (pt R.space rb)) = mk ≫ fb :=
            e.inv.naturality_apply mk.op (pt R.space rb)
          rw [← hnat1, ← hnat2, hR]
        change fa (Classical.choice (hFieldSub a.isSpecOfField).2) = fb (Classical.choice (hFieldSub b.isSpecOfField).2)
        rw [← hi, ← hk, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hf])
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    have := R.isEquivalence (op (Spec (Z.residueField x)))
    have := R.isEquivalence (op Z)
    let fx : Spec (Z.residueField x) ⟶ Z := Z.fromSpecResidueField x
    let r0 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨op Z⟩ := ⟨⟨e.hom.app (op Z) (𝟙 Z)⟩⟩
    let r1 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨op (Spec (Z.residueField x))⟩ :=
      ⟨⟨R.space.map fx.op (e.hom.app (op Z) (𝟙 Z))⟩⟩
    let c := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} i q fx.op).obj ((R.equiv (op Z)).obj r0)
    have hiso : (R.equiv (op (Spec (Z.residueField x)))).obj r1 ≅
        (R.equiv (op (Spec (Z.residueField x)))).obj
          ((R.equiv (op (Spec (Z.residueField x)))).asEquivalence.inverse.obj c) :=
      (R.naturality fx.op).app r0 ≪≫
        ((R.equiv (op (Spec (Z.residueField x)))).asEquivalence.counitIso.app c).symm
    have hr : R.space.map fx.op (e.hom.app (op Z) (𝟙 Z)) =
        pt R.space ((R.equiv (op (Spec (Z.residueField x)))).asEquivalence.inverse.obj c) :=
      hom_eq R.space ((R.equiv (op (Spec (Z.residueField x)))).preimage hiso.hom)
    let fmor : Spec (Z.residueField x) ⟶ Z :=
      e.inv.app (op (Spec (Z.residueField x)))
        (pt R.space ((R.equiv (op (Spec (Z.residueField x)))).asEquivalence.inverse.obj c))
    have hmor : fmor = fx := by
      dsimp only [fmor]
      rw [← hr]
      have h1 : e.inv.app (op (Spec (Z.residueField x)))
          (R.space.map fx.op (e.hom.app (op Z) (𝟙 Z))) =
          fx ≫ (e.inv.app (op Z) (e.hom.app (op Z) (𝟙 Z)) : Z ⟶ Z) :=
        e.inv.naturality_apply fx.op (e.hom.app (op Z) (𝟙 Z))
      rw [h1]
      have h2 : (e.inv.app (op Z) (e.hom.app (op Z) (𝟙 Z)) : Z ⟶ Z) = 𝟙 Z :=
        congrArg (fun η => η.app (op Z) (𝟙 Z)) e.hom_inv_id
      rw [h2, Category.comp_id]
    change fmor _ = x
    rw [hmor]
    exact Scheme.fromSpecResidueField_apply x _
  have hright : Function.RightInverse invFun toFun := by
    intro z
    refine Quot.inductionOn z fun fp => ?_
    have := R.isEquivalence (op fp.S)
    let ra := (R.equiv (op fp.S)).asEquivalence.inverse.obj fp.x
    let f : fp.S ⟶ Z := e.inv.app (op fp.S) (pt R.space ra)
    let s0 : fp.S := Classical.choice (hFieldSub fp.isSpecOfField).2
    have hinv_fp : invFun (Quot.mk _ fp) = f s0 := rfl
    change toFun (invFun (Quot.mk _ fp)) = Quot.mk _ fp
    rw [hinv_fp]
    let L := Spec (fp.S.residueField s0)
    let iL : L ⟶ Spec (Z.residueField (f s0)) := Spec.map (f.residueFieldMap s0)
    let kL : L ⟶ fp.S := fp.S.fromSpecResidueField s0
    have hcomm : iL ≫ Z.fromSpecResidueField (f s0) = kL ≫ f :=
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f s0
    have hR_eq : R.space.map (iL ≫ Z.fromSpecResidueField (f s0)).op (e.hom.app (op Z) (𝟙 Z)) =
        R.space.map kL.op (pt R.space ra) := by
      rw [hcomm]
      have h1 : e.hom.app (op L) ((kL ≫ f) ≫ 𝟙 Z) =
          R.space.map (kL ≫ f).op (e.hom.app (op Z) (𝟙 Z)) :=
        e.hom.naturality_apply (kL ≫ f).op (𝟙 Z)
      rw [← h1, Category.comp_id]
      have h3 : e.inv.app (op L) (R.space.map kL.op (pt R.space ra)) = kL ≫ f :=
        e.inv.naturality_apply kL.op (pt R.space ra)
      rw [← h3]
      exact congrArg (fun η => η.app (op L) (R.space.map kL.op (pt R.space ra))) e.inv_hom_id
    refine Quot.sound ⟨L, ⟨fp.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩, iL, kL, ⟨?_⟩⟩
    let rU : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨op Z⟩ := ⟨⟨e.hom.app (op Z) (𝟙 Z)⟩⟩
    have := R.isEquivalence (op L)
    have hL1 : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} i q).map iL.op.toLoc).toFunctor.obj
        (((TauCeti.Stack.twoFiberProduct.{u + 1, u} i q).map (Z.fromSpecResidueField (f s0)).op.toLoc).toFunctor.obj
          ((R.equiv (op Z)).obj rU)) ≅
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} i q).map (iL ≫ Z.fromSpecResidueField (f s0)).op.toLoc).toFunctor.obj
          ((R.equiv (op Z)).obj rU) :=
      ((Cat.Hom.toNatIso ((TauCeti.Stack.twoFiberProduct.{u + 1, u} i q).mapComp (Z.fromSpecResidueField (f s0)).op.toLoc iL.op.toLoc)).app _).symm
    have hL2 : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} i q).map (iL ≫ Z.fromSpecResidueField (f s0)).op.toLoc).toFunctor.obj
        ((R.equiv (op Z)).obj rU) ≅
        (R.equiv (op L)).obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map (iL ≫ Z.fromSpecResidueField (f s0)).op.toLoc).toFunctor.obj rU) :=
      ((R.naturality (iL ≫ Z.fromSpecResidueField (f s0)).op).app rU).symm
    have hL3 : (R.equiv (op L)).obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map (iL ≫ Z.fromSpecResidueField (f s0)).op.toLoc).toFunctor.obj rU) ≅
        (R.equiv (op L)).obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map kL.op.toLoc).toFunctor.obj ra) :=
      (R.equiv (op L)).mapIso (eqToIso (hpt_eq hR_eq))
    have hL4 : (R.equiv (op L)).obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map kL.op.toLoc).toFunctor.obj ra) ≅
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} i q).map kL.op.toLoc).toFunctor.obj ((R.equiv (op fp.S)).obj ra) :=
      (R.naturality kL.op).app ra
    have hL5 : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} i q).map kL.op.toLoc).toFunctor.obj ((R.equiv (op fp.S)).obj ra) ≅
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} i q).map kL.op.toLoc).toFunctor.obj fp.x :=
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} i q).map kL.op.toLoc).toFunctor.mapIso
        ((R.equiv (op fp.S)).asEquivalence.counitIso.app fp.x)
    exact hL1 ≪≫ hL2 ≪≫ hL3 ≪≫ hL4 ≪≫ hL5
  have hcont_to : Continuous toFun :=
    continuous_iSup_rng (i := Z) (continuous_iSup_rng (i := φ) continuous_coinduced_rng)
  have hcont_inv : Continuous invFun := by
    refine continuous_iSup_dom.2 fun V => continuous_iSup_dom.2 fun p =>
      continuous_coinduced_dom.2 ?_
    let u : V ⟶ Z := yoneda.preimage (aROf V p ≫ e.inv)
    have hfun : invFun ∘ StackPoints.ofScheme p = u := by
      ext y
      have := R.isEquivalence (op (Spec (V.residueField y)))
      have := R.isEquivalence (op V)
      let fy : Spec (V.residueField y) ⟶ V := V.fromSpecResidueField y
      let cV := (p.app ⟨op V⟩).toFunctor.obj ⟨⟨𝟙 V⟩⟩
      let rV := (R.equiv (op V)).asEquivalence.inverse.obj cV
      let cK := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} i q fy.op).obj cV
      let rK := (R.equiv (op (Spec (V.residueField y)))).asEquivalence.inverse.obj cK
      have hiso : (R.equiv (op (Spec (V.residueField y)))).obj
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map fy.op.toLoc).toFunctor.obj rV) ≅
          (R.equiv (op (Spec (V.residueField y)))).obj rK :=
        (R.naturality fy.op).app rV ≪≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} i q fy.op).mapIso ((R.equiv (op V)).asEquivalence.counitIso.app cV) ≪≫
          ((R.equiv (op (Spec (V.residueField y)))).asEquivalence.counitIso.app cK).symm
      have hr : R.space.map fy.op (pt R.space rV) = pt R.space rK :=
        hom_eq R.space ((R.equiv (op (Spec (V.residueField y)))).preimage hiso.hom)
      have hu : (e.inv.app (op V) (pt R.space rV) : V ⟶ Z) = u := by
        have h1 : (yoneda.map u).app (op V) (𝟙 V) = (aROf V p ≫ e.inv).app (op V) (𝟙 V) :=
          congrArg (fun η => η.app (op V) (𝟙 V)) (yoneda.map_preimage (aROf V p ≫ e.inv))
        exact h1.symm.trans (Category.id_comp u)
      let fmor : Spec (V.residueField y) ⟶ Z :=
        e.inv.app (op (Spec (V.residueField y))) (pt R.space rK)
      have hmor : fmor = fy ≫ u := by
        dsimp only [fmor]
        rw [← hr, ← hu]
        exact e.inv.naturality_apply fy.op (pt R.space rV)
      change fmor _ = u y
      rw [hmor, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    rw [hfun]
    exact u.continuous
  let ψ : Z ≃ₜ StackPoints (twoFibreProductStack i q) :=
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }
  obtain ⟨eT, heTspec, heTinv⟩ := closedInclusion_schemeHomeo U
  have hstackPointsMap_ofScheme : ∀ {Y' : StackInGroupoids.{u}}
      (p : StackInGroupoids.Hom (schemeStack Z) (twoFibreProductStack i q))
      (π : StackInGroupoids.Hom (twoFibreProductStack i q) Y') (z : Z),
      stackPointsMap π (StackPoints.ofScheme p z) = StackPoints.ofScheme (p.vcomp π) z := by
    intro Y' p π z
    have hL : stackPointsMap π (StackPoints.ofScheme p z) =
        (Quot.mk _
          ⟨Spec (Z.residueField z),
            ⟨Z.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            (π.app (.mk (op (Spec (Z.residueField z))))).toFunctor.obj
              (((twoFibreProductStack i q).toSchPseudofunctor.map (Z.fromSpecResidueField z).op.toLoc).toFunctor.obj
                ((p.app (.mk (op Z))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (Z ⟶ Z)) from ⟨⟨𝟙 Z⟩⟩)))⟩ : StackPoints Y') := by
      rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
      exact stackPointsMap_mk π _ _ _
    rw [hL, StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
    refine Quot.sound ⟨Spec (Z.residueField z),
      ⟨Z.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso
        (Y'.toSchPseudofunctor.mapId (.mk (op (Spec (Z.residueField z)))))).app _ ≪≫
      (Cat.Hom.toNatIso
        (π.naturality (Z.fromSpecResidueField z).op.toLoc)).app _ ≪≫
      (Cat.Hom.toNatIso
        (Y'.toSchPseudofunctor.mapId (.mk (op (Spec (Z.residueField z)))))).symm.app _
  have hfibEq : (stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i q) :
        StackPoints (twoFibreProductStack i q) → StackPoints (schemeStack U)) =
      eT ∘ j ∘ ψ.symm := by
    ext z
    have hz : z = ψ (ψ.symm z) := (ψ.apply_symm_apply z).symm
    conv_lhs => rw [hz]
    change stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i q)
      (StackPoints.ofScheme φ (ψ.symm z)) = eT (j (ψ.symm z))
    rw [hstackPointsMap_ofScheme φ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i q) (ψ.symm z)]
    apply eT.symm.injective
    rw [Homeomorph.symm_apply_apply]
    rw [heTinv Z (φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i q)) (ψ.symm z)]
    have hpre : yoneda.preimage (homOfStrongTrans (X := yoneda.obj Z) (Y := yoneda.obj U)
        (φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i q))) = j := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage]
      ext b f
      exact congrArg (fun η => η.app b f) he
    exact congrArg (fun k : Z ⟶ U => k (ψ.symm z)) hpre
  refine ⟨Z, j, ψ, hj, ?_, ?_⟩
  · intro z
    have hg1 := hstackPointsMap_ofScheme φ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i q) z
    have hf1 := hf Z (φ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i q)) z
    show f (stackPointsMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i q)
        (StackPoints.ofScheme φ z)) =
      dmFiniteTypeProperStacks.pointOfScheme Y U q (j z)
    rw [hg1, show StackPoints.ofScheme
        (φ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i q)) z =
        dmFiniteTypeProperStacks.pointOfScheme X Z
          (φ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i q)) z from rfl, hf1]
    show StackPoints.ofScheme
        ((φ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i q)).vcomp i) z =
      StackPoints.ofScheme q (j z)
    let w0 := (φ.app ⟨op Z⟩).toFunctor.obj ⟨⟨𝟙 Z⟩⟩
    have hto : R.toBase.app (op Z) (e.hom.app (op Z) (𝟙 Z)) = 𝟙 Z ≫ j := by
      have h1 := congrFun (congrArg (fun η => η.app (op Z)) he) (𝟙 Z)
      simpa using h1
    rw [SpaceRep.toBase_app] at hto
    have hsnd : w0.snd = ⟨⟨𝟙 Z ≫ j⟩⟩ :=
      Equiv.injective _ hto
    rw [ofScheme_eq_of_obj_iso (p := (φ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i q)).vcomp i)
      (p' := (HodgeAtoms.schemeStackMap j).vcomp q)
      (w0.iso ≪≫ (q.app ⟨op Z⟩).toFunctor.mapIso (eqToIso hsnd)) z]
    exact StackPoints.ofScheme_precomp q j z
  · intro z
    have h2 := congrFun hfibEq (ψ z)
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply] at h2
    rw [heTspec (j z)] at h2
    exact h2

/-- Every compatible pair of a stack point and a scheme point lifts to a point of the
2-fibre product. -/
@[blueprint "reduced_image.closed_immersion_points_closed.fiber_lift.compatible_point_lift"]
theorem IsClosedImmersion.fiberPointCompatibleLift
    {X Y : StackInGroupoids.{u}} (i : StackInGroupoids.Hom X Y)
    (hi : IsClosedImmersion i) (U : Scheme.{u})
    (q : StackInGroupoids.Hom (schemeStack U) Y)
    (f : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hf : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      f (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T
          (Pseudofunctor.StrongTrans.vcomp t i) s) :
    let W := twoFibreProductStack i q
    let π₁ : StackInGroupoids.Hom W X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i q
    let π₂ : StackInGroupoids.Hom W (schemeStack U) := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i q
    let g : StackPoints W → StackPoints X := stackPointsMap π₁
    let g₂ : StackPoints W → StackPoints (schemeStack U) := stackPointsMap π₂
    ∀ (x : StackPoints X) (u : U),
      f x = dmFiniteTypeProperStacks.pointOfScheme Y U q u →
        ∃ w : StackPoints W,
          g w = x ∧ g₂ w = StackPoints.ofScheme (𝟙 (schemeStack U)) u := by
  intro W π₁ π₂ g g₂ x u hxu
  have hFieldSub : ∀ {L : Scheme.{u}}, IsSpecOfField L → Subsingleton L ∧ Nonempty L := by
    intro L hL
    obtain ⟨K, hK, ⟨eK⟩⟩ := hL
    let _ := hK.toField
    let eK : L ≅ Spec (CommRingCat.of K) := eK
    refine ⟨⟨fun x y => ?_⟩, ⟨eK.inv default⟩⟩
    rw [← Scheme.hom_inv_apply eK x, ← Scheme.hom_inv_apply eK y,
      Subsingleton.elim (eK.hom x) (eK.hom y)]
  obtain ⟨⟨S, hS, ξ⟩, rfl⟩ := Quot.exists_rep x
  obtain ⟨s⟩ := (hFieldSub hS).2
  let t : StackInGroupoids.Hom (schemeStack S) X :=
    (StackInGroupoids.yonedaEquiv S X).inverse.obj ξ
  have htobj : (t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ ≅ ξ :=
    eqToIso (yonedaEquiv_inverse_obj S S X ξ (𝟙 S)) ≪≫
      (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨op S⟩)).app ξ
  have htrep : dmFiniteTypeProperStacks.pointOfScheme X S t s =
      Quot.mk _ ⟨S, hS, ξ⟩ := by
    show StackPoints.ofScheme t s = _
    rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
    refine Quot.sound ⟨Spec (S.residueField s),
      ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, S.fromSpecResidueField s, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨op (Spec (S.residueField s))⟩)).app _ ≪≫
      (X.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.mapIso htobj
  rw [← htrep, hf] at hxu
  have hxu' : (Quot.mk _
      ⟨Spec (S.residueField s), ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (Y.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.obj
          (((t.vcomp i).app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩)⟩ : StackPoints Y) =
      Quot.mk _
        ⟨Spec (U.residueField u), ⟨U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (Y.toSchPseudofunctor.map (U.fromSpecResidueField u).op.toLoc).toFunctor.obj
            ((q.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩)⟩ := hxu
  obtain ⟨L, hL, aL, bL, ⟨eY⟩⟩ := stackPoints_exact.mp hxu'
  obtain ⟨l₀⟩ := (hFieldSub hL).2
  let tObjS := (t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩
  let wfst : X.toSchPseudofunctor.obj ⟨op L⟩ :=
    (X.toSchPseudofunctor.map aL.op.toLoc).toFunctor.obj
      ((X.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.obj tObjS)
  let wsnd : (schemeStack U).toSchPseudofunctor.obj ⟨op L⟩ := ⟨⟨bL ≫ U.fromSpecResidueField u⟩⟩
  have hwsnd : ((schemeStack U).toSchPseudofunctor.map bL.op.toLoc).toFunctor.obj
        (((schemeStack U).toSchPseudofunctor.map (U.fromSpecResidueField u).op.toLoc).toFunctor.obj
          ⟨⟨𝟙 U⟩⟩) = wsnd := by
    apply ULift.ext; apply Discrete.ext
    show bL ≫ (U.fromSpecResidueField u ≫ 𝟙 U) = bL ≫ U.fromSpecResidueField u
    simp
  let eW : (i.app ⟨op L⟩).toFunctor.obj wfst ≅ (q.app ⟨op L⟩).toFunctor.obj wsnd :=
    (Cat.Hom.toNatIso (i.naturality aL.op.toLoc)).app _ ≪≫
    (Y.toSchPseudofunctor.map aL.op.toLoc).toFunctor.mapIso
      ((Cat.Hom.toNatIso (i.naturality (S.fromSpecResidueField s).op.toLoc)).app _) ≪≫
    eY ≪≫
    (Y.toSchPseudofunctor.map bL.op.toLoc).toFunctor.mapIso
      ((Cat.Hom.toNatIso (q.naturality (U.fromSpecResidueField u).op.toLoc)).app _).symm ≪≫
    ((Cat.Hom.toNatIso (q.naturality bL.op.toLoc)).app _).symm ≪≫
    (q.app ⟨op L⟩).toFunctor.mapIso (eqToIso hwsnd)
  let wL : CategoricalPullback (i.app ⟨op L⟩).toFunctor (q.app ⟨op L⟩).toFunctor :=
    ⟨wfst, wsnd, eW⟩
  let Φ : StackInGroupoids.Hom (schemeStack L) (twoFibreProductStack i q) :=
    (StackInGroupoids.yonedaEquiv L (twoFibreProductStack i q)).inverse.obj wL
  have hΦobj : (Φ.app ⟨op L⟩).toFunctor.obj ⟨⟨𝟙 L⟩⟩ ≅ wL :=
    eqToIso (yonedaEquiv_inverse_obj L L (twoFibreProductStack i q) wL (𝟙 L)) ≪≫
      (Cat.Hom.toNatIso ((twoFibreProductStack i q).toSchPseudofunctor.mapId ⟨op L⟩)).app wL
  have hstackPointsMap_ofScheme : ∀ {Y' : StackInGroupoids.{u}}
      (π : StackInGroupoids.Hom (twoFibreProductStack i q) Y'),
      stackPointsMap π (StackPoints.ofScheme Φ l₀) = StackPoints.ofScheme (Φ.vcomp π) l₀ := by
    intro Y' π
    have hL : stackPointsMap π (StackPoints.ofScheme Φ l₀) =
        (Quot.mk _
          ⟨Spec (L.residueField l₀),
            ⟨L.residueField l₀, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            (π.app (.mk (op (Spec (L.residueField l₀))))).toFunctor.obj
              (((twoFibreProductStack i q).toSchPseudofunctor.map (L.fromSpecResidueField l₀).op.toLoc).toFunctor.obj
                ((Φ.app (.mk (op L))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (L ⟶ L)) from ⟨⟨𝟙 L⟩⟩)))⟩ : StackPoints Y') := by
      rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
      exact stackPointsMap_mk π _ _ _
    rw [hL, StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
    refine Quot.sound ⟨Spec (L.residueField l₀),
      ⟨L.residueField l₀, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso
        (Y'.toSchPseudofunctor.mapId (.mk (op (Spec (L.residueField l₀)))))).app _ ≪≫
      (Cat.Hom.toNatIso
        (π.naturality (L.fromSpecResidueField l₀).op.toLoc)).app _ ≪≫
      (Cat.Hom.toNatIso
        (Y'.toSchPseudofunctor.mapId (.mk (op (Spec (L.residueField l₀)))))).symm.app _
  refine ⟨dmFiniteTypeProperStacks.pointOfScheme (twoFibreProductStack i q) L Φ l₀, ?_, ?_⟩
  · have hg := hstackPointsMap_ofScheme (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i q)
    show stackPointsMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i q)
        (StackPoints.ofScheme Φ l₀) = _
    refine hg.trans ?_
    show StackPoints.ofScheme (Φ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i q)) l₀ = _
    rw [← htrep]
    show StackPoints.ofScheme (Φ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i q)) l₀ =
      StackPoints.ofScheme t s
    calc StackPoints.ofScheme (Φ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i q)) l₀
              = StackPoints.ofScheme
                  ((HodgeAtoms.schemeStackMap (aL ≫ S.fromSpecResidueField s)).vcomp t) l₀ := by
                apply ofScheme_eq_of_obj_iso _ l₀
                have efst : ((Φ.app ⟨op L⟩).toFunctor.obj ⟨⟨𝟙 L⟩⟩).fst ≅ wfst :=
                  { hom := hΦobj.hom.fst
                    inv := hΦobj.inv.fst
                    hom_inv_id := congrArg CategoricalPullback.Hom.fst hΦobj.hom_inv_id
                    inv_hom_id := congrArg CategoricalPullback.Hom.fst hΦobj.inv_hom_id }
                exact efst ≪≫
                  ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp
                    (S.fromSpecResidueField s).op.toLoc aL.op.toLoc)).app tObjS).symm ≪≫
                  ((Cat.Hom.toNatIso (t.naturality (aL ≫ S.fromSpecResidueField s).op.toLoc)).app
                    ⟨⟨𝟙 S⟩⟩).symm ≪≫
                  (t.app ⟨op L⟩).toFunctor.mapIso (eqToIso (by
                    apply ULift.ext; apply Discrete.ext
                    show (aL ≫ S.fromSpecResidueField s) ≫ 𝟙 S =
                      𝟙 L ≫ (aL ≫ S.fromSpecResidueField s)
                    simp))
            _ = StackPoints.ofScheme t ((aL ≫ S.fromSpecResidueField s) l₀) :=
                StackPoints.ofScheme_precomp t _ l₀
            _ = StackPoints.ofScheme t s := by
                congr 1
                simp [Scheme.fromSpecResidueField_apply]
  · have hg2 := hstackPointsMap_ofScheme (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i q)
    show stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i q)
        (StackPoints.ofScheme Φ l₀) = _
    refine hg2.trans ?_
    show StackPoints.ofScheme (Φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i q)) l₀ = _
    calc StackPoints.ofScheme (Φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i q)) l₀
              = StackPoints.ofScheme
                  ((HodgeAtoms.schemeStackMap (bL ≫ U.fromSpecResidueField u)).vcomp
                    (𝟙 (schemeStack U))) l₀ := by
                apply ofScheme_eq_of_obj_iso _ l₀
                exact eqToIso (by
                    apply ULift.ext; apply Discrete.ext
                    exact Discrete.eq_of_hom hΦobj.hom.snd) ≪≫
                  eqToIso (by
                    apply ULift.ext; apply Discrete.ext
                    show bL ≫ U.fromSpecResidueField u =
                      𝟙 L ≫ (bL ≫ U.fromSpecResidueField u)
                    simp)
            _ = StackPoints.ofScheme (𝟙 (schemeStack U)) ((bL ≫ U.fromSpecResidueField u) l₀) :=
                StackPoints.ofScheme_precomp _ _ l₀
            _ = StackPoints.ofScheme (𝟙 (schemeStack U)) u := by
                congr 1
                simp [Scheme.fromSpecResidueField_apply]

end HodgeAtoms.Stack


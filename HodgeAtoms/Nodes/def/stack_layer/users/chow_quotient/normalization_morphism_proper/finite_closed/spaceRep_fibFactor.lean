module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.closed_inclusion_proper
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The point-space map of a 2-fibre product with a scheme representation

For a morphism `π : X ⟶ Y` of stacks in groupoids, a scheme `T`, a morphism `t : h_T ⟶ Y` and a
representation `R` of the 2-fibre product `X ×_Y h_T` by an algebraic space whose representing
space is a scheme `U` (an isomorphism `e : h_U ≅ R.space`), the continuous point-space map
`|X ×_Y h_T| → |h_T|` of the second projection, chosen by `points_map_continuous`, factors as
`T ≃ₜ |h_T|` after the scheme morphism `g : U ⟶ T` with `h_g = e.hom ≫ R.toBase`, after the
inverse of a homeomorphism `U ≃ₜ |X ×_Y h_T|`. This generalizes the fibre factorization of
`closedInclusion_fibFactor` (in `closed_inclusion_proper.lean`) from closed immersions to any
space representation.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- Let `π : X ⟶ Y` be a morphism of stacks in groupoids, `T` a scheme, `t : h_T ⟶ Y`, `R` a
representation of the 2-fibre product `X ×_Y h_T` by an algebraic space, `U` a scheme with an
isomorphism `e : h_U ≅ R.space`, and `g : U ⟶ T` a morphism of schemes with
`e.hom ≫ R.toBase = h_g`. Then, for homeomorphisms `ψ : U ≃ₜ |X ×_Y h_T|` and
`eT : T ≃ₜ |h_T|`, the continuous map `|X ×_Y h_T| → |h_T|` chosen for the second projection of
the 2-fibre product equals `eT ∘ g ∘ ψ⁻¹`. -/
theorem spaceRep_fibFactor {X Y : StackInGroupoids.{u}}
    (π : StackInGroupoids.Hom X Y) (T : Scheme.{u})
    (t : StackInGroupoids.Hom (schemeStack T) Y)
    (R : SpaceRep π t) (U : Scheme.{u}) (e : yoneda.obj U ≅ R.space)
    (g : U ⟶ T) (hg : e.hom ≫ R.toBase = yoneda.map g) :
    ∃ (ψ : U ≃ₜ StackPoints (twoFibreProductStack π t))
      (eT : T ≃ₜ StackPoints (schemeStack T)),
      (Classical.choose (points_map_continuous (X := twoFibreProductStack π t)
        (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π t)) :
          StackPoints (twoFibreProductStack π t) → StackPoints (schemeStack T)) =
        eT ∘ g ∘ ψ.symm := by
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
    rcases q with ⟨q⟩
    rfl
  have hpt_eq : ∀ {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩},
      pt F x = pt F y → x = y := by
    intro F b x y h
    rcases x with ⟨⟨fx⟩⟩
    rcases y with ⟨⟨fy⟩⟩
    exact congrArg (fun g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (F.obj b)))) h
  have hthin : ∀ (b : Scheme.{u}ᵒᵖ)
      {c₁ c₂ : CategoricalPullback (π.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor}
      (k₁ k₂ : c₁ ⟶ c₂), k₁ = k₂ := by
    intro b c₁ c₂ k₁ k₂
    have := R.isEquivalence b
    exact (R.equiv b).asEquivalence.inverse.map_injective (subDisc _ _)
  let eMap := HodgeAtoms.Stack.ofPresheafHom e.hom
  let φ : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack π t) :=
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
  let aROf (V : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack V) (twoFibreProductStack π t)) :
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
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π t u).obj ((R.equiv b).obj r) :=
          (R.naturality u).app r
        have h2 : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π t u).obj ((R.equiv b).obj r) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π t u).obj ((p.app ⟨b⟩).toFunctor.obj x) :=
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π t u).mapIso ((R.equiv b).asEquivalence.counitIso.app _)
        have h3 : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π t u).obj ((p.app ⟨b⟩).toFunctor.obj x) ≅
            (p.app ⟨b'⟩).toFunctor.obj ⟨⟨u.unop ≫ g⟩⟩ :=
          ((Cat.Hom.toNatIso (p.naturality u.toLoc)).app x).symm
        have h4 : (p.app ⟨b'⟩).toFunctor.obj ⟨⟨u.unop ≫ g⟩⟩ ≅ (R.equiv b').obj r' :=
          ((R.equiv b').asEquivalence.counitIso.app _).symm
        exact (hom_eq R.space ((R.equiv b').preimage (h1 ≪≫ h2 ≪≫ h3 ≪≫ h4).hom)).symm }
  let toFun : U → StackPoints (twoFibreProductStack π t) := StackPoints.ofScheme φ
  let invFun : StackPoints (twoFibreProductStack π t) → U := fun z =>
    Quot.liftOn z
      (fun fp =>
        have := R.isEquivalence (op fp.S)
        let f : fp.S ⟶ U :=
          e.inv.app (op fp.S) (pt R.space ((R.equiv (op fp.S)).asEquivalence.inverse.obj fp.x))
        f (Classical.choice (hFieldSub fp.isSpecOfField).2))
      (by
        rintro a b ⟨L, hL, i, k, ⟨iso⟩⟩
        have := R.isEquivalence (op a.S)
        have := R.isEquivalence (op b.S)
        have := R.isEquivalence (op L)
        let ptL : L := Classical.choice (hFieldSub hL).2
        have hi : i ptL = Classical.choice (hFieldSub a.isSpecOfField).2 := (hFieldSub a.isSpecOfField).1.elim _ _
        have hk : k ptL = Classical.choice (hFieldSub b.isSpecOfField).2 := (hFieldSub b.isSpecOfField).1.elim _ _
        let ra := (R.equiv (op a.S)).asEquivalence.inverse.obj a.x
        let rb := (R.equiv (op b.S)).asEquivalence.inverse.obj b.x
        have h1 : (R.equiv (op L)).obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map i.op.toLoc).toFunctor.obj ra) ≅
            (R.equiv (op L)).obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map k.op.toLoc).toFunctor.obj rb) :=
          (R.naturality i.op).app ra ≪≫
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π t i.op).mapIso ((R.equiv (op a.S)).asEquivalence.counitIso.app a.x) ≪≫
            iso ≪≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π t k.op).mapIso ((R.equiv (op b.S)).asEquivalence.counitIso.app b.x)).symm ≪≫
            ((R.naturality k.op).app rb).symm
        have hR : R.space.map i.op (pt R.space ra) = R.space.map k.op (pt R.space rb) :=
          hom_eq R.space ((R.equiv (op L)).preimage h1.hom)
        let fa : a.S ⟶ U := e.inv.app (op a.S) (pt R.space ra)
        let fb : b.S ⟶ U := e.inv.app (op b.S) (pt R.space rb)
        have hf : i ≫ fa = k ≫ fb := by
          have hnat1 : e.inv.app (op L) (R.space.map i.op (pt R.space ra)) = i ≫ fa :=
            e.inv.naturality_apply i.op (pt R.space ra)
          have hnat2 : e.inv.app (op L) (R.space.map k.op (pt R.space rb)) = k ≫ fb :=
            e.inv.naturality_apply k.op (pt R.space rb)
          rw [← hnat1, ← hnat2, hR]
        change fa (Classical.choice (hFieldSub a.isSpecOfField).2) = fb (Classical.choice (hFieldSub b.isSpecOfField).2)
        rw [← hi, ← hk, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hf])
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    have := R.isEquivalence (op (Spec (U.residueField x)))
    have := R.isEquivalence (op U)
    let fx : Spec (U.residueField x) ⟶ U := U.fromSpecResidueField x
    let r0 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨op U⟩ := ⟨⟨e.hom.app (op U) (𝟙 U)⟩⟩
    let r1 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨op (Spec (U.residueField x))⟩ :=
      ⟨⟨R.space.map fx.op (e.hom.app (op U) (𝟙 U))⟩⟩
    let c := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π t fx.op).obj ((R.equiv (op U)).obj r0)
    have hiso : (R.equiv (op (Spec (U.residueField x)))).obj r1 ≅
        (R.equiv (op (Spec (U.residueField x)))).obj
          ((R.equiv (op (Spec (U.residueField x)))).asEquivalence.inverse.obj c) :=
      (R.naturality fx.op).app r0 ≪≫
        ((R.equiv (op (Spec (U.residueField x)))).asEquivalence.counitIso.app c).symm
    have hr : R.space.map fx.op (e.hom.app (op U) (𝟙 U)) =
        pt R.space ((R.equiv (op (Spec (U.residueField x)))).asEquivalence.inverse.obj c) :=
      hom_eq R.space ((R.equiv (op (Spec (U.residueField x)))).preimage hiso.hom)
    let fmor : Spec (U.residueField x) ⟶ U :=
      e.inv.app (op (Spec (U.residueField x)))
        (pt R.space ((R.equiv (op (Spec (U.residueField x)))).asEquivalence.inverse.obj c))
    have hmor : fmor = fx := by
      dsimp only [fmor]
      rw [← hr]
      have h1 : e.inv.app (op (Spec (U.residueField x)))
          (R.space.map fx.op (e.hom.app (op U) (𝟙 U))) =
          fx ≫ (e.inv.app (op U) (e.hom.app (op U) (𝟙 U)) : U ⟶ U) :=
        e.inv.naturality_apply fx.op (e.hom.app (op U) (𝟙 U))
      rw [h1]
      have h2 : (e.inv.app (op U) (e.hom.app (op U) (𝟙 U)) : U ⟶ U) = 𝟙 U :=
        congrArg (fun η => η.app (op U) (𝟙 U)) e.hom_inv_id
      rw [h2, Category.comp_id]
    change fmor _ = x
    rw [hmor]
    exact Scheme.fromSpecResidueField_apply x _
  have hright : Function.RightInverse invFun toFun := by
    intro z
    refine Quot.inductionOn z fun fp => ?_
    have := R.isEquivalence (op fp.S)
    let ra := (R.equiv (op fp.S)).asEquivalence.inverse.obj fp.x
    let f : fp.S ⟶ U := e.inv.app (op fp.S) (pt R.space ra)
    let s0 : fp.S := Classical.choice (hFieldSub fp.isSpecOfField).2
    have hinv_fp : invFun (Quot.mk _ fp) = f s0 := rfl
    change toFun (invFun (Quot.mk _ fp)) = Quot.mk _ fp
    rw [hinv_fp]
    let L := Spec (fp.S.residueField s0)
    let iL : L ⟶ Spec (U.residueField (f s0)) := Spec.map (f.residueFieldMap s0)
    let kL : L ⟶ fp.S := fp.S.fromSpecResidueField s0
    have hcomm : iL ≫ U.fromSpecResidueField (f s0) = kL ≫ f :=
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f s0
    have hR_eq : R.space.map (iL ≫ U.fromSpecResidueField (f s0)).op (e.hom.app (op U) (𝟙 U)) =
        R.space.map kL.op (pt R.space ra) := by
      rw [hcomm]
      have h1 : e.hom.app (op L) ((kL ≫ f) ≫ 𝟙 U) =
          R.space.map (kL ≫ f).op (e.hom.app (op U) (𝟙 U)) :=
        e.hom.naturality_apply (kL ≫ f).op (𝟙 U)
      rw [← h1, Category.comp_id]
      have h3 : e.inv.app (op L) (R.space.map kL.op (pt R.space ra)) = kL ≫ f :=
        e.inv.naturality_apply kL.op (pt R.space ra)
      rw [← h3]
      exact congrArg (fun η => η.app (op L) (R.space.map kL.op (pt R.space ra))) e.inv_hom_id
    refine Quot.sound ⟨L, ⟨fp.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩, iL, kL, ⟨?_⟩⟩
    let rU : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨op U⟩ := ⟨⟨e.hom.app (op U) (𝟙 U)⟩⟩
    have := R.isEquivalence (op L)
    have hL1 : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} π t).map iL.op.toLoc).toFunctor.obj
        (((TauCeti.Stack.twoFiberProduct.{u + 1, u} π t).map (U.fromSpecResidueField (f s0)).op.toLoc).toFunctor.obj
          ((R.equiv (op U)).obj rU)) ≅
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} π t).map (iL ≫ U.fromSpecResidueField (f s0)).op.toLoc).toFunctor.obj
          ((R.equiv (op U)).obj rU) :=
      ((Cat.Hom.toNatIso ((TauCeti.Stack.twoFiberProduct.{u + 1, u} π t).mapComp (U.fromSpecResidueField (f s0)).op.toLoc iL.op.toLoc)).app _).symm
    have hL2 : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} π t).map (iL ≫ U.fromSpecResidueField (f s0)).op.toLoc).toFunctor.obj
        ((R.equiv (op U)).obj rU) ≅
        (R.equiv (op L)).obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map (iL ≫ U.fromSpecResidueField (f s0)).op.toLoc).toFunctor.obj rU) :=
      ((R.naturality (iL ≫ U.fromSpecResidueField (f s0)).op).app rU).symm
    have hL3 : (R.equiv (op L)).obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map (iL ≫ U.fromSpecResidueField (f s0)).op.toLoc).toFunctor.obj rU) ≅
        (R.equiv (op L)).obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map kL.op.toLoc).toFunctor.obj ra) :=
      (R.equiv (op L)).mapIso (eqToIso (hpt_eq hR_eq))
    have hL4 : (R.equiv (op L)).obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map kL.op.toLoc).toFunctor.obj ra) ≅
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} π t).map kL.op.toLoc).toFunctor.obj ((R.equiv (op fp.S)).obj ra) :=
      (R.naturality kL.op).app ra
    have hL5 : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} π t).map kL.op.toLoc).toFunctor.obj ((R.equiv (op fp.S)).obj ra) ≅
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} π t).map kL.op.toLoc).toFunctor.obj fp.x :=
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} π t).map kL.op.toLoc).toFunctor.mapIso
        ((R.equiv (op fp.S)).asEquivalence.counitIso.app fp.x)
    exact hL1 ≪≫ hL2 ≪≫ hL3 ≪≫ hL4 ≪≫ hL5
  have hcont_to : Continuous toFun :=
    continuous_iSup_rng (i := U) (continuous_iSup_rng (i := φ) continuous_coinduced_rng)
  have hcont_inv : Continuous invFun := by
    refine continuous_iSup_dom.2 fun V => continuous_iSup_dom.2 fun p =>
      continuous_coinduced_dom.2 ?_
    let u : V ⟶ U := yoneda.preimage (aROf V p ≫ e.inv)
    have hfun : invFun ∘ StackPoints.ofScheme p = u := by
      ext y
      have := R.isEquivalence (op (Spec (V.residueField y)))
      have := R.isEquivalence (op V)
      let fy : Spec (V.residueField y) ⟶ V := V.fromSpecResidueField y
      let cV := (p.app ⟨op V⟩).toFunctor.obj ⟨⟨𝟙 V⟩⟩
      let rV := (R.equiv (op V)).asEquivalence.inverse.obj cV
      let cK := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π t fy.op).obj cV
      let rK := (R.equiv (op (Spec (V.residueField y)))).asEquivalence.inverse.obj cK
      have hiso : (R.equiv (op (Spec (V.residueField y)))).obj
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map fy.op.toLoc).toFunctor.obj rV) ≅
          (R.equiv (op (Spec (V.residueField y)))).obj rK :=
        (R.naturality fy.op).app rV ≪≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π t fy.op).mapIso ((R.equiv (op V)).asEquivalence.counitIso.app cV) ≪≫
          ((R.equiv (op (Spec (V.residueField y)))).asEquivalence.counitIso.app cK).symm
      have hr : R.space.map fy.op (pt R.space rV) = pt R.space rK :=
        hom_eq R.space ((R.equiv (op (Spec (V.residueField y)))).preimage hiso.hom)
      have hu : (e.inv.app (op V) (pt R.space rV) : V ⟶ U) = u := by
        have h1 : (yoneda.map u).app (op V) (𝟙 V) = (aROf V p ≫ e.inv).app (op V) (𝟙 V) :=
          congrArg (fun η => η.app (op V) (𝟙 V)) (yoneda.map_preimage (aROf V p ≫ e.inv))
        exact h1.symm.trans (Category.id_comp u)
      let fmor : Spec (V.residueField y) ⟶ U :=
        e.inv.app (op (Spec (V.residueField y))) (pt R.space rK)
      have hmor : fmor = fy ≫ u := by
        dsimp only [fmor]
        rw [← hr, ← hu]
        exact e.inv.naturality_apply fy.op (pt R.space rV)
      change fmor _ = u y
      rw [hmor, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    rw [hfun]
    exact u.continuous
  let ψ : U ≃ₜ StackPoints (twoFibreProductStack π t) :=
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }
  obtain ⟨eT, -, heT_inv⟩ := closedInclusion_schemeHomeo T
  refine ⟨ψ, eT, ?_⟩
  have hpT_spec := (Classical.choose_spec (points_map_continuous (X := twoFibreProductStack π t)
    (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π t))).2
  ext z
  have hz : z = ψ (ψ.symm z) := (ψ.apply_symm_apply z).symm
  conv_lhs => rw [hz]
  change Classical.choose (points_map_continuous (X := twoFibreProductStack π t)
    (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π t))
    (dmFiniteTypeProperStacks.pointOfScheme (twoFibreProductStack π t) U φ (ψ.symm z)) =
    eT (g (ψ.symm z))
  rw [hpT_spec U φ (ψ.symm z)]
  apply eT.symm.injective
  rw [Homeomorph.symm_apply_apply]
  change eT.symm (StackPoints.ofScheme (φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π t)) (ψ.symm z)) =
    g (ψ.symm z)
  rw [heT_inv U (φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π t)) (ψ.symm z)]
  have hpre : yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
      (φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π t))) = g := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    ext b f
    exact congrArg (fun η => η.app b f) hg
  exact congrArg (fun k : U ⟶ T => k (ψ.symm z)) hpre

end HodgeAtoms.Stack

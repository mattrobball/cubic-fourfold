module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality
import TauCeti.CategoryTheory.EquivalenceRelation
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Subcategory

@[expose] public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For any scheme `S`, the canonical map `S → |h_S|` sending `s` to the point of `𝟙 h_S` at `s`
is a homeomorphism `S ≃ₜ |h_S|` whose inverse sends `|h_V ⟶ h_S|` at `y` to the image of `y`
under the corresponding morphism of schemes `V ⟶ S`. -/
theorem closedInclusion_schemeHomeo (S : Scheme.{u}) :
    ∃ e : S ≃ₜ StackPoints (schemeStack S),
      (∀ s : S, e s = StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) s) ∧
      (∀ (V : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack V) (schemeStack S)) (y : V),
        e.symm (StackPoints.ofScheme p y) = (yoneda.preimage (homOfStrongTrans p)) y) := by
  have hFieldSub : ∀ {L : Scheme.{u}}, IsSpecOfField L → Subsingleton L ∧ Nonempty L := by
    intro L hL
    obtain ⟨K, hK, ⟨eK⟩⟩ := hL
    let _ := hK.toField
    let eK : L ≅ Spec (CommRingCat.of K) := eK
    refine ⟨⟨fun x y => ?_⟩, ⟨eK.inv default⟩⟩
    rw [← Scheme.hom_inv_apply eK x, ← Scheme.hom_inv_apply eK y,
      Subsingleton.elim (eK.hom x) (eK.hom y)]
  have hpt_eq : ∀ {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩},
      pt F x = pt F y → x = y := by
    intro F b x y h
    rcases x with ⟨⟨fx⟩⟩
    rcases y with ⟨⟨fy⟩⟩
    exact congrArg (fun g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (F.obj b)))) h
  let idS : StackInGroupoids.Hom (schemeStack S) (schemeStack S) :=
    Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor
  let toFun : S → StackPoints (schemeStack S) := StackPoints.ofScheme idS
  let invFun : StackPoints (schemeStack S) → S := fun z =>
    Quot.liftOn z
      (fun fp =>
        let f : fp.S ⟶ S := pt (yoneda.obj S) fp.x
        f (Classical.choice (hFieldSub fp.isSpecOfField).2))
      (by
        rintro a b ⟨L, hL, i, k, ⟨e⟩⟩
        let ptL : L := Classical.choice (hFieldSub hL).2
        have hi : i ptL = Classical.choice (hFieldSub a.isSpecOfField).2 :=
          (hFieldSub a.isSpecOfField).1.elim _ _
        have hk : k ptL = Classical.choice (hFieldSub b.isSpecOfField).2 :=
          (hFieldSub b.isSpecOfField).1.elim _ _
        let fa : a.S ⟶ S := pt (yoneda.obj S) a.x
        let fb : b.S ⟶ S := pt (yoneda.obj S) b.x
        have heq : i ≫ fa = k ≫ fb := hom_eq (yoneda.obj S) e.hom
        change fa (Classical.choice (hFieldSub a.isSpecOfField).2) =
          fb (Classical.choice (hFieldSub b.isSpecOfField).2)
        rw [← hi, ← hk, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, heq])
  have hinv_ofScheme : ∀ (V : Scheme.{u})
      (p : StackInGroupoids.Hom (schemeStack V) (schemeStack S)) (y : V),
      invFun (StackPoints.ofScheme p y) = (yoneda.preimage (homOfStrongTrans p)) y := by
    intro V p y
    let v : V ⟶ S := yoneda.preimage (homOfStrongTrans p)
    let fV : V ⟶ S := pt (yoneda.obj S) ((p.app ⟨op V⟩).toFunctor.obj ⟨⟨𝟙 V⟩⟩)
    have hv : fV = v := by
      have h1 : (yoneda.map v).app (op V) (𝟙 V) = (homOfStrongTrans p).app (op V) (𝟙 V) :=
        congrArg (fun η => η.app (op V) (𝟙 V)) (yoneda.map_preimage (homOfStrongTrans p))
      exact h1.symm.trans (Category.id_comp v)
    change (V.fromSpecResidueField y ≫ fV) _ = v y
    rw [hv, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  have hleft : Function.LeftInverse invFun toFun := by
    intro s
    have h1 := hinv_ofScheme S idS s
    have h2 : yoneda.preimage (homOfStrongTrans (X := yoneda.obj S) (Y := yoneda.obj S) idS) = 𝟙 S := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage, yoneda.map_id]
      ext b f
      rfl
    change invFun (StackPoints.ofScheme idS s) = s
    rw [h1, h2]
    simp
  have hright : Function.RightInverse invFun toFun := by
    intro z
    refine Quot.inductionOn z fun fp => ?_
    let f : fp.S ⟶ S := pt (yoneda.obj S) fp.x
    let s0 : fp.S := Classical.choice (hFieldSub fp.isSpecOfField).2
    have hinv_fp : invFun (Quot.mk _ fp) = f s0 := rfl
    change toFun (invFun (Quot.mk _ fp)) = Quot.mk _ fp
    rw [hinv_fp]
    let L := Spec (fp.S.residueField s0)
    let iL : L ⟶ Spec (S.residueField (f s0)) := Spec.map (f.residueFieldMap s0)
    let kL : L ⟶ fp.S := fp.S.fromSpecResidueField s0
    have hEqObj :
        ((schemeStack S).toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj
          (((schemeStack S).toSchPseudofunctor.map (S.fromSpecResidueField (f s0)).op.toLoc).toFunctor.obj
            ((idS.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩)) =
        ((schemeStack S).toSchPseudofunctor.map kL.op.toLoc).toFunctor.obj fp.x := by
      apply hpt_eq
      change iL ≫ (S.fromSpecResidueField (f s0) ≫ 𝟙 S) = kL ≫ f
      rw [Category.comp_id]
      exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f s0
    exact Quot.sound ⟨L, ⟨fp.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      iL, kL, ⟨eqToIso hEqObj⟩⟩
  have hcont_to : Continuous toFun :=
    continuous_iSup_rng (i := S) (continuous_iSup_rng (i := idS) continuous_coinduced_rng)
  have hcont_inv : Continuous invFun := by
    refine continuous_iSup_dom.2 fun V => continuous_iSup_dom.2 fun p =>
      continuous_coinduced_dom.2 ?_
    have hfun : invFun ∘ StackPoints.ofScheme p = (yoneda.preimage (homOfStrongTrans p)) :=
      funext (hinv_ofScheme V p)
    rw [hfun]
    exact (yoneda.preimage (homOfStrongTrans p)).continuous
  exact ⟨{ toFun := toFun
           invFun := invFun
           left_inv := hleft
           right_inv := hright
           continuous_toFun := hcont_to
           continuous_invFun := hcont_inv },
         fun _ => rfl, hinv_ofScheme⟩

/-- For a closed immersion `ι : W ⟶ X` of stacks in groupoids, a scheme `T`, and a morphism
`t : h_T ⟶ X`, the continuous point-space map `|W ×_X h_T| → |h_T|` of the second projection
factors through a closed immersion of schemes `j : U_T ⟶ T` via homeomorphisms
`U_T ≃ₜ |W ×_X h_T|` and `T ≃ₜ |h_T|`. -/
theorem closedInclusion_fibFactor {W X : StackInGroupoids.{u}}
    (ι : StackInGroupoids.Hom W X) (hclosed : IsClosedImmersion (X := W) (Y := X) ι)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) :
    ∃ (U_T : Scheme.{u}) (j : U_T ⟶ T)
      (ψ : U_T ≃ₜ StackPoints (twoFibreProductStack ι t))
      (eT : T ≃ₜ StackPoints (schemeStack T)),
      AlgebraicGeometry.IsClosedImmersion j ∧
      (Classical.choose (points_map_continuous (X := twoFibreProductStack ι t)
        (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ι t)) :
          StackPoints (twoFibreProductStack ι t) → StackPoints (schemeStack T)) =
        eT ∘ j ∘ ψ.symm := by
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
  obtain ⟨R, hRclosed⟩ := hclosed.2.2 T t
  obtain ⟨U_T, j, fst, hpb⟩ := hRclosed.1 (𝟙 (yoneda.obj T))
  have hj : AlgebraicGeometry.IsClosedImmersion j :=
    hRclosed.2 (𝟙 (yoneda.obj T)) fst j hpb
  have hfst : IsIso fst := hpb.isIso_fst_of_isIso
  let e : yoneda.obj U_T ≅ R.space := asIso fst
  have he : e.hom ≫ R.toBase = yoneda.map j := by simpa [e, asIso_hom] using hpb.w
  have hthin : ∀ (b : Scheme.{u}ᵒᵖ)
      {c₁ c₂ : CategoricalPullback (ι.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor}
      (k₁ k₂ : c₁ ⟶ c₂), k₁ = k₂ := by
    intro b c₁ c₂ k₁ k₂
    have := R.isEquivalence b
    exact (R.equiv b).asEquivalence.inverse.map_injective (subDisc _ _)
  let eMap := HodgeAtoms.Stack.ofPresheafHom e.hom
  let φ : StackInGroupoids.Hom (schemeStack U_T) (twoFibreProductStack ι t) :=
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
  let aROf (V : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack V) (twoFibreProductStack ι t)) :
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
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ι t u).obj ((R.equiv b).obj r) :=
          (R.naturality u).app r
        have h2 : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ι t u).obj ((R.equiv b).obj r) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ι t u).obj ((p.app ⟨b⟩).toFunctor.obj x) :=
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ι t u).mapIso ((R.equiv b).asEquivalence.counitIso.app _)
        have h3 : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ι t u).obj ((p.app ⟨b⟩).toFunctor.obj x) ≅
            (p.app ⟨b'⟩).toFunctor.obj ⟨⟨u.unop ≫ g⟩⟩ :=
          ((Cat.Hom.toNatIso (p.naturality u.toLoc)).app x).symm
        have h4 : (p.app ⟨b'⟩).toFunctor.obj ⟨⟨u.unop ≫ g⟩⟩ ≅ (R.equiv b').obj r' :=
          ((R.equiv b').asEquivalence.counitIso.app _).symm
        exact (hom_eq R.space ((R.equiv b').preimage (h1 ≪≫ h2 ≪≫ h3 ≪≫ h4).hom)).symm }
  let toFun : U_T → StackPoints (twoFibreProductStack ι t) := StackPoints.ofScheme φ
  let invFun : StackPoints (twoFibreProductStack ι t) → U_T := fun z =>
    Quot.liftOn z
      (fun fp =>
        have := R.isEquivalence (op fp.S)
        let f : fp.S ⟶ U_T :=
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
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ι t i.op).mapIso ((R.equiv (op a.S)).asEquivalence.counitIso.app a.x) ≪≫
            iso ≪≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ι t k.op).mapIso ((R.equiv (op b.S)).asEquivalence.counitIso.app b.x)).symm ≪≫
            ((R.naturality k.op).app rb).symm
        have hR : R.space.map i.op (pt R.space ra) = R.space.map k.op (pt R.space rb) :=
          hom_eq R.space ((R.equiv (op L)).preimage h1.hom)
        let fa : a.S ⟶ U_T := e.inv.app (op a.S) (pt R.space ra)
        let fb : b.S ⟶ U_T := e.inv.app (op b.S) (pt R.space rb)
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
    have := R.isEquivalence (op (Spec (U_T.residueField x)))
    have := R.isEquivalence (op U_T)
    let fx : Spec (U_T.residueField x) ⟶ U_T := U_T.fromSpecResidueField x
    let r0 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨op U_T⟩ := ⟨⟨e.hom.app (op U_T) (𝟙 U_T)⟩⟩
    let r1 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨op (Spec (U_T.residueField x))⟩ :=
      ⟨⟨R.space.map fx.op (e.hom.app (op U_T) (𝟙 U_T))⟩⟩
    let c := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ι t fx.op).obj ((R.equiv (op U_T)).obj r0)
    have hiso : (R.equiv (op (Spec (U_T.residueField x)))).obj r1 ≅
        (R.equiv (op (Spec (U_T.residueField x)))).obj
          ((R.equiv (op (Spec (U_T.residueField x)))).asEquivalence.inverse.obj c) :=
      (R.naturality fx.op).app r0 ≪≫
        ((R.equiv (op (Spec (U_T.residueField x)))).asEquivalence.counitIso.app c).symm
    have hr : R.space.map fx.op (e.hom.app (op U_T) (𝟙 U_T)) =
        pt R.space ((R.equiv (op (Spec (U_T.residueField x)))).asEquivalence.inverse.obj c) :=
      hom_eq R.space ((R.equiv (op (Spec (U_T.residueField x)))).preimage hiso.hom)
    let fmor : Spec (U_T.residueField x) ⟶ U_T :=
      e.inv.app (op (Spec (U_T.residueField x)))
        (pt R.space ((R.equiv (op (Spec (U_T.residueField x)))).asEquivalence.inverse.obj c))
    have hmor : fmor = fx := by
      dsimp only [fmor]
      rw [← hr]
      have h1 : e.inv.app (op (Spec (U_T.residueField x)))
          (R.space.map fx.op (e.hom.app (op U_T) (𝟙 U_T))) =
          fx ≫ (e.inv.app (op U_T) (e.hom.app (op U_T) (𝟙 U_T)) : U_T ⟶ U_T) :=
        e.inv.naturality_apply fx.op (e.hom.app (op U_T) (𝟙 U_T))
      rw [h1]
      have h2 : (e.inv.app (op U_T) (e.hom.app (op U_T) (𝟙 U_T)) : U_T ⟶ U_T) = 𝟙 U_T :=
        congrArg (fun η => η.app (op U_T) (𝟙 U_T)) e.hom_inv_id
      rw [h2, Category.comp_id]
    change fmor _ = x
    rw [hmor]
    exact Scheme.fromSpecResidueField_apply x _
  have hright : Function.RightInverse invFun toFun := by
    intro z
    refine Quot.inductionOn z fun fp => ?_
    have := R.isEquivalence (op fp.S)
    let ra := (R.equiv (op fp.S)).asEquivalence.inverse.obj fp.x
    let f : fp.S ⟶ U_T := e.inv.app (op fp.S) (pt R.space ra)
    let s0 : fp.S := Classical.choice (hFieldSub fp.isSpecOfField).2
    have hinv_fp : invFun (Quot.mk _ fp) = f s0 := rfl
    change toFun (invFun (Quot.mk _ fp)) = Quot.mk _ fp
    rw [hinv_fp]
    let L := Spec (fp.S.residueField s0)
    let iL : L ⟶ Spec (U_T.residueField (f s0)) := Spec.map (f.residueFieldMap s0)
    let kL : L ⟶ fp.S := fp.S.fromSpecResidueField s0
    have hcomm : iL ≫ U_T.fromSpecResidueField (f s0) = kL ≫ f :=
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f s0
    have hR_eq : R.space.map (iL ≫ U_T.fromSpecResidueField (f s0)).op (e.hom.app (op U_T) (𝟙 U_T)) =
        R.space.map kL.op (pt R.space ra) := by
      rw [hcomm]
      have h1 : e.hom.app (op L) ((kL ≫ f) ≫ 𝟙 U_T) =
          R.space.map (kL ≫ f).op (e.hom.app (op U_T) (𝟙 U_T)) :=
        e.hom.naturality_apply (kL ≫ f).op (𝟙 U_T)
      rw [← h1, Category.comp_id]
      have h3 : e.inv.app (op L) (R.space.map kL.op (pt R.space ra)) = kL ≫ f :=
        e.inv.naturality_apply kL.op (pt R.space ra)
      rw [← h3]
      exact congrArg (fun η => η.app (op L) (R.space.map kL.op (pt R.space ra))) e.inv_hom_id
    refine Quot.sound ⟨L, ⟨fp.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩, iL, kL, ⟨?_⟩⟩
    let rU : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨op U_T⟩ := ⟨⟨e.hom.app (op U_T) (𝟙 U_T)⟩⟩
    have := R.isEquivalence (op L)
    have hL1 : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} ι t).map iL.op.toLoc).toFunctor.obj
        (((TauCeti.Stack.twoFiberProduct.{u + 1, u} ι t).map (U_T.fromSpecResidueField (f s0)).op.toLoc).toFunctor.obj
          ((R.equiv (op U_T)).obj rU)) ≅
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} ι t).map (iL ≫ U_T.fromSpecResidueField (f s0)).op.toLoc).toFunctor.obj
          ((R.equiv (op U_T)).obj rU) :=
      ((Cat.Hom.toNatIso ((TauCeti.Stack.twoFiberProduct.{u + 1, u} ι t).mapComp (U_T.fromSpecResidueField (f s0)).op.toLoc iL.op.toLoc)).app _).symm
    have hL2 : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} ι t).map (iL ≫ U_T.fromSpecResidueField (f s0)).op.toLoc).toFunctor.obj
        ((R.equiv (op U_T)).obj rU) ≅
        (R.equiv (op L)).obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map (iL ≫ U_T.fromSpecResidueField (f s0)).op.toLoc).toFunctor.obj rU) :=
      ((R.naturality (iL ≫ U_T.fromSpecResidueField (f s0)).op).app rU).symm
    have hL3 : (R.equiv (op L)).obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map (iL ≫ U_T.fromSpecResidueField (f s0)).op.toLoc).toFunctor.obj rU) ≅
        (R.equiv (op L)).obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map kL.op.toLoc).toFunctor.obj ra) :=
      (R.equiv (op L)).mapIso (eqToIso (hpt_eq hR_eq))
    have hL4 : (R.equiv (op L)).obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map kL.op.toLoc).toFunctor.obj ra) ≅
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} ι t).map kL.op.toLoc).toFunctor.obj ((R.equiv (op fp.S)).obj ra) :=
      (R.naturality kL.op).app ra
    have hL5 : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} ι t).map kL.op.toLoc).toFunctor.obj ((R.equiv (op fp.S)).obj ra) ≅
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} ι t).map kL.op.toLoc).toFunctor.obj fp.x :=
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} ι t).map kL.op.toLoc).toFunctor.mapIso
        ((R.equiv (op fp.S)).asEquivalence.counitIso.app fp.x)
    exact hL1 ≪≫ hL2 ≪≫ hL3 ≪≫ hL4 ≪≫ hL5
  have hcont_to : Continuous toFun :=
    continuous_iSup_rng (i := U_T) (continuous_iSup_rng (i := φ) continuous_coinduced_rng)
  have hcont_inv : Continuous invFun := by
    refine continuous_iSup_dom.2 fun V => continuous_iSup_dom.2 fun p =>
      continuous_coinduced_dom.2 ?_
    let u : V ⟶ U_T := yoneda.preimage (aROf V p ≫ e.inv)
    have hfun : invFun ∘ StackPoints.ofScheme p = u := by
      ext y
      have := R.isEquivalence (op (Spec (V.residueField y)))
      have := R.isEquivalence (op V)
      let fy : Spec (V.residueField y) ⟶ V := V.fromSpecResidueField y
      let cV := (p.app ⟨op V⟩).toFunctor.obj ⟨⟨𝟙 V⟩⟩
      let rV := (R.equiv (op V)).asEquivalence.inverse.obj cV
      let cK := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ι t fy.op).obj cV
      let rK := (R.equiv (op (Spec (V.residueField y)))).asEquivalence.inverse.obj cK
      have hiso : (R.equiv (op (Spec (V.residueField y)))).obj
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map fy.op.toLoc).toFunctor.obj rV) ≅
          (R.equiv (op (Spec (V.residueField y)))).obj rK :=
        (R.naturality fy.op).app rV ≪≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ι t fy.op).mapIso ((R.equiv (op V)).asEquivalence.counitIso.app cV) ≪≫
          ((R.equiv (op (Spec (V.residueField y)))).asEquivalence.counitIso.app cK).symm
      have hr : R.space.map fy.op (pt R.space rV) = pt R.space rK :=
        hom_eq R.space ((R.equiv (op (Spec (V.residueField y)))).preimage hiso.hom)
      have hu : (e.inv.app (op V) (pt R.space rV) : V ⟶ U_T) = u := by
        have h1 : (yoneda.map u).app (op V) (𝟙 V) = (aROf V p ≫ e.inv).app (op V) (𝟙 V) :=
          congrArg (fun η => η.app (op V) (𝟙 V)) (yoneda.map_preimage (aROf V p ≫ e.inv))
        exact h1.symm.trans (Category.id_comp u)
      let fmor : Spec (V.residueField y) ⟶ U_T :=
        e.inv.app (op (Spec (V.residueField y))) (pt R.space rK)
      have hmor : fmor = fy ≫ u := by
        dsimp only [fmor]
        rw [← hr, ← hu]
        exact e.inv.naturality_apply fy.op (pt R.space rV)
      change fmor _ = u y
      rw [hmor, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    rw [hfun]
    exact u.continuous
  let ψ : U_T ≃ₜ StackPoints (twoFibreProductStack ι t) :=
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }
  obtain ⟨eT, -, heT_inv⟩ := closedInclusion_schemeHomeo T
  refine ⟨U_T, j, ψ, eT, hj, ?_⟩
  have hpT_spec := (Classical.choose_spec (points_map_continuous (X := twoFibreProductStack ι t)
    (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ι t))).2
  ext z
  have hz : z = ψ (ψ.symm z) := (ψ.apply_symm_apply z).symm
  conv_lhs => rw [hz]
  change Classical.choose (points_map_continuous (X := twoFibreProductStack ι t)
    (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ι t))
    (dmFiniteTypeProperStacks.pointOfScheme (twoFibreProductStack ι t) U_T φ (ψ.symm z)) =
    eT (j (ψ.symm z))
  rw [hpT_spec U_T φ (ψ.symm z)]
  apply eT.symm.injective
  rw [Homeomorph.symm_apply_apply]
  change eT.symm (StackPoints.ofScheme (φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ι t)) (ψ.symm z)) =
    j (ψ.symm z)
  rw [heT_inv U_T (φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ι t)) (ψ.symm z)]
  have hpre : yoneda.preimage (homOfStrongTrans (X := yoneda.obj U_T) (Y := yoneda.obj T)
      (φ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ι t))) = j := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    ext b f
    exact congrArg (fun η => η.app b f) he
  exact congrArg (fun k : U_T ⟶ T => k (ψ.symm z)) hpre

/-- For a closed immersion `ι : W ⟶ X` of stacks in groupoids, a scheme `T`, a morphism
`t : h_T ⟶ X`, and any smooth atlas `A` of the 2-fibre product `W ×_X h_T`, the composite
morphism of schemes `A.U ⟶ T` is locally of finite type. -/
theorem closedInclusion_smoothAtlas_lft {W X : StackInGroupoids.{u}}
    (ι : StackInGroupoids.Hom W X) (hclosed : IsClosedImmersion (X := W) (Y := X) ι)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X)
    (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} ι t)) :
    LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
      (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ι t)))) := by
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
  obtain ⟨R, hRclosed⟩ := hclosed.2.2 T t
  obtain ⟨U_T, j, fst, hpb⟩ := hRclosed.1 (𝟙 (yoneda.obj T))
  have hj : AlgebraicGeometry.IsClosedImmersion j :=
    hRclosed.2 (𝟙 (yoneda.obj T)) fst j hpb
  have hfst : IsIso fst := hpb.isIso_fst_of_isIso
  let e : yoneda.obj U_T ≅ R.space := asIso fst
  have he : e.hom ≫ R.toBase = yoneda.map j := by simpa [e, asIso_hom] using hpb.w
  have hthin : ∀ (b : Scheme.{u}ᵒᵖ)
      {c₁ c₂ : CategoricalPullback (ι.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor}
      (k₁ k₂ : c₁ ⟶ c₂), k₁ = k₂ := by
    intro b c₁ c₂ k₁ k₂
    have := R.isEquivalence b
    exact (R.equiv b).asEquivalence.inverse.map_injective (subDisc _ _)
  let eMap := HodgeAtoms.Stack.ofPresheafHom e.hom
  let φ : StackInGroupoids.Hom (schemeStack U_T) (twoFibreProductStack ι t) :=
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
        ext x; exact hthin b.as _ _
      naturality_id a := by ext x; exact hthin a.as _ _
      naturality_comp {a b c} u v := by ext x; exact hthin c.as _ _ }
  let aR : yoneda.obj A.U ⟶ R.space :=
    { app b := TypeCat.ofHom fun g =>
        have := R.isEquivalence b
        pt R.space ((R.equiv b).asEquivalence.inverse.obj
          ((A.map.app ⟨b⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (b.unop ⟶ A.U)) from ⟨⟨g⟩⟩)))
      naturality b b' u := by
        ext g
        have := R.isEquivalence b
        have := R.isEquivalence b'
        let x : (schemeStack A.U).toSchPseudofunctor.obj ⟨b⟩ := ⟨⟨g⟩⟩
        let r := (R.equiv b).asEquivalence.inverse.obj ((A.map.app ⟨b⟩).toFunctor.obj x)
        let r' := (R.equiv b').asEquivalence.inverse.obj ((A.map.app ⟨b'⟩).toFunctor.obj ⟨⟨u.unop ≫ g⟩⟩)
        have h1 : (R.equiv b').obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map u.toLoc).toFunctor.obj r) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ι t u).obj ((R.equiv b).obj r) :=
          (R.naturality u).app r
        have h2 : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ι t u).obj ((R.equiv b).obj r) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ι t u).obj ((A.map.app ⟨b⟩).toFunctor.obj x) :=
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ι t u).mapIso ((R.equiv b).asEquivalence.counitIso.app _)
        have h3 : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} ι t u).obj ((A.map.app ⟨b⟩).toFunctor.obj x) ≅
            (A.map.app ⟨b'⟩).toFunctor.obj ⟨⟨u.unop ≫ g⟩⟩ :=
          ((Cat.Hom.toNatIso (A.map.naturality u.toLoc)).app x).symm
        have h4 : (A.map.app ⟨b'⟩).toFunctor.obj ⟨⟨u.unop ≫ g⟩⟩ ≅ (R.equiv b').obj r' :=
          ((R.equiv b').asEquivalence.counitIso.app _).symm
        exact (hom_eq R.space ((R.equiv b').preimage (h1 ≪≫ h2 ≪≫ h3 ≪≫ h4).hom)).symm }
  let u : A.U ⟶ U_T := yoneda.preimage (aR ≫ e.inv)
  have hcomp_eq : u ≫ j = yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
      (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ι t))) := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage, Functor.map_comp]
    have hmap_u : yoneda.map u = aR ≫ e.inv := yoneda.map_preimage (aR ≫ e.inv)
    rw [hmap_u, ← he, Category.assoc, e.inv_hom_id_assoc]
    ext b f
    have := R.isEquivalence b
    let x : (schemeStack A.U).toSchPseudofunctor.obj ⟨b⟩ := ⟨⟨f⟩⟩
    let r := (R.equiv b).asEquivalence.inverse.obj ((A.map.app ⟨b⟩).toFunctor.obj x)
    have hmk : (⟨⟨pt R.space r⟩⟩ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) = r := by
      rcases r with ⟨⟨_⟩⟩; rfl
    change pt (yoneda.obj T) ((R.equiv b).obj ⟨⟨pt R.space r⟩⟩).snd =
      pt (yoneda.obj T) (((A.map.app ⟨b⟩).toFunctor.obj x).snd)
    rw [hmk]
    exact hom_eq (yoneda.obj T) (((R.equiv b).asEquivalence.counitIso.app _).hom.snd)
  rw [← hcomp_eq]
  have : AlgebraicGeometry.IsClosedImmersion j := hj
  have hu_lft : LocallyOfFiniteType u := by
    obtain ⟨RA, π, hSmooth⟩ := A.isSmooth.2.2 U_T φ
    have hmkObj : ∀ (b : Scheme.{u}ᵒᵖ) (f : b.unop ⟶ A.U),
        (A.map.app ⟨b⟩).toFunctor.obj ⟨⟨f⟩⟩ ≅ (φ.app ⟨b⟩).toFunctor.obj ⟨⟨f ≫ u⟩⟩ := by
      intro b f
      have := R.isEquivalence b
      let x : (schemeStack A.U).toSchPseudofunctor.obj ⟨b⟩ := ⟨⟨f⟩⟩
      let r := (R.equiv b).asEquivalence.inverse.obj ((A.map.app ⟨b⟩).toFunctor.obj x)
      have hfu : e.hom.app b (f ≫ u) = pt R.space r := by
        have hmap_u : yoneda.map u ≫ e.hom = aR := by
          rw [yoneda.map_preimage (aR ≫ e.inv), Category.assoc, e.inv_hom_id, Category.comp_id]
        exact congrArg (fun η => η.app b f) hmap_u
      exact ((R.equiv b).asEquivalence.counitIso.app _).symm ≪≫
        (R.equiv b).mapIso (eqToIso (hpt_eq hfu.symm))
    let eA_inv : yoneda.obj A.U ⟶ RA.space :=
      { app b := TypeCat.ofHom fun f =>
          have := RA.isEquivalence b
          pt RA.space ((RA.equiv b).asEquivalence.inverse.obj
            ⟨⟨⟨f⟩⟩, ⟨⟨f ≫ u⟩⟩, hmkObj b f⟩)
        naturality b b' v := by
          ext f
          have := RA.isEquivalence b
          have := RA.isEquivalence b'
          let d : CategoricalPullback (A.map.app ⟨b⟩).toFunctor (φ.app ⟨b⟩).toFunctor :=
            ⟨⟨⟨f⟩⟩, ⟨⟨f ≫ u⟩⟩, hmkObj b f⟩
          let d' : CategoricalPullback (A.map.app ⟨b'⟩).toFunctor (φ.app ⟨b'⟩).toFunctor :=
            ⟨⟨⟨v.unop ≫ f⟩⟩, ⟨⟨(v.unop ≫ f) ≫ u⟩⟩, hmkObj b' (v.unop ≫ f)⟩
          let r := (RA.equiv b).asEquivalence.inverse.obj d
          let r' := (RA.equiv b').asEquivalence.inverse.obj d'
          have hdd' : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map φ v).obj d ≅ d' :=
            CategoricalPullback.mkIso (Iso.refl _) (eqToIso (by
              apply hpt_eq; exact (Category.assoc v.unop f u).symm))
              (hthin b' _ _)
          have hiso : (RA.equiv b').obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} RA.space).map v.toLoc).toFunctor.obj r) ≅
              (RA.equiv b').obj r' :=
            (RA.naturality v).app r ≪≫
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map φ v).mapIso ((RA.equiv b).asEquivalence.counitIso.app d) ≪≫
              hdd' ≪≫ ((RA.equiv b').asEquivalence.counitIso.app d').symm
          exact (hom_eq RA.space ((RA.equiv b').preimage hiso.hom)).symm }
    have heA_lr : RA.toSource ≫ eA_inv = 𝟙 RA.space := by
      ext b x
      have := RA.isEquivalence b
      have := R.isEquivalence b
      let d := (RA.equiv b).obj (show ULift.{u + 1} (Discrete (RA.space.obj b)) from ⟨⟨x⟩⟩)
      let f : b.unop ⟶ A.U := pt (yoneda.obj A.U) d.fst
      let g : b.unop ⟶ U_T := pt (yoneda.obj U_T) d.snd
      have hgf : g = f ≫ u := by
        have h1 : (R.equiv b).obj ⟨⟨e.hom.app b g⟩⟩ ≅ (A.map.app ⟨b⟩).toFunctor.obj ⟨⟨f⟩⟩ :=
          d.iso.symm
        have h2 : e.hom.app b g = pt R.space ((R.equiv b).asEquivalence.inverse.obj
            ((A.map.app ⟨b⟩).toFunctor.obj ⟨⟨f⟩⟩)) := by
          have hiso : (R.equiv b).obj ⟨⟨e.hom.app b g⟩⟩ ≅
              (R.equiv b).obj ((R.equiv b).asEquivalence.inverse.obj ((A.map.app ⟨b⟩).toFunctor.obj ⟨⟨f⟩⟩)) :=
            h1 ≪≫ ((R.equiv b).asEquivalence.counitIso.app _).symm
          exact hom_eq R.space ((R.equiv b).preimage hiso.hom)
        have h3 : (yoneda.map u).app b f = e.inv.app b (pt R.space
            ((R.equiv b).asEquivalence.inverse.obj ((A.map.app ⟨b⟩).toFunctor.obj ⟨⟨f⟩⟩))) := by
          have := congrArg (fun η => η.app b f) (yoneda.map_preimage (aR ≫ e.inv))
          exact this
        change g = (yoneda.map u).app b f
        rw [h3, ← h2]
        exact (congrArg (fun η => η.app b g) e.hom_inv_id).symm
      let d' : CategoricalPullback (A.map.app ⟨b⟩).toFunctor (φ.app ⟨b⟩).toFunctor :=
        ⟨⟨⟨f⟩⟩, ⟨⟨f ≫ u⟩⟩, hmkObj b f⟩
      have hdd' : d ≅ d' :=
        CategoricalPullback.mkIso (eqToIso (hpt_eq (rfl : pt (yoneda.obj A.U) d.fst = pt (yoneda.obj A.U) d'.fst)))
          (eqToIso (hpt_eq hgf)) (hthin b _ _)
      have hiso : (RA.equiv b).obj ⟨⟨x⟩⟩ ≅ (RA.equiv b).obj ((RA.equiv b).asEquivalence.inverse.obj d') :=
        hdd' ≪≫ ((RA.equiv b).asEquivalence.counitIso.app d').symm
      exact (hom_eq RA.space ((RA.equiv b).preimage hiso.hom)).symm
    have heA_rl : eA_inv ≫ RA.toSource = 𝟙 (yoneda.obj A.U) := by
      ext b f
      have := RA.isEquivalence b
      let d' : CategoricalPullback (A.map.app ⟨b⟩).toFunctor (φ.app ⟨b⟩).toFunctor :=
        ⟨⟨⟨f⟩⟩, ⟨⟨f ≫ u⟩⟩, hmkObj b f⟩
      let r' := (RA.equiv b).asEquivalence.inverse.obj d'
      have hmk : (⟨⟨pt RA.space r'⟩⟩ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} RA.space).obj ⟨b⟩) = r' := by
        rcases r' with ⟨⟨_⟩⟩; rfl
      change pt (yoneda.obj A.U) ((RA.equiv b).obj ⟨⟨pt RA.space r'⟩⟩).fst = f
      rw [hmk]
      exact hom_eq (yoneda.obj A.U) (((RA.equiv b).asEquivalence.counitIso.app d').hom.fst)
    let eA : RA.space ≅ yoneda.obj A.U := ⟨RA.toSource, eA_inv, heA_lr, heA_rl⟩
    have heA_base : eA.inv ≫ RA.toBase = yoneda.map u := by
      ext b f
      have := RA.isEquivalence b
      let d' : CategoricalPullback (A.map.app ⟨b⟩).toFunctor (φ.app ⟨b⟩).toFunctor :=
        ⟨⟨⟨f⟩⟩, ⟨⟨f ≫ u⟩⟩, hmkObj b f⟩
      let r' := (RA.equiv b).asEquivalence.inverse.obj d'
      have hmk : (⟨⟨pt RA.space r'⟩⟩ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} RA.space).obj ⟨b⟩) = r' := by
        rcases r' with ⟨⟨_⟩⟩; rfl
      change pt (yoneda.obj U_T) ((RA.equiv b).obj ⟨⟨pt RA.space r'⟩⟩).snd = f ≫ u
      rw [hmk]
      exact hom_eq (yoneda.obj U_T) (((RA.equiv b).asEquivalence.counitIso.app d').hom.snd)
    let q_et : π.U ⟶ A.U := yoneda.preimage (π.a ≫ eA.hom)
    have hpb_q : IsPullback (𝟙 (yoneda.obj π.U)) (yoneda.map q_et) π.a eA.inv := by
      have : IsIso eA.inv := eA.isIso_inv
      exact IsPullback.of_horiz_isIso (CommSq.mk (by simp [q_et]))
    have hq_et_etale : Etale q_et :=
      π.isEtaleAtlas.etale.2 eA.inv (𝟙 (yoneda.obj π.U)) q_et hpb_q
    have hq_et_surj : Surjective q_et :=
      π.isEtaleAtlas.surjective.2 eA.inv (𝟙 (yoneda.obj π.U)) q_et hpb_q
    have hq_comp : q_et ≫ u = yoneda.preimage (π.a ≫ RA.toBase) := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage, Functor.map_comp, yoneda.map_preimage, ← heA_base,
        Category.assoc, eA.hom_inv_id_assoc]
    have hq_lft : LocallyOfFiniteType (q_et ≫ u) := by
      rw [hq_comp]
      have : Smooth (yoneda.preimage (π.a ≫ RA.toBase)) := hSmooth
      infer_instance
    exact locallyOfFiniteType_of_etale_surjective_comp π.U A.U U_T q_et u
      hq_et_etale hq_et_surj hq_lft
  infer_instance

/-- For any morphism `ι : W ⟶ X` of stacks in groupoids that is fibrewise fully faithful, there
exists a relative diagonal `δ : W ⟶ W ×_X W` compatible with the two projections and the
comparison 2-morphism such that `δ` is proper (`IsProperStack δ`). -/
theorem closedInclusion_relativeDiag_proper {W X : StackInGroupoids.{u}}
    (ι : StackInGroupoids.Hom W X)
    (hff : ∀ b : Scheme.{u}ᵒᵖ, (ι.app ⟨b⟩).toFunctor.FullyFaithful) :
    ∃ (δ : W.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} ι ι)
      (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ι ι ≅ 𝟙 W.toSchPseudofunctor)
      (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ι ι ≅ 𝟙 W.toSchPseudofunctor),
      eA.hom ▷ ι = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ι ι) ι).hom ≫
        δ ◁ (twoFibreProductComm.{u, u + 1} ι ι).hom ≫
          (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ι ι) ι).inv ≫ eB.hom ▷ ι ∧
      IsProperStack δ := by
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
  obtain ⟨δ, eA, eB, hcompat⟩ :=
    (twoFibreProduct_universal.{u, u + 1} ι ι W.toSchPseudofunctor).1
      (𝟙 _) (𝟙 _) (Iso.refl _)
  have hcompat' : eA.hom ▷ ι = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ι ι) ι).hom ≫
      δ ◁ (twoFibreProductComm.{u, u + 1} ι ι).hom ≫
        (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ι ι) ι).inv ≫ eB.hom ▷ ι :=
    (Category.comp_id _).symm.trans hcompat
  refine ⟨δ, eA, eB, hcompat', ?_⟩
  refine ⟨W.isGroupoid,
    twoFibreProduct_isGroupoid.{u, u + 1} ι ι W.isGroupoid W.isGroupoid, ?_⟩
  intro T t
  let eA_b (b : Scheme.{u}ᵒᵖ) :
      (δ.app ⟨b⟩).toFunctor ⋙ ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ι ι).app ⟨b⟩).toFunctor ≅ 𝟭 _ :=
    NatIso.ofComponents
      (fun w =>
        { hom := (eA.hom.as.app ⟨b⟩).toNatTrans.app w
          inv := (eA.inv.as.app ⟨b⟩).toNatTrans.app w
          hom_inv_id := congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app w) eA.hom_inv_id
          inv_hom_id := congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app w) eA.inv_hom_id })
      (fun f => (eA.hom.as.app ⟨b⟩).toNatTrans.naturality f)
  let eB_b (b : Scheme.{u}ᵒᵖ) :
      (δ.app ⟨b⟩).toFunctor ⋙ ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ι ι).app ⟨b⟩).toFunctor ≅ 𝟭 _ :=
    NatIso.ofComponents
      (fun w =>
        { hom := (eB.hom.as.app ⟨b⟩).toNatTrans.app w
          inv := (eB.inv.as.app ⟨b⟩).toNatTrans.app w
          hom_inv_id := congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app w) eB.hom_inv_id
          inv_hom_id := congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app w) eB.inv_hom_id })
      (fun f => (eB.hom.as.app ⟨b⟩).toNatTrans.naturality f)
  have hcompat_app : ∀ (b : Scheme.{u}ᵒᵖ) (w : W.toSchPseudofunctor.obj ⟨b⟩),
      (ι.app ⟨b⟩).toFunctor.map ((eA_b b).hom.app w) =
        ((δ.app ⟨b⟩).toFunctor.obj w).iso.hom ≫
          (ι.app ⟨b⟩).toFunctor.map ((eB_b b).hom.app w) := by
    intro b w
    have h : (ι.app ⟨b⟩).toFunctor.map ((eA.hom.as.app ⟨b⟩).toNatTrans.app w) =
        𝟙 _ ≫ ((δ.app ⟨b⟩).toFunctor.obj w).iso.hom ≫ 𝟙 _ ≫
          (ι.app ⟨b⟩).toFunctor.map ((eB.hom.as.app ⟨b⟩).toNatTrans.app w) :=
      congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app w) hcompat'
    simp only [Category.id_comp] at h
    exact h
  let mkIsoDiag (b : Scheme.{u}ᵒᵖ)
      (c : CategoricalPullback (ι.app ⟨b⟩).toFunctor (ι.app ⟨b⟩).toFunctor) :
      (δ.app ⟨b⟩).toFunctor.obj c.fst ≅ c :=
    CategoricalPullback.mkIso ((eA_b b).app c.fst)
      ((eB_b b).app c.fst ≪≫ (hff b).preimageIso c.iso) (by
        let F := (ι.app ⟨b⟩).toFunctor
        have hcomp := F.map_comp ((eB_b b).hom.app c.fst) (((hff b).preimageIso c.iso).hom)
        have hpre : F.map (((hff b).preimageIso c.iso).hom) = c.iso.hom :=
          (hff b).map_preimage c.iso.hom
        exact (congrArg (· ≫ c.iso.hom) (hcompat_app b c.fst)).trans
          ((Category.assoc _ _ _).trans
            (congrArg (((δ.app ⟨b⟩).toFunctor.obj c.fst).iso.hom ≫ ·)
              ((congrArg (_ ≫ ·) hpre.symm).trans hcomp.symm))))
  let equivFun (b : Scheme.{u}ᵒᵖ) :
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨b⟩ ⥤
        CategoricalPullback (δ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { obj x :=
        let c := (t.app ⟨b⟩).toFunctor.obj x
        ⟨c.fst, x, mkIsoDiag b c⟩
      map {x y} k := by
        rcases x with ⟨⟨x⟩⟩
        rcases y with ⟨⟨y⟩⟩
        rcases k with ⟨⟨⟨rfl⟩⟩⟩
        exact 𝟙 _
      map_id x := by rcases x with ⟨⟨x⟩⟩; rfl
      map_comp {x y z} f g := by
        rcases x with ⟨⟨x⟩⟩
        rcases y with ⟨⟨y⟩⟩
        rcases z with ⟨⟨z⟩⟩
        rcases f with ⟨⟨⟨rfl⟩⟩⟩
        rcases g with ⟨⟨⟨rfl⟩⟩⟩
        exact (Category.id_comp _).symm }
  let hdiag_counit (b : Scheme.{u}ᵒᵖ)
      (d : CategoricalPullback (δ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
      (equivFun b).obj d.snd ≅ d := by
    let c : CategoricalPullback (ι.app ⟨b⟩).toFunctor (ι.app ⟨b⟩).toFunctor :=
      (t.app ⟨b⟩).toFunctor.obj d.snd
    let g : c.fst ≅ d.fst :=
      (CategoricalPullback.π₁ (ι.app ⟨b⟩).toFunctor (ι.app ⟨b⟩).toFunctor).mapIso d.iso.symm ≪≫
        (eA_b b).app d.fst
    refine CategoricalPullback.mkIso g (Iso.refl _) ?_
    have hfst_eq : ((δ.app ⟨b⟩).toFunctor.map g.hom).fst ≫ d.iso.hom.fst =
        (mkIsoDiag b c).hom.fst := by
      have hnat := (eA_b b).hom.naturality g.hom
      change ((δ.app ⟨b⟩).toFunctor.map g.hom).fst ≫ (eA_b b).hom.app d.fst =
        (eA_b b).hom.app c.fst ≫ (d.iso.inv.fst ≫ (eA_b b).hom.app d.fst) at hnat
      have h1 : ((δ.app ⟨b⟩).toFunctor.map g.hom).fst = (eA_b b).hom.app c.fst ≫ d.iso.inv.fst :=
        (cancel_mono ((eA_b b).hom.app d.fst)).mp (hnat.trans (Category.assoc _ _ _).symm)
      rw [h1]
      have hinv : d.iso.inv.fst ≫ d.iso.hom.fst = 𝟙 _ :=
        congrArg CategoricalPullback.Hom.fst d.iso.inv_hom_id
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hinv).trans (Category.comp_id _))
    apply CategoricalPullback.hom_ext
    · change ((δ.app ⟨b⟩).toFunctor.map g.hom).fst ≫ d.iso.hom.fst =
        (mkIsoDiag b c).hom.fst ≫ ((t.app ⟨b⟩).toFunctor.map (𝟙 d.snd)).fst
      rw [CategoryTheory.Functor.map_id]
      exact hfst_eq.trans (Category.comp_id _).symm
    · apply (hff b).map_injective
      change (ι.app ⟨b⟩).toFunctor.map (((δ.app ⟨b⟩).toFunctor.map g.hom).snd ≫ d.iso.hom.snd) =
        (ι.app ⟨b⟩).toFunctor.map ((mkIsoDiag b c).hom.snd ≫ ((t.app ⟨b⟩).toFunctor.map (𝟙 d.snd)).snd)
      rw [CategoryTheory.Functor.map_id]
      have hcomp_id : (mkIsoDiag b c).hom.snd ≫ 𝟙 c.snd = (mkIsoDiag b c).hom.snd :=
        Category.comp_id _
      change (ι.app ⟨b⟩).toFunctor.map (((δ.app ⟨b⟩).toFunctor.map g.hom).snd ≫ d.iso.hom.snd) =
        (ι.app ⟨b⟩).toFunctor.map ((mkIsoDiag b c).hom.snd ≫ 𝟙 c.snd)
      rw [hcomp_id, CategoryTheory.Functor.map_comp]
      have hw1 := ((δ.app ⟨b⟩).toFunctor.map g.hom).w
      have hw2 := d.iso.hom.w
      have hw3 := (mkIsoDiag b c).hom.w
      apply (cancel_epi ((δ.app ⟨b⟩).toFunctor.obj c.fst).iso.hom).mp
      calc ((δ.app ⟨b⟩).toFunctor.obj c.fst).iso.hom ≫
            ((ι.app ⟨b⟩).toFunctor.map ((δ.app ⟨b⟩).toFunctor.map g.hom).snd ≫
              (ι.app ⟨b⟩).toFunctor.map d.iso.hom.snd)
          = (((δ.app ⟨b⟩).toFunctor.obj c.fst).iso.hom ≫
              (ι.app ⟨b⟩).toFunctor.map ((δ.app ⟨b⟩).toFunctor.map g.hom).snd) ≫
              (ι.app ⟨b⟩).toFunctor.map d.iso.hom.snd := (Category.assoc _ _ _).symm
        _ = ((ι.app ⟨b⟩).toFunctor.map ((δ.app ⟨b⟩).toFunctor.map g.hom).fst ≫
              ((δ.app ⟨b⟩).toFunctor.obj d.fst).iso.hom) ≫
              (ι.app ⟨b⟩).toFunctor.map d.iso.hom.snd := by rw [← hw1]
        _ = (ι.app ⟨b⟩).toFunctor.map ((δ.app ⟨b⟩).toFunctor.map g.hom).fst ≫
              (((δ.app ⟨b⟩).toFunctor.obj d.fst).iso.hom ≫
                (ι.app ⟨b⟩).toFunctor.map d.iso.hom.snd) := Category.assoc _ _ _
        _ = (ι.app ⟨b⟩).toFunctor.map ((δ.app ⟨b⟩).toFunctor.map g.hom).fst ≫
              ((ι.app ⟨b⟩).toFunctor.map d.iso.hom.fst ≫ c.iso.hom) := by rw [← hw2]
        _ = (ι.app ⟨b⟩).toFunctor.map (((δ.app ⟨b⟩).toFunctor.map g.hom).fst ≫ d.iso.hom.fst) ≫
              c.iso.hom := by rw [← Category.assoc, CategoryTheory.Functor.map_comp]
        _ = (ι.app ⟨b⟩).toFunctor.map (mkIsoDiag b c).hom.fst ≫ c.iso.hom := by rw [hfst_eq]
        _ = ((δ.app ⟨b⟩).toFunctor.obj c.fst).iso.hom ≫
              (ι.app ⟨b⟩).toFunctor.map (mkIsoDiag b c).hom.snd := hw3
  have hdiag_equiv (b : Scheme.{u}ᵒᵖ) : (equivFun b).IsEquivalence := by
    let E : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨b⟩ ≌
        CategoricalPullback (δ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { functor := equivFun b
        inverse := CategoricalPullback.π₂ (δ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
        unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => subDisc _ _)
        counitIso := NatIso.ofComponents (fun d => hdiag_counit b d) (by
          intro d₁ d₂ k
          apply CategoricalPullback.hom_ext
          · rcases d₁ with ⟨df1, ⟨⟨ds1⟩⟩, di1⟩
            rcases d₂ with ⟨df2, ⟨⟨ds2⟩⟩, di2⟩
            rcases k with ⟨kf, ks, kw⟩
            rcases ks with ⟨⟨⟨rfl⟩⟩⟩
            change 𝟙 _ ≫ (di2.inv.fst ≫ (eA_b b).hom.app df2) =
              (di1.inv.fst ≫ (eA_b b).hom.app df1) ≫ kf
            have hnat_kf : ((δ.app ⟨b⟩).toFunctor.map kf).fst ≫ (eA_b b).hom.app df2 =
                (eA_b b).hom.app df1 ≫ kf := (eA_b b).hom.naturality kf
            let s1 : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ := ⟨⟨ds1⟩⟩
            have hmap_id : (t.app ⟨b⟩).toFunctor.map (𝟙 s1) = 𝟙 _ :=
              CategoryTheory.Functor.map_id _ _
            have hkw : ((δ.app ⟨b⟩).toFunctor.map kf).fst ≫ di2.hom.fst = di1.hom.fst := by
              have h := congrArg CategoricalPullback.Hom.fst kw
              change ((δ.app ⟨b⟩).toFunctor.map kf).fst ≫ di2.hom.fst =
                di1.hom.fst ≫ ((t.app ⟨b⟩).toFunctor.map (𝟙 s1)).fst at h
              rw [hmap_id] at h
              exact h.trans (Category.comp_id _)
            have h1 : di1.inv.fst ≫ di1.hom.fst = 𝟙 _ :=
              congrArg CategoricalPullback.Hom.fst di1.inv_hom_id
            have h2 : di2.hom.fst ≫ di2.inv.fst = 𝟙 _ :=
              congrArg CategoricalPullback.Hom.fst di2.hom_inv_id
            have hkw' : di1.inv.fst ≫ ((δ.app ⟨b⟩).toFunctor.map kf).fst = di2.inv.fst :=
              calc di1.inv.fst ≫ ((δ.app ⟨b⟩).toFunctor.map kf).fst
                  = di1.inv.fst ≫ (((δ.app ⟨b⟩).toFunctor.map kf).fst ≫
                      (di2.hom.fst ≫ di2.inv.fst)) := by rw [h2, Category.comp_id]
                _ = di1.inv.fst ≫ ((((δ.app ⟨b⟩).toFunctor.map kf).fst ≫
                      di2.hom.fst) ≫ di2.inv.fst) := by rw [Category.assoc]
                _ = di1.inv.fst ≫ (di1.hom.fst ≫ di2.inv.fst) := by rw [hkw]
                _ = (di1.inv.fst ≫ di1.hom.fst) ≫ di2.inv.fst := (Category.assoc _ _ _).symm
                _ = di2.inv.fst := by rw [h1, Category.id_comp]
            calc 𝟙 _ ≫ (di2.inv.fst ≫ (eA_b b).hom.app df2)
                = di2.inv.fst ≫ (eA_b b).hom.app df2 := Category.id_comp _
              _ = (di1.inv.fst ≫ ((δ.app ⟨b⟩).toFunctor.map kf).fst) ≫ (eA_b b).hom.app df2 := by
                    rw [← hkw']
              _ = di1.inv.fst ≫ (((δ.app ⟨b⟩).toFunctor.map kf).fst ≫ (eA_b b).hom.app df2) :=
                    Category.assoc _ _ _
              _ = di1.inv.fst ≫ ((eA_b b).hom.app df1 ≫ kf) := congrArg (di1.inv.fst ≫ ·) hnat_kf
              _ = (di1.inv.fst ≫ (eA_b b).hom.app df1) ≫ kf := (Category.assoc _ _ _).symm
          · exact subDisc _ _)
        functor_unitIso_comp := fun x => by
          apply CategoricalPullback.hom_ext
          · have hmap_id : (equivFun b).map (𝟙 x) = 𝟙 ((equivFun b).obj x) :=
              CategoryTheory.Functor.map_id _ _
            change ((equivFun b).map (𝟙 x)).fst ≫
              ((eA_b b).inv.app ((t.app ⟨b⟩).toFunctor.obj x).fst ≫
                (eA_b b).hom.app ((t.app ⟨b⟩).toFunctor.obj x).fst) = 𝟙 _
            rw [hmap_id]
            change 𝟙 _ ≫ (((eA_b b).app ((t.app ⟨b⟩).toFunctor.obj x).fst).inv ≫
              ((eA_b b).app ((t.app ⟨b⟩).toFunctor.obj x).fst).hom) = 𝟙 _
            rw [Category.id_comp, Iso.inv_hom_id]
          · exact subDisc _ _ }
    exact E.isEquivalence_functor
  let R_diag : SpaceRep δ t :=
    { space := yoneda.obj T
      isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj T
      equiv := equivFun
      isEquivalence := hdiag_equiv
      naturality {b b'} u := NatIso.ofComponents
        (fun x => hdiag_counit b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t u).obj ((equivFun b).obj x)))
        (fun {x y} k => by
          rcases x with ⟨⟨x⟩⟩
          rcases y with ⟨⟨y⟩⟩
          rcases k with ⟨⟨⟨rfl⟩⟩⟩
          let x₀ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨b⟩ := ⟨⟨x⟩⟩
          have h1 : (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map u.toLoc).toFunctor ⋙ equivFun b').map
              (𝟙 x₀) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
          have h2 : (equivFun b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t u).map (𝟙 x₀) = 𝟙 _ :=
            CategoryTheory.Functor.map_id _ _
          change (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map u.toLoc).toFunctor ⋙ equivFun b').map
              (𝟙 x₀) ≫ _ =
            _ ≫ (equivFun b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t u).map (𝟙 x₀)
          rw [h1, h2, Category.id_comp, Category.comp_id]) }
  have htoBase : R_diag.toBase = 𝟙 (yoneda.obj T) := by
    ext b x
    rfl
  refine ⟨R_diag, ?_⟩
  rw [htoBase]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · have hdiag_iso : IsIso (Limits.pullback.diagonal (𝟙 (yoneda.obj T))) := by
      have : IsIso (Limits.pullback.fst (𝟙 (yoneda.obj T)) (𝟙 (yoneda.obj T))) :=
        inferInstance
      have h1 : Limits.pullback.diagonal (𝟙 (yoneda.obj T)) ≫
          Limits.pullback.fst (𝟙 (yoneda.obj T)) (𝟙 (yoneda.obj T)) = 𝟙 (yoneda.obj T) :=
        Limits.pullback.diagonal_fst (𝟙 (yoneda.obj T))
      have : IsIso (Limits.pullback.diagonal (𝟙 (yoneda.obj T)) ≫
          Limits.pullback.fst (𝟙 (yoneda.obj T)) (𝟙 (yoneda.obj T))) := by
        rw [h1]; infer_instance
      exact IsIso.of_isIso_comp_right (Limits.pullback.diagonal (𝟙 (yoneda.obj T)))
        (Limits.pullback.fst (𝟙 (yoneda.obj T)) (𝟙 (yoneda.obj T)))
    refine ⟨fun {U} g => ⟨U, 𝟙 U, g ≫ inv (Limits.pullback.diagonal (𝟙 (yoneda.obj T))), ?_⟩,
      fun {U V} g fst snd hpb => ?_⟩
    · refine IsPullback.of_vert_isIso (CommSq.mk ?_)
      simp
    · have : IsIso (yoneda.map snd) := hpb.isIso_snd_of_isIso
      have : IsIso snd := isIso_of_fully_faithful yoneda snd
      infer_instance
  · intro V hV s
    have : IsAffine V := hV
    let ePB : pullback (𝟙 (yoneda.obj T)) (yoneda.map s) ≅ yoneda.obj V :=
      asIso (pullback.snd (𝟙 (yoneda.obj T)) (yoneda.map s))
    have hV_comp : CompactSpace V := inferInstance
    let f : V → Points (pullback (𝟙 (yoneda.obj T)) (yoneda.map s)) :=
      fun y => Points.map ePB.inv (schemePoint V y)
    have hf_cont : Continuous f :=
      continuous_iSup_rng (i := V) (continuous_iSup_rng (i := ePB.inv) continuous_coinduced_rng)
    have hf_surj : Function.Surjective f := by
      intro p
      have hsurj : ∃ y : V, schemePoint V y = Points.map ePB.hom p := by
        refine Points.ind (fun fp => ?_) (Points.map ePB.hom p)
        let s0 : fp.S := Classical.choice (hFieldSub fp.isSpecOfField).2
        let g : fp.S ⟶ V := fp.x
        refine ⟨g s0, ?_⟩
        rw [schemePoint_eq]
        exact Points.sound ⟨Spec (fp.S.residueField s0),
          ⟨fp.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          Spec.map (g.residueFieldMap s0), fp.S.fromSpecResidueField s0,
          Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g s0⟩
      obtain ⟨y, hy⟩ := hsurj
      refine ⟨y, ?_⟩
      change Points.map ePB.inv (schemePoint V y) = p
      rw [hy, ← pointsMap_comp, ePB.hom_inv_id, pointsMap_id]
    exact ⟨by
      rw [← hf_surj.range_eq]
      exact isCompact_range hf_cont⟩
  · refine ⟨⟨T, 𝟙 (yoneda.obj T), EtaleAtlas.of_isIso _⟩, ?_⟩
    have h : yoneda.preimage (𝟙 (yoneda.obj T) ≫ 𝟙 (yoneda.obj T)) = 𝟙 T := by
      apply yoneda.map_injective
      simp
    rw [h]
    infer_instance
  · intro T' s
    let ePB : pullback (𝟙 (yoneda.obj T)) (yoneda.map s) ≅ yoneda.obj T' :=
      asIso (pullback.snd (𝟙 (yoneda.obj T)) (yoneda.map s))
    have hcont_inv : Continuous (Points.map ePB.inv) := by
      refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u =>
        continuous_coinduced_dom.2 ?_
      have hfun : (Points.map ePB.inv) ∘ (fun y : U => Points.map u (schemePoint U y)) =
          (fun y : U => Points.map (u ≫ ePB.inv) (schemePoint U y)) := by
        ext y; exact (pointsMap_comp u ePB.inv (schemePoint U y)).symm
      rw [hfun]
      exact continuous_iSup_rng (i := U) (continuous_iSup_rng (i := u ≫ ePB.inv) continuous_coinduced_rng)
    have hbij_left : Function.LeftInverse (Points.map ePB.inv) (Points.map ePB.hom) := by
      intro p
      rw [← pointsMap_comp, ePB.hom_inv_id, pointsMap_id]
    have hbij_right : Function.RightInverse (Points.map ePB.inv) (Points.map ePB.hom) := by
      intro p
      rw [← pointsMap_comp, ePB.inv_hom_id, pointsMap_id]
    intro C hC
    have hEq : Points.map ePB.hom '' C = Points.map ePB.inv ⁻¹' C := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        simpa [hbij_left q] using hq
      · intro hp
        exact ⟨Points.map ePB.inv p, hp, hbij_right p⟩
    change IsClosed (Points.map ePB.hom '' C)
    rw [hEq]
    exact hC.preimage hcont_inv

/-- The closed inclusion of an integral closed substack `W` of `X` into `X`, as a morphism
over `B`, is proper (Stacks Lemma 101.37.4, Tag 0CL8). -/
@[blueprint "def.stack_layer.users.chow_quotient.closed_inclusion_proper"]
theorem closed_inclusion_proper {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X) :
    IsProperMorphismDMStacks
      (closedSubstack_inherits_stack_properties X W)
      ⟨W.isDeligneMumford, W.isSeparated, W.isFiniteType⟩
      (ClosedSubstack.inclusionOver X W.W) := by
  let P : X.X.toSchPseudofunctor.ObjectProperty := W.W.objects
  let _ : P.IsClosedUnderMapObj := W.W.isClosedUnderMapObj
  let ι : StackInGroupoids.Hom W.W.toStack X.X := P.ι
  have hff : ∀ b : Scheme.{u}ᵒᵖ, (ι.app ⟨b⟩).toFunctor.FullyFaithful := fun b =>
    ObjectProperty.fullyFaithfulι (P.prop ⟨b⟩)
  have hclosed : IsClosedImmersion (X := W.W.toStack) (Y := X.X) ι :=
    W.W.isClosedImmersion
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T t V hVopen hVcomp
    obtain ⟨U_T, j, ψ, eT, hj, hfac⟩ := closedInclusion_fibFactor ι hclosed T t
    change IsCompact ((Classical.choose (points_map_continuous (X := twoFibreProductStack ι t)
      (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ι t)) :
        StackPoints (twoFibreProductStack ι t) → StackPoints (schemeStack T)) ⁻¹' V)
    rw [hfac]
    have : AlgebraicGeometry.IsClosedImmersion j := hj
    have hV' : IsCompact (eT ⁻¹' V) := eT.isCompact_preimage.mpr hVcomp
    have hV'open : IsOpen (eT ⁻¹' V) := hVopen.preimage eT.continuous
    have hjcomp : IsCompact (j ⁻¹' (eT ⁻¹' V)) :=
      QuasiCompact.isCompact_preimage (f := j) (eT ⁻¹' V) hV'open hV'
    have hpre : (⇑eT ∘ ⇑j ∘ ⇑ψ.symm) ⁻¹' V = ψ '' (j ⁻¹' (eT ⁻¹' V)) := by
      ext z
      constructor
      · intro hz
        exact ⟨ψ.symm z, hz, ψ.apply_symm_apply z⟩
      · rintro ⟨x, hx, rfl⟩
        change eT (j (ψ.symm (ψ x))) ∈ V
        rw [ψ.symm_apply_apply]
        exact hx
    rw [hpre]
    exact hjcomp.image ψ.continuous
  · intro T t A
    exact closedInclusion_smoothAtlas_lft ι hclosed T t A
  · exact closedInclusion_relativeDiag_proper ι hff
  · intro T t
    obtain ⟨U_T, j, ψ, eT, hj, hfac⟩ := closedInclusion_fibFactor ι hclosed T t
    change IsClosedMap (Classical.choose (points_map_continuous (X := twoFibreProductStack ι t)
      (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ι t)) :
        StackPoints (twoFibreProductStack ι t) → StackPoints (schemeStack T))
    rw [hfac]
    have : AlgebraicGeometry.IsClosedImmersion j := hj
    exact eT.isClosedMap.comp (hj.isClosedEmbedding.isClosedMap.comp ψ.symm.isClosedMap)

end HodgeAtoms.Stack

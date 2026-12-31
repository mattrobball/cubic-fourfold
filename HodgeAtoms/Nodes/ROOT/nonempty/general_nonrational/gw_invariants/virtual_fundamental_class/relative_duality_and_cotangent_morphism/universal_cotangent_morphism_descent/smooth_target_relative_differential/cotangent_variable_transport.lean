module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_map_simplicial_public.PolyG
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_resolution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_map_simplicial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_pulled_back_sections_comp
import StacksFrontier.CategoryTheory.Adjunction.UniversalArrowTransport
import StacksFrontier.CategoryTheory.Sites.Modules.PolynomialPresheafDerivations

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf Opposite
namespace HodgeAtoms.Stack
universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (g : GeometricMorphism J K)


open PresheafPolynomial

set_option backward.isDefEq.respectTransparency false in
private theorem ringSheafification_forget_W (P : Cᵒᵖ ⥤ CommRingCat.{w}) :
    J.W (Functor.whiskerRight (toSheafify J P) (forget CommRingCat.{w})) := by
  obtain ⟨hs, hi⟩ := Stacks.SheafOfModules.isLocallyBijective_toSheafification_commRingCat.{w,w,w}
    J P
  let f := Functor.whiskerRight (toSheafify J P) (forget CommRingCat.{w})
  let : Presheaf.IsLocallySurjective J f :=
    ⟨fun {_} x => Presheaf.imageSieve_mem J (toSheafify J P) x⟩
  let : Presheaf.IsLocallyInjective J f :=
    ⟨fun {_} x y h => Presheaf.equalizerSieve_mem J (toSheafify J P) x y h⟩
  exact J.W_of_isLocallyBijective f

set_option backward.isDefEq.respectTransparency false in
private theorem polynomialSectionHom_transport
    {P : Cᵒᵖ ⥤ CommRingCat.{w}} {Q : Dᵒᵖ ⥤ CommRingCat.{w}}
    (v : ∀ (V : C) (U : D), ((g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) →
      (P.obj (op V) →+* Q.obj (op U)))
    (h : ∀ T : Sheaf K CommRingCat.{w},
      ∃ e : (Q ⟶ T.obj) ≃ (P ⟶ ((ringedDirectImage g).obj T).obj),
        ∀ (f : Q ⟶ T.obj) (V : C) (U : D) (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) (x : P.obj (op V)),
          evaluateDirectImageSection (F := (sheafCompose K (forget CommRingCat.{w})).obj T)
            g p ((e f).app (op V) x) = f.app (op U) (v V U p x))
    (T : Sheaf K (Type w)) :
    ∃ e : (Q ⋙ forget CommRingCat.{w} ⟶ T.obj) ≃
          (P ⋙ forget CommRingCat.{w} ⟶ (g.R.obj T).obj),
      ∀ (f : Q ⋙ forget CommRingCat.{w} ⟶ T.obj) (V : C) (U : D)
        (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) (x : P.obj (op V)),
        evaluateDirectImageSection g p ((e f).app (op V) x) = f.app (op U) (v V U p x) := by
  let X := (presheafToSheaf J CommRingCat.{w}).obj P
  let Y := (presheafToSheaf K CommRingCat.{w}).obj Q
  let R := ringedDirectImage g
  let adj := RingedToposMorphism.ringedInverseDirectAdjunction g
  let i := toSheafify J P
  let j := toSheafify K Q
  let L (Z : Sheaf J CommRingCat.{w}) := (sheafificationAdjunction J CommRingCat.{w}).homEquiv P Z
  obtain ⟨e, he⟩ := h Y
  let d : X ⟶ R.obj Y := (L _).symm (e j)
  have hd (V : C) (U : D) (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) (x : P.obj (op V)) :
      evaluateDirectImageSection (F := (sheafCompose K (forget CommRingCat.{w})).obj Y)
        g p (d.hom.app (op V) (i.app (op V) x)) = j.app (op U) (v V U p x) := by
    have hh : i ≫ d.hom = e j := (L _).apply_symm_apply _
    exact (congrArg (fun k : P ⟶ (R.obj Y).obj =>
      evaluateDirectImageSection (F := (sheafCompose K (forget CommRingCat.{w})).obj Y)
        g p (k.app (op V) x)) hh).trans (he j V U p x)
  let a := (adj.homEquiv X Y).symm d
  have ha : IsIso a := by
    apply Stacks.CategoryTheory.Adjunction.isIso_homEquiv_symm_of_bijective adj d
    intro Z
    obtain ⟨eZ, hZ⟩ := h Z
    let G := (sheafificationAdjunction K CommRingCat.{w}).homEquiv Q Z
    let EE : (Y ⟶ Z) ≃ (X ⟶ R.obj Z) := (G.trans eZ).trans (L (R.obj Z)).symm
    have eq : (fun f : Y ⟶ Z => d ≫ R.map f) = EE := by
      funext f
      apply (L _).injective
      refine Eq.trans ?_ ((L (R.obj Z)).apply_symm_apply (eZ (G f))).symm
      apply NatTrans.ext
      funext V
      apply ConcreteCategory.hom_ext
      intro x
      let H := sheafCompose K (forget CommRingCat.{w})
      apply evaluateDirectImageSection_ext g (F := H.obj Z) (V := V.unop)
      intro U p
      refine (evaluateDirectImageSection_map g (H.map f) p
        (d.hom.app V (i.app V x))).trans ?_
      rw [hd V.unop U p x]
      exact (hZ (G f) V.unop U p x).symm
    rw [eq]
    exact EE.bijective
  let H := sheafCompose K (forget CommRingCat.{w})
  let Xs := (sheafCompose J (forget CommRingCat.{w})).obj X
  let Ys := H.obj Y
  let l : g.L.obj Xs ≅ Ys := asIso (H.map a)
  let ei : (Xs ⟶ g.R.obj T) ≃ (P ⋙ forget CommRingCat.{w} ⟶ (g.R.obj T).obj) :=
    Sheaf.homEquiv.trans ((ringSheafification_forget_W (J := J) P).homEquiv _ (g.R.obj T).property)
  let ej : (Ys ⟶ T) ≃ (Q ⋙ forget CommRingCat.{w} ⟶ T.obj) :=
    Sheaf.homEquiv.trans ((ringSheafification_forget_W (J := K) Q).homEquiv _ T.property)
  refine ⟨ej.symm.trans (l.homFromEquiv.symm.trans ((g.adj.homEquiv Xs T).trans ei)), ?_⟩
  intro f V U p x
  let r := ej.symm f
  let z := i.app (op V) x
  have hz : cotangentPulledBackRingSections g a p z = j.app (op U) (v V U p x) := by
    refine (evaluateDirectImageSection_ring g a p z).symm.trans ?_
    have hh : adj.homEquiv X Y a = d := (adj.homEquiv X Y).apply_symm_apply _
    rw [show (RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv X Y a = d from hh]
    exact hd V U p x
  refine (evaluateDirectImageSection_transpose g (l.hom ≫ r) p z).trans ?_
  rw [← Category.assoc]
  have hh := (pulledBackRingSections_eval g a p z).trans hz
  refine (congrArg (fun y => r.hom.app (op U) y) hh).trans ?_
  exact congrArg (fun k => k.app (op U) (v V U p x)) (ej.apply_symm_apply f)

set_option backward.isDefEq.respectTransparency false in
private theorem ringSectionHom_transport {A : Sheaf J CommRingCat.{w}}
    {A' : Sheaf K CommRingCat.{w}} (a : (ringedInverseImage g).obj A ⟶ A') [IsIso a] :
    ∀ T : Sheaf K CommRingCat.{w},
      ∃ e : (A'.obj ⟶ T.obj) ≃ (A.obj ⟶ ((ringedDirectImage g).obj T).obj),
        ∀ (f : A'.obj ⟶ T.obj) (V : C) (U : D)
          (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) (x : (A.obj).obj (op V)),
          evaluateDirectImageSection (F := (sheafCompose K (forget CommRingCat.{w})).obj T)
            g p ((e f).app (op V) x) = f.app (op U) (cotangentPulledBackRingSections g a p x) := by
  intro T
  let adj := RingedToposMorphism.ringedInverseDirectAdjunction g
  let e : (A' ⟶ T) ≃ (A ⟶ (ringedDirectImage g).obj T) :=
    (asIso a).homFromEquiv.symm.trans (adj.homEquiv A T)
  refine ⟨Sheaf.homEquiv.symm.trans (e.trans Sheaf.homEquiv), ?_⟩
  intro f V U p x
  let k : A' ⟶ T := ⟨f⟩
  exact (evaluateDirectImageSection_ring g (a ≫ k) p x).trans
    (cotangentPulledBackRingSections_comp g a k V U p x)

set_option backward.isDefEq.respectTransparency false in
private theorem directImageRingEvaluation (T : Sheaf K CommRingCat.{w})
    (V : C) (U : D) (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) :
    ∃ ev : ((ringedDirectImage g).obj T).obj.obj (op V) →+* T.obj.obj (op U),
      ∀ y, ev y = evaluateDirectImageSection
        (F := (sheafCompose K (forget CommRingCat.{w})).obj T) g p y := by
  let R := (ringedDirectImage g).obj T
  let S := (sheafCompose K (forget CommRingCat.{w})).obj T
  let adj := RingedToposMorphism.ringedInverseDirectAdjunction g
  let t := (adj.homEquiv R T).symm (𝟙 R)
  let ev := cotangentPulledBackRingSections g t p
  have hev (y : R.obj.obj (op V)) : ev y = evaluateDirectImageSection (F := S) g p y := by
    have ht : adj.homEquiv R T t = 𝟙 R := (adj.homEquiv R T).apply_symm_apply _
    have h := evaluateDirectImageSection_ring g t p y
    rw [show (RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv R T t = 𝟙 R from ht,
      ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, CommRingCat.id_apply] at h
    exact h.symm
  exact ⟨ev, hev⟩

set_option backward.isDefEq.respectTransparency false in
private theorem polynomialSectionHom_step
    {A : Sheaf J CommRingCat.{w}} {A' : Sheaf K CommRingCat.{w}}
    (a : (ringedInverseImage g).obj A ⟶ A') [IsIso a]
    {P : Cᵒᵖ ⥤ CommRingCat.{w}} {Q : Dᵒᵖ ⥤ CommRingCat.{w}}
    (v : ∀ (V : C) (U : D), ((g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) →
      (P.obj (op V) →+* Q.obj (op U)))
    (h : ∀ T : Sheaf K CommRingCat.{w},
      ∃ e : (Q ⟶ T.obj) ≃ (P ⟶ ((ringedDirectImage g).obj T).obj),
        ∀ (f : Q ⟶ T.obj) (V : C) (U : D)
          (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) (x : (P).obj (op V)),
          evaluateDirectImageSection (F := (sheafCompose K (forget CommRingCat.{w})).obj T)
            g p ((e f).app (op V) x) = f.app (op U) (v V U p x))
    (m : ∀ (V : C) (U : D), ((g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) →
      (MvPolynomial (P.obj (op V)) (A.obj.obj (op V)) →+*
        MvPolynomial (Q.obj (op U)) (A'.obj.obj (op U))))
    (hc : ∀ V U p z, m V U p (MvPolynomial.C z) =
      MvPolynomial.C (cotangentPulledBackRingSections g a p z))
    (hx : ∀ V U p z, m V U p (MvPolynomial.X z) = MvPolynomial.X (v V U p z)) :
    ∀ T : Sheaf K CommRingCat.{w},
      ∃ e : (polynomial A'.obj (Q ⋙ forget CommRingCat.{w}) ⟶ T.obj) ≃ (polynomial A.obj (P ⋙ forget CommRingCat.{w}) ⟶ ((ringedDirectImage g).obj T).obj),
        ∀ (f : polynomial A'.obj (Q ⋙ forget CommRingCat.{w}) ⟶ T.obj) (V : C) (U : D)
          (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) (x : (polynomial A.obj (P ⋙ forget CommRingCat.{w})).obj (op V)),
          evaluateDirectImageSection (F := (sheafCompose K (forget CommRingCat.{w})).obj T)
            g p ((e f).app (op V) x) = f.app (op U) (m V U p x) := by
  intro T
  let R := (ringedDirectImage g).obj T
  let S := (sheafCompose K (forget CommRingCat.{w})).obj T
  obtain ⟨c, hC⟩ := ringSectionHom_transport g a T
  obtain ⟨b, hX⟩ := polynomialSectionHom_transport g v h S
  obtain ⟨e, he⟩ := polynomial_homEquiv_exists A.obj (P ⋙ forget CommRingCat.{w}) R.obj
  obtain ⟨e', he'⟩ := polynomial_homEquiv_exists A'.obj (Q ⋙ forget CommRingCat.{w}) T.obj
  let b' : (Q ⋙ forget CommRingCat.{w} ⟶ T.obj ⋙ forget CommRingCat.{w}) ≃
      (P ⋙ forget CommRingCat.{w} ⟶ R.obj ⋙ forget CommRingCat.{w}) := b
  let E := e'.trans ((Equiv.prodCongr c b').trans e.symm)
  refine ⟨E, ?_⟩
  intro f V U p x
  have hE : e (E f) = (c (e' f).1, b' (e' f).2) := e.apply_symm_apply _
  obtain ⟨ev, hev⟩ := directImageRingEvaluation g T V U p
  have hh : ev.comp ((E f).app (op V)).hom = (f.app (op U)).hom.comp (m V U p) := by
    apply MvPolynomial.ringHom_ext (σ := P.obj (op V)) (R := A.obj.obj (op V))
    · intro z
      refine (hev _).trans (Eq.trans ?_ (congrArg (fun y => f.app (op U) y) (hc V U p z)).symm)
      have hec := ((he (E f) (op V)).1 z).symm.trans
        (congrArg (fun r => r.1.app (op V) z) hE)
      exact (congrArg (fun y => evaluateDirectImageSection (F := S) g p y) hec).trans
        ((hC (e' f).1 V U p z).trans ((he' f (op U)).1 _))
    · intro z
      refine (hev _).trans (Eq.trans ?_ (congrArg (fun y => f.app (op U) y) (hx V U p z)).symm)
      have hex := ((he (E f) (op V)).2 z).symm.trans
        (congrArg (fun r => r.2.app (op V) z) hE)
      exact (congrArg (fun y => evaluateDirectImageSection (F := S) g p y) hex).trans
        ((hX (e' f).2 V U p z).trans ((he' f (op U)).2 _))
  exact (hev _).symm.trans (DFunLike.congr_fun hh x)

local notation "St" A:arg s:arg n:arg =>
  Under.right (Functor.obj (Comonad.resolutionStage (PolyG A) n) (Under.mk s))

set_option backward.isDefEq.respectTransparency false in
/-- For inverse-image coefficients and algebra, the variables in degree n
represent the adjoint section functor, with their specified evaluation formula. -/
@[blueprint "cotangent_variable_transport"]
theorem cotangentVariableTransport
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (s : A ⟶ B) (t : A' ⟶ B') (a : (ringedInverseImage g).obj A ⟶ A')
    (b : (ringedInverseImage g).obj B ⟶ B') [IsIso a] [IsIso b] (n : ℕ)
    (T : Sheaf K (Type w)) :
    let P := St A.obj s.hom n
    let Q := St A'.obj t.hom n
    ∃ (v : ∀ (V : C) (U : D), ((g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) →
          (P.obj (op V) →+* Q.obj (op U)))
      (e : (Q ⋙ forget CommRingCat.{w} ⟶ T.obj) ≃
          (P ⋙ forget CommRingCat.{w} ⟶ (g.R.obj T).obj)),
      (∀ (f : Q ⋙ forget CommRingCat.{w} ⟶ T.obj) (V : C) (U : D)
        (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) (x : P.obj (op V)),
        evaluateDirectImageSection g p ((e f).app (op V) x) = f.app (op U) (v V U p x)) ∧
      ∀ (V : C) (U : D) (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) (x : P.obj (op V)),
        (stageEquiv t.hom (op U) (n+1)).symm
          (TauCeti.PolynomialResolution.map (cotangentPulledBackRingSections g a p)
            (cotangentPulledBackRingSections g b p) (n+1)
            (stageEquiv s.hom (op V) (n+1) (MvPolynomial.X x))) =
          MvPolynomial.X (v V U p x) := by
  let P (k : ℕ) := St A.obj s.hom k
  let Q (k : ℕ) := St A'.obj t.hom k
  let m (k : ℕ) (V : C) (U : D) (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) :
      (P (k+1)).obj (op V) →+* (Q (k+1)).obj (op U) :=
    (stageEquiv t.hom (op U) (k+1)).symm.toRingHom.comp
      ((TauCeti.PolynomialResolution.map (cotangentPulledBackRingSections g a p)
        (cotangentPulledBackRingSections g b p) (k+1)).comp
          (stageEquiv s.hom (op V) (k+1)).toRingHom)
  let v : ∀ (k : ℕ) (V : C) (U : D), ((g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) →
      ((P k).obj (op V) →+* (Q k).obj (op U))
    | 0 => fun _ _ p => cotangentPulledBackRingSections g b p
    | k+1 => m k
  have hc (k : ℕ) (V : C) (U : D) (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
      (z : A.obj.obj (op V)) : m k V U p (MvPolynomial.C z) =
      MvPolynomial.C (cotangentPulledBackRingSections g a p z) := by
    apply (stageEquiv t.hom (op U) (k+1)).symm_apply_eq.mpr
    rw [TauCeti.PolynomialResolution.map_stage_succ]
    let α := cotangentPulledBackRingSections g a p
    let β := cotangentPulledBackRingSections g b p
    let r := TauCeti.PolynomialResolution.map
      (B := @CommAlgCat.of _ _ (B.obj.obj (op V)) _ (s.hom.app (op V)).hom.toAlgebra)
      (C := @CommAlgCat.of _ _ (B'.obj.obj (op U)) _ (t.hom.app (op U)).hom.toAlgebra) α β k
    refine Eq.trans ?_ (presheafPolynomialStageMapAuxC' t.hom U k (α z)).symm
    refine (congrArg (fun y => MvPolynomial.map α (MvPolynomial.rename r y))
      (presheafPolynomialStageMapAuxC' s.hom V k z)).trans ?_
    rw [MvPolynomial.rename_C, MvPolynomial.map_C]
  have hx (k : ℕ) (V : C) (U : D) (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
      (z : (P k).obj (op V)) : m k V U p (MvPolynomial.X z) =
      MvPolynomial.X (v k V U p z) := by
    apply (stageEquiv t.hom (op U) (k+1)).symm_apply_eq.mpr
    rw [TauCeti.PolynomialResolution.map_stage_succ]
    let α := cotangentPulledBackRingSections g a p
    let β := cotangentPulledBackRingSections g b p
    let r := TauCeti.PolynomialResolution.map
      (B := @CommAlgCat.of _ _ (B.obj.obj (op V)) _ (s.hom.app (op V)).hom.toAlgebra)
      (C := @CommAlgCat.of _ _ (B'.obj.obj (op U)) _ (t.hom.app (op U)).hom.toAlgebra) α β k
    cases k with
    | zero =>
      refine Eq.trans ?_ (stageEquiv_one_X t.hom (op U) (β z)).symm
      refine (congrArg (fun y => MvPolynomial.map α (MvPolynomial.rename r y))
        (stageEquiv_one_X s.hom (op V) z)).trans ?_
      rw [MvPolynomial.rename_X, MvPolynomial.map_X]
      exact congrArg MvPolynomial.X (DFunLike.congr_fun
        (TauCeti.PolynomialResolution.map_stage_zero
          (B := @CommAlgCat.of _ _ (B.obj.obj (op V)) _ (s.hom.app (op V)).hom.toAlgebra)
          (C := @CommAlgCat.of _ _ (B'.obj.obj (op U)) _ (t.hom.app (op U)).hom.toAlgebra) α β) z)
    | succ k =>
      refine Eq.trans ?_ (stageEquiv_succ_X t.hom (op U) k (v (k+1) V U p z)).symm
      refine (congrArg (fun y => MvPolynomial.map α (MvPolynomial.rename r y))
        (stageEquiv_succ_X s.hom (op V) k z)).trans ?_
      rw [MvPolynomial.rename_X, MvPolynomial.map_X]
      exact congrArg MvPolynomial.X ((stageEquiv t.hom (op U) (k+1)).apply_symm_apply
        (r (stageEquiv s.hom (op V) (k+1) z))).symm
  have h (k : ℕ) : ∀ T : Sheaf K CommRingCat.{w},
      ∃ e : (Q k ⟶ T.obj) ≃ (P k ⟶ ((ringedDirectImage g).obj T).obj),
        ∀ (f : Q k ⟶ T.obj) (V : C) (U : D)
          (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) (x : (P k).obj (op V)),
          evaluateDirectImageSection (F := (sheafCompose K (forget CommRingCat.{w})).obj T)
            g p ((e f).app (op V) x) = f.app (op U) (v k V U p x) := by
    induction k with
    | zero => exact ringSectionHom_transport g b
    | succ k ih =>
      exact polynomialSectionHom_step g a (P := P k) (Q := Q k) (v k) ih (m k) (hc k) (hx k)
  obtain ⟨e, he⟩ := polynomialSectionHom_transport g (P := P n) (Q := Q n) (v n) (h n) T
  exact ⟨v n, e, he, hx n⟩

end HodgeAtoms.Stack

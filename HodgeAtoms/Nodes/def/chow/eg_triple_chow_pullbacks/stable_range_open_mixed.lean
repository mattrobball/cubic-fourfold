module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.stable_range_open_value
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_public.stackActionQuotient
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientSliceMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMap.cartesian.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api

/-! # The open part of a quotient and of a mixed quotient

For an invariant open `U₀` of a scheme `V` with group action, a point of `[V/G]` lifts to
`[U₀/G]` exactly when the value map of its torsor factors through `U₀`; a point of the mixed
quotient of `V` lifts to that of `U₀` exactly when its quotient component does. -/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {S : Scheme.{u}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

set_option backward.isDefEq.respectTransparency false

section Faithful

variable {FP : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  (V : Over S) [ModObj G.X V]
  (A : CoherentGroupPresheafAction (yonedaGrp.obj G) FP)
  (hA : A.action = (schemeActionPoints G V ⋙ discreteCat.{u, u + 1}).toPseudofunctor')

include hA in
private lemma egValueMap_faithful {y y' : StackActionQuotientTotal G A} (n m : y ⟶ y')
    (h : n.base = m.base) : n = m := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext n m h ?_
  exact (coherentEquivariantMaps_scheme_equiv G V A hA
    ((torsorTotalSpace G).obj y.base)).functor.map_injective (Subsingleton.elim _ _)

private lemma egValueMap_iso {y y' : StackActionQuotientTotal G A} (b : y.base ≅ y'.base)
    (h : egValueMap G V A hA y = (torsorTotalSpace G).map b.hom ≫ egValueMap G V A hA y') :
    ∃ n : y ≅ y', n.hom.base = b.hom := by
  obtain ⟨n, hn⟩ := egValueMap_lift G V A hA b.hom h
  have h' : egValueMap G V A hA y' =
      (torsorTotalSpace G).map b.inv ≫ egValueMap G V A hA y := by
    rw [h, ← Category.assoc, ← Functor.map_comp, b.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  obtain ⟨m, hm⟩ := egValueMap_lift G V A hA b.inv h'
  refine ⟨⟨n, m, egValueMap_faithful G V A hA _ _ ?_,
    egValueMap_faithful G V A hA _ _ ?_⟩, hn⟩
  · change n.base ≫ m.base = 𝟙 y.base
    rw [hn, hm, b.hom_inv_id]
  · change m.base ≫ n.base = 𝟙 y'.base
    rw [hm, hn, b.inv_hom_id]

end Faithful

/-- A morphism whose conjugate by identifications of objects is an identification is one. -/
private lemma egConj {C : Type*} [Category C] {a b c d : C} (h₁ : a = b) (g : b ⟶ c)
    (h₂ : c = d) (k : a = d) (h : eqToHom k = eqToHom h₁ ≫ g ≫ eqToHom h₂) :
    ∃ e, g = eqToHom e := by
  subst h₁ h₂
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact ⟨k, h.symm⟩

/-- Composing an isomorphism's inverse with the isomorphism, between identifications of objects,
is an identification. -/
private lemma egIsoCancel {C : Type*} [Category C] {x y z x' y' : C} (i : x ≅ y) (a : x' = y)
    (b : x = z) (c : z = x) (d : y = y') :
    (eqToHom a ≫ i.inv ≫ eqToHom b) ≫ (eqToHom c ≫ i.hom ≫ eqToHom d) = eqToHom (a.trans d) := by
  subst a b d
  simp

/-- A functor sends a composite of two arrows it sends to identifications to an
identification. -/
private lemma egMapComp {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {a b c : C}
    (f : a ⟶ b) (g : b ⟶ c) (hf : ∃ h, F.map f = eqToHom h) (hg : ∃ h, F.map g = eqToHom h) :
    ∃ h, F.map (f ≫ g) = eqToHom h := by
  obtain ⟨h1, hf⟩ := hf
  obtain ⟨h2, hg⟩ := hg
  exact ⟨h1.trans h2, by rw [F.map_comp, hf, hg, eqToHom_trans]⟩

/-- A point of `[V/G]` lifts to `[U₀/G]`, for an invariant open `U₀`, exactly when the value map
of its torsor factors through `U₀`. -/
theorem egQuotient_open_iff (V U₀ : Over S) [ModObj G.X V] [ModObj G.X U₀]
    (eps : U₀ ⟶ V) [IsModHom G.X eps] [IsOpenImmersion eps.left]
    (X_V X_U : FppfSliceStack S)
    (A_V : CoherentGroupPresheafAction (yonedaGrp.obj G) X_V.val)
    (A_U : CoherentGroupPresheafAction (yonedaGrp.obj G) X_U.val)
    (hAV : A_V.action = (schemeActionPoints G V ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (hAU : A_U.action = (schemeActionPoints G U₀ ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (f : A_U.action ⟶ A_V.action)
    (hf : f = eqToHom hAU ≫ schemeActionMapStrongTrans G eps ≫ eqToHom hAV.symm)
    (T : Scheme.{u})
    (q : (stackActionQuotient G X_V A_V).X.toSchPseudofunctor.obj ⟨op T⟩) :
    (∃ q' : (stackActionQuotient G X_U A_U).X.toSchPseudofunctor.obj ⟨op T⟩,
        Nonempty (((stackActionQuotientMap G X_U X_V A_U A_V f).left.app
          ⟨op T⟩).toFunctor.obj q' ≅ q)) ↔
      ∃ w : ((torsorTotalSpace G).obj ((stackActionQuotientSlicePresentation G X_V A_V).2.val.functor.obj
          ((sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X_V A_V).1).obj
            ⟨T, q⟩)).base).X ⟶ U₀,
        w ≫ eps = (egValueMap G V A_V hAV ((stackActionQuotientSlicePresentation G X_V A_V).2.val.functor.obj
          ((sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X_V A_V).1).obj
            ⟨T, q⟩))).hom := by
  let PV := stackActionQuotientSlicePresentation G X_V A_V
  let PU := stackActionQuotientSlicePresentation G X_U A_U
  have hPV := stackActionQuotient_isStack G X_V A_V PV.1 PV.2.val PV.2.property
  have hPU := stackActionQuotient_isStack G X_U A_U PU.1 PU.2.val PU.2.property
  let α := stackActionQuotientSliceMap G X_U X_V A_U A_V f
  let j := (StackOver.ofSliceMap hPU.1 hPV.1 hPU.2 hPV.2 α).left
  change (∃ q' : (sliceExtension PU.1).obj ⟨op T⟩, Nonempty ((j.app ⟨op T⟩).toFunctor.obj q' ≅ q)) ↔
    ∃ w : ((torsorTotalSpace G).obj (PV.2.val.functor.obj
        ((sliceExtensionTotalComparison PV.1).obj ⟨T, q⟩)).base).X ⟶ U₀,
      w ≫ eps = (egValueMap G V A_V hAV (PV.2.val.functor.obj
        ((sliceExtensionTotalComparison PV.1).obj ⟨T, q⟩))).hom
  obtain ⟨e₁, he₁⟩ := StackOver.ofSliceMap_comparison hPU.1 hPV.1 hPU.2 hPV.2 α
  obtain ⟨e₂, he₂⟩ := stackActionQuotientSliceMap_comparison G X_U X_V A_U A_V f
  let qf : (totalProj PV.1).Fiber T := q
  let y : StackActionQuotientTotal G A_V :=
    PV.2.val.functor.obj ((sliceExtensionTotalComparison PV.1).obj ⟨T, q⟩)
  let epsm : ({ X := U₀, mod := inferInstance } : Mod (Over S) G.X) ⟶
      { X := V, mod := inferInstance } := { hom := eps }
  have htot : ∀ x : StackActionQuotientTotal G A_U,
      egValueMap G V A_V hAV ((stackActionQuotientTotalMap G f).obj x) =
        egValueMap G U₀ A_U hAU x ≫ epsm := fun x => by
    rw [egValueMap_eq, egValueMap_eq]
    unfold stackActionQuotientTotalMap
    rw [coherentEquivariantMapsFunctorMap_def]
    exact coherentEquivariantMaps_scheme_equiv_postcomp G U₀ V eps A_U A_V hAU hAV f hf _ x.fiber
  change _ ↔ ∃ w : ((torsorTotalSpace G).obj y.base).X ⟶ U₀,
    w ≫ eps = (egValueMap G V A_V hAV y).hom
  constructor
  · rintro ⟨q', ⟨i⟩⟩
    let x : StackActionQuotientTotal G A_U :=
      PU.2.val.functor.obj ((sliceExtensionTotalComparison PU.1).obj ⟨T, q'⟩)
    let i₀ : y ≅ (stackActionQuotientTotalMap G f).obj x :=
      PV.2.val.functor.mapIso ((sliceExtensionTotalComparison PV.1).mapIso
        ((Pseudofunctor.CoGrothendieck.ι (sliceExtension PV.1) T).mapIso i.symm)) ≪≫
      PV.2.val.functor.mapIso (e₁.app ⟨T, q'⟩) ≪≫
      e₂.app ((sliceExtensionTotalComparison PU.1).obj ⟨T, q'⟩)
    have h1 : egValueMap G V A_V hAV y = (torsorTotalSpace G).map i₀.hom.base ≫
        egValueMap G U₀ A_U hAU x ≫ epsm :=
      (egValueMap_hom G V A_V hAV i₀.hom).trans
        (congrArg ((torsorTotalSpace G).map i₀.hom.base ≫ ·) (htot x))
    refine ⟨((torsorTotalSpace G).map i₀.hom.base).hom ≫ (egValueMap G U₀ A_U hAU x).hom, ?_⟩
    have h2 := congrArg (fun k => k.hom) h1
    simp only [Mod.comp_hom'] at h2
    rw [h2]
    exact Category.assoc _ _ _
  · rintro ⟨w, hw⟩
    haveI : Mono eps := Over.mono_of_mono_left eps
    haveI : IsModHom G.X w := ⟨by
      refine (cancel_mono eps).1 ?_
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      rw [hw, IsModHom.smul_hom (A := G.X) (f := eps)]
      refine (IsModHom.smul_hom (A := G.X) (f := (egValueMap G V A_V hAV y).hom)).trans ?_
      rw [← hw]
      change (G.X ◁ (w ≫ eps)) ≫ _ = (G.X ◁ w) ≫ (G.X ◁ eps) ≫ _
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]⟩
    let wm : (torsorTotalSpace G).obj y.base ⟶
        ({ X := U₀, mod := inferInstance } : Mod (Over S) G.X) := { hom := w }
    let eU := coherentEquivariantMaps_scheme_equiv G U₀ A_U hAU ((torsorTotalSpace G).obj y.base)
    let x : StackActionQuotientTotal G A_U := ⟨y.base, eU.inverse.obj ⟨wm⟩⟩
    have hx : egValueMap G U₀ A_U hAU x = wm :=
      (egValueMap_eq G U₀ A_U hAU x).trans (Discrete.eq_of_hom (eU.counitIso.hom.app ⟨wm⟩))
    have h4 : egValueMap G V A_V hAV ((stackActionQuotientTotalMap G f).obj x) =
        (torsorTotalSpace G).map (Iso.refl y.base).hom ≫ egValueMap G V A_V hAV y := by
      have h5 : (torsorTotalSpace G).map (Iso.refl y.base).hom ≫ egValueMap G V A_V hAV y =
          egValueMap G V A_V hAV y := by
        rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp]
      refine (htot x).trans (Eq.trans ?_ h5.symm)
      rw [hx]
      exact Mod.Hom.ext hw
    obtain ⟨n, hn⟩ := egValueMap_iso G V A_V hAV
      (y := (stackActionQuotientTotalMap G f).obj x) (y' := y) (Iso.refl y.base) h4
    let w₀ := PU.2.val.inverse.obj x
    let c : PU.2.val.functor.obj w₀ ≅ x := PU.2.val.counitIso.app x
    have hyb : y.base.base = qf.1.base := Functor.congr_obj PV.2.property qf.1
    have hw₀ : (PU.2.val.functor.obj w₀).base.base = w₀.base :=
      Functor.congr_obj PU.2.property w₀
    let i : w₀.base ≅ qf.1.base :=
      eqToIso hw₀.symm ≪≫ (stackActionQuotientProjection G A_U).mapIso c ≪≫ eqToIso hyb
    let cl := Pseudofunctor.CoGrothendieck.cartesianLift (F := PU.1) w₀.fiber i.inv
    haveI : IsIso (Pseudofunctor.CoGrothendieck.cartesianLift (F := PU.1) w₀.fiber i.inv) :=
      haveI := Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift
        (F := PU.1) w₀.fiber i.inv
      Functor.IsStronglyCartesian.isIso_of_base_isIso
        (Pseudofunctor.CoGrothendieck.forget PU.1) i.inv _
    haveI : IsIso cl := this
    let q' : (sliceExtension PU.1).obj ⟨op T⟩ :=
      (⟨Pseudofunctor.CoGrothendieck.domainCartesianLift w₀.fiber i.inv, qf.2⟩ :
        (totalProj PU.1).Fiber T)
    refine ⟨q', ?_⟩
    let x' : StackActionQuotientTotal G A_U :=
      PU.2.val.functor.obj ((sliceExtensionTotalComparison PU.1).obj ⟨T, q'⟩)
    let cl' : (sliceExtensionTotalComparison PU.1).obj ⟨T, q'⟩ ≅ w₀ := asIso cl
    let a : PV.2.val.functor.obj ((sliceExtensionTotalComparison PV.1).obj
          ⟨T, (j.app ⟨op T⟩).toFunctor.obj q'⟩) ≅ y :=
      PV.2.val.functor.mapIso (e₁.app ⟨T, q'⟩) ≪≫
      e₂.app ((sliceExtensionTotalComparison PU.1).obj ⟨T, q'⟩) ≪≫
      (stackActionQuotientTotalMap G f).mapIso (PU.2.val.functor.mapIso cl' ≪≫ c) ≪≫ n
    have ha : ∃ h, (stackActionQuotientProjection G A_V).map a.hom = eqToHom h := by
      have h1 : ∃ h, (stackActionQuotientProjection G A_V).map
          (PV.2.val.functor.map (e₁.hom.app ⟨T, q'⟩)) = eqToHom h := by
        have h11 : ∃ h, (Pseudofunctor.CoGrothendieck.forget PV.1).map (e₁.hom.app ⟨T, q'⟩) =
            eqToHom h := by
          haveI := he₁ ⟨T, q'⟩
          have := IsHomLift.fac' (Pseudofunctor.CoGrothendieck.forget PV.1)
            (𝟙 ((sliceExtensionTotalComparison PU.1).obj ⟨T, q'⟩).base) (e₁.hom.app ⟨T, q'⟩)
          rw [Category.id_comp, eqToHom_trans] at this
          exact ⟨_, this⟩
        obtain ⟨h, h11⟩ := h11
        have h12 := Functor.congr_hom PV.2.property (e₁.hom.app ⟨T, q'⟩)
        rw [Functor.comp_map] at h12
        rw [h11, eqToHom_trans, eqToHom_trans] at h12
        exact ⟨_, h12⟩
      have h2 : ∃ h, (stackActionQuotientProjection G A_V).map
          (e₂.hom.app ((sliceExtensionTotalComparison PU.1).obj ⟨T, q'⟩)) = eqToHom h := he₂ _
      have h3 : ∃ h, (stackActionQuotientProjection G A_U).map
          (PU.2.val.functor.map cl'.hom ≫ c.hom) = eqToHom h := by
        have h31 := Functor.congr_hom PU.2.property cl'.hom
        rw [Functor.comp_map] at h31
        have h32 : (Pseudofunctor.CoGrothendieck.forget PU.1).map cl'.hom = i.inv := by
          with_unfolding_all rfl
        have h33 : (stackActionQuotientProjection G A_U).map c.hom =
            eqToHom hw₀ ≫ i.hom ≫ eqToHom hyb.symm := by
          simp only [i, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Category.assoc,
            eqToHom_trans, eqToHom_refl, Category.comp_id, eqToHom_trans_assoc, Category.id_comp]
        exact ⟨_, by
          rw [Functor.map_comp, h31, h32, h33]
          exact egIsoCancel i _ _ _ _⟩
      have h4' : ∃ h, (stackActionQuotientProjection G A_V).map n.hom = eqToHom h :=
        ⟨rfl, congrArg (fun k => k.base) hn⟩
      obtain ⟨k1, h1⟩ := h1
      obtain ⟨k2, h2⟩ := h2
      obtain ⟨k3, h3⟩ := h3
      obtain ⟨k4, h4'⟩ := h4'
      have h3' : (stackActionQuotientProjection G A_V).map
          ((stackActionQuotientTotalMap G f).map (PU.2.val.functor.map cl'.hom ≫ c.hom)) =
          eqToHom k3 := h3
      exact egMapComp _ _ _ ⟨k1, h1⟩ (egMapComp _ _ _ ⟨k2, h2⟩
        (egMapComp _ _ _ ⟨k3, h3'⟩ ⟨k4, h4'⟩))
    let β := PV.2.val.functor.preimageIso a
    have hβ : β.hom.base.left = eqToHom (((j.app ⟨op T⟩).toFunctor.obj q').2.trans qf.2.symm) := by
      have h1 := Functor.congr_hom PV.2.property β.hom
      rw [Functor.comp_map] at h1
      have h2 : PV.2.val.functor.map β.hom = a.hom := PV.2.val.functor.map_preimage _
      obtain ⟨k, ha⟩ := ha
      rw [h2, ha] at h1
      have h3 : ∃ h, β.hom.base = eqToHom h := egConj _ _ _ _ h1
      obtain ⟨h, h3⟩ := h3
      rw [h3, Over.eqToHom_left]
    exact ⟨sliceExtension_iso_of_total_iso (yL := (j.app ⟨op T⟩).toFunctor.obj q') (yR := qf)
      β hβ⟩

/-- A point of the mixed quotient of `V` lifts to that of `U₀` along the mixed map exactly when
its quotient component lifts along the quotient map. -/
theorem egMixed_essImage (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (B : Over S) (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (f : A.action ⟶ D.action) (T : Scheme.{u})
    (m : (stackActionMixedQuotient G Y D B P).X.toSchPseudofunctor.obj ⟨op T⟩) :
    (∃ m' : (stackActionMixedQuotient G X A B P).X.toSchPseudofunctor.obj ⟨op T⟩,
        Nonempty (((stackActionMixedQuotientMap G X A B P Y D f).left.app
          ⟨op T⟩).toFunctor.obj m' ≅ m)) ↔
      ∃ q' : (stackActionQuotient G X A).X.toSchPseudofunctor.obj ⟨op T⟩,
        Nonempty (((stackActionQuotientMap G X Y A D f).left.app ⟨op T⟩).toFunctor.obj q' ≅
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (stackActionQuotientForget G Y D).left
            (Classical.choose (torsor_classifyingMap_exists G.X B P)).left).app
              ⟨op T⟩).toFunctor.obj m) := by
  obtain ⟨cell, hcell⟩ := (stackActionMixedQuotientMap_isTwoCartesian G X A B P Y D
    f).exists_lift_isEquivalence
  constructor
  · rintro ⟨m', ⟨k⟩⟩
    refine ⟨((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (stackActionQuotientForget G X A).left
      (Classical.choose (torsor_classifyingMap_exists G.X B P)).left).app
        ⟨op T⟩).toFunctor.obj m', ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell ⟨op T⟩)).symm.app m' ≪≫
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (stackActionQuotientForget G Y D).left
        (Classical.choose (torsor_classifyingMap_exists G.X B P)).left).app
          ⟨op T⟩).toFunctor.mapIso k
  · rintro ⟨q', ⟨i⟩⟩
    let F := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (stackActionQuotientForget G Y D).left
        (Classical.choose (torsor_classifyingMap_exists G.X B P)).left)
      (stackActionQuotientMap G X Y A D f).left
      (stackActionMixedQuotientMap G X A B P Y D f).left
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (stackActionQuotientForget G X A).left
        (Classical.choose (torsor_classifyingMap_exists G.X B P)).left) cell).app
          ⟨op T⟩).toFunctor
    let O : CategoricalPullback
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (stackActionQuotientForget G Y D).left
          (Classical.choose (torsor_classifyingMap_exists G.X B P)).left).app ⟨op T⟩).toFunctor
        ((stackActionQuotientMap G X Y A D f).left.app ⟨op T⟩).toFunctor :=
      { fst := m, snd := q', iso := i.symm }
    haveI : F.IsEquivalence := hcell (op T)
    exact ⟨F.objPreimage O, ⟨(CategoricalPullback.π₁ _ _).mapIso (F.objObjPreimageIso O)⟩⟩

end HodgeAtoms.Stack

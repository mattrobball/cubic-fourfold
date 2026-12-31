module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
public import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift
public import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.section_evaluation_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.eq_of_comp_fiberInclusion
import HodgeAtoms.Nodes.Concepts.coherent_equivariant_map_fibre_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_natural
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

/-! # Assembly of the concrete 2-Cartesian square from marked unit lifts

Given an equivariant morphism `α : A.action ⟶ B.action`, we construct a pair of marked cartesian
strict lifts `(LA, ιA)` and `(LB, ιB)` commuting vertically with `stackActionQuotientTotalMap G α`,
and show that identifying `jA` and `jB` vertically with `LA.functor` and `LB.functor` yields the
2-Cartesian square for `kA`, `coherentActionUnderlyingMap`, `stackActionQuotientMap`, and `kB`. -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u

private theorem vertical_inv_of_iso {E B : Type*} [Category* E] [Category* B] (p : E ⥤ B)
    {x y : E} (i : x ≅ y) (h : ∃ e, p.map i.hom = eqToHom e) : ∃ e, p.map i.inv = eqToHom e := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.symm, ?_⟩
  rw [← cancel_epi (p.map i.hom), ← p.map_comp, i.hom_inv_id, p.map_id, h, eqToHom_trans,
    eqToHom_refl]

/-- Cancelling a factored equivalence `cP1 ⋙ E` over the base from vertical comparisons of
two strong transformations `k, k' : F ⟶ G` with a model functor `Φ` yields `Nonempty (k ≅ k')`. -/
private theorem exists_strongTransIso_of_factor_equiv
    {C : Type*} [Category* C] {D : Type*} [Category* D]
    {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {X' P' : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {T : Type*} [Category* T]
    (cX : F.CoGrothendieck ⥤ X'.CoGrothendieck)
    (cP1 : G.CoGrothendieck ⥤ P'.CoGrothendieck) [cP1.IsEquivalence]
    (E : P'.CoGrothendieck ⥤ T) [E.IsEquivalence]
    (q : T ⥤ D) (r : D ⥤ C)
    (hE : E ⋙ q = Pseudofunctor.CoGrothendieck.forget P')
    (hcP : (cP1 ⋙ E) ⋙ (q ⋙ r) = Pseudofunctor.CoGrothendieck.forget G)
    (k k' : F ⟶ G) (j : X' ⟶ P') (Φ : X'.CoGrothendieck ⥤ T)
    (eK : Pseudofunctor.CoGrothendieck.map k ⋙ (cP1 ⋙ E) ≅ cX ⋙ Φ)
    (heK : ∀ x, ∃ h, (q ⋙ r).map (eK.hom.app x) = eqToHom h)
    (cJ : Pseudofunctor.CoGrothendieck.map k' ⋙ cP1 ≅ cX ⋙ Pseudofunctor.CoGrothendieck.map j)
    (hcJ : ∀ x, (Pseudofunctor.CoGrothendieck.forget P').IsHomLift
      (𝟙 (cX.obj x).base) (cJ.hom.app x))
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E ≅ Φ)
    (hθ : ∀ z, ∃ h, q.map (θ.hom.app z) = eqToHom h) :
    Nonempty (k ≅ k') := by
  let cP := cP1 ⋙ E
  let π := q ⋙ r
  have : cP.IsEquivalence := inferInstance
  let e' : Pseudofunctor.CoGrothendieck.map k' ⋙ cP ≅ cX ⋙ Φ :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight cJ E ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft cX θ
  have he' : ∀ x, ∃ h, π.map (e'.hom.app x) = eqToHom h := by
    intro x
    have hcomp : e'.hom.app x = E.map (cJ.hom.app x) ≫ θ.hom.app (cX.obj x) := by
      dsimp only [e', Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
        Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.associator_hom_app, Functor.associator_inv_app, Iso.symm_hom, Functor.comp_obj]
      rw [Category.id_comp]
      exact Category.id_comp _
    have h1 : ∃ h, q.map (E.map (cJ.hom.app x)) = eqToHom h := by
      have hv := hcJ x
      have hf := IsHomLift.fac' (Pseudofunctor.CoGrothendieck.forget P')
        (𝟙 (cX.obj x).base) (cJ.hom.app x)
      rw [Category.id_comp, eqToHom_trans] at hf
      have hp := Functor.congr_hom hE (cJ.hom.app x)
      rw [Functor.comp_map, hf] at hp
      exact ⟨_, hp.trans ((congrArg (eqToHom _ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _))⟩
    obtain ⟨a1, ha1⟩ := h1
    obtain ⟨a2, ha2⟩ := hθ (cX.obj x)
    refine ⟨congrArg r.obj (a1.trans a2), ?_⟩
    rw [hcomp, Functor.map_comp]
    change r.map (q.map _) ≫ r.map (q.map _) = _
    rw [ha1, ha2, eqToHom_map, eqToHom_map, eqToHom_trans]
  let mIso : Pseudofunctor.CoGrothendieck.map k ⋙ cP ≅
      Pseudofunctor.CoGrothendieck.map k' ⋙ cP := eK ≪≫ e'.symm
  have hmIso : ∀ x, ∃ h, π.map (mIso.hom.app x) = eqToHom h := by
    intro x
    obtain ⟨a1, ha1⟩ := heK x
    obtain ⟨a2, ha2⟩ := vertical_inv_of_iso π (e'.app x) (he' x)
    refine ⟨a1.trans a2, ?_⟩
    change π.map (eK.hom.app x ≫ (e'.app x).inv) = _
    rw [π.map_comp, ha1, ha2, eqToHom_trans]
  let η : Pseudofunctor.CoGrothendieck.map k ≅ Pseudofunctor.CoGrothendieck.map k' :=
    NatIso.ofComponents (fun x => cP.preimageIso (mIso.app x)) (fun {x y} m => cP.map_injective (by
      rw [cP.map_comp, cP.map_comp]
      exact (congrArg (_ ≫ ·) (cP.map_preimage _)).trans ((mIso.hom.naturality m).trans
        (congrArg (· ≫ _) (cP.map_preimage _).symm))))
  have hη : ∀ x, (η.hom.app x).base = 𝟙 x.base := by
    intro x
    have h := Functor.congr_hom hcP (η.hom.app x)
    have hmap : (cP ⋙ π).map (η.hom.app x) = π.map (mIso.hom.app x) :=
      congrArg π.map (cP.map_preimage _)
    obtain ⟨a, ha⟩ := hmIso x
    rw [hmap, ha] at h
    apply (cancel_epi (eqToHom (Functor.congr_obj hcP ((Pseudofunctor.CoGrothendieck.map k).obj x)))).1
    apply (cancel_mono (eqToHom (Functor.congr_obj hcP ((Pseudofunctor.CoGrothendieck.map k').obj x)).symm)).1
    refine (Category.assoc _ _ _).trans (h.symm.trans ?_)
    exact ((congrArg (· ≫ eqToHom _) (Category.comp_id _)).trans (eqToHom_trans _ _)).symm
  obtain ⟨i, -⟩ := exists_strongTransIso_of_total k k' η hη
  exact ⟨i⟩

/-- Marked cartesian unit lifts for two coherent actions, together with a vertical natural
isomorphism commuting them with equivariant postcomposition. -/
theorem exists_equivariantUnitLift_natural
    {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F F' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (A' : CoherentGroupPresheafAction (yonedaGrp.obj G) F')
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hF' : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F'.obj ⟨U⟩))
    (α : A.action ⟶ A'.action) :
    let VA := (trivialTorsorPointedFamily G).evaluation A hF
    let VA' := (trivialTorsorPointedFamily G).evaluation A' hF'
    let TA := actionSectionFunctor A hF
    let TA' := actionSectionFunctor A' hF'
    ∃ (L : StrictLiftData (PointedTorsorFamily.Kd A)
          (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
      (ι : ∀ z : F.CoGrothendieck, (VA.ev z.base).obj (L.pt z) ≅ TA.obj (op z))
      (L' : StrictLiftData (PointedTorsorFamily.Kd A')
          (Pseudofunctor.CoGrothendieck.forget F' ⋙ trivialTorsorFunctor G))
      (ι' : ∀ z : F'.CoGrothendieck, (VA'.ev z.base).obj (L'.pt z) ≅ TA'.obj (op z))
      (N : L.functor ⋙ stackActionQuotientTotalMap G α ≅
        Pseudofunctor.CoGrothendieck.map (show F ⟶ F' from A.restrict ▸ A'.restrict ▸
          (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α) ⋙
          L'.functor),
      (∀ z, (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
        (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op z.base))) (ι z).hom) ∧
      (∀ {z z' : F.CoGrothendieck} (h : z ⟶ z'),
        ((ι z').hom ≫ TA.map h.op ≫ (ι z).inv) ≫ (VA.ev z.base).map (L.hom h) =
          VA.θ h.base (L.pt z')) ∧
      (∀ z, (Pseudofunctor.Grothendieck.forget A'.action).IsHomLift
        (𝟙 ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op z.base))) (ι' z).hom) ∧
      (∀ {z z' : F'.CoGrothendieck} (h : z ⟶ z'),
        ((ι' z').hom ≫ TA'.map h.op ≫ (ι' z).inv) ≫ (VA'.ev z.base).map (L'.hom h) =
          VA'.θ h.base (L'.pt z')) ∧
      (∀ z, ∃ h, (N.hom.app z).base = eqToHom h) ∧
      (∀ {z z' : F.CoGrothendieck} (n : L.functor.obj z ⟶ L.functor.obj z')
        (g : z.base ⟶ z'.base),
        n.base ≫ eqToHom (Functor.congr_obj L.functor_forget z') =
          eqToHom (Functor.congr_obj L.functor_forget z) ≫ (trivialTorsorFunctor G).map g →
            ∃! h : z ⟶ z', h.base = g ∧ L.functor.map h = n) ∧
      (∀ (y : StackActionQuotientTotal G A) (U : Over S)
        (ζ : y.base ≅ (trivialTorsorFunctor G).obj U),
        ∃ (z : F.CoGrothendieck) (hz : z.base = U) (k : y ≅ L.functor.obj z),
          k.hom.base ≫ eqToHom (Functor.congr_obj L.functor_forget z) ≫
            (trivialTorsorFunctor G).map (eqToHom hz) = ζ.hom) ∧
      ∀ {z z' : F'.CoGrothendieck} (n : L'.functor.obj z ⟶ L'.functor.obj z')
        (g : z.base ⟶ z'.base),
        n.base ≫ eqToHom (Functor.congr_obj L'.functor_forget z') =
          eqToHom (Functor.congr_obj L'.functor_forget z) ≫ (trivialTorsorFunctor G).map g →
            ∃! h : z ⟶ z', h.base = g ∧ L'.functor.map h = n := by
  intro VA VA' TA TA'
  obtain ⟨L, i, hi, hL, full, ess⟩ :=
    StrictEvaluation.exists_strictLiftData_cartesian (unitFunctor_sectionEvaluation A hF)
      (fun _ => coherentEquivariantMapFibreGroupoid G A hF _)
  obtain ⟨L', i', hi', hL', full', -⟩ :=
    StrictEvaluation.exists_strictLiftData_cartesian (unitFunctor_sectionEvaluation A' hF')
      (fun _ => coherentEquivariantMapFibreGroupoid G A' hF' _)
  obtain ⟨e, he⟩ := actionSectionFunctor_naturality A A' hF hF' α
  let f' : F ⟶ F' := A.restrict ▸ A'.restrict ▸
    (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α
  let m := Pseudofunctor.CoGrothendieck.map f'
  have hN : ∃ N : L.functor ⋙ stackActionQuotientTotalMap G α ≅ m ⋙ L'.functor,
      ∀ z, ∃ h, (N.hom.app z).base = eqToHom h := by
    let φ : coherentEquivariantMapsFunctor G A ⟶ coherentEquivariantMapsFunctor G A' :=
      { app := fun Q => (coherentEquivariantMapsPostcomp G α Q.unop).toCatHom
        naturality := fun {Q Q'} a => by
          apply Cat.Hom.ext
          apply eq_of_comp_fiberInclusion
          rfl }
    have hφ : coherentEquivariantMapsFunctorMap G α = φ :=
      coherentEquivariantMapsFunctorMap_def G α
    let κ := Functor.whiskerLeft (torsorTotalSpace G).op φ
    unfold stackActionQuotientTotalMap
    rw [hφ]
    obtain ⟨ξ, hξ⟩ := exists_lift_compatible VA VA'
      κ (Pseudofunctor.Grothendieck.map α)
      (Pseudofunctor.Grothendieck.map_comp_forget α)
      (fun d x => (trivialTorsorPointedFamily G).evaluation_obj_postcomp hF hF' α d x)
      (fun d _ _ ξ => (trivialTorsorPointedFamily G).evaluation_map_postcomp hF hF' α d ξ _ _)
      (fun g x h₂ => (trivialTorsorPointedFamily G).evaluation_θ_postcomp hF hF' α g x _ h₂)
      (fun d _ _ ξ => vertical_of_isHomLift _ _
        ((trivialTorsorPointedFamily G).evaluation_ev_lift A' hF' d ξ))
      m (Pseudofunctor.CoGrothendieck.forget F') TA TA' e
      (fun z => vertical_of_isHomLift _ _ (he z)) L L' i
      (fun z => vertical_of_isHomLift _ _ (hi z)) i'
      (fun z => vertical_inv_of_iso _ _ (vertical_of_isHomLift _ _ (hi' z))) hL hL'
    exact StrictLiftData.exists_mapIso
      (β := Pseudofunctor.CoGrothendieck.forget F' ⋙ trivialTorsorFunctor G) κ m L L'
      (fun _ => coherentEquivariantMapFibreGroupoid G A' hF' _) ξ (fun f e₀ => hξ f e₀)
  obtain ⟨N, hNbase⟩ := hN
  exact ⟨L, i, L', i', N, hi, hL, hi', hL', hNbase, full, ess, full'⟩

/-- A stack morphism into `[X/G]` whose total functor, read through the slice presentation, is
vertically isomorphic to `Φ` is isomorphic to the extension of a slice morphism `j` whose total
functor is also vertically isomorphic to `Φ`. -/
theorem exists_strongTransIso_of_unitLift
    {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (j : X.val ⟶ (stackActionQuotientSlicePresentation G X A).1)
    (k : (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor ⟶
      (stackActionQuotient G X A).X.toSchPseudofunctor)
    (Φ : X.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (eK : Pseudofunctor.CoGrothendieck.map k ⋙
        (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1 ⋙
          (stackActionQuotientSlicePresentation G X A).2.val.functor) ≅
      sliceExtensionTotalComparison X.val ⋙ Φ)
    (heK : ∀ x, ∃ h, (stackActionQuotientProjection G A ⋙ Over.forget S).map (eK.hom.app x) =
      eqToHom h)
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙
        (stackActionQuotientSlicePresentation G X A).2.val.functor ≅ Φ)
    (hθ : ∀ z, ∃ h, (stackActionQuotientProjection G A).map (θ.hom.app z) = eqToHom h) :
    let PA := stackActionQuotientSlicePresentation G X A
    let hPA := stackActionQuotient_isStack G X A PA.1 PA.2.val PA.2.property
    Nonempty (k ≅ (StackOver.ofSliceMap X.property.1 hPA.1 X.property.2 hPA.2 j).left) := by
  intro PA hPA
  have := sliceExtensionTotalComparison_isEquivalence PA.1
  exact exists_strongTransIso_of_factor_equiv
    (F := sliceExtension X.val) (G := sliceExtension PA.1)
    (X' := X.val) (P' := PA.1)
    (sliceExtensionTotalComparison X.val)
    (sliceExtensionTotalComparison PA.1)
    PA.2.val.functor
    (stackActionQuotientProjection G A) (Over.forget S)
    PA.2.property
    ((congrArg (sliceExtensionTotalComparison PA.1 ⋙ · ⋙ Over.forget S) PA.2.property).trans
      (totalComparison_forget PA.1))
    k (StackOver.ofSliceMap X.property.1 hPA.1 X.property.2 hPA.2 j).left j Φ
    eK heK
    (StackOver.ofSliceMapComparison X.property.1 hPA.1 X.property.2 hPA.2 j)
    (StackOver.ofSliceMapComparison_vertical X.property.1 hPA.1 X.property.2 hPA.2 j)
    θ hθ

/-- If slice maps `jA` and `jB` lift vertically to a pair of cartesian unit functors commuting
vertically with equivariant postcomposition, then their stack extensions form a 2-Cartesian square
with `coherentActionUnderlyingMap` and `stackActionQuotientMap`. -/
theorem quotientEvaluation_unitCartesian_of_unitLifts
    {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (α : A.action ⟶ B.action)
    (jA : X.val ⟶ (stackActionQuotientSlicePresentation G X A).1)
    (jB : Y.val ⟶ (stackActionQuotientSlicePresentation G Y B).1)
    (ΦA : X.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (ΦB : Y.val.CoGrothendieck ⥤ StackActionQuotientTotal G B)
    (hΦA : ΦA ⋙ Pseudofunctor.CoGrothendieck.forget _ =
      Pseudofunctor.CoGrothendieck.forget X.val ⋙ trivialTorsorFunctor G)
    (hΦB : ΦB ⋙ Pseudofunctor.CoGrothendieck.forget _ =
      Pseudofunctor.CoGrothendieck.forget Y.val ⋙ trivialTorsorFunctor G)
    (N : ΦA ⋙ stackActionQuotientTotalMap G α ≅
      Pseudofunctor.CoGrothendieck.map (show X.val ⟶ Y.val from A.restrict ▸ B.restrict ▸
        (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α) ⋙ ΦB)
    (hN : ∀ z, ∃ h, (N.hom.app z).base = eqToHom h)
    (fullA : ∀ {z z' : X.val.CoGrothendieck} (n : ΦA.obj z ⟶ ΦA.obj z') (g : z.base ⟶ z'.base),
      n.base ≫ eqToHom (Functor.congr_obj hΦA z') =
        eqToHom (Functor.congr_obj hΦA z) ≫ (trivialTorsorFunctor G).map g →
          ∃! h : z ⟶ z', h.base = g ∧ ΦA.map h = n)
    (essA : ∀ (y : StackActionQuotientTotal G A) (U : Over S)
      (ζ : y.base ≅ (trivialTorsorFunctor G).obj U),
      ∃ (z : X.val.CoGrothendieck) (hz : z.base = U) (k : y ≅ ΦA.obj z),
        k.hom.base ≫ eqToHom (Functor.congr_obj hΦA z) ≫
          (trivialTorsorFunctor G).map (eqToHom hz) = ζ.hom)
    (fullB : ∀ {z z' : Y.val.CoGrothendieck} (n : ΦB.obj z ⟶ ΦB.obj z') (g : z.base ⟶ z'.base),
      n.base ≫ eqToHom (Functor.congr_obj hΦB z') =
        eqToHom (Functor.congr_obj hΦB z) ≫ (trivialTorsorFunctor G).map g →
          ∃! h : z ⟶ z', h.base = g ∧ ΦB.map h = n)
    (θA : Pseudofunctor.CoGrothendieck.map jA ⋙
        (stackActionQuotientSlicePresentation G X A).2.val.functor ≅ ΦA)
    (hθA : ∀ z, ∃ h, (stackActionQuotientProjection G A).map (θA.hom.app z) = eqToHom h)
    (θB : Pseudofunctor.CoGrothendieck.map jB ⋙
        (stackActionQuotientSlicePresentation G Y B).2.val.functor ≅ ΦB)
    (hθB : ∀ z, ∃ h, (stackActionQuotientProjection G B).map (θB.hom.app z) = eqToHom h) :
    let PA := stackActionQuotientSlicePresentation G X A
    let hPA := stackActionQuotient_isStack G X A PA.1 PA.2.val PA.2.property
    let kA : StackOver.Hom (StackOver.ofSlice X.val X.property.1 X.property.2)
        (stackActionQuotient G X A) :=
      StackOver.ofSliceMap X.property.1 hPA.1 X.property.2 hPA.2 jA
    let PB := stackActionQuotientSlicePresentation G Y B
    let hPB := stackActionQuotient_isStack G Y B PB.1 PB.2.val PB.2.property
    let kB : StackOver.Hom (StackOver.ofSlice Y.val Y.property.1 Y.property.2)
        (stackActionQuotient G Y B) :=
      StackOver.ofSliceMap Y.property.1 hPB.1 Y.property.2 hPB.2 jB
    IsTwoCartesian kA.left (coherentActionUnderlyingMap G X A Y B α).left
      (stackActionQuotientMap G X Y A B α).left kB.left := by
  intro PA hPA kA PB hPB kB
  obtain ⟨k, t, eK, et, hsq, heK, het⟩ :=
    stackActionQuotientMap_isTwoCartesian_of_unitFunctors G X Y A B α ΦA ΦB hΦA hΦB N hN
      fullA essA fullB
  obtain ⟨eTop⟩ := exists_strongTransIso_of_unitLift G X A jA k ΦA eK heK θA hθA
  obtain ⟨eBot⟩ := exists_strongTransIso_of_unitLift G Y B jB t ΦB et het θB hθB
  exact isTwoCartesian_of_iso_top_bot eTop eBot hsq

end HodgeAtoms.Stack

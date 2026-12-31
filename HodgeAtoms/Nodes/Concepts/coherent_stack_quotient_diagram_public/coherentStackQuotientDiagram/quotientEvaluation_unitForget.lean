module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientAtlas
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.unit.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.section_evaluation_cartesian
import HodgeAtoms.Nodes.Concepts.coherent_equivariant_map_fibre_groupoid
import HodgeAtoms.Nodes.Concepts.stack_action_quotient_forget_torsor_marking
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.total_square_transport
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Abstract cancellation of a presentation equivalence `sP ⋙ Pfun` to extract a strictly
vertical natural isomorphism `CoGrothendieck.map k ≅ CoGrothendieck.map kA` from vertical total
comparisons. -/
private theorem vertical_iso_of_comparisons
    {B : Type*} [Category* B]
    {F P : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {D₁ D₂ D₃ : Type*} [Category* D₁] [Category* D₂] [Category* D₃]
    (sX : F.CoGrothendieck ⥤ D₁)
    (sP : P.CoGrothendieck ⥤ D₂) (pP : D₂ ⥤ B)
    (Pfun : D₂ ⥤ D₃) (πP : D₃ ⥤ B)
    (hPfun : Pfun ⋙ πP = pP)
    (hcP : (sP ⋙ Pfun) ⋙ πP = Pseudofunctor.CoGrothendieck.forget P)
    [(sP ⋙ Pfun).IsEquivalence]
    (k kA : F ⟶ P)
    (J : D₁ ⥤ D₂) (N : D₁ ⥤ D₃)
    (eK : Pseudofunctor.CoGrothendieck.map k ⋙ (sP ⋙ Pfun) ≅ sX ⋙ N)
    (heK : ∀ x, ∃ h, πP.map (eK.hom.app x) = eqToHom h)
    (eComp : Pseudofunctor.CoGrothendieck.map kA ⋙ sP ≅ sX ⋙ J)
    (heComp : ∀ x, ∃ h, pP.map (eComp.hom.app x) = eqToHom h)
    (eJ : J ⋙ Pfun ≅ N)
    (heJ : ∀ y, ∃ h, πP.map (eJ.hom.app y) = eqToHom h) :
    ∃ η : Pseudofunctor.CoGrothendieck.map k ≅ Pseudofunctor.CoGrothendieck.map kA,
      ∀ x, (η.hom.app x).base = 𝟙 x.base := by
  let cP := sP ⋙ Pfun
  let eKA : Pseudofunctor.CoGrothendieck.map kA ⋙ cP ≅ sX ⋙ N :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eComp Pfun ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft sX eJ
  have heKA : ∀ x, ∃ h, πP.map (eKA.hom.app x) = eqToHom h := by
    intro x
    obtain ⟨h1, hh1⟩ := heComp x
    have h1' : ∃ h, πP.map (Pfun.map (eComp.hom.app x)) = eqToHom h := by
      have hcongr := Functor.congr_hom hPfun (eComp.hom.app x)
      refine ⟨(Functor.congr_obj hPfun _).trans (h1.trans (Functor.congr_obj hPfun _).symm), ?_⟩
      change (Pfun ⋙ πP).map (eComp.hom.app x) = _
      rw [hcongr, hh1, eqToHom_trans, eqToHom_trans]
    obtain ⟨h1a, hh1a⟩ := h1'
    obtain ⟨h2, hh2⟩ := heJ (sX.obj x)
    refine ⟨h1a.trans h2, ?_⟩
    have happ : eKA.hom.app x = Pfun.map (eComp.hom.app x) ≫ eJ.hom.app (sX.obj x) := by
      dsimp only [eKA, cP, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
        Functor.associator_inv_app, Functor.associator_hom_app,
        Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
        Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.comp_obj]
      simp only [Category.id_comp]
    rw [happ, πP.map_comp, hh1a, hh2, eqToHom_trans]
  let μ : Pseudofunctor.CoGrothendieck.map k ⋙ cP ≅ Pseudofunctor.CoGrothendieck.map kA ⋙ cP :=
    eK ≪≫ eKA.symm
  have hμ : ∀ x, ∃ h, πP.map (μ.hom.app x) = eqToHom h := by
    intro x
    obtain ⟨h1, hh1⟩ := heK x
    obtain ⟨h2, hh2⟩ := heKA x
    have hinv : πP.map (eKA.inv.app x) = eqToHom h2.symm := by
      have hid : πP.map (eKA.hom.app x) ≫ πP.map (eKA.inv.app x) = 𝟙 _ := by
        rw [← πP.map_comp, Iso.hom_inv_id_app, πP.map_id]
      rw [hh2] at hid
      exact (cancel_epi (eqToHom h2)).1
        (hid.trans ((eqToHom_trans h2 h2.symm).trans (eqToHom_refl _ _)).symm)
    refine ⟨h1.trans h2.symm, ?_⟩
    change πP.map (eK.hom.app x ≫ eKA.inv.app x) = _
    rw [πP.map_comp, hh1, hinv, eqToHom_trans]
  let ff := (Functor.FullyFaithful.ofFullyFaithful cP).whiskeringRight F.CoGrothendieck
  let η : Pseudofunctor.CoGrothendieck.map k ≅ Pseudofunctor.CoGrothendieck.map kA :=
    ff.preimageIso μ
  have hη : ∀ x, cP.map (η.hom.app x) = μ.hom.app x := fun x =>
    congrArg (fun τ => τ.app x) (ff.map_preimage μ.hom)
  refine ⟨η, fun x => ?_⟩
  obtain ⟨h, hh⟩ := hμ x
  have h1 : (cP ⋙ πP).map (η.hom.app x) = eqToHom h := by
    change πP.map (cP.map (η.hom.app x)) = eqToHom h
    rw [hη x, hh]
  have h2 := Functor.congr_hom hcP.symm (η.hom.app x)
  change (Pseudofunctor.CoGrothendieck.forget P).map (η.hom.app x) = _
  rw [h2, h1, eqToHom_trans, eqToHom_trans, eqToHom_refl]
  rfl

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- Build the 2-Cartesian unit square from a cartesian unit functor `Φ` together with the
full vertical natural isomorphism `eK` on total categories. -/
private theorem exists_unitSquare_totalComparison
    {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (Φ : X.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hΦ : Φ ⋙ Pseudofunctor.CoGrothendieck.forget _ =
      Pseudofunctor.CoGrothendieck.forget X.val ⋙ trivialTorsorFunctor G)
    (full : ∀ {z z' : X.val.CoGrothendieck} (n : Φ.obj z ⟶ Φ.obj z') (g : z.base ⟶ z'.base),
      n.base ≫ eqToHom (Functor.congr_obj hΦ z') =
        eqToHom (Functor.congr_obj hΦ z) ≫ (trivialTorsorFunctor G).map g →
          ∃! h : z ⟶ z', h.base = g ∧ Φ.map h = n)
    (ess : ∀ (y : StackActionQuotientTotal G A) (U : Over S)
      (ζ : y.base ≅ (trivialTorsorFunctor G).obj U),
      ∃ (z : X.val.CoGrothendieck) (hz : z.base = U) (k : y ≅ Φ.obj z),
        k.hom.base ≫ eqToHom (Functor.congr_obj hΦ z) ≫
          (trivialTorsorFunctor G).map (eqToHom hz) = ζ.hom) :
    ∃ (k : StackInGroupoids.Hom (OnBase X).X (stackActionQuotient G X A).X)
      (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X)
      (eK : Pseudofunctor.CoGrothendieck.map k ⋙
        (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1 ⋙
          (stackActionQuotientSlicePresentation G X A).2.val.functor) ≅
        sliceExtensionTotalComparison X.val ⋙ Φ),
      (∀ x, ∃ h, (stackActionQuotientProjection G A ⋙ Over.forget S).map (eK.hom.app x) =
        eqToHom h) ∧
      IsTwoCartesian k (OnBase X).toBase (stackActionQuotientForget G X A).left t ∧
      ∀ (T : Scheme.{u}) (x : T ⟶ S),
        ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
              ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
          ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h := by
  obtain ⟨eQ, heQ⟩ := stackActionQuotientForgetTorsorMarking G X A
  obtain ⟨ep, hep⟩ := exists_toBase_marking X.val X.property.1 X.property.2
  have := sliceExtensionTotalComparison_isEquivalence X.val
  have := sliceExtensionTotalComparison_isEquivalence (stackActionQuotientSlicePresentation G X A).1
  have := sliceExtensionTotalComparison_isEquivalence (quotientSlice G.X (Over.mk (𝟙 S)))
  obtain ⟨k, t, eK, et, sq, heK, het, -⟩ := exists_twoCartesianSquareAt_of_models
    (P := sliceExtension (stackActionQuotientSlicePresentation G X A).1)
    (H := sliceExtension (quotientSlice G.X (Over.mk (𝟙 S))))
    (Y := (schemeStack S).toSchPseudofunctor) (F := sliceExtension X.val)
    (fun T => (stackActionQuotient G X A).X.isGroupoid _)
    (fun T => (quotientStackOver G.X (Over.mk (𝟙 S))).X.isGroupoid _)
    (fun T => (schemeStack S).isGroupoid _)
    (stackActionQuotientForget G X A).left
    (OnBase X).toBase
    (totalProj X.val) (stackActionQuotientProjection G A ⋙ Over.forget S)
    (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))) (Over.forget S)
    (K' := Φ) (Q' := Pseudofunctor.CoGrothendieck.forget _)
    (p' := Pseudofunctor.CoGrothendieck.forget X.val) (t' := trivialTorsorFunctor G)
    ((congrArg (· ⋙ totalProj (quotientSlice G.X (Over.mk (𝟙 S)))) hΦ).trans
      (congrArg (Pseudofunctor.CoGrothendieck.forget X.val ⋙ · ⋙ Over.forget S)
        (trivialTorsorFunctor_forget G)))
    rfl
    (congrArg (· ⋙ Over.forget S) (trivialTorsorFunctor_forget G))
    (sliceExtensionTotalComparison X.val)
    (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1 ⋙
      (stackActionQuotientSlicePresentation G X A).2.val.functor)
    (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S))))
    (schemeStackTotalFunctor S)
    (totalComparison_forget _)
    ((congrArg (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1 ⋙
      · ⋙ Over.forget S) (stackActionQuotientSlicePresentation G X A).2.property).trans
        (totalComparison_forget _))
    (totalComparison_forget _)
    schemeStackTotalFunctor_forget
    eQ
    (fun x => map_eqToHom_of_isHomLift _ (Over.forget S) _ (heQ x))
    ep hep hΦ
    (fun {z z'} n g h => by
      obtain ⟨m, ⟨h₁, h₂⟩, hu⟩ := full n g h
      exact ⟨m, ⟨h₂, h₁⟩, fun m' hm' => hu m' ⟨hm'.2, hm'.1⟩⟩)
    (fun y U ζ => by
      obtain ⟨z, hz, i, hi⟩ := ess y U ζ
      refine ⟨z, i, eqToIso hz.symm, ?_⟩
      subst hz
      have h : (trivialTorsorFunctor G).map (𝟙 z.base) = 𝟙 _ := (trivialTorsorFunctor G).map_id _
      refine Eq.trans ?_ (congrArg (· ≫ _) hi)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine congrArg (i.hom.base ≫ ·) ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      have h' : (trivialTorsorFunctor G).map (𝟙 z.base) ≫ (trivialTorsorFunctor G).map (𝟙 z.base) =
          𝟙 _ := (congrArg (· ≫ (trivialTorsorFunctor G).map (𝟙 z.base)) h).trans
        ((Category.id_comp _).trans h)
      exact ((congrArg (eqToHom (Functor.congr_obj hΦ z) ≫ ·) h').trans
        (Category.comp_id _)).symm)
  exact ⟨k, t, eK, heK, ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩,
    fun T x =>
      let hobj := congrArg (trivialTorsorFunctor G).obj
        (schemeStackTotalFunctor_obj S ⟨T, ⟨⟨x⟩⟩⟩)
      ⟨et.app ⟨T, ⟨⟨x⟩⟩⟩ ≪≫ eqToIso hobj, by
        obtain ⟨h, hh⟩ := het ⟨T, ⟨⟨x⟩⟩⟩
        refine ⟨h.trans (congrArg (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).obj hobj), ?_⟩
        change (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map
          (et.hom.app ⟨T, ⟨⟨x⟩⟩⟩ ≫ eqToHom hobj) = _
        rw [(totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map_comp, hh, eqToHom_map,
          eqToHom_trans]⟩⟩

/-- Assemble the 2-Cartesian unit square for a slice map `jA` vertically isomorphic to a
cartesian unit functor `Φ`. -/
private theorem quotientEvaluation_unitForget_of_unitFunctor
    {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (Φ : X.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hΦ : Φ ⋙ Pseudofunctor.CoGrothendieck.forget _ =
      Pseudofunctor.CoGrothendieck.forget X.val ⋙ trivialTorsorFunctor G)
    (full : ∀ {z z' : X.val.CoGrothendieck} (n : Φ.obj z ⟶ Φ.obj z') (g : z.base ⟶ z'.base),
      n.base ≫ eqToHom (Functor.congr_obj hΦ z') =
        eqToHom (Functor.congr_obj hΦ z) ≫ (trivialTorsorFunctor G).map g →
          ∃! h : z ⟶ z', h.base = g ∧ Φ.map h = n)
    (ess : ∀ (y : StackActionQuotientTotal G A) (U : Over S)
      (ζ : y.base ≅ (trivialTorsorFunctor G).obj U),
      ∃ (z : X.val.CoGrothendieck) (hz : z.base = U) (k : y ≅ Φ.obj z),
        k.hom.base ≫ eqToHom (Functor.congr_obj hΦ z) ≫
          (trivialTorsorFunctor G).map (eqToHom hz) = ζ.hom)
    (jA : X.val ⟶ (stackActionQuotientSlicePresentation G X A).1)
    (eJ : Pseudofunctor.CoGrothendieck.map jA ⋙
        (stackActionQuotientSlicePresentation G X A).2.val.functor ≅ Φ)
    (heJ : ∀ z : X.val.CoGrothendieck,
      ∃ h, (stackActionQuotientProjection G A).map (eJ.hom.app z) = eqToHom h) :
    let PA := stackActionQuotientSlicePresentation G X A
    let hPA := stackActionQuotient_isStack G X A PA.1 PA.2.val PA.2.property
    let kA : StackOver.Hom (OnBase X) (stackActionQuotient G X A) :=
      StackOver.ofSliceMap X.property.1 hPA.1 X.property.2 hPA.2 jA
    ∃ t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X,
      IsTwoCartesian kA.left (OnBase X).toBase (stackActionQuotientForget G X A).left t ∧
      ∀ (T : Scheme.{u}) (x : T ⟶ S),
        ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
              ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
          ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h := by
  intro PA hPA kA
  obtain ⟨k, t, eK, heK, hsq, ht⟩ :=
    exists_unitSquare_totalComparison G X A Φ hΦ full ess
  have := sliceExtensionTotalComparison_isEquivalence PA.1
  let πP : StackActionQuotientTotal G A ⥤ Scheme.{u} :=
    stackActionQuotientProjection G A ⋙ Over.forget S
  have hPfun : PA.2.val.functor ⋙ πP = totalProj PA.1 :=
    congrArg (· ⋙ Over.forget S) PA.2.property
  have hcP : (sliceExtensionTotalComparison PA.1 ⋙ PA.2.val.functor) ⋙ πP =
      Pseudofunctor.CoGrothendieck.forget (sliceExtension PA.1) :=
    (congrArg (sliceExtensionTotalComparison PA.1 ⋙ · ⋙ Over.forget S) PA.2.property).trans
      (totalComparison_forget _)
  obtain ⟨η, hbase⟩ := vertical_iso_of_comparisons
    (sliceExtensionTotalComparison X.val)
    (sliceExtensionTotalComparison PA.1) (totalProj PA.1)
    PA.2.val.functor πP hPfun hcP k kA.left
    (Pseudofunctor.CoGrothendieck.map jA) Φ
    eK heK
    (StackOver.ofSliceMapComparison X.property.1 hPA.1 X.property.2 hPA.2 jA)
    (fun x => map_eqToHom_of_isHomLift (Pseudofunctor.CoGrothendieck.forget PA.1)
      (Over.forget S) _
      (StackOver.ofSliceMapComparison_vertical X.property.1 hPA.1 X.property.2 hPA.2 jA x))
    eJ
    (fun y => by
      obtain ⟨h, hh⟩ := heJ y
      exact ⟨congrArg (Over.forget S).obj h, by
        change (Over.forget S).map ((stackActionQuotientProjection G A).map (eJ.hom.app y)) = _
        rw [hh, eqToHom_map]⟩)
  obtain ⟨i, -⟩ := exists_strongTransIso_of_total k kA.left η hbase
  exact ⟨t, isTwoCartesian_of_iso_top_bot (bot := t) (bot' := t) i (Iso.refl _) hsq, ht⟩

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] {X Y : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val}

theorem quotientEvaluation_unitForget
    (qA : A.action ⟶ (Grothendieck.forget
      (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp
      (stackActionQuotientSlicePresentation G X A).1)
    (hA : IsTorsorQuotientCoconeEvaluationId G X
      ⟨(stackActionQuotientSlicePresentation G X A).1,
        stackActionQuotient_isStack G X A _ _ (stackActionQuotientSlicePresentation G X A).2.property⟩
      A qA (𝟙 _)) :
    let PA := stackActionQuotientSlicePresentation G X A
    let hPA := stackActionQuotient_isStack G X A PA.1 PA.2.val PA.2.property
    let jA : X.val ⟶ PA.1 := Eq.mp
      (congrArg₂ (fun C D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} => C ⟶ D)
        A.restrict (identityLabelProjection G PA.1))
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft qA)
    let kA : StackOver.Hom (OnBase X) (stackActionQuotient G X A) :=
      StackOver.ofSliceMap X.property.1 hPA.1 X.property.2 hPA.2 jA
    ∃ t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X,
      IsTwoCartesian kA.left (OnBase X).toBase (stackActionQuotientForget G X A).left t ∧
      ∀ (T : Scheme.{u}) (x : T ⟶ S),
        ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
              ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
          ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h := by
  intro PA hPA jA kA
  obtain ⟨N, ι, hι, hN, full, ess⟩ := StrictEvaluation.exists_strictLiftData_cartesian
    (unitFunctor_sectionEvaluation A X.property.1)
    (fun y => coherentEquivariantMapFibreGroupoid G A X.property.1 ((torsorTotalSpace G).obj y.unop))
  obtain ⟨eJ, heJ⟩ := IsTorsorQuotientCoconeEvaluationId.exists_unitLift_iso G qA hA N ι hι hN
  exact quotientEvaluation_unitForget_of_unitFunctor G X A N.functor N.functor_forget full ess
    jA eJ heJ

end HodgeAtoms.Stack

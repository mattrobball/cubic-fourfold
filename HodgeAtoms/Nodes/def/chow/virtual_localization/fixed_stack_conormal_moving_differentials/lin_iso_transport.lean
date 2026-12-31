module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_differential
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification.linearization.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.trivial_action_conormal_laws
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.conormal_iso_laws
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "BaseAct(" G "," F ")" => trivialCoherentAction (yonedaGrp.obj G) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The unit law for the conjugated conormal linearization with opaque `act` and `fix`. -/
private theorem trivialAction_conormalIso_unitLaw
    {S : Scheme.{u}} {G : Grp (Over S)} [Flat G.X.hom] {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X)) (hi : Stack.IsClosedImmersion i.left)
    (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct G.X (OnBase F)).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G.X (OnBase X)).X)
    (act : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase X)).X (OnBase X).X)
    (fix : Cell((groupSchemeActionProduct G.X (OnBase F)).X, (OnBase X).X;
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).vcomp i.left,
      (groupSchemeActionProductMap G.X i).left.vcomp act))
    [hb₁ : IsIso (dmConormalBaseChange hF hX hGF hGX i.left
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
      (groupSchemeActionProductMap G.X i).left (actionProductProjectionCell G i))]
    [IsIso (dmConormalBaseChange hF hX hGF hGX i.left act
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
      (groupSchemeActionProductMap G.X i).left fix)]
    (ηa : Cell((OnBase X).X, (OnBase X).X; (trivialDmStackGroupAction G X).unitMap.vcomp act,
      Pseudofunctor.StrongTrans.id (OnBase X).X.toSchPseudofunctor))
    (hunit : IsFixingUnitCompatible G i act fix ηa)
    {N : DifferentialStackModules (OnBase F).X}
    (eCon : dmConormalModule i.left hX hF ≅ N) :
    twoTermUnitLaw S G.X hF (trivialDmStackGroupAction G F) hGF
      (trivialActionLinIso G F hF hGF
        (((dmModulePullback (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
            hF hGF).mapIso eCon.symm ≪≫
          asIso (dmConormalBaseChange hF hX hGF hGX i.left
            (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))
            (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
            (groupSchemeActionProductMap G.X i).left (actionProductProjectionCell G i))) ≪≫
        ((dmModulePullback (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
            hF hGF).mapIso eCon.symm ≪≫
          asIso (dmConormalBaseChange hF hX hGF hGX i.left act
            (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
            (groupSchemeActionProductMap G.X i).left fix)).symm)) := by
  have := isIso_dmConormalBaseChange_unitProductSquareCell i hi hF hX hGF hGX hb₁
  exact twoTermUnitLaw_of_dmConormalBaseChange_iso hF hX (trivialDmStackGroupAction G F) hGF hGX
    i.left eCon _ rfl (trivialDmStackGroupAction_smul_eq_proj G F).symm rfl
    (groupSchemeActionProductMap G.X i).left
    (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) act
    (actionProductProjectionCell G i) fix (trivialDmStackGroupAction G X).unitMap
    (unitProductSquareCell G i) (eqToIso (trivialDmStackGroupAction G X).unitMap_snd) ηa hunit
    (trivialActionLinIso_hom_heq G F hF hGF _)

/-- The cocycle law for the conjugated conormal linearization with opaque `act` and `fix`. -/
private theorem trivialAction_conormalIso_cocycleLaw
    {S : Scheme.{u}} {G : Grp (Over S)} [Flat G.X.hom] {F X : FppfSliceStack S}
    (i : StackOver.Hom (OnBase F) (OnBase X)) (hi : Stack.IsClosedImmersion i.left)
    (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct G.X (OnBase F)).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G.X (OnBase X)).X)
    (hGGF : IsDeligneMumford (tripDom (S := S) (G := G.X) (OnBase F).toBase))
    (act : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase X)).X (OnBase X).X)
    (hOver : Pseudofunctor.StrongTrans.vcomp act (OnBase X).toBase =
      (groupSchemeActionProduct G.X (OnBase X)).toBase)
    (fix : Cell((groupSchemeActionProduct G.X (OnBase F)).X, (OnBase X).X;
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).vcomp i.left,
      (groupSchemeActionProductMap G.X i).left.vcomp act))
    [hb₁ : IsIso (dmConormalBaseChange hF hX hGF hGX i.left
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
      (groupSchemeActionProductMap G.X i).left (actionProductProjectionCell G i))]
    [IsIso (dmConormalBaseChange hF hX hGF hGX i.left act
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
      (groupSchemeActionProductMap G.X i).left fix)]
    (ηm : Cell(tripDom (S := S) (G := G.X) (OnBase X).toBase, (OnBase X).X;
      (trivialDmStackGroupAction G X).mulWhisker.vcomp act,
      (coherentActionWhiskerMap G act hOver).vcomp act))
    (hmul : IsFixingMulCompatible G i act hOver fix ηm)
    {N : DifferentialStackModules (OnBase F).X}
    (eCon : dmConormalModule i.left hX hF ≅ N) :
    twoTermCocycleLaw S G.X hF (trivialDmStackGroupAction G F) hGF hGGF
      (trivialActionLinIso G F hF hGF
        (((dmModulePullback (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
            hF hGF).mapIso eCon.symm ≪≫
          asIso (dmConormalBaseChange hF hX hGF hGX i.left
            (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))
            (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
            (groupSchemeActionProductMap G.X i).left (actionProductProjectionCell G i))) ≪≫
        ((dmModulePullback (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
            hF hGF).mapIso eCon.symm ≪≫
          asIso (dmConormalBaseChange hF hX hGF hGX i.left act
            (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
            (groupSchemeActionProductMap G.X i).left fix)).symm)) := by
  have hGGX : IsDeligneMumford (tripDom (S := S) (G := G.X) (OnBase X).toBase) :=
    tripDom_isDeligneMumford G hX
  have := isIso_dmConormalBaseChange_faceDropProductSquareCell i hi hF hX hGF hGX hGGF hGGX hb₁
  exact twoTermCocycleLaw_of_dmConormalBaseChange_iso hF hX (trivialDmStackGroupAction G F) hGF hGX
    hGGF hGGX i.left eCon _ rfl rfl rfl (trivialDmStackGroupAction_smul_eq_proj G F).symm rfl _ _
    act (actionProductProjectionCell G i) fix (tripActionProductMap G i) (mulProductSquareCell G i)
    (actionWhiskerProductSquareCell G i act hOver fix) (faceDropProductSquareCell G i)
    ((trivialDmStackGroupAction G F).mulWhisker_snd.trans
      (trivialDmStackGroupAction G F).faceDrop_snd.symm)
    (((trivialDmStackGroupAction G F).mulWhisker_snd.trans
      (trivialDmStackGroupAction G F).faceDrop_snd.symm).trans
        (trivialAction_actWhisker_snd G F).symm)
    (trivialAction_actWhisker_snd G F)
    (eqToIso ((trivialDmStackGroupAction G X).mulWhisker_snd.trans
      (trivialDmStackGroupAction G X).faceDrop_snd.symm)) ηm
    (coherentActionWhiskerMap_sndIso G act hOver) (coherentAction_hmr_cell_eq G i) hmul
    (coherentAction_hbr_cell_eq G i act hOver fix) (trivialActionLinIso_inv_heq G F hF hGF _)

/-- Transport the `G`-linearization of `coherentFixedConormalDifferential` along any isomorphism
`iso : data.conormal ≅ N` of sheaves of modules on `F_et`, yielding a `G`-linearization on `N`
making `iso.hom` equivariant. -/
theorem coherentFixedConormal_linearization_of_iso
    {S : Scheme.{u}} {G : Grp (Over S)} [Flat G.X.hom]
    {F X : FppfSliceStack S} (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (α : (BaseAct(G, F)).action ⟶ A.action)
    (i : StackOver.Hom (OnBase F) (OnBase X))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
      sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
        (show F.val ⟶ X.val from (BaseAct(G, F)).restrict ▸ A.restrict ▸
          (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z))
    (hi : Stack.IsClosedImmersion i.left)
    (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct G.X (OnBase F)).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G.X (OnBase X)).X)
    (hGGF : IsDeligneMumford (tripDom (S := S) (G := G.X) (OnBase F).toBase))
    {N : DifferentialStackModules (OnBase F).X}
    (iso : (coherentFixedConormalDifferential A α i e vertical hi hF hX hGF hGX hGGF).conormal ≅ N) :
    ∃ lin : DmStackModuleLinearization S G.X hF (trivialDmStackGroupAction G F) hGF hGGF N,
      (dmModulePullback
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)) hF hGF).map iso.hom ≫
        lin.lin.hom =
      (coherentFixedConormalDifferential A α i e vertical hi hF hX hGF hGX hGGF).conormalLinearization.lin.hom ≫
        (dmModulePullback (trivialDmStackGroupAction G F).smul hF hGF).map iso.hom := by
  let data := coherentFixedConormalDifferential A α i e vertical hi hF hX hGF hGX hGGF
  have hSpec := (IsCoherentFixedConormal_def A α i e vertical hF hX hGF hGX hGGF data).mp
    (coherentFixedConormalDifferential_spec A α i e vertical hi hF hX hGF hGX hGGF)
  have hCon : data.conormal = dmConormalModule i.left hX hF := hSpec.2.2.1
  have hLin := (IsCoherentFixedConormalLinearization_def A α i e vertical hF hX hGF hGX hGGF data).mp
    hSpec.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine Exists.elim hLin fun hb₁ hLin₁ => ?_
  refine Exists.elim hLin₁ fun hb₂ hLin₂ => ?_
  have hLinEq := hLin₂.1
  have hMain :
      ∀ (fix : Cell((groupSchemeActionProduct G.X (OnBase F)).X, (OnBase X).X;
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).vcomp i.left,
          (groupSchemeActionProductMap G.X i).left.vcomp (coherentActionMorphism A).left))
        (hfix : fix = Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (trivialCoherentActionUnitCell G F) i.left ≪≫
          coherentActionMorphismCell (BaseAct(G, F)) A α i e vertical)
        [hb₁' : IsIso (dmConormalBaseChange hF hX hGF hGX i.left
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
          (groupSchemeActionProductMap G.X i).left (actionProductProjectionCell G i))]
        [hb₂' : IsIso (dmConormalBaseChange hF hX hGF hGX i.left (coherentActionMorphism A).left
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
          (groupSchemeActionProductMap G.X i).left fix)]
        (hLinEq' : HEq data.conormalLinearization.lin
          (asIso (dmConormalBaseChange hF hX hGF hGX i.left
            (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))
            (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
            (groupSchemeActionProductMap G.X i).left (actionProductProjectionCell G i)) ≪≫
          (asIso (dmConormalBaseChange hF hX hGF hGX i.left (coherentActionMorphism A).left
            (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
            (groupSchemeActionProductMap G.X i).left fix)).symm)),
        ∃ lin : DmStackModuleLinearization S G.X hF (trivialDmStackGroupAction G F) hGF hGGF N,
          (dmModulePullback
              (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)) hF hGF).map iso.hom ≫
            lin.lin.hom =
          data.conormalLinearization.lin.hom ≫
            (dmModulePullback (trivialDmStackGroupAction G F).smul hF hGF).map iso.hom := by
    intro fix hfix hb₁' hb₂' hLinEq'
    let prF := groupSchemeActionProjectionPseudofunctor G.X (OnBase F)
    let eCon : dmConormalModule i.left hX hF ≅ N := eqToIso hCon.symm ≪≫ iso
    obtain ⟨⟨ηa, hunit⟩, ηm, hmul⟩ := exists_action_cells G A α i e vertical fix hfix
    refine ⟨⟨trivialActionLinIso G F hF hGF _,
      trivialAction_conormalIso_unitLaw i hi hF hX hGF hGX _ fix ηa hunit eCon,
      trivialAction_conormalIso_cocycleLaw i hi hF hX hGF hGX hGGF _ (coherentActionMorphism A).w
        fix ηm hmul eCon⟩, ?_⟩
    have hEqAux : ∀ (sm : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase F)).X (OnBase F).X)
        (hsm : sm = prF)
        (C' : DifferentialStackModules (OnBase F).X) (hC' : C' = dmConormalModule i.left hX hF)
        (iso' : C' ≅ N)
        (lC : (dmModulePullback prF hF hGF).obj C' ≅ (dmModulePullback sm hF hGF).obj C')
        (hlC : HEq lC (asIso (dmConormalBaseChange hF hX hGF hGX i.left
            (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))
            (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
            (groupSchemeActionProductMap G.X i).left (actionProductProjectionCell G i)) ≪≫
          (asIso (dmConormalBaseChange hF hX hGF hGX i.left (coherentActionMorphism A).left
            (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
            (groupSchemeActionProductMap G.X i).left fix)).symm))
        (lN : (dmModulePullback prF hF hGF).obj N ≅ (dmModulePullback sm hF hGF).obj N)
        (hlN : HEq lN.hom
          (((dmModulePullback prF hF hGF).mapIso (eqToIso hC'.symm ≪≫ iso').symm ≪≫
              asIso (dmConormalBaseChange hF hX hGF hGX i.left
                (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))
                (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
                (groupSchemeActionProductMap G.X i).left (actionProductProjectionCell G i))) ≪≫
            ((dmModulePullback prF hF hGF).mapIso (eqToIso hC'.symm ≪≫ iso').symm ≪≫
              asIso (dmConormalBaseChange hF hX hGF hGX i.left (coherentActionMorphism A).left
                (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
                (groupSchemeActionProductMap G.X i).left fix)).symm).hom),
        (dmModulePullback prF hF hGF).map iso'.hom ≫ lN.hom =
        lC.hom ≫ (dmModulePullback sm hF hGF).map iso'.hom := by
      intro sm hsm C' hC' iso' lC hlC lN hlN
      subst hsm hC'
      obtain rfl := eq_of_heq hlC
      rw [eq_of_heq hlN]
      simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
        Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc]
      rw [← Category.assoc ((dmModulePullback prF hF hGF).map iso'.hom),
        ← CategoryTheory.Functor.map_comp, iso'.hom_inv_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
    exact hEqAux (trivialDmStackGroupAction G F).smul
      (trivialDmStackGroupAction_smul_eq_proj G F) data.conormal hCon iso
      data.conormalLinearization.lin hLinEq' _ (trivialActionLinIso_hom_heq G F hF hGF _)
  have := hb₁
  have := hb₂
  exact hMain _ rfl hLinEq

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections
public import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.projector_absorb
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.monomial_inverse
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.unit_action_projectors
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.projection_summand
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.monomial_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.categorical_orthogonality
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.group_algebra_coord_retract
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIso.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- The derived weight projectors are orthogonal idempotents, and on the image of the weight-`χ`
projector the descent automorphism is multiplication by the monomial `χ`. -/
theorem derivedWeightProjector_comp_and_monomial {S : Scheme.{u}} (r : ℕ)
    [DecidableEq (TauCeti.SplitTorus.characterGroup (Fin r))]
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    {K : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)}
    (desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S)
        (G := (splitTorusOver S (ULift.{u} (Fin r))).X)
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase)))
    :
    (∀ χ ψ : TauCeti.SplitTorus.characterGroup (Fin r),
      derivedWeightProjector r Y hY K desc χ ≫ derivedWeightProjector r Y hY K desc ψ =
        if ψ = χ then derivedWeightProjector r Y hY K desc χ else 0) ∧
    ∀ χ : TauCeti.SplitTorus.characterGroup (Fin r),
      (trivialActionDescentPullback r Y hY).map (derivedWeightProjector r Y hY K desc χ) ≫
          (trivialActionDescentAut r Y hY K desc).hom =
        (trivialActionDescentPullback r Y hY).map (derivedWeightProjector r Y hY K desc χ) ≫
          derivedUnitAction
            (Z := (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X
              ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
               (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X)
            (splitTorusMonomialMultiplication
              ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
               (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ χ)
            ((trivialActionDescentPullback r Y hY).obj K) ∧
      (trivialActionDescentAut r Y hY K desc).hom ≫
          (trivialActionDescentPullback r Y hY).map (derivedWeightProjector r Y hY K desc χ) =
        (trivialActionDescentPullback r Y hY).map (derivedWeightProjector r Y hY K desc χ) ≫
          derivedUnitAction
            (Z := (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X
              ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
               (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X)
            (splitTorusMonomialMultiplication
              ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
               (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ χ)
            ((trivialActionDescentPullback r Y hY).obj K) := by
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
  let PO := groupSchemeActionProduct T.X Y'
  have hP : IsDeligneMumford PO.X := groupSchemeActionProduct_isDeligneMumford T Y' hY
  have hQ : IsDeligneMumford (groupSchemeActionProduct T.X PO).X :=
    groupSchemeActionProduct_isDeligneMumford T PO hP
  have hR : IsDeligneMumford (tripDom (G := T.X) YOver.toBase) :=
    groupSchemeActionTriple_isDeligneMumford T Y' hY
  let act := trivialDmStackGroupAction T Y
  let p : StackInGroupoids.Hom PO.X YOver.X := groupSchemeActionProjectionPseudofunctor T.X Y'
  let q₂ : StackInGroupoids.Hom (groupSchemeActionProduct T.X PO).X PO.X :=
    groupSchemeActionProjectionPseudofunctor T.X PO
  have hcomp : Pseudofunctor.StrongTrans.vcomp act.assoc q₂ = act.faceDrop :=
    trivialAction_assoc_proj T Y
  obtain ⟨inv, hinv₁, hinv₂⟩ := trivialAction_assoc_hasInverse T Y
  have hθ : (dmStackDerivedPullback act.mulWhisker hP hR).mapIso desc.descentIso =
      dmDerivedCocycleIso hY hP hR inferInstance inferInstance inferInstance
        (act.mulWhisker_snd.trans act.faceDrop_snd.symm) desc.faceDropAction
        act.mul_smul.symm K desc.descentIso :=
    desc.descentCocycle.trans
      (congrFun (actionGroupoidCocycleIso_eq S T.X hY _ act K hP _ hR _ desc.faceDropAction)
        desc.descentIso)
  have hmap : ∀ (d : StackInGroupoids.Hom (tripDom (G := T.X) YOver.toBase) PO.X)
      (w : TauCeti.SplitTorus.characterGroup (Fin r))
      (M : DerivedCategory.{u + 1} (DifferentialStackModules PO.X)),
      (dmStackDerivedPullback d hP hR).map
          (derivedUnitAction (Z := PO.X) (splitTorusMonomialMultiplication Y' w) M) =
        derivedUnitAction
          (dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp d (actFst (G := T.X) Y'.toBase)) w)
          ((dmStackDerivedPullback d hP hR).obj M) :=
    fun d w M => dmStackDerivedPullback_map_splitTorusMonomial Y' hP hR d w M
  have hmap₁ : ∀ (w : TauCeti.SplitTorus.characterGroup (Fin r))
      (M : DerivedCategory.{u + 1} (DifferentialStackModules PO.X)),
      (dmStackDerivedPullback act.mulWhisker hP hR).map
          (derivedUnitAction (Z := PO.X) (splitTorusMonomialMultiplication Y' w) M) =
        derivedUnitAction
          (dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp act.faceDrop
              (actFst (G := T.X) Y'.toBase)) w ≫
            dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp
              (Pseudofunctor.StrongTrans.vcomp act.assoc act.actWhisker)
              (actFst (G := T.X) Y'.toBase)) w)
          ((dmStackDerivedPullback act.mulWhisker hP hR).obj M) := by
    intro w M
    exact (hmap act.mulWhisker w M).trans
      (congrArg (fun c => derivedUnitAction c ((dmStackDerivedPullback act.mulWhisker hP hR).obj M))
        (dmMonomialEndo_trivialAction_mul r Y w))
  have ha : ∀ (w : TauCeti.SplitTorus.characterGroup (Fin r))
      (M : DerivedCategory.{u + 1}
        (DifferentialStackModules (groupSchemeActionProduct T.X PO).X)),
      (dmStackDerivedPullback act.assoc hQ hR).map
          (derivedUnitAction (Z := (groupSchemeActionProduct T.X PO).X)
            (splitTorusMonomialMultiplication PO w) M) =
        derivedUnitAction
          (dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp
            (Pseudofunctor.StrongTrans.vcomp act.assoc act.actWhisker)
            (actFst (G := T.X) Y'.toBase)) w)
          ((dmStackDerivedPullback act.assoc hQ hR).obj M) := by
    intro w M
    refine (dmStackDerivedPullback_map_splitTorusMonomial PO hQ hR act.assoc w M).trans ?_
    rw [← trivialAction_hfst_b_eq T Y]
  have hcoord : ∀ (Z : StackInGroupoids.{u}) (m n : TauCeti.SplitTorus.characterGroup (Fin r)),
      groupAlgebraCoordIncl Z r m ≫ groupAlgebraCoordProj Z r n =
        if m = n then 𝟙 _ else 0 := by
    intro Z m n
    split
    · next h =>
      subst h
      exact groupAlgebraCoordIncl_comp_groupAlgebraCoordProj Z r m
    · next h =>
      classical
      rw [groupAlgebraCoordIncl_def, groupAlgebraCoordProj_def]
      exact Limits.Sigma.ι_π_of_ne _ (fun e => h (congrArg ULift.down e))
  have hG : IsColimit (Cofan.mk (groupAlgebraSheaf YOver.X r)
      fun i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
        groupAlgebraCoordIncl YOver.X r i.down) := by
    have h : (fun i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
        groupAlgebraCoordIncl YOver.X r i.down) = fun i => Sigma.ι
          (fun _ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
            SheafOfModules.unit (ringCatSheaf
              (structureSheafCommRing YOver.X.toSchPseudofunctor))) i := by
      funext i
      exact groupAlgebraCoordIncl_def YOver.X r i.down
    rw [h]
    exact coproductIsCoproduct _
  have hM := dmStackDerivedPullback_proj_isDmSmallQcoh r Y' hY K desc.quasicoherent
  have hnat : ∀ f : K ⟶ K,
      (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism p hY hP)).map
          ((dmStackDerivedPullback p hY hP).map f) ≫
        (splitTorusDerivedProjectionIso r Y' hY K desc.quasicoherent).hom =
      (splitTorusDerivedProjectionIso r Y' hY K desc.quasicoherent).hom ≫
        (f ⊗ₘ 𝟙 ((DerivedCategory.singleFunctor (DifferentialStackModules YOver.X) 0).obj
          (groupAlgebraSheaf YOver.X r))) := by
    intro f
    rw [splitTorusDerivedProjectionIso_eq r Y' hY K desc.quasicoherent]
    exact StackProjectionFormulaData.derivedProjectionIso_natural
      (splitTorusProjectionFormula r Y' hY) desc.quasicoherent desc.quasicoherent f
  have hAut : (trivialActionDescentAut r Y hY K desc).hom =
      desc.descentIso.hom ≫
        (dmStackDerivedPullbackEqualityAppIso act.smul p
          (trivialDmStackGroupAction_smul_eq_proj T Y) hY hP K).hom := by
    rw [trivialActionDescentAut_def r Y hY K desc]
    simp only [Iso.trans_hom]
    rfl
  have he : ∀ n : TauCeti.SplitTorus.characterGroup (Fin r),
      derivedWeightProjector r Y hY K desc n =
      (Sheaf.derivedPullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism p hY hP)).derivedAdj.homEquiv K
          ((dmStackDerivedPullback p hY hP).obj K)
          (desc.descentIso.hom ≫ (dmStackDerivedPullbackEqualityAppIso act.smul p
            (trivialDmStackGroupAction_smul_eq_proj T Y) hY hP K).hom) ≫
        (splitTorusDerivedProjectionIso r Y' hY K desc.quasicoherent).hom ≫
        (𝟙 K ⊗ₘ ((DerivedCategory.singleFunctor (DifferentialStackModules YOver.X) 0).map
            (groupAlgebraCoordProj YOver.X r n) ≫
          (HodgeAtoms.Stack.etaleDerivedTensorUnitIso YOver.X).inv)) ≫ (ρ_ K).hom := by
    intro n
    rw [derivedWeightProjector_def r Y hY K desc n, derivedWeightCoaction_def r Y hY K desc,
      ← hAut]
  have H := unitActionCoaction_comp (X := YOver.X) (P := PO.X)
    (Q := (groupSchemeActionProduct T.X PO).X) (R := tripDom (G := T.X) YOver.toBase)
    hY hP hQ hR p act.smul q₂ act.assoc inv act.faceDrop act.mulWhisker
    (Pseudofunctor.StrongTrans.vcomp act.assoc act.actWhisker) hcomp hinv₁ hinv₂
    (act.mulWhisker_snd.trans act.faceDrop_snd.symm) desc.faceDropAction act.mul_smul.symm
    (trivialDmStackGroupAction_smul_eq_proj T Y) K desc.descentIso hθ
    (I := TauCeti.SplitTorus.characterGroup (Fin r))
    (fun w => splitTorusMonomialMultiplication Y' w)
    (fun w => splitTorusMonomialMultiplication PO w) _ _
    (fun w M => hmap act.faceDrop w M) hmap₁
    (fun w M => hmap (Pseudofunctor.StrongTrans.vcomp act.assoc act.actWhisker) w M) ha
    (Sheaf.derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism p hY hP)).derivedAdj
    (Sheaf.derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism q₂ hP hQ)).derivedAdj
    (fun w => groupAlgebraCoordIncl YOver.X r w) (fun w => groupAlgebraCoordProj YOver.X r w)
    (hcoord YOver.X) hG
    (fun w => groupAlgebraCoordIncl PO.X r w) (fun w => groupAlgebraCoordProj PO.X r w)
    (hcoord PO.X)
    (splitTorusDerivedProjectionIso r Y' hY K desc.quasicoherent)
    (fun w => inc_comp_splitTorusDerivedProjectionIso_inv r Y' hY K desc.quasicoherent w)
    (splitTorusDerivedProjectionIso r PO hP _ hM)
    (fun w => inc_comp_splitTorusDerivedProjectionIso_inv r PO hP _ hM w)
    hnat (fun n => derivedWeightProjector r Y hY K desc n) he
  refine ⟨H.1, fun χ => ?_⟩
  rw [hAut]
  refine H.2 (fun w => w⁻¹) inv_inv (fun w => ?_) (fun f => ?_) χ
  · exact derivedUnitAction_splitTorusMonomial_mul_inv r Y' hP w _
  · rw [splitTorusDerivedProjectionIso_eq r PO hP _ hM]
    exact StackProjectionFormulaData.derivedProjectionIso_natural
      (splitTorusProjectionFormula r PO hP) hM hM f

/-- The derived weight projectors are orthogonal idempotents. -/
theorem derivedWeightProjector_comp {S : Scheme.{u}} (r : ℕ)
    [DecidableEq (TauCeti.SplitTorus.characterGroup (Fin r))]
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    {K : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)}
    (desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S)
        (G := (splitTorusOver S (ULift.{u} (Fin r))).X)
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase)))
    (χ ψ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    derivedWeightProjector r Y hY K desc χ ≫ derivedWeightProjector r Y hY K desc ψ =
      if ψ = χ then derivedWeightProjector r Y hY K desc χ else 0 :=
  (derivedWeightProjector_comp_and_monomial r Y hY desc).1 χ ψ

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.projector_orthogonality_torus
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.categorical_orthogonality
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.torus_scalars
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1

set_option cleanup.letToHave false in
open scoped Classical in
/-- Orthogonality of the weight projectors for an action of a split torus whose action morphism
equals the projection. The maps, the projection formulas and the scalars are variables, tied to the
torus by equations. -/
theorem splitTorus_projectors_orthogonal {S : Scheme.{u}} (r : ℕ) {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (act : DmStackGroupAction (S := S) (G := (splitTorusOver S (ULift.{u} (Fin r))).X) X toBase)
    (hR : IsDeligneMumford (tripDom (G := (splitTorusOver S (ULift.{u} (Fin r))).X) toBase))
    (q : StackInGroupoids.Hom (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X ⟨X, toBase⟩).X X)
    (hq : q = (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, toBase⟩ : StackOver S)))
    (hs : act.smul = q)
    (q₂ : StackInGroupoids.Hom (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, toBase⟩ : StackOver S))).X (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X ⟨X, toBase⟩).X)
    (b : StackInGroupoids.Hom (tripDom (G := (splitTorusOver S (ULift.{u} (Fin r))).X) toBase) (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X ⟨X, toBase⟩).X)
    (hb : Pseudofunctor.StrongTrans.vcomp act.assoc act.actWhisker = b)
    (ass : StackInGroupoids.Hom (tripDom (G := (splitTorusOver S (ULift.{u} (Fin r))).X) toBase) (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, toBase⟩ : StackOver S))).X)
    (hq₂ : q₂ = (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, toBase⟩ : StackOver S))))
    (hfst : Pseudofunctor.StrongTrans.vcomp b (actFst (G := (splitTorusOver S (ULift.{u} (Fin r))).X) toBase) = Pseudofunctor.StrongTrans.vcomp ass (actFst (G := (splitTorusOver S (ULift.{u} (Fin r))).X) (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, toBase⟩ : StackOver S)).toBase))
    (h_ass_q2 : Pseudofunctor.StrongTrans.vcomp ass q₂ = act.faceDrop)
    (h_ass_equiv : (dmModulePullback ass (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, toBase⟩ : StackOver S)) (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX)) hR).IsEquivalence)
    (pf₁ : StackProjectionFormulaData q hX (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX) (groupAlgebraSheaf X r))
    (pf₂ : StackProjectionFormulaData q₂ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX) (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, toBase⟩ : StackOver S)) (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX)) (groupAlgebraSheaf (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X ⟨X, toBase⟩).X r))
    (hpf₁ : HEq pf₁ (splitTorusProjectionFormula r (⟨X, toBase⟩ : StackOver S) hX))
    (hpf₂ : HEq pf₂ (splitTorusProjectionFormula r (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, toBase⟩ : StackOver S)) (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX)))
    (H : DifferentialStackModules X)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) H)
    (hmul : ∀ mu : TauCeti.SplitTorus.characterGroup (Fin r), dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp act.mulWhisker (actFst (G := (splitTorusOver S (ULift.{u} (Fin r))).X) toBase)) mu = dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp act.faceDrop (actFst (G := (splitTorusOver S (ULift.{u} (Fin r))).X) toBase)) mu ≫ dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp b (actFst (G := (splitTorusOver S (ULift.{u} (Fin r))).X) toBase)) mu)
    (lin : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hX act (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX) hR H)
    (l : (dmModulePullback q hX (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX)).obj H ≅ (dmModulePullback act.smul hX (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX)).obj H)
    (hl : HEq lin.lin.inv l.inv)
    (P : TauCeti.SplitTorus.characterGroup (Fin r) → (H ⟶ H))
    (hP : ∀ χ, P χ = dmModuleWeightProjectorOfProjFormula r q hX (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX) pf₁ H hH (l.hom ≫ (dmModulePullbackCongr hX (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX) hs).hom.app H) χ)
    (χ ψ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    P χ ≫ P ψ = if ψ = χ then P χ else 0 := by
  have hmq : Pseudofunctor.StrongTrans.vcomp act.mulWhisker q =
      Pseudofunctor.StrongTrans.vcomp act.faceDrop q := by
    subst hq
    exact act.mulWhisker_snd.trans act.faceDrop_snd.symm
  have hbq : Pseudofunctor.StrongTrans.vcomp b q =
      Pseudofunctor.StrongTrans.vcomp act.faceDrop q := by
    rw [← hs]
    subst hb
    refine Eq.trans ?_ (equivariantLinearization_hbq S _ act)
    rw [hs, hq]
  obtain ⟨sc₁, hsc₁⟩ := exists_monoidalUnit_scalar (fun mu : TauCeti.SplitTorus.characterGroup (Fin r) =>
    splitTorusMonomialMultiplication (⟨X, toBase⟩ : StackOver S) mu)
  obtain ⟨sc₂, hsc₂⟩ := exists_monoidalUnit_scalar (fun mu : TauCeti.SplitTorus.characterGroup (Fin r) =>
    splitTorusMonomialMultiplication
      (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, toBase⟩ : StackOver S)) mu)
  obtain ⟨scR, hscR⟩ := exists_monoidalUnit_scalar (fun mu : TauCeti.SplitTorus.characterGroup (Fin r) =>
    dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp b
      (actFst (G := (splitTorusOver S (ULift.{u} (Fin r))).X) toBase)) mu)
  obtain ⟨scm, hscm⟩ := exists_monoidalUnit_scalar (fun mu : TauCeti.SplitTorus.characterGroup (Fin r) =>
    dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp act.mulWhisker
      (actFst (G := (splitTorusOver S (ULift.{u} (Fin r))).X) toBase)) mu)
  obtain ⟨scr, hscr⟩ := exists_monoidalUnit_scalar (fun mu : TauCeti.SplitTorus.characterGroup (Fin r) =>
    dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp act.faceDrop
      (actFst (G := (splitTorusOver S (ULift.{u} (Fin r))).X) toBase)) mu)
  rw [hP χ, hP ψ]
  exact splitTorus_weightProjector_orthogonality r hX act hR q hq hs q₂ b hb ass hq₂ hfst hmq hbq
    h_ass_q2 h_ass_equiv pf₁ pf₂ hpf₁ hpf₂ H hH (dmModulePullback_isQuasicoherent q hX _ H hH)
    sc₁ sc₂ scR scm scr hsc₁ hsc₂ hscR hscm hscr hmul lin l hl χ ψ

set_option cleanup.letToHave false in
open scoped Classical in
/-- For the trivial action of a split torus, the weight projectors of a linearized quasi-coherent
module are orthogonal idempotents. -/
theorem moduleWeightProjector_comp {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let hTY := groupSchemeActionProduct_isDeligneMumford T YOver hY
    let hTTY := groupSchemeActionTriple_isDeligneMumford T YOver hY
    let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
    let act := trivialDmStackGroupAction T Y
    ∀ (H : DifferentialStackModules YOver.X)
      (hH : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) H)
      (lin : DmStackModuleLinearization S T.X hY act hTY hTTY H)
      (χ ψ : TauCeti.SplitTorus.characterGroup (Fin r)),
      moduleWeightProjector r Y hY H hH lin χ ≫ moduleWeightProjector r Y hY H hH lin ψ =
        if ψ = χ then moduleWeightProjector r Y hY H hH lin χ else 0 := by
  intro T YOver hTY hTTY RY act H hH lin χ ψ
  exact splitTorus_projectors_orthogonal r (X := YOver.X) (toBase := YOver.toBase) hY act hTTY
    _ rfl (trivialDmStackGroupAction_smul_eq_proj T Y) _ _ rfl act.assoc rfl
    (trivialAction_hfst_b_eq T Y) (trivialAction_assoc_proj T Y)
    (trivialAction_assoc_isEquivalence T Y hY) (splitTorusProjectionFormula r _ hY)
    (splitTorusProjectionFormula r _ _) HEq.rfl HEq.rfl
    H hH (fun mu => dmMonomialEndo_trivialAction_mul r Y mu) lin lin.lin HEq.rfl
    (fun χ => moduleWeightProjector r Y hY H hH lin χ)
    (fun χ => moduleWeightProjector_def r Y hY H hH lin χ) χ ψ

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.projector_orthogonality_general
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.torus_scalars
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.torus_monomials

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
theorem splitTorus_weightProjector_orthogonality {S : Scheme.{u}} (r : ℕ) {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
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
    (hmq : Pseudofunctor.StrongTrans.vcomp act.mulWhisker q =
      Pseudofunctor.StrongTrans.vcomp act.faceDrop q)
    (hbq : Pseudofunctor.StrongTrans.vcomp b q = Pseudofunctor.StrongTrans.vcomp act.faceDrop q)
    (h_ass_q2 : Pseudofunctor.StrongTrans.vcomp ass q₂ = act.faceDrop)
    (h_ass_equiv : (dmModulePullback ass (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, toBase⟩ : StackOver S)) (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX)) hR).IsEquivalence)
    (pf₁ : StackProjectionFormulaData q hX (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX) (groupAlgebraSheaf X r))
    (pf₂ : StackProjectionFormulaData q₂ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX) (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, toBase⟩ : StackOver S)) (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX)) (groupAlgebraSheaf (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X ⟨X, toBase⟩).X r))
    (hpf₁ : HEq pf₁ (splitTorusProjectionFormula r (⟨X, toBase⟩ : StackOver S) hX))
    (hpf₂ : HEq pf₂ (splitTorusProjectionFormula r (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, toBase⟩ : StackOver S)) (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX)))
    (H : DifferentialStackModules X)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) H)
    (hLH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X ⟨X, toBase⟩).X.toSchPseudofunctor))
      ((dmModulePullback q hX (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX)).obj H))
    (sc₁ : TauCeti.SplitTorus.characterGroup (Fin r) →
      (𝟙_ (DifferentialStackModules (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X ⟨X, toBase⟩).X) ⟶ 𝟙_ (DifferentialStackModules (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X ⟨X, toBase⟩).X)))
    (sc₂ : TauCeti.SplitTorus.characterGroup (Fin r) →
      (𝟙_ (DifferentialStackModules (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, toBase⟩ : StackOver S))).X) ⟶ 𝟙_ (DifferentialStackModules (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, toBase⟩ : StackOver S))).X)))
    (scR scR_m scR_r : TauCeti.SplitTorus.characterGroup (Fin r) →
      (𝟙_ (DifferentialStackModules (tripDom (G := (splitTorusOver S (ULift.{u} (Fin r))).X) toBase)) ⟶ 𝟙_ (DifferentialStackModules (tripDom (G := (splitTorusOver S (ULift.{u} (Fin r))).X) toBase))))
    (hsc₁ : ∀ mu, sc₁ mu = splitTorusMonomialMultiplication (⟨X, toBase⟩ : StackOver S) mu)
    (hsc₂ : ∀ mu, sc₂ mu = splitTorusMonomialMultiplication (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, toBase⟩ : StackOver S)) mu)
    (hscR : ∀ mu, scR mu = dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp b (actFst (G := (splitTorusOver S (ULift.{u} (Fin r))).X) toBase)) mu)
    (hscm : ∀ mu, scR_m mu = dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp act.mulWhisker (actFst (G := (splitTorusOver S (ULift.{u} (Fin r))).X) toBase)) mu)
    (hscr : ∀ mu, scR_r mu = dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp act.faceDrop (actFst (G := (splitTorusOver S (ULift.{u} (Fin r))).X) toBase)) mu)
    (hmul : ∀ mu : TauCeti.SplitTorus.characterGroup (Fin r), dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp act.mulWhisker (actFst (G := (splitTorusOver S (ULift.{u} (Fin r))).X) toBase)) mu = dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp act.faceDrop (actFst (G := (splitTorusOver S (ULift.{u} (Fin r))).X) toBase)) mu ≫ dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp b (actFst (G := (splitTorusOver S (ULift.{u} (Fin r))).X) toBase)) mu)
    (lin : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hX act (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX) hR H)
    (l : (dmModulePullback q hX (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX)).obj H ≅ (dmModulePullback act.smul hX (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX)).obj H)
    (hl : HEq lin.lin.inv l.inv)
    (χ ψ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    dmModuleWeightProjectorOfProjFormula r q hX (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX) pf₁ H hH (l.hom ≫ (dmModulePullbackCongr hX (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX) hs).hom.app H) χ ≫
        dmModuleWeightProjectorOfProjFormula r q hX (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX) pf₁ H hH (l.hom ≫ (dmModulePullbackCongr hX (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX) hs).hom.app H) ψ =
      if ψ = χ then dmModuleWeightProjectorOfProjFormula r q hX (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX) pf₁ H hH (l.hom ≫ (dmModulePullbackCongr hX (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX) hs).hom.app H) χ
      else 0 :=
  weightProjector_orthogonality_of_smul_eq_proj (splitTorusOver S (ULift.{u} (Fin r))).X r hX act (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX) (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, toBase⟩ : StackOver S)) (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX)) hR q
    (heq_of_eq hq.symm) hs q₂ b hb ass hmq hbq h_ass_q2 h_ass_equiv pf₁ pf₂ H hH hLH
    sc₁ sc₂ scR scR_m scR_r
    (fun mu => splitTorus_hmon_components r hX q hq pf₁ hpf₁ H hH mu (sc₁ mu) (hsc₁ mu))
    (fun mu => splitTorus_hmon_scalar_of_eq r (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, toBase⟩ : StackOver S)) (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX) q₂ hq₂ pf₂ hpf₂ ((dmModulePullback q hX (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX)).obj H) hLH mu (sc₂ mu) (hsc₂ mu))
    (fun mu A => dmModulePullback_map_monomial_scalar r (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, toBase⟩ : StackOver S)) (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, toBase⟩ : StackOver S)) (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX)) hR ass mu A
      (sc₂ mu) (hsc₂ mu) (scR mu) ((hscR mu).trans (congrArg (fun f => dmMonomialEndo f mu) hfst)))
    (fun mu A => dmModulePullback_map_monomial_scalar r (⟨X, toBase⟩ : StackOver S) (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX) hR b mu A
      (sc₁ mu) (hsc₁ mu) (scR mu) (hscR mu))
    (fun mu A => dmModulePullback_map_monomial_scalar r (⟨X, toBase⟩ : StackOver S) (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX) hR act.mulWhisker mu A
      (sc₁ mu) (hsc₁ mu) (scR_m mu) (hscm mu))
    (fun mu A => dmModulePullback_map_monomial_scalar r (⟨X, toBase⟩ : StackOver S) (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX) hR act.faceDrop mu A
      (sc₁ mu) (hsc₁ mu) (scR_r mu) (hscr mu))
    (fun mu => scalar_mul_congr _ _ _ _ _ _ (hscm mu) (hscr mu) (hscR mu) (hmul mu))
    lin l hl χ ψ

end HodgeAtoms

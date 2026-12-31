module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.projector_orthogonality_abstract
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.linearization_cocycle_transport

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1

set_option cleanup.letToHave false in
open scoped Classical in
/-- Orthogonality of the weight projectors for an action of a group whose action morphism equals the
projection. The group, the projection `q`, the map `b` (rebracket, then act on the inner factor),
the two projection formulas and the scalars are variables; the hypotheses are the identities
between them that the trivial action of a split torus satisfies. -/
theorem weightProjector_orthogonality_of_smul_eq_proj {S : Scheme.{u}} (G : Over S) [GrpObj G]
    (r : ℕ) {X Q : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (act : DmStackGroupAction (S := S) (G := G) X toBase)
    (hP : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hQ : IsDeligneMumford Q)
    (hR : IsDeligneMumford (tripDom (G := G) toBase))
    (q : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X, toBase⟩).X X)
    (hq : HEq (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) q)
    (hs : act.smul = q)
    (q₂ : StackInGroupoids.Hom Q (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (b : StackInGroupoids.Hom (tripDom (G := G) toBase) (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hb : Pseudofunctor.StrongTrans.vcomp act.assoc act.actWhisker = b)
    (ass : StackInGroupoids.Hom (tripDom (G := G) toBase) Q)
    (hmq : Pseudofunctor.StrongTrans.vcomp act.mulWhisker q =
      Pseudofunctor.StrongTrans.vcomp act.faceDrop q)
    (hbq : Pseudofunctor.StrongTrans.vcomp b q = Pseudofunctor.StrongTrans.vcomp act.faceDrop q)
    (h_ass_q2 : Pseudofunctor.StrongTrans.vcomp ass q₂ = act.faceDrop)
    (h_ass_equiv : (dmModulePullback ass hQ hR).IsEquivalence)
    (pf₁ : StackProjectionFormulaData q hX hP (groupAlgebraSheaf X r))
    (pf₂ : StackProjectionFormulaData q₂ hP hQ (groupAlgebraSheaf (groupSchemeActionProduct G ⟨X, toBase⟩).X r))
    (H : DifferentialStackModules X)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) H)
    (hLH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor))
      ((dmModulePullback q hX hP).obj H))
    (sc₁ : TauCeti.SplitTorus.characterGroup (Fin r) →
      (𝟙_ (DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X) ⟶ 𝟙_ (DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X)))
    (sc₂ : TauCeti.SplitTorus.characterGroup (Fin r) →
      (𝟙_ (DifferentialStackModules Q) ⟶ 𝟙_ (DifferentialStackModules Q)))
    (scR scR_m scR_r : TauCeti.SplitTorus.characterGroup (Fin r) →
      (𝟙_ (DifferentialStackModules (tripDom (G := G) toBase)) ⟶ 𝟙_ (DifferentialStackModules (tripDom (G := G) toBase))))
    (hmon₁ : ∀ mu : TauCeti.SplitTorus.characterGroup (Fin r),
      (λ_ H).inv ≫ (groupAlgebraCoordIncl X r mu ▷ H) ≫ (pf₁.moduleProjectionIso H hH).inv =
        (dmModulePullbackAdj q hX hP).homEquiv H ((dmModulePullback q hX hP).obj H)
          ((λ_ ((dmModulePullback q hX hP).obj H)).inv ≫
            (sc₁ mu ▷ (dmModulePullback q hX hP).obj H) ≫
            (λ_ ((dmModulePullback q hX hP).obj H)).hom))
    (hmon₂ : ∀ mu : TauCeti.SplitTorus.characterGroup (Fin r),
      (λ_ ((dmModulePullback q hX hP).obj H)).inv ≫
        (groupAlgebraCoordIncl (groupSchemeActionProduct G ⟨X, toBase⟩).X r mu ▷ (dmModulePullback q hX hP).obj H) ≫
        (pf₂.moduleProjectionIso ((dmModulePullback q hX hP).obj H) hLH).inv =
        (dmModulePullbackAdj q₂ hP hQ).homEquiv ((dmModulePullback q hX hP).obj H)
          ((dmModulePullback q₂ hP hQ).obj ((dmModulePullback q hX hP).obj H))
          ((λ_ ((dmModulePullback q₂ hP hQ).obj ((dmModulePullback q hX hP).obj H))).inv ≫
            (sc₂ mu ▷ (dmModulePullback q₂ hP hQ).obj ((dmModulePullback q hX hP).obj H)) ≫
            (λ_ ((dmModulePullback q₂ hP hQ).obj ((dmModulePullback q hX hP).obj H))).hom))
    (h_ass_sc : ∀ mu (A : DifferentialStackModules Q),
      (dmModulePullback ass hQ hR).map ((λ_ A).inv ≫ (sc₂ mu ▷ A) ≫ (λ_ A).hom) =
        (λ_ ((dmModulePullback ass hQ hR).obj A)).inv ≫
          (scR mu ▷ (dmModulePullback ass hQ hR).obj A) ≫
          (λ_ ((dmModulePullback ass hQ hR).obj A)).hom)
    (h_b_sc : ∀ mu (A : DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X),
      (dmModulePullback b hP hR).map ((λ_ A).inv ≫ (sc₁ mu ▷ A) ≫ (λ_ A).hom) =
        (λ_ ((dmModulePullback b hP hR).obj A)).inv ≫
          (scR mu ▷ (dmModulePullback b hP hR).obj A) ≫
          (λ_ ((dmModulePullback b hP hR).obj A)).hom)
    (h_m_sc : ∀ mu (A : DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X),
      (dmModulePullback act.mulWhisker hP hR).map ((λ_ A).inv ≫ (sc₁ mu ▷ A) ≫ (λ_ A).hom) =
        (λ_ ((dmModulePullback act.mulWhisker hP hR).obj A)).inv ≫
          (scR_m mu ▷ (dmModulePullback act.mulWhisker hP hR).obj A) ≫
          (λ_ ((dmModulePullback act.mulWhisker hP hR).obj A)).hom)
    (h_r_sc : ∀ mu (A : DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X),
      (dmModulePullback act.faceDrop hP hR).map ((λ_ A).inv ≫ (sc₁ mu ▷ A) ≫ (λ_ A).hom) =
        (λ_ ((dmModulePullback act.faceDrop hP hR).obj A)).inv ≫
          (scR_r mu ▷ (dmModulePullback act.faceDrop hP hR).obj A) ≫
          (λ_ ((dmModulePullback act.faceDrop hP hR).obj A)).hom)
    (h_sc_mul : ∀ mu, scR_m mu = scR_r mu ≫ scR mu)
    (lin : DmStackModuleLinearization S G hX act hP hR H)
    (l : (dmModulePullback q hX hP).obj H ≅ (dmModulePullback act.smul hX hP).obj H)
    (hl : HEq lin.lin.inv l.inv)
    (χ ψ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    dmModuleWeightProjectorOfProjFormula r q hX hP pf₁ H hH (l.hom ≫ (dmModulePullbackCongr hX hP hs).hom.app H) χ ≫
        dmModuleWeightProjectorOfProjFormula r q hX hP pf₁ H hH (l.hom ≫ (dmModulePullbackCongr hX hP hs).hom.app H) ψ =
      if ψ = χ then dmModuleWeightProjectorOfProjFormula r q hX hP pf₁ H hH (l.hom ≫ (dmModulePullbackCongr hX hP hs).hom.app H) χ
      else 0 :=
  weightProjector_orthogonality_abstract r hX hP hQ hR act.smul q hs q₂ act.mulWhisker b
    act.faceDrop ass hmq hbq h_ass_q2 h_ass_equiv pf₁ pf₂ H hH hLH sc₁ sc₂ scR scR_m scR_r
    hmon₁ hmon₂ h_ass_sc h_b_sc h_m_sc h_r_sc h_sc_mul l
    (linearization_cocycle_transport S G hX act hP hR H lin act.smul q
      act.mulWhisker b act.faceDrop HEq.rfl hq rfl hb rfl hs hmq hbq l hl) χ ψ

end HodgeAtoms

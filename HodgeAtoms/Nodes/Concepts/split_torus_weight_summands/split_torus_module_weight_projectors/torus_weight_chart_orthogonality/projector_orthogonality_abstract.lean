module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.categorical_orthogonality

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

open scoped Classical in
/-- Orthogonality of the weight projectors, for arbitrary stacks and maps: if the comparison
`l` satisfies the cocycle identity and the scalars multiply, the projectors attached to `l` are
orthogonal idempotents. -/
theorem weightProjector_orthogonality_abstract
    {X P Q R : StackInGroupoids.{u}} (r : ℕ)
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    (hQ : IsDeligneMumford Q) (hR : IsDeligneMumford R)
    (a q : StackInGroupoids.Hom P X) (hs : a = q) (q₂ : StackInGroupoids.Hom Q P)
    (m b rr : StackInGroupoids.Hom R P) (ass : StackInGroupoids.Hom R Q)
    (hmq : Pseudofunctor.StrongTrans.vcomp m q = Pseudofunctor.StrongTrans.vcomp rr q)
    (hbq : Pseudofunctor.StrongTrans.vcomp b q = Pseudofunctor.StrongTrans.vcomp rr q)
    (h_ass_q2 : Pseudofunctor.StrongTrans.vcomp ass q₂ = rr)
    (h_ass_equiv : (dmModulePullback ass hQ hR).IsEquivalence)
    (pf₁ : StackProjectionFormulaData q hX hP (groupAlgebraSheaf X r))
    (pf₂ : StackProjectionFormulaData q₂ hP hQ (groupAlgebraSheaf P r))
    (H : DifferentialStackModules X)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) H)
    (hLH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor))
      ((dmModulePullback q hX hP).obj H))
    (sc₁ : TauCeti.SplitTorus.characterGroup (Fin r) →
      (𝟙_ (DifferentialStackModules P) ⟶ 𝟙_ (DifferentialStackModules P)))
    (sc₂ : TauCeti.SplitTorus.characterGroup (Fin r) →
      (𝟙_ (DifferentialStackModules Q) ⟶ 𝟙_ (DifferentialStackModules Q)))
    (scR scR_m scR_r : TauCeti.SplitTorus.characterGroup (Fin r) →
      (𝟙_ (DifferentialStackModules R) ⟶ 𝟙_ (DifferentialStackModules R)))
    (hmon₁ : ∀ mu : TauCeti.SplitTorus.characterGroup (Fin r),
      (λ_ H).inv ≫ (groupAlgebraCoordIncl X r mu ▷ H) ≫ (pf₁.moduleProjectionIso H hH).inv =
        (dmModulePullbackAdj q hX hP).homEquiv H ((dmModulePullback q hX hP).obj H)
          ((λ_ ((dmModulePullback q hX hP).obj H)).inv ≫
            (sc₁ mu ▷ (dmModulePullback q hX hP).obj H) ≫
            (λ_ ((dmModulePullback q hX hP).obj H)).hom))
    (hmon₂ : ∀ mu : TauCeti.SplitTorus.characterGroup (Fin r),
      (λ_ ((dmModulePullback q hX hP).obj H)).inv ≫
        (groupAlgebraCoordIncl P r mu ▷ (dmModulePullback q hX hP).obj H) ≫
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
    (h_b_sc : ∀ mu (A : DifferentialStackModules P),
      (dmModulePullback b hP hR).map ((λ_ A).inv ≫ (sc₁ mu ▷ A) ≫ (λ_ A).hom) =
        (λ_ ((dmModulePullback b hP hR).obj A)).inv ≫
          (scR mu ▷ (dmModulePullback b hP hR).obj A) ≫
          (λ_ ((dmModulePullback b hP hR).obj A)).hom)
    (h_m_sc : ∀ mu (A : DifferentialStackModules P),
      (dmModulePullback m hP hR).map ((λ_ A).inv ≫ (sc₁ mu ▷ A) ≫ (λ_ A).hom) =
        (λ_ ((dmModulePullback m hP hR).obj A)).inv ≫
          (scR_m mu ▷ (dmModulePullback m hP hR).obj A) ≫
          (λ_ ((dmModulePullback m hP hR).obj A)).hom)
    (h_r_sc : ∀ mu (A : DifferentialStackModules P),
      (dmModulePullback rr hP hR).map ((λ_ A).inv ≫ (sc₁ mu ▷ A) ≫ (λ_ A).hom) =
        (λ_ ((dmModulePullback rr hP hR).obj A)).inv ≫
          (scR_r mu ▷ (dmModulePullback rr hP hR).obj A) ≫
          (λ_ ((dmModulePullback rr hP hR).obj A)).hom)
    (h_sc_mul : ∀ mu, scR_m mu = scR_r mu ≫ scR mu)
    (l : (dmModulePullback q hX hP).obj H ≅ (dmModulePullback a hX hP).obj H)
    (hcoc :
      (dmModulePullbackComp rr q hR hP hX ≪≫
          dmModulePullbackCongr hX hR hmq.symm ≪≫
          (dmModulePullbackComp m q hR hP hX).symm).hom.app H ≫
        (dmModulePullback m hP hR).map
          (l.hom ≫ (dmModulePullbackCongr hX hP hs).hom.app H) ≫
        (dmModulePullbackComp rr q hR hP hX ≪≫
          dmModulePullbackCongr hX hR hmq.symm ≪≫
          (dmModulePullbackComp m q hR hP hX).symm).inv.app H =
      (dmModulePullback rr hP hR).map
          (l.hom ≫ (dmModulePullbackCongr hX hP hs).hom.app H) ≫
        ((dmModulePullbackComp rr q hR hP hX ≪≫
            dmModulePullbackCongr hX hR hbq.symm ≪≫
            (dmModulePullbackComp b q hR hP hX).symm).hom.app H ≫
          (dmModulePullback b hP hR).map
            (l.hom ≫ (dmModulePullbackCongr hX hP hs).hom.app H) ≫
          (dmModulePullbackComp rr q hR hP hX ≪≫
            dmModulePullbackCongr hX hR hbq.symm ≪≫
            (dmModulePullbackComp b q hR hP hX).symm).inv.app H))
    (χ ψ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    dmModuleWeightProjectorOfProjFormula r q hX hP pf₁ H hH (l.hom ≫ (dmModulePullbackCongr hX hP hs).hom.app H) χ ≫
        dmModuleWeightProjectorOfProjFormula r q hX hP pf₁ H hH (l.hom ≫ (dmModulePullbackCongr hX hP hs).hom.app H) ψ =
      if ψ = χ then dmModuleWeightProjectorOfProjFormula r q hX hP pf₁ H hH (l.hom ≫ (dmModulePullbackCongr hX hP hs).hom.app H) χ
      else 0 :=
  projFormula_orthogonality_of_equivariance r q hX hP pf₁ H hH sc₁ hmon₁ _ χ ψ
    (torusWeight_projector_equivariance_abstract r hX hP hQ hR q q₂ m b rr ass hmq hbq h_ass_q2
      h_ass_equiv pf₁ pf₂ H hH hLH sc₁ sc₂ scR scR_m scR_r hmon₁ hmon₂ h_ass_sc h_b_sc h_m_sc
      h_r_sc h_sc_mul _ hcoc ψ)

end HodgeAtoms

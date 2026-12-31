module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.center_section_identification
public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Hironaka.Scheme.Snc.Defs
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

/-- The full exceptional projective bundle geometry in the deformation to the normal cone:
the exceptional divisor projective bundle identification, the deformation exceptional bundle
identification and boundary map, the transverse exceptional intersection, and the canonical
center section identification, with their full scheme theoretic propositions. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry"]
theorem HodgeAtoms.exceptional_projective_bundle_geometry
    {X : Scheme.{0}} (I : X.IdealSheafData)
    (fX : X ⟶ Spec (.of ℂ)) (fZ : I.subscheme ⟶ Spec (.of ℂ))
    (hcompat : I.subschemeι ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth fX] [IsProjective fX] [Smooth fZ]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (zero : Spec (.of ℂ) ⟶ ProjectiveSpace (Fin 2) (Spec (.of ℂ)))
    [IsClosedImmersion zero]
    (hzero : zero ≫ ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)) = 𝟙 _) :
    let p := ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))
    let slice : X ⟶ pullback fX p :=
      pullback.lift (𝟙 X) (fX ≫ zero) (by
        change 𝟙 X ≫ fX = (fX ≫ zero) ≫ ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))
        rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
    let J := slice.ker
    let K := I.comap (pullback.fst fX p) ⊔ J
    let S := I.comap (pullback.fst fX p)
    let T := S.strictTransform K
    let Tcentral := J.strictTransform K
    let W := K.blowUp
    let E := K.exceptionalDivisor
    let N : Scheme.Modules _ := SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj
    let O := 𝟙_ I.subscheme.Modules
    let F : Scheme.Modules _ := SheafOfModules.dual N
    let L : Scheme.Modules _ := SheafOfModules.dual O
    let G : Scheme.Modules _ := SheafOfModules.dual (N ⊞ O)
    (∃ hC : (Scheme.Hom.conormal I.subschemeι).obj.IsQuasicoherent,
      ∃ e : I.exceptionalDivisor.subscheme ≅
          @Scheme.Modules.projectiveBundle I.subscheme
            (Scheme.Hom.conormal I.subschemeι).obj hC,
        e.hom ≫ @Scheme.Modules.projectiveBundleπ I.subscheme
            (Scheme.Hom.conormal I.subschemeι).obj hC =
          (I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι) ∧
    (∃ hF : F.IsQuasicoherent, ∃ hG : G.IsQuasicoherent,
      letI := hF
      letI := hG
      ∃ eZ : K.subscheme ≅ I.subscheme,
        eZ.hom ≫ I.subschemeι = K.subschemeι ≫ pullback.fst fX p ∧
      ∃ eS : I.blowUp ≅ (J.strictTransform K).subscheme,
        eS.hom ≫ (J.strictTransform K).subschemeι ≫ K.blowUpπ = I.blowUpπ ≫ slice ∧
      ∃ eD : I.exceptionalDivisor.subscheme ≅ F.projectiveBundle,
      ∃ eHat : K.exceptionalDivisor.subscheme ≅ G.projectiveBundle,
      ∃ j : F.projectiveBundle ⟶ G.projectiveBundle,
      ∃ d : I.exceptionalDivisor.subscheme ⟶ K.exceptionalDivisor.subscheme,
        IsClosedImmersion j ∧ j.ker.IsEffectiveCartierIdeal ∧ IsClosedImmersion d ∧
        eD.hom ≫ F.projectiveBundleπ =
          (I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι ∧
        eHat.hom ≫ G.projectiveBundleπ =
          (K.comapIso K.blowUpπ).hom ≫ pullback.snd K.blowUpπ K.subschemeι ≫ eZ.hom ∧
        j ≫ G.projectiveBundleπ = F.projectiveBundleπ ∧
        d ≫ K.exceptionalDivisor.subschemeι =
          I.exceptionalDivisor.subschemeι ≫ eS.hom ≫ (J.strictTransform K).subschemeι ∧
        d ≫ eHat.hom = eD.hom ≫ j ∧
        (∀ U : I.subscheme.affineOpens,
          let q := (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ O)).app O
          let qU : Γ(G, U.1) →ₗ[Γ(I.subscheme, U.1)] Γ(F, U.1) :=
            (q.val.app (Opposite.op U.1)).hom
          ∃ hq : Submodule.span Γ(I.subscheme, U) (Set.range qU) = ⊤,
            colimit.ι (projectiveBundleGluingData F).functor U ≫ j =
              affineProjectiveBundle.map (RingHom.id Γ(I.subscheme, U)) qU hq ≫
                colimit.ι (projectiveBundleGluingData G).functor U)) ∧
    (E.IsSncBoundaryWith Tcentral ∧
      ∃ eT : I.blowUp ≅ Tcentral.subscheme,
        eT.hom ≫ Tcentral.subschemeι ≫ K.blowUpπ = I.blowUpπ ≫ slice ∧
        (E.comap Tcentral.subschemeι).comap eT.hom = I.exceptionalDivisor ∧
        ∀ x : I.blowUp, x ∈ I.exceptionalDivisor.support →
          ∃ (n : ℕ) (z : Fin n → W.presheaf.stalk ((eT.hom ≫ Tcentral.subschemeι) x)),
            IsLocalRing.IsRegularSystemOfParameters z ∧
            ∃ sE sT : Finset (Fin n),
              (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal E) ((eT.hom ≫ Tcentral.subschemeι) x) = Ideal.span (z '' ↑sE) ∧
              (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal Tcentral) ((eT.hom ≫ Tcentral.subschemeι) x) = Ideal.span (z '' ↑sT)
                  ∧
              Disjoint sE sT) ∧
    (∃ hF : F.IsQuasicoherent, ∃ hL : L.IsQuasicoherent, ∃ hG : G.IsQuasicoherent,
      letI := hF
      letI := hL
      letI := hG
      (∃ eT' : T.subscheme ≅ S.subscheme,
        eT'.hom ≫ S.subschemeι = T.subschemeι ≫ K.blowUpπ) ∧
      ∃ eZ : K.subscheme ≅ I.subscheme,
        eZ.hom ≫ I.subschemeι = K.subschemeι ≫ pullback.fst fX p ∧
      ∃ eHat : E.subscheme ≅ G.projectiveBundle,
        eHat.hom ≫ G.projectiveBundleπ =
          (K.comapIso K.blowUpπ).hom ≫ pullback.snd K.blowUpπ K.subschemeι ≫ eZ.hom ∧
      ∃ j : F.projectiveBundle ⟶ G.projectiveBundle,
        (∀ U : I.subscheme.affineOpens,
          let q := (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ O)).app O
          let qU : Γ(G, U.1) →ₗ[Γ(I.subscheme, U.1)] Γ(F, U.1) :=
            (q.val.app (Opposite.op U.1)).hom
          ∃ hq : Submodule.span Γ(I.subscheme, U) (Set.range qU) = ⊤,
            colimit.ι (projectiveBundleGluingData F).functor U ≫ j =
              affineProjectiveBundle.map (RingHom.id Γ(I.subscheme, U)) qU hq ≫
                colimit.ι (projectiveBundleGluingData G).functor U) ∧
        J.strictTransform K ⊔ E = (j ≫ eHat.inv ≫ E.subschemeι).ker ∧
      ∃ k : L.projectiveBundle ⟶ G.projectiveBundle,
        (∀ U : I.subscheme.affineOpens,
          let q := (MonoidalClosed.pre (biprod.inr : O ⟶ N ⊞ O)).app O
          let qU : Γ(G, U.1) →ₗ[Γ(I.subscheme, U.1)] Γ(L, U.1) :=
            (q.val.app (Opposite.op U.1)).hom
          ∃ hq : Submodule.span Γ(I.subscheme, U) (Set.range qU) = ⊤,
            colimit.ι (projectiveBundleGluingData L).functor U ≫ k =
              affineProjectiveBundle.map (RingHom.id Γ(I.subscheme, U)) qU hq ≫
                colimit.ι (projectiveBundleGluingData G).functor U) ∧
      ∃ _ : IsIso L.projectiveBundleπ,
        inv L.projectiveBundleπ ≫ k ≫ eHat.inv ≫ E.subschemeι ≫ K.blowUpπ =
          I.subschemeι ≫ slice ∧
        T ⊔ E = (inv L.projectiveBundleπ ≫ k ≫ eHat.inv ≫ E.subschemeι).ker) := by
  exact ⟨
    HodgeAtoms.exceptional_divisor_bundle I fX fZ hcompat r hr hcodim,
    HodgeAtoms.deformation_exceptional_bundle I fX fZ hcompat r hr hcodim zero hzero,
    HodgeAtoms.transverse_exceptional_intersection I fX fZ hcompat zero hzero,
    HodgeAtoms.center_section_identification I fX fZ hcompat r hr hcodim zero hzero⟩

end

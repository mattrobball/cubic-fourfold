module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Stalk
public import TauCeti.AlgebraicGeometry.ResidueField

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Residue-field compatibility for the pullback `S ×_T Spec κ(ψ x)`: transported
along the residue isomorphisms of the two projections and of an open inclusion
`Ω`, the residue map of `ψ` at `x` agrees with the residue map of the projection
to `Spec κ(ψ x)` precomposed with the canonical identification. This is
functoriality of residue-field maps in a pullback square
(`residueFieldCongr_inv_residueFieldMap_ofPoint`). -/
@[blueprint "pullback_residueFieldMap_compat"]
theorem pullbackResidueFieldMap_compat {S T : Scheme.{u}} (ψ : S ⟶ T) (x : S)
    (p : ↥(Limits.pullback ψ (T.fromSpecResidueField (ψ x))))
    (hp : Limits.pullback.fst ψ (T.fromSpecResidueField (ψ x)) p = x)
    (Ω : (Limits.pullback ψ (T.fromSpecResidueField (ψ x))).Opens) (hpΩ : p ∈ Ω)
    [IsIso ((T.fromSpecResidueField (ψ x)).residueFieldMap
      ((Ω.ι ≫ Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x))) ⟨p, hpΩ⟩))]
    [IsIso ((Limits.pullback.fst ψ (T.fromSpecResidueField (ψ x))).residueFieldMap p)]
    [IsIso (Ω.ι.residueFieldMap ⟨p, hpΩ⟩)] :
    let e1 : ↥(T.residueField (ψ x)) ≃+*
        ↥((Spec (T.residueField (ψ x))).residueField
          ((Ω.ι ≫ Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x))) ⟨p, hpΩ⟩)) :=
      ((T.residueFieldCongr
        (Scheme.fromSpecResidueField_apply (ψ x)
          ((Ω.ι ≫ Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x))) ⟨p, hpΩ⟩))).symm.trans
        (asIso ((T.fromSpecResidueField (ψ x)).residueFieldMap
          ((Ω.ι ≫ Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x))) ⟨p, hpΩ⟩)))).commRingCatIsoToRingEquiv
    let e2 : ↥((Limits.pullback ψ (T.fromSpecResidueField (ψ x))).residueField p) ≃+*
        ↥(S.residueField x) :=
      ((asIso ((Limits.pullback.fst ψ (T.fromSpecResidueField (ψ x))).residueFieldMap p)).symm.trans
        (S.residueFieldCongr hp)).commRingCatIsoToRingEquiv
    let eΩ : ↥(Ω.toScheme.residueField ⟨p, hpΩ⟩) ≃+*
        ↥((Limits.pullback ψ (T.fromSpecResidueField (ψ x))).residueField p) :=
      (asIso (Ω.ι.residueFieldMap ⟨p, hpΩ⟩)).symm.commRingCatIsoToRingEquiv
    let eP : ↥(Ω.toScheme.residueField ⟨p, hpΩ⟩) ≃+* ↥(S.residueField x) := eΩ.trans e2
    ∀ a : ↥(T.residueField (ψ x)),
      eP (((Ω.ι ≫ Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x))).residueFieldMap
        ⟨p, hpΩ⟩).hom (e1 a)) = (ψ.residueFieldMap x).hom a := by
  intro e1 e2 eΩ eP a
  have hg_snd : T.fromSpecResidueField (ψ x)
      (Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x)) p) = ψ x :=
    T.fromSpecResidueField_apply (ψ x) _
  have hcomp_snd :
      (T.residueFieldCongr hg_snd).inv ≫
        (Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x)) ≫
          T.fromSpecResidueField (ψ x)).residueFieldMap p
      = (T.residueFieldCongr hg_snd).inv ≫
          (T.fromSpecResidueField (ψ x)).residueFieldMap
            (Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x)) p) ≫
          (Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x))).residueFieldMap p := by
    simp
  have hcomp_fst :
      (T.residueFieldCongr (congrArg ψ hp)).inv ≫
        (Limits.pullback.fst ψ (T.fromSpecResidueField (ψ x)) ≫ ψ).residueFieldMap p
      = ψ.residueFieldMap x ≫ (S.residueFieldCongr hp).inv ≫
          (Limits.pullback.fst ψ (T.fromSpecResidueField (ψ x))).residueFieldMap p := by
    have h := AlgebraicGeometry.Scheme.Hom.residueFieldCongr_inv_residueFieldMap_comp
      (Limits.pullback.fst ψ (T.fromSpecResidueField (ψ x))) ψ
      (hf := hp) (hg := rfl) (hfg := congrArg ψ hp)
    simpa [Category.assoc] using h
  have heq :
      (T.residueFieldCongr hg_snd).inv ≫
        (Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x)) ≫
          T.fromSpecResidueField (ψ x)).residueFieldMap p
      = (T.residueFieldCongr (congrArg ψ hp)).inv ≫
          (Limits.pullback.fst ψ (T.fromSpecResidueField (ψ x)) ≫ ψ).residueFieldMap p :=
    AlgebraicGeometry.Scheme.Hom.residueFieldCongr_inv_residueFieldMap_congr
      Limits.pullback.condition.symm hg_snd (congrArg ψ hp)
  have hroute :
      (T.residueFieldCongr hg_snd).inv ≫
        (T.fromSpecResidueField (ψ x)).residueFieldMap
          (Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x)) p) ≫
        (Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x))).residueFieldMap p
      = ψ.residueFieldMap x ≫ (S.residueFieldCongr hp).inv ≫
          (Limits.pullback.fst ψ (T.fromSpecResidueField (ψ x))).residueFieldMap p := by
    rw [← hcomp_snd, heq, hcomp_fst]
  have hroute_left :
      ((T.residueFieldCongr hg_snd).inv ≫
        (T.fromSpecResidueField (ψ x)).residueFieldMap
          (Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x)) p)) ≫
        (Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x))).residueFieldMap p
      = (ψ.residueFieldMap x ≫ (S.residueFieldCongr hp).inv) ≫
          (Limits.pullback.fst ψ (T.fromSpecResidueField (ψ x))).residueFieldMap p :=
    (Category.assoc _ _ _).trans (hroute.trans (Category.assoc _ _ _).symm)
  have hmid :
      ((Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x))).residueFieldMap (Ω.ι ⟨p, hpΩ⟩) ≫
        Ω.ι.residueFieldMap ⟨p, hpΩ⟩) ≫
        (inv (Ω.ι.residueFieldMap ⟨p, hpΩ⟩) ≫
          (asIso ((Limits.pullback.fst ψ (T.fromSpecResidueField (ψ x))).residueFieldMap p)).inv ≫
            (S.residueFieldCongr hp).hom)
      = (Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x))).residueFieldMap (Ω.ι ⟨p, hpΩ⟩) ≫
          (asIso ((Limits.pullback.fst ψ (T.fromSpecResidueField (ψ x))).residueFieldMap p)).inv ≫
            (S.residueFieldCongr hp).hom :=
    (Category.assoc _ _ _).trans
      (congrArg (fun g => (Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x))).residueFieldMap
        (Ω.ι ⟨p, hpΩ⟩) ≫ g)
        (IsIso.hom_inv_id_assoc (Ω.ι.residueFieldMap ⟨p, hpΩ⟩) _))
  have key :
      (T.residueFieldCongr hg_snd).inv
      ≫ (T.fromSpecResidueField (ψ x)).residueFieldMap
          (Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x)) p)
      ≫ ((Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x))).residueFieldMap (Ω.ι ⟨p, hpΩ⟩)
          ≫ Ω.ι.residueFieldMap ⟨p, hpΩ⟩)
      ≫ (inv (Ω.ι.residueFieldMap ⟨p, hpΩ⟩)
          ≫ (asIso ((Limits.pullback.fst ψ (T.fromSpecResidueField (ψ x))).residueFieldMap p)).inv
          ≫ (S.residueFieldCongr hp).hom)
      = ψ.residueFieldMap x := by
    have hmidA :
        (T.residueFieldCongr hg_snd).inv ≫
          (T.fromSpecResidueField (ψ x)).residueFieldMap
            (Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x)) p) ≫
          (((Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x))).residueFieldMap (Ω.ι ⟨p, hpΩ⟩) ≫
            Ω.ι.residueFieldMap ⟨p, hpΩ⟩) ≫
            (inv (Ω.ι.residueFieldMap ⟨p, hpΩ⟩) ≫
              (asIso ((Limits.pullback.fst ψ (T.fromSpecResidueField (ψ x))).residueFieldMap p)).inv ≫
                (S.residueFieldCongr hp).hom))
        = (T.residueFieldCongr hg_snd).inv ≫
            (T.fromSpecResidueField (ψ x)).residueFieldMap
              (Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x)) p) ≫
            ((Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x))).residueFieldMap (Ω.ι ⟨p, hpΩ⟩) ≫
              (asIso ((Limits.pullback.fst ψ (T.fromSpecResidueField (ψ x))).residueFieldMap p)).inv ≫
                (S.residueFieldCongr hp).hom) :=
      congrArg (fun g => (T.residueFieldCongr hg_snd).inv ≫
        (T.fromSpecResidueField (ψ x)).residueFieldMap
          (Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x)) p) ≫ g) hmid
    rw [hmidA]
    simp only [Scheme.Opens.ι_apply]
    have hrouteA :
        (((T.residueFieldCongr hg_snd).inv ≫
          (T.fromSpecResidueField (ψ x)).residueFieldMap
            (Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x)) p)) ≫
          (Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x))).residueFieldMap p) ≫
          ((asIso ((Limits.pullback.fst ψ (T.fromSpecResidueField (ψ x))).residueFieldMap p)).inv ≫
            (S.residueFieldCongr hp).hom)
        = ((ψ.residueFieldMap x ≫ (S.residueFieldCongr hp).inv) ≫
            (Limits.pullback.fst ψ (T.fromSpecResidueField (ψ x))).residueFieldMap p) ≫
            ((asIso ((Limits.pullback.fst ψ (T.fromSpecResidueField (ψ x))).residueFieldMap p)).inv ≫
              (S.residueFieldCongr hp).hom) :=
      congrArg (fun g => g ≫ ((asIso ((Limits.pullback.fst ψ
        (T.fromSpecResidueField (ψ x))).residueFieldMap p)).inv ≫
          (S.residueFieldCongr hp).hom)) hroute_left
    rw [← Category.assoc, ← Category.assoc, hrouteA]
    simp [Category.assoc]
  have key2 :
      (T.residueFieldCongr hg_snd).inv
      ≫ (T.fromSpecResidueField (ψ x)).residueFieldMap
          (Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x)) p)
      ≫ ((Ω.ι ≫ Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x))).residueFieldMap ⟨p, hpΩ⟩)
      ≫ (inv (Ω.ι.residueFieldMap ⟨p, hpΩ⟩)
          ≫ (asIso ((Limits.pullback.fst ψ (T.fromSpecResidueField (ψ x))).residueFieldMap p)).inv
          ≫ (S.residueFieldCongr hp).hom)
      = ψ.residueFieldMap x := by
    have h2 := AlgebraicGeometry.Scheme.residueFieldMap_comp Ω.ι
      (Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x))) ⟨p, hpΩ⟩
    rw [h2]
    exact key
  have happ := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom key2) a
  exact happ

end HodgeAtoms

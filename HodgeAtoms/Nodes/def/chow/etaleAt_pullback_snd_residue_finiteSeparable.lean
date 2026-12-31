module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.fiber_etale.finite_flat_case.neighborhood_of_etale_fiber.residue_separable
import HodgeAtoms.Nodes.«def».chow.pullback_residueFieldMap_compat
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Stalk
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.LocalStructure.OpenCopies
public import StacksFrontier.AlgebraicGeometry.Properties.CohenMacaulayCharacterization
public import StacksFrontier.AlgebraicGeometry.SeminormalizationGluing.Basic
public import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.DerivedStalkModel
public import StacksFrontier.AlgebraicGeometry.Scheme.ResidueFieldMapFromSpec
public import TauCeti.AlgebraicGeometry.ResidueField
public import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
public import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- If the base change of `ψ` to `Spec κ(ψ x)` is étale at a point `p` over `x`, then
`κ(x)` is finite separable over `κ(ψ x)`: restrict to an open étale neighbourhood of
`p`, where finiteness is local quasi-finiteness and separability is formal
unramifiedness of the fibre (Tag 02GH), and transport along the pullback
residue-field isomorphisms. -/
@[blueprint "etaleAt_pullback_snd_residue_finiteSeparable"]
theorem etaleAtPullbackSnd_finiteSeparable_residueField {S T : Scheme.{u}} (ψ : S ⟶ T)
    (x : S) (p : ↥(Limits.pullback ψ (T.fromSpecResidueField (ψ x))))
    (hp : Limits.pullback.fst ψ (T.fromSpecResidueField (ψ x)) p = x)
    (hEt : Stacks.AlgebraicGeometry.EtaleAt (Limits.pullback.snd ψ (T.fromSpecResidueField (ψ x))) p) :
    letI : Algebra ↥(T.residueField (ψ x)) ↥(S.residueField x) :=
      (ψ.residueFieldMap x).hom.toAlgebra
    Module.Finite ↥(T.residueField (ψ x)) ↥(S.residueField x) ∧
      Algebra.IsSeparable ↥(T.residueField (ψ x)) ↥(S.residueField x) := by
  classical
  let ι := T.fromSpecResidueField (ψ x)
  let ψK : Limits.pullback ψ ι ⟶ Spec (T.residueField (ψ x)) := Limits.pullback.snd ψ ι
  obtain ⟨Ω, hpΩ, hEtΩ⟩ := Stacks.AlgebraicGeometry.exists_open_etale_of_etaleAt ψK hEt
  haveI : Etale (Ω.ι ≫ ψK) := hEtΩ
  letI : Algebra ↥(T.residueField (ψ x)) ↥(S.residueField x) :=
    (ψ.residueFieldMap x).hom.toAlgebra
  letI : Algebra ↥((Spec (T.residueField (ψ x))).residueField ((Ω.ι ≫ ψK) ⟨p, hpΩ⟩))
      ↥(Ω.toScheme.residueField ⟨p, hpΩ⟩) :=
    (((Ω.ι ≫ ψK).residueFieldMap ⟨p, hpΩ⟩).hom).toAlgebra
  haveI hfinΩ : Module.Finite
      ↥((Spec (T.residueField (ψ x))).residueField ((Ω.ι ≫ ψK) ⟨p, hpΩ⟩))
      ↥(Ω.toScheme.residueField ⟨p, hpΩ⟩) :=
    Scheme.Hom.finite_residueField (Ω.ι ≫ ψK) ⟨p, hpΩ⟩
  haveI : IsLocalRing ↥(Ω.toScheme.presheaf.stalk ⟨p, hpΩ⟩) :=
    Stacks.AlgebraicGeometry.openStalkIsLocalRing Ω ⟨p, hpΩ⟩
  haveI hsepΩ : Algebra.IsSeparable
      ↥((Spec (T.residueField (ψ x))).residueField ((Ω.ι ≫ ψK) ⟨p, hpΩ⟩))
      ↥(Ω.toScheme.residueField ⟨p, hpΩ⟩) := by
    have hx := isSeparable_residueField_of_formallyUnramified_fiber (Ω.ι ≫ ψK) ⟨p, hpΩ⟩
      (inferInstanceAs (FormallyUnramified
        (Limits.pullback.snd (Ω.ι ≫ ψK) ((Spec (T.residueField (ψ x))).fromSpecResidueField
          ((Ω.ι ≫ ψK) ⟨p, hpΩ⟩)))))
    letI : Algebra ↥((Spec (T.residueField (ψ x))).presheaf.stalk ((Ω.ι ≫ ψK) ⟨p, hpΩ⟩))
        ↥(Ω.toScheme.presheaf.stalk ⟨p, hpΩ⟩) :=
      (((Ω.ι ≫ ψK).stalkMap ⟨p, hpΩ⟩).hom).toAlgebra
    haveI : IsLocalHom (algebraMap
        ↥((Spec (T.residueField (ψ x))).presheaf.stalk ((Ω.ι ≫ ψK) ⟨p, hpΩ⟩))
        ↥(Ω.toScheme.presheaf.stalk ⟨p, hpΩ⟩)) := by
      have h1 : IsLocalHom ((Ω.ι ≫ ψK).stalkMap ⟨p, hpΩ⟩).hom :=
        AlgebraicGeometry.LocallyRingedSpace.isLocalHomStalkMap' (Ω.ι ≫ ψK).toLRSHom
          ⟨p, hpΩ⟩
      exact h1
    exact @Algebra.IsSeparable.of_equiv_equiv _ _ _ _ _ _ _ _
      IsLocalRing.ResidueField.instAlgebra _
      (RingEquiv.refl ((Spec (T.residueField (ψ x))).residueField ((Ω.ι ≫ ψK) ⟨p, hpΩ⟩)) :
        ↥((Spec (T.residueField (ψ x))).residueField ((Ω.ι ≫ ψK) ⟨p, hpΩ⟩)) ≃+*
          IsLocalRing.ResidueField ↥((Spec (T.residueField (ψ x))).presheaf.stalk
            ((Ω.ι ≫ ψK) ⟨p, hpΩ⟩)))
      (RingEquiv.refl (Ω.toScheme.residueField ⟨p, hpΩ⟩) :
        ↥(Ω.toScheme.residueField ⟨p, hpΩ⟩) ≃+*
          IsLocalRing.ResidueField ↥(Ω.toScheme.presheaf.stalk ⟨p, hpΩ⟩))
      (by
        ext a
        obtain ⟨b, rfl⟩ := (Spec (T.residueField (ψ x))).residue_surjective _ a
        rfl) hx
  haveI hιiso : IsIso (ι.residueFieldMap ((Ω.ι ≫ ψK) ⟨p, hpΩ⟩)) :=
    Stacks.AlgebraicGeometry.isIso_residueFieldMap_fromSpecResidueField T (ψ x) ((Ω.ι ≫ ψK) ⟨p, hpΩ⟩)
  haveI hιiso' : IsIso (ι.residueFieldMap (ψK p)) :=
    Stacks.AlgebraicGeometry.isIso_residueFieldMap_fromSpecResidueField T (ψ x) (ψK p)
  haveI hfstiso : IsIso ((Limits.pullback.fst ψ ι).residueFieldMap p) :=
    Scheme.Pullback.isIso_residueFieldMap_fst p
  haveI : IsOpenImmersion Ω.ι := inferInstance
  haveI hΩiso : IsIso (Ω.ι.residueFieldMap ⟨p, hpΩ⟩) :=
    Stacks.AlgebraicGeometry.isIso_residueFieldMap_of_isOpenImmersion Ω.ι inferInstance ⟨p, hpΩ⟩
  let e1 : ↥(T.residueField (ψ x)) ≃+*
      ↥((Spec (T.residueField (ψ x))).residueField ((Ω.ι ≫ ψK) ⟨p, hpΩ⟩)) :=
    ((T.residueFieldCongr
      (Scheme.fromSpecResidueField_apply (ψ x) ((Ω.ι ≫ ψK) ⟨p, hpΩ⟩))).symm.trans
      (asIso (ι.residueFieldMap ((Ω.ι ≫ ψK) ⟨p, hpΩ⟩)))).commRingCatIsoToRingEquiv
  let e2 : ↥((Limits.pullback ψ ι).residueField p) ≃+* ↥(S.residueField x) :=
    ((asIso ((Limits.pullback.fst ψ ι).residueFieldMap p)).symm.trans
      (S.residueFieldCongr hp)).commRingCatIsoToRingEquiv
  let eΩ : ↥(Ω.toScheme.residueField ⟨p, hpΩ⟩) ≃+*
      ↥((Limits.pullback ψ ι).residueField p) :=
    (asIso (Ω.ι.residueFieldMap ⟨p, hpΩ⟩)).symm.commRingCatIsoToRingEquiv
  let eP : ↥(Ω.toScheme.residueField ⟨p, hpΩ⟩) ≃+* ↥(S.residueField x) := eΩ.trans e2
  have key : ∀ a : ↥(T.residueField (ψ x)),
      eP (((Ω.ι ≫ ψK).residueFieldMap ⟨p, hpΩ⟩).hom (e1 a)) =
        (ψ.residueFieldMap x).hom a := by
    exact pullbackResidueFieldMap_compat ψ x p hp Ω hpΩ
  refine ⟨?_, ?_⟩
  · exact Module.Finite.of_equiv_equiv e1.symm eP
      (by ext c; have h := key (e1.symm c); rw [RingEquiv.apply_symm_apply] at h; exact h.symm)
  · exact Algebra.IsSeparable.of_equiv_equiv e1.symm eP
      (by ext c; have h := key (e1.symm c); rw [RingEquiv.apply_symm_apply] at h; exact h.symm)

end HodgeAtoms

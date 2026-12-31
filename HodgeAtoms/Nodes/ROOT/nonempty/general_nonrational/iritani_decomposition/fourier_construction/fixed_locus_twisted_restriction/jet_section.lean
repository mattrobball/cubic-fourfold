module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.jet_coordinate

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry TauCeti.NodeAlgebra
open IsLocalRing
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- At a nodal point compare the two maps from a common local refinement
to the same chart. If one nonconstant branch test is unchanged and the
other is moved within its branch, the singular locus is étale locally
split over the base. -/
theorem bigJFixed_jet_section {R : Type} [CommRing R] (a : R)
    {X W : Scheme.{0}} [X.Over (Spec (.of R))] [W.Over (Spec (.of R))]
    [PrestableFamily (X ↘ Spec (.of R))] [SyntomicOfRelativeDimension 1 (W ↘ Spec (.of R))]
    (g : W ⟶ X) [Etale g] [g.IsOver (Spec (.of R))]
    (ψ : W ⟶ Spec (.of (NodeAlgebra R a))) [Etale ψ]
    (h : ψ ≫ Spec.algebraMap R (NodeAlgebra R a) = (W ↘ Spec (.of R)))
    (w : W) (hw : g w ∉ (X ↘ Spec (.of R)).smoothLocus) :
    let I := ((W ↘ Spec (.of R)) w).asIdeal
    ∀ [_i : I.IsPrime],
    let L := Localization.AtPrime I
    let b := algebraMap R L a
    ∀ {B : Type} [CommRing B] [IsLocalRing B] [Algebra L B] [IsLocalHom (algebraMap L B)]
      [Algebra (NodeAlgebra L b) B] [IsScalarTower L (NodeAlgebra L b) B]
      [Algebra.FormallyEtale (NodeAlgebra L b) B] [Module.Flat (NodeAlgebra L b) B]
      (φ : NodeAlgebra L b →ₐ[L] B), φ.toRingHom.FormallyEtale →
      (∀ i, IsLocalRing.residue B (algebraMap (NodeAlgebra L b) B (coord b i)) = 0) →
      ∀ {C : Type} [CommRing C] [Algebra L C] [Algebra (NodeAlgebra L b) C]
        [IsScalarTower L (NodeAlgebra L b) C] [Algebra.FormallyUnramified (NodeAlgebra L b) C]
        (p q : C →ₐ[L] B),
      let t := fun i => algebraMap (NodeAlgebra L b) C (coord b i)
      (∀ i, p (t i) = algebraMap (NodeAlgebra L b) B (coord b i)) →
      (∀ i, q (t i) = φ (coord b i)) →
      let K := ResidueField B
      ∀ D E : B →ₐ[L] TrivSqZeroExt K K,
        (∀ z, (D z).fst = residue B z) → (∀ z, (E z).fst = residue B z) →
        (∃ z, (D z).snd ≠ 0) → D.comp p = D.comp q → E.comp p ≠ E.comp q →
        (D (p (t 1))).snd = 0 → (E (p (t 0))).snd = 0 → (E (q (t 0))).snd = 0 →
      ∃ (D : Scheme.{0}) (s : D ⟶ (X.singularLocus R).subscheme),
        Etale (s ≫ (X.singularLocus R).subschemeι ≫ (X ↘ Spec (.of R))) ∧
        g w ∈ Set.range (s ≫ (X.singularLocus R).subschemeι) := by
  intro I hI L b B _ _ _ _ _ _ _ _ φ hφ hn C _ _ _ _ _ p q t hp hq K D E hd he non fix move dz ez ez'
  let A := NodeAlgebra L b
  let x := fun i => algebraMap A B (coord b i)
  let z := (TrivSqZeroExt.inlAlgHom L K K).comp (IsScalarTower.toAlgHom L B K)
  have hz (u : B) : (z u).fst = algebraMap B K u := rfl
  have hx (u : B) : (z u).snd = 0 := rfl
  have res (c : C) : residue B (q c) = residue B (p c) := by
    rw [← hd,← hd]
    exact congrArg TrivSqZeroExt.fst (DFunLike.congr_fun fix.symm c)
  have dn : D ≠ z := by
    obtain ⟨u,hu⟩ := non
    exact fun h => hu (h.symm ▸ hx u)
  have en : E ≠ z := by
    intro h
    apply move
    rw [h]
    apply AlgHom.ext
    intro c
    exact congrArg (fun k : K => (TrivSqZeroExt.inl k : TrivSqZeroExt K K)) (res c).symm
  have d0 : (D (x 0)).snd ≠ 0 :=
    bigJFixed_jet_coordinate b D z hd hz dn 1 0 (by decide) (by rw [hp] at dz; exact dz)
  have e1 : (E (x 1)).snd ≠ 0 :=
    bigJFixed_jet_coordinate b E z he hz en 0 1 (by decide) (by rw [hp] at ez; exact ez)
  have delta : (E (q (t 1))).snd ≠ (E (p (t 1))).snd := by
    let : Algebra C K := ((residue B).comp p.toRingHom).toAlgebra
    have : IsScalarTower L C K := .of_algebraMap_eq fun u => by
      change algebraMap L K u = residue B (p (algebraMap L C u))
      rw [p.commutes]
      exact IsScalarTower.algebraMap_apply L B K u
    exact bigJFixed_jet_coordinate b (E.comp q) (E.comp p)
      (fun c => (he _).trans (res c)) (fun c => he _) (Ne.symm move) 0 1 (by decide) (ez'.trans ez.symm)
  let H := derivationToTrivSqZeroExtEquivLift (M := K) L B K
  let d := H.symm ⟨D,AlgHom.ext hd⟩
  let e := H.symm ⟨E,AlgHom.ext he⟩
  have du (u : B) : d u = (D u).snd := derivationToTrivSqZeroExtEquivLift_symm_apply _ _
  have eu (u : B) : e u = (E u).snd := derivationToTrivSqZeroExtEquivLift_symm_apply _ _
  have df (i) : D (p (t i)) = D (q (t i)) := DFunLike.congr_fun fix _
  have dfix := df 0
  have dy : (D (q (t 1))).snd = 0 := by rw [← df]; exact dz
  rw [hp] at dz ez
  rw [hq] at dy ez'
  rw [hp,hq] at dfix delta
  exact bigJFixed_branch_section a g ψ h w hw φ hφ hn d e
    (fun eq => d0 ((du _).symm.trans eq)) ((du _).trans dz) ((eu _).trans ez) (fun eq => e1 ((eu _).symm.trans eq))
    ((du _).trans ((congrArg TrivSqZeroExt.snd dfix.symm).trans (du _).symm))
    ((du _).trans dy) ((eu _).trans ez')
    (fun eq => delta ((eu _).symm.trans (eq.trans (eu _))))

end HodgeAtoms

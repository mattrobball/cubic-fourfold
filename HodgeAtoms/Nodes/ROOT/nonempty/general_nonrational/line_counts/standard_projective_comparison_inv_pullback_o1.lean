module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1.api
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open AlgebraicGeometry.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The standard degree-one twist pulls back along the inverse of the standard projective
comparison to the second-projection pullback of the integral twisting sheaf. -/
@[blueprint "standard_projective_comparison_inv_pullback_o1"]
theorem standardProjectiveComparison_inv_pullback_o1 (d : ℕ) :
    Nonempty
      ((Scheme.Modules.pullback (standardProjectiveComparison d).inv).obj
          (standardProjectiveO1 d).2.obj ≅
        (Scheme.Modules.pullback
            (Limits.pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
              (terminal.from
                (Proj (homogeneousSubmodule (Fin (d + 1)) (ULift.{0, 0} ℤ)))))).obj
          (twistingSheaf (homogeneousSubmodule (Fin (d + 1)) (ULift.{0, 0} ℤ)) 1)) := by
  refine ⟨?_⟩
  let R := ULift.{0, 0} ℤ
  let A := homogeneousSubmodule (Fin (d + 1)) R
  let Y := ProjectiveSpace.{0, 0} (Fin (d + 1)) (Spec (CommRingCat.of ℂ))
  let p : Y ⟶ Proj A :=
    Limits.pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
      (terminal.from (Proj A))
  let s := standardProjectiveComparison d
  let Nz : (Proj A).Modules := twistingSheaf A 1
  let Nraw := (Scheme.Modules.pullback p).obj Nz
  letI : Algebra R ℂ :=
    ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra
  let f := gradedMap (σ := Fin (d + 1)) (R := R) (S := ℂ)
  let hf := irrelevant_le_map_gradedMap (σ := Fin (d + 1)) (R := R) (S := ℂ)
  have ha : ∀ i : Fin (d + 1), (MvPolynomial.X i : MvPolynomial (Fin (d + 1)) R) ∈ A 1 :=
    fun i => X_mem_one R i
  have hcover : ⨆ i : Fin (d + 1), basicOpen A (MvPolynomial.X i) = ⊤ :=
    ComplexProjectiveSpace.iSup_coordinateBasicOpen_eq_top d
  have hFwd :
      (Scheme.Modules.pullback s.hom).obj Nraw ≅ (standardProjectiveO1 d).2.obj := by
    let step1 := (Scheme.Modules.pullbackComp s.hom p).app Nz
    let step2 := (Scheme.Modules.pullbackCongr (standardProjectiveComparison_hom_snd d)).app Nz
    let step3 :=
      pullbackTwistingSheafIso f hf (fun i : Fin (d + 1) => MvPolynomial.X i) ha hcover (1 : ℤ)
    rw [standardProjectiveO1_snd_obj d]
    exact step1 ≪≫ step2 ≪≫ step3
  exact (Scheme.Modules.pullback s.inv).mapIso hFwd.symm ≪≫
    (Scheme.Modules.pullbackComp s.inv s.hom).app Nraw ≪≫
    (Scheme.Modules.pullbackCongr s.inv_hom_id).app Nraw ≪≫
    (Scheme.Modules.pullbackId Y).app Nraw

end HodgeAtoms

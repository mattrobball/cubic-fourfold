module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.DefiningSectionInducedTwistMultiplication
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.line_bundle_cohomology.cubic_hypersurface_twist_exact_sequence.twist_square.defining_section_action
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.line_bundle_cohomology.cubic_hypersurface_twist_exact_sequence.twist_square.forget_tensor_map
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.line_bundle_cohomology.cubic_hypersurface_twist_exact_sequence.twist_square.untwisted_section_action

import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu11_isomorphism.standard_open_cover

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace HodgeAtoms

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

attribute [local instance] MvPolynomial.gradedAlgebra

/-- On `P = Proj ℂ[x₀,…,x₅]`, write `μ_m` for multiplication by a homogeneous cubic
`F` from `𝒪_P(m - 3)` to `𝒪_P(m)`. Let `μ` be `μ₀` followed by the identification
`𝒪_P(0) ≅ 𝒪_P`. For each integer `k` there is an isomorphism
`e : 𝒪_P(k) ⊗ 𝒪_P(-3) ≅ 𝒪_P(k - 3)` such that `id ⊗ μ` followed by the right
unitor equals `e.hom` followed by `μ_k`. The degree-one charts identify both
composites with multiplication by `F / xⱼ^3` in the respective local bases. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.line_bundle_cohomology.cubic_hypersurface_twist_exact_sequence.twist_square"]
theorem definingSectionInducedTwistMultiplication_tensor_square
    (F : MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) (k : ℤ) :
    let OPk : (Proj 𝒜).Modules := Proj.twistingSheaf 𝒜 k
    let μ : Proj.twistingSheaf 𝒜 (0 - 3) ⟶ SheafOfModules.unit (Proj 𝒜).ringCatSheaf :=
      HodgeAtoms.definingSectionInducedTwistMultiplication F 0 ≫
        (Proj.unitIsoTwistingSheafZero 𝒜).inv
    ∃ e : OPk ⊗ Proj.twistingSheaf 𝒜 (0 - 3) ≅ Proj.twistingSheaf 𝒜 (k - 3),
      OPk ◁ μ ≫ (ρ_ OPk).hom = e.hom ≫ HodgeAtoms.definingSectionInducedTwistMultiplication F k := by
  intro OPk μ
  have hindex : k + (0 - 3 : ℤ) = k - 3 := by omega
  let e : OPk ⊗ Proj.twistingSheaf 𝒜 (0 - 3) ≅ Proj.twistingSheaf 𝒜 (k - 3) :=
    Proj.twistingSheaf.tensorObjIso (fun j : Fin 6 => MvPolynomial.X j)
      (fun j => MvPolynomial.isHomogeneous_X ℂ j) proj_mvPolynomial_iSup_basicOpen_X_eq_top k
      (0 - 3) ≪≫ eqToIso (congrArg (Proj.twistingSheaf 𝒜) hindex)
  refine ⟨e, ?_⟩
  let X := Proj 𝒜
  let O3 : X.Modules := Proj.twistingSheaf 𝒜 3
  let Okm3 : X.Modules := Proj.twistingSheaf 𝒜 (k - 3)
  let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let sTop : O3.val.obj (Opposite.op ⊤) :=
    AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 3) rfl ⊤ F
  let s : O3.sections := O3.val.sectionsMk
    (fun U => (O3.val.map (homOfLE le_top).op).hom sTop)
    (by
      intro U V f
      have hcomp : (homOfLE le_top).op ≫ f = (homOfLE le_top).op :=
        Subsingleton.elim _ _
      rw [← O3.val.map_comp_apply (homOfLE le_top).op f, hcomp])
  let sectionMap : OX ⟶ O3 := (SheafOfModules.unitHomEquiv O3).symm s
  let tensor : X.Modules := TauCeti.SheafOfModules.tensorProduct X.sheaf O3 Okm3
  let hTensor : tensor ≅ O3 ⊗ Okm3 :=
    TauCeti.SheafOfModules.tensorProductIso X.sheaf O3 Okm3 ≪≫
      (O3.tensorUnderlyingIso Okm3).symm
  let insertSection : Okm3 ⟶ tensor :=
    (λ_ Okm3).inv ≫ (sectionMap ⊗ₘ 𝟙 Okm3) ≫ hTensor.inv
  have hdeg : (3 : ℤ) + (k - 3) = k := by omega
  have hY : Proj.twistingSheaf 𝒜 ((3 : ℤ) + (k - 3)) = Proj.twistingSheaf 𝒜 k :=
    congrArg (Proj.twistingSheaf 𝒜) hdeg
  have htypes :
      (Okm3 ⟶ Proj.twistingSheaf 𝒜 ((3 : ℤ) + (k - 3))) =
        (Okm3 ⟶ Proj.twistingSheaf 𝒜 k) :=
    congrArg (fun W : (Proj 𝒜).Modules => Okm3 ⟶ W) hY
  have hchar : definingSectionInducedTwistMultiplication F k =
      htypes.mp (insertSection ≫ serreTwistMultiplication 𝒜 3 (k - 3)) := by
    unfold definingSectionInducedTwistMultiplication
    simp only [id_eq]
    refine congrArg (fun q =>
      Eq.mp q (insertSection ≫ serreTwistMultiplication 𝒜 3 (k - 3))) ?_
    exact Subsingleton.elim _ _
  have hchar' : definingSectionInducedTwistMultiplication F k =
      (insertSection ≫ serreTwistMultiplication 𝒜 3 (k - 3)) ≫ eqToHom hY := by
    rw [hchar]
    exact CategoryTheory.congrArg_cast_hom_right
      (insertSection ≫ serreTwistMultiplication 𝒜 3 (k - 3)) hY.symm
  apply TauCeti.SheafOfModules.tensor_hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro s t
  change
    (((Functor.LaxMonoidal.μ
        (SheafOfModules.forget
          (TauCeti.SheafOfModules.ringCatSheaf (Proj 𝒜).sheaf)) OPk
        (Proj.twistingSheaf 𝒜 (0 - 3))).app U) ≫
      ((SheafOfModules.forget
        (TauCeti.SheafOfModules.ringCatSheaf (Proj 𝒜).sheaf)).map
        (OPk ◁ μ ≫ (ρ_ OPk).hom)).app U) (s ⊗ₜ t) =
    (((Functor.LaxMonoidal.μ
        (SheafOfModules.forget
          (TauCeti.SheafOfModules.ringCatSheaf (Proj 𝒜).sheaf)) OPk
        (Proj.twistingSheaf 𝒜 (0 - 3))).app U) ≫
      ((SheafOfModules.forget
        (TauCeti.SheafOfModules.ringCatSheaf (Proj 𝒜).sheaf)).map
        (e.hom ≫ definingSectionInducedTwistMultiplication F k)).app U)
        (s ⊗ₜ t)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  have hleft := HodgeAtoms.forgetTensorMap_comp_apply_tmulRight
    (U := U) (s := s) (t := t)
    (p := OPk ◁ μ ≫ (ρ_ OPk).hom)
  have hright := HodgeAtoms.forgetTensorMap_comp_apply_tmulRight
    (U := U) (s := s) (t := t)
    (p := e.hom ≫ definingSectionInducedTwistMultiplication F k)
  erw [hleft, hright]
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  erw [Scheme.Modules.whiskerLeft_app_tmulRight (F := OPk) (g := μ)
    (U := U.unop) (e := t) (t := s)]
  erw [Scheme.Modules.rightUnitor_hom_app_tmulRight (F := OPk)
    (U := U.unop) (r := (Scheme.Modules.Hom.app μ U.unop) t) (t := s)]
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  apply Proj.twistingSheaf.ext
  intro x
  let sΓ : Γ(OPk, U.unop) := s
  let tΓ : Γ(Proj.twistingSheaf 𝒜 (0 - 3), U.unop) := t
  let rΓ : Γ(Proj 𝒜, U.unop) := Scheme.Modules.Hom.app μ U.unop tΓ
  change (rΓ • sΓ).val x =
    (Scheme.Modules.Hom.app (definingSectionInducedTwistMultiplication F k) U.unop
      (Scheme.Modules.Hom.app e.hom U.unop
        (Scheme.Modules.tmulRight (X := Proj 𝒜) (F := OPk)
          (L := Proj.twistingSheaf 𝒜 (0 - 3)) (U := U.unop) tΓ sΓ))).val x
  rw [Proj.twistingSheaf.smul_apply]
  have hzero := HodgeAtoms.definingSectionInducedTwistMultiplication_zero_app
    F U.unop tΓ x
  have hscalar : (rΓ.val x).val =
      (Proj.toTwistingSheaf 𝒜 (j := 3) rfl U.unop F).val x * tΓ.val x := by
    have hzero' := hzero
    erw [Proj.unitIsoTwistingSheafZero_hom_app_apply,
      Proj.sectionsLinearEquivTwistingSheafZero_apply_apply] at hzero'
    simpa [μ, rΓ] using hzero'
  have htwist := HodgeAtoms.definingSectionInducedTwistMultiplication_app
    F k U.unop
      (Scheme.Modules.Hom.app e.hom U.unop
        (Scheme.Modules.tmulRight (X := Proj 𝒜) (F := OPk)
          (L := Proj.twistingSheaf 𝒜 (0 - 3)) (U := U.unop) tΓ sΓ)) x
  have he :
      (Scheme.Modules.Hom.app e.hom U.unop
        (Scheme.Modules.tmulRight (X := Proj 𝒜) (F := OPk)
          (L := Proj.twistingSheaf 𝒜 (0 - 3)) (U := U.unop) tΓ sΓ)).val x =
      (Proj.twistingSheaf.mul 𝒜 U.unop k (0 - 3) sΓ tΓ).val x := by
    have hmul := Proj.twistingSheaf.tensorObjIso_hom_app_tmulRight
        (f := fun j : Fin 6 => MvPolynomial.X j)
        (hf := fun j => MvPolynomial.isHomogeneous_X ℂ j)
        (hcover := proj_mvPolynomial_iSup_basicOpen_X_eq_top)
        k (0 - 3) U.unop sΓ tΓ
    simpa [e] using congrArg (fun z => z.val x) hmul
  rw [hscalar, htwist, he, Proj.twistingSheaf.mul_apply]
  ring

end HodgeAtoms

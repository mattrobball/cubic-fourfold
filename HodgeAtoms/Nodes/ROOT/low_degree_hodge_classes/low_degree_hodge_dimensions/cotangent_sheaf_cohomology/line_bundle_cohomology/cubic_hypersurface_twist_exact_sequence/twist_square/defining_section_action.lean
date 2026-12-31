module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.DefiningSectionInducedTwistMultiplication
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.line_bundle_cohomology.cubic_hypersurface_twist_exact_sequence.twist_square.tensor_pure_section

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The defining-section-induced map acts on local twist sections by pointwise multiplication
by the section represented by the homogeneous polynomial. -/
@[blueprint "twist_square_defining_section_action"]
theorem definingSectionInducedTwistMultiplication_app
    (F : MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) (k : ℤ)
    (U : (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).Opens)
    (t : Γ(Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (k - 3), U))
    (x : U) :
    ((HodgeAtoms.definingSectionInducedTwistMultiplication F k).app U t).val x =
      (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
        (j := 3) rfl U F).val x * t.val x := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  have hmul :
      ((HodgeAtoms.definingSectionInducedTwistMultiplication F k).app U t).val x =
        (Proj.twistingSheaf.mul 𝒜 U 3 (k - 3)
          (Proj.toTwistingSheaf 𝒜 (j := 3) rfl U F) t).val x := by
    classical
    let X := Proj 𝒜
    let O3 : X.Modules := Proj.twistingSheaf 𝒜 3
    let Okm3 : X.Modules := Proj.twistingSheaf 𝒜 (k - 3)
    let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let sTop : O3.val.obj (Opposite.op ⊤) :=
      Proj.toTwistingSheaf 𝒜 (j := 3) rfl ⊤ F
    let s : O3.sections := O3.val.sectionsMk
      (fun V => O3.val.map (homOfLE le_top).op sTop)
      (by
        intro V W f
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
    let j : ℤ := (3 : ℤ) + (k - 3)
    have hindex : j = k := by dsimp [j]; omega
    have hY : Proj.twistingSheaf 𝒜 j =
        Proj.twistingSheaf 𝒜 k := congrArg (Proj.twistingSheaf 𝒜) hindex
    have htypes : (Okm3 ⟶ Proj.twistingSheaf 𝒜 j) =
        (Okm3 ⟶ Proj.twistingSheaf 𝒜 k) :=
      congrArg (fun W : X.Modules => Okm3 ⟶ W) hY
    have hchar : HodgeAtoms.definingSectionInducedTwistMultiplication F k =
        htypes.mp (insertSection ≫ HodgeAtoms.serreTwistMultiplication 𝒜 3 (k - 3)) := by
      unfold HodgeAtoms.definingSectionInducedTwistMultiplication
      simp only [id_eq]
      refine congrArg (fun q => Eq.mp q
        (insertSection ≫ HodgeAtoms.serreTwistMultiplication 𝒜 3 (k - 3))) ?_
      exact Subsingleton.elim _ _
    have hchar' : HodgeAtoms.definingSectionInducedTwistMultiplication F k =
        (insertSection ≫ HodgeAtoms.serreTwistMultiplication 𝒜 3 (k - 3)) ≫ eqToHom hY := by
      rw [hchar]
      exact CategoryTheory.congrArg_cast_hom_right
        (insertSection ≫ HodgeAtoms.serreTwistMultiplication 𝒜 3 (k - 3)) hY.symm
    let MT :=
      «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
        X O3 Okm3
    have hsection : s.eval (op U) =
        Proj.toTwistingSheaf 𝒜 (j := 3) rfl U F := by
      change O3.val.map (homOfLE le_top).op sTop = _
      exact Proj.res_toTwistingSheaf (𝒜 := 𝒜) (n := 3) (j := 3)
        rfl (homOfLE le_top) F
    have hinsert : insertSection.app U t = MT.2 U
        (Proj.toTwistingSheaf 𝒜 (j := 3) rfl U F) t := by
      change Scheme.Modules.Hom.app
        ((λ_ Okm3).inv ≫
          ((SheafOfModules.unitHomEquiv O3).symm s ⊗ₘ 𝟙 Okm3) ≫
          (TauCeti.SheafOfModules.tensorProductIso X.sheaf O3 Okm3 ≪≫
            (O3.tensorUnderlyingIso Okm3).symm).inv) U t = _
      rw [← hsection]
      exact HodgeAtoms.twistSquareTensorPureSection X O3 Okm3 U s t
    have htmul : ∀ (a : Γ(O3, U)) (b : Γ(Okm3, U)),
        (HodgeAtoms.serreTwistMultiplication 𝒜 3 (k - 3)).app U (MT.2 U a b) =
          Proj.twistingSheaf.mul 𝒜 U 3 (k - 3) a b := by
      intro a b
      let P := PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := X.sheaf.obj)
        O3.val Okm3.val
      let Fsh := PresheafOfModules.sheafification (R := X.ringCatSheaf)
        (𝟙 X.ringCatSheaf.obj)
      let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
      let G := _root_.SheafOfModules.forget X.ringCatSheaf ⋙
        PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)
      let μ := Proj.twistingSheaf.tensorPresheafHom 𝒜 3 (k - 3)
      have hunit : adj.unit.app P ≫ G.map
          (Fsh.map μ ≫ (TauCeti.SheafOfModules.sheafificationIso X.ringCatSheaf _).hom) = μ := by
        apply (adj.unit_comp_map_eq_iff _ _).2
        exact congrArg (fun g => Fsh.map μ ≫ g)
          (TauCeti.SheafOfModules.sheafificationIso_hom X.ringCatSheaf _)
      have htransport : ∀ (S : X.Modules) (e : Fsh.obj P = S) (z : P.obj (op U)),
          Scheme.Modules.Hom.app (X := X) (eqToHom e.symm ≫
            Fsh.map μ ≫ (TauCeti.SheafOfModules.sheafificationIso X.ringCatSheaf _).hom) U
            (Scheme.Modules.Hom.app (X := X) (eqToHom e) U
              ((adj.unit.app P).app (op U) z)) = μ.app (op U) z := by
        rintro S rfl z
        exact congrArg (fun g => g.app (op U) z) hunit
      refine (htransport _ _ (a ⊗ₜ[Γ(X, U)] b)).trans ?_
      exact (Proj.twistingSheaf.tensorPresheafHom_app_apply
        (𝒜 := 𝒜) 3 (k - 3) U (a ⊗ₜ[Γ(X, U)] b)).trans rfl
    rw [hchar']
    change (((eqToHom hY).app U)
      (((insertSection ≫ HodgeAtoms.serreTwistMultiplication 𝒜 3 (k - 3)).app U) t)).val x =
        (Proj.twistingSheaf.mul 𝒜 U 3 (k - 3)
          (Proj.toTwistingSheaf 𝒜 (j := 3) rfl U F) t).val x
    have hcomp :
        (insertSection ≫ HodgeAtoms.serreTwistMultiplication 𝒜 3 (k - 3)).app U t =
          (HodgeAtoms.serreTwistMultiplication 𝒜 3 (k - 3)).app U
            (insertSection.app U t) := by
      exact Scheme.Modules.Hom.comp_val_app_apply insertSection
        (HodgeAtoms.serreTwistMultiplication 𝒜 3 (k - 3)) U t
    rw [hcomp]
    rw [hinsert]
    erw [htmul (Proj.toTwistingSheaf 𝒜 (j := 3) rfl U F) t]
    have hcast (j k : ℤ) (hjk : j = k)
        (a : Γ(Proj.twistingSheaf 𝒜 j, U)) :
        ((eqToHom (congrArg (Proj.twistingSheaf 𝒜) hjk)).app U a).val x = a.val x := by
      cases hjk
      rfl
    rw [hcast j k hindex, Proj.twistingSheaf.mul_apply]
  rw [hmul, Proj.twistingSheaf.mul_apply]

end HodgeAtoms

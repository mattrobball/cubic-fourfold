module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (pullback)

namespace HodgeAtoms

universe u

/-- An isomorphism from the sheaf of relative differentials of a scheme over a base ring to
the chosen relative differential sheaf of the structure morphism. -/
noncomputable def schemeDifferentialPairSpecIso {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of R)) [Y.Over (Spec (CommRingCat.of R))]
    (hq : q = Y ↘ Spec (CommRingCat.of R)) :
    (HodgeAtoms.schemeDifferentialPair q).1 ≅ Y.relativeDifferentials R :=
  Classical.choose (HodgeAtoms.schemeDifferentialPair_overSpec_iso_relativeDifferentials (R := R) Y q hq)

/-- On every section, `schemeDifferentialPairSpecIso` sends the differential of the sheaf
differential pair to the universal derivation. -/
theorem schemeDifferentialPairSpecIso_d {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of R)) [Y.Over (Spec (CommRingCat.of R))]
    (hq : q = Y ↘ Spec (CommRingCat.of R)) (U : (Y.Opens)ᵒᵖ) (s : Γ(Y, U.unop)) :
    (ConcreteCategory.hom ((schemeDifferentialPairSpecIso q hq).hom.val.app U))
        ((HodgeAtoms.schemeDifferentialPair q).2.d s) =
      (Y.universalDerivation R).d s :=
  Classical.choose_spec (HodgeAtoms.schemeDifferentialPair_overSpec_iso_relativeDifferentials (R := R) Y q hq) U s

/-- The canonical base-change comparison of the relative differential sheaves of projective
space along a base change of the coefficient ring. -/
noncomputable def omegaBaseChangeIso {R M R' M' : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [CommRing R'] [AddCommGroup M'] [Module R' M']
    (φ : R →+* R')
    (ψ : homogeneousSubmodule R M →+*ᵍ homogeneousSubmodule R' M')
    (hψ : HomogeneousIdeal.irrelevant (homogeneousSubmodule R' M') ≤
      HomogeneousIdeal.map ψ (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)))
    (sqP : IsPullback (Proj.map ψ hψ) (projToSpec R' M') (projToSpec R M)
      (Spec.map (CommRingCat.ofHom φ))) :
    (pullback (Proj.map ψ hψ)).obj
        (HodgeAtoms.schemeDifferentialPair (projToSpec R M)).1 ≅
      (HodgeAtoms.schemeDifferentialPair (projToSpec R' M')).1 := by
  letI : Algebra R R' := φ.toAlgebra
  let P := Proj (homogeneousSubmodule R M)
  let P' := Proj (homogeneousSubmodule R' M')
  have hbc : IsPullback (Proj.map ψ hψ) (P' ↘ Spec (CommRingCat.of R'))
      (P ↘ Spec (CommRingCat.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R R'))) := sqP
  let eRel := TauCeti.AlgebraicGeometry.relativeDifferentialsBaseChangeIso (X := P) (X' := P') hbc
  let eP := schemeDifferentialPairSpecIso (R := R) (Y := P) (q := projToSpec R M) rfl
  let eP' := schemeDifferentialPairSpecIso (R := R') (Y := P') (q := projToSpec R' M') rfl
  exact (pullback (Proj.map ψ hψ)).mapIso eP ≪≫ eRel ≪≫ eP'.symm

/-- The base-change comparison of relative differential sheaves commutes with the universal
derivations on sections. -/
theorem omegaBaseChangeIso_pull_sections {R M R' M' : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [CommRing R'] [AddCommGroup M'] [Module R' M']
    (φ : R →+* R')
    (ψ : homogeneousSubmodule R M →+*ᵍ homogeneousSubmodule R' M')
    (hψ : HomogeneousIdeal.irrelevant (homogeneousSubmodule R' M') ≤
      HomogeneousIdeal.map ψ (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)))
    (sqP : IsPullback (Proj.map ψ hψ) (projToSpec R' M') (projToSpec R M)
      (Spec.map (CommRingCat.ofHom φ)))
    (O : (Proj (homogeneousSubmodule R M)).Opens)
    (O' : (Proj (homogeneousSubmodule R' M')).Opens)
    (hOO' : O' ≤ (Proj.map ψ hψ) ⁻¹ᵁ O)
    (s : Γ(Proj (homogeneousSubmodule R M), O)) :
    (ConcreteCategory.hom (Scheme.Modules.Hom.app
        (omegaBaseChangeIso φ ψ hψ sqP).hom O'))
      ((Proj.map ψ hψ).pullbackSectionsLE
        (HodgeAtoms.schemeDifferentialPair (projToSpec R M)).1 O O' hOO'
        ((HodgeAtoms.schemeDifferentialPair (projToSpec R M)).2.d s)) =
    (HodgeAtoms.schemeDifferentialPair (projToSpec R' M')).2.d
      ((Proj.map ψ hψ).appLE O O' hOO' s) := by
  letI : Algebra R R' := φ.toAlgebra
  let P := Proj (homogeneousSubmodule R M)
  let P' := Proj (homogeneousSubmodule R' M')
  let h := Proj.map ψ hψ
  have hbc : IsPullback h (P' ↘ Spec (CommRingCat.of R')) (P ↘ Spec (CommRingCat.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))) := sqP
  let eRel := TauCeti.AlgebraicGeometry.relativeDifferentialsBaseChangeIso (X := P) (X' := P') hbc
  let eP := schemeDifferentialPairSpecIso (R := R) (Y := P) (q := projToSpec R M) rfl
  let eP' := schemeDifferentialPairSpecIso (R := R') (Y := P') (q := projToSpec R' M') rfl
  have hUnfold : omegaBaseChangeIso φ ψ hψ sqP =
      (pullback h).mapIso eP ≪≫ eRel ≪≫ eP'.symm := rfl
  rw [hUnfold]
  change (ConcreteCategory.hom (Scheme.Modules.Hom.app eP'.inv O'))
      ((ConcreteCategory.hom (Scheme.Modules.Hom.app eRel.hom O'))
        ((ConcreteCategory.hom (Scheme.Modules.Hom.app
            ((pullback h).map eP.hom) O'))
          ((Scheme.Hom.pullbackSectionsLE h
            (HodgeAtoms.schemeDifferentialPair (projToSpec R M)).1 O O' hOO')
            ((HodgeAtoms.schemeDifferentialPair (projToSpec R M)).2.d s)))) =
    (HodgeAtoms.schemeDifferentialPair (projToSpec R' M')).2.d
      ((ConcreteCategory.hom (Scheme.Hom.appLE h O O' hOO')) s)
  -- pullback of the differential pair map commutes with the section pullback
  have hmap := Scheme.Hom.pullbackSectionsLE_naturality h
    (HodgeAtoms.schemeDifferentialPair (projToSpec R M)).1 O O' hOO' eP.hom
    ((HodgeAtoms.schemeDifferentialPair (projToSpec R M)).2.d s)
  erw [hmap]
  -- replace the pulled-back differential by the universal derivation
  have heP_d : (ConcreteCategory.hom (Scheme.Modules.Hom.app eP.hom O))
      ((HodgeAtoms.schemeDifferentialPair (projToSpec R M)).2.d s) =
      (P.universalDerivation R).d s := by
    change (ConcreteCategory.hom (eP.hom.val.app (op O)))
      ((HodgeAtoms.schemeDifferentialPair (projToSpec R M)).2.d s) = _
    exact schemeDifferentialPairSpecIso_d
      (R := R) (Y := P) (q := projToSpec R M) rfl (op O) s
  -- the relative differentials base change map sends pulled-back universal differentials
  have hrel : (ConcreteCategory.hom (Scheme.Modules.Hom.app eRel.hom O'))
      ((Scheme.Hom.pullbackSectionsLE h (P.relativeDifferentials R) O O' hOO')
        ((P.universalDerivation R).d s)) =
      (P'.universalDerivation R').d
        ((ConcreteCategory.hom (Scheme.Hom.appLE h O O' hOO')) s) := by
    dsimp only [eRel]
    rw [TauCeti.AlgebraicGeometry.relativeDifferentialsBaseChangeIso_hom]
    exact TauCeti.AlgebraicGeometry.relativeDifferentialsPullbackHom_app_pullbackSectionsLE_d
      hbc.toCommSq O O' hOO' s
  -- finally undo the comparison for the primed differential pair
  have heP'_d : (ConcreteCategory.hom (Scheme.Modules.Hom.app eP'.hom O'))
      ((HodgeAtoms.schemeDifferentialPair (projToSpec R' M')).2.d
        (h.appLE O O' hOO' s)) =
      (P'.universalDerivation R').d (h.appLE O O' hOO' s) := by
    change (ConcreteCategory.hom (eP'.hom.val.app (op O')))
      ((HodgeAtoms.schemeDifferentialPair (projToSpec R' M')).2.d
        (h.appLE O O' hOO' s)) = _
    exact schemeDifferentialPairSpecIso_d
      (R := R') (Y := P') (q := projToSpec R' M') rfl (op O') (h.appLE O O' hOO' s)
  -- assemble
  rw [heP_d]
  -- the goal has the composite applied to the pullback of the universal differential
  change (ConcreteCategory.hom (Scheme.Modules.Hom.app eP'.inv O'))
      ((ConcreteCategory.hom (Scheme.Modules.Hom.app eRel.hom O'))
        ((Scheme.Hom.pullbackSectionsLE h (P.relativeDifferentials R) O O' hOO')
          ((P.universalDerivation R).d s))) = _
  rw [hrel]
  -- now show eP'.inv of universal differential is the differential pair differential
  have hinv : (ConcreteCategory.hom (Scheme.Modules.Hom.app eP'.inv O'))
      ((P'.universalDerivation R').d (h.appLE O O' hOO' s)) =
      (HodgeAtoms.schemeDifferentialPair (projToSpec R' M')).2.d (h.appLE O O' hOO' s) := by
    rw [← heP'_d]
    have hc := congrArg (fun m : (HodgeAtoms.schemeDifferentialPair (projToSpec R' M')).1 ⟶
        (HodgeAtoms.schemeDifferentialPair (projToSpec R' M')).1 =>
        (ConcreteCategory.hom (Scheme.Modules.Hom.app m O'))
          ((HodgeAtoms.schemeDifferentialPair (projToSpec R' M')).2.d
            (h.appLE O O' hOO' s))) eP'.hom_inv_id
    erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hc
    exact hc
  rw [hinv]

end HodgeAtoms

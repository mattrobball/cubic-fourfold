module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.prod_rational_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.pi_rational_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild1
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.dec_hodge_quotient_conj_points_forward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.dec_hodge_quotient_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.dec_hodge_quotient_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.dec_hodge_quotient_center
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.sub_hodge_group_surjection_summand
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.sub_hodge_group_incl_restriction_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.diagonal_center_block.hodge_group_containment.minimality_containment
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.diagonal_center_block.hodge_group_containment.circle_action_prod_pi_twists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.hodge_subspace_stabilizer.circle_preserves_hodge_subspace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smallest_rational_subgroup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.actual_circle_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.rationalRealFormEquiv.api
public import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.DirectSum.Internal

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Algebra
open HodgeAtoms.TwistInvariance HodgeAtoms.CircleAction HodgeAtoms.Offline
open scoped TensorProduct DirectSum

namespace HodgeAtoms

/-- The blowup Hodge-quotient statement: for the direct-sum rational Hodge structure
`E = H^*(X) ⊕ ⊕_{j=0}^{r-2} H^*(Z)(-j-1)` (`r ≥ 2`) and a rational-Hodge isomorphism
`dec : E ≃ H^*(X̃)` preserving every Hodge piece, conjugation by the matrix of `dec` in the
chosen finite bases defines an ambient isomorphism `GL(E) ≅ GL(H^*(X̃))` whose subgroup transport
carries `Hod_E` to `G = Hod_{X̃}` and induces a unique group-scheme isomorphism `Hod_E ≅ G`
intertwining `dec` in both directions. Restricting the `G`-action to any split Hodge summand
`H^*(X)` and to the canonical center summands `H^*(Z)(-j-1)` gives unique surjective
`ℚ`-algebraic group homomorphisms `G → Hod_X` and one common `G → Hod_Z`, with each twist
`H^*(Z)(-j-1)` having the same Hodge group `Hod_Z` and circle action as `H^*(Z)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.dec_hodge_quotient"]
theorem dec_hodge_quotient
    {HX HZ HT : Type} [AddCommGroup HX] [AddCommGroup HZ] [AddCommGroup HT]
    [Module ℚ HX] [Module ℚ HZ] [Module ℚ HT]
    [FiniteDimensional ℚ HX] [FiniteDimensional ℚ HZ] [FiniteDimensional ℚ HT]
    (r : ℕ) (hr : 2 ≤ r)
    (DX : RationalHodgeStructure HX) (DZ : RationalHodgeStructure HZ)
    (DXT : RationalHodgeStructure HT) :
    let DE := prodRationalHodgeStructure DX
      (piRationalHodgeStructure (fun j : Fin (r - 1) =>
        tateTwist DZ (-(((j : ℕ) : ℤ) + 1))))
    ∀ (dec : (HX × (Fin (r - 1) → HZ)) ≃ₗ[ℚ] HT),
      (∀ pq : ℤ × ℤ, (DE.piece pq).map (dec.toLinearMap.baseChange ℂ) = DXT.piece pq) →
      ∀ (inclX : HX →ₗ[ℚ] (HX × (Fin (r - 1) → HZ)))
        (projX : (HX × (Fin (r - 1) → HZ)) →ₗ[ℚ] HX),
        projX.comp inclX = LinearMap.id →
        Function.Injective inclX →
        Function.Surjective projX →
        (∀ pq : ℤ × ℤ, (DX.piece pq).map (inclX.baseChange ℂ) ≤ DE.piece pq) →
        (∀ pq : ℤ × ℤ, (DE.piece pq).map (projX.baseChange ℂ) ≤ DX.piece pq) →
          let nE := Module.finrank ℚ (HX × (Fin (r - 1) → HZ))
          let nT := Module.finrank ℚ HT
          let nX := Module.finrank ℚ HX
          let nZ := Module.finrank ℚ HZ
          let bE := Module.finBasis ℚ (HX × (Fin (r - 1) → HZ))
          let bT := Module.finBasis ℚ HT
          let bX := Module.finBasis ℚ HX
          let bZ := Module.finBasis ℚ HZ
          let hn : nE = nT := dec.finrank_eq
          let Pdec : Matrix.GeneralLinearGroup (Fin nE) ℚ :=
            bE.toGL (dec.trans (bT.equiv bE (finCongr hn).symm))
          let conjIsoE :
              TauCeti.GeneralLinear.groupScheme ℚ nE ≅
                TauCeti.GeneralLinear.groupScheme ℚ nE :=
            eqToIso (TauCeti.GeneralLinear.groupScheme_def ℚ nE) ≪≫
              (AlgebraicGeometry.hopfSpec (CommRingCat.of ℚ)).mapIso
                (TauCeti.GeneralLinear.conjCoordinateIso Pdec).op ≪≫
              (eqToIso (TauCeti.GeneralLinear.groupScheme_def ℚ nE)).symm
          let ambientIso :
              TauCeti.GeneralLinear.groupScheme ℚ nE ≅
                TauCeti.GeneralLinear.groupScheme ℚ nT :=
            conjIsoE ≪≫ eqToIso (congrArg (TauCeti.GeneralLinear.groupScheme ℚ) hn)
          let C :
              TauCeti.ClosedSubgroupScheme (TauCeti.GeneralLinear.groupScheme ℚ nE) ≃o
                TauCeti.ClosedSubgroupScheme (TauCeti.GeneralLinear.groupScheme ℚ nT) :=
            TauCeti.ClosedSubgroupScheme.mapIso ambientIso
          let GE := Subobject.underlying.obj (hodgeGroup (HX × (Fin (r - 1) → HZ)) DE).1
          let GT := Subobject.underlying.obj (hodgeGroup HT DXT).1
          let GX := Subobject.underlying.obj (hodgeGroup HX DX).1
          let GZ := Subobject.underlying.obj (hodgeGroup HZ DZ).1
          let inclZj (j : Fin (r - 1)) : HZ →ₗ[ℚ] (HX × (Fin (r - 1) → HZ)) :=
            (LinearMap.inr ℚ HX (Fin (r - 1) → HZ)).comp
              (LinearMap.single ℚ (fun _ : Fin (r - 1) => HZ) j)
          let projZj (j : Fin (r - 1)) : (HX × (Fin (r - 1) → HZ)) →ₗ[ℚ] HZ :=
            (LinearMap.proj (R := ℚ) (φ := fun _ : Fin (r - 1) => HZ) j).comp
              (LinearMap.snd ℚ HX (Fin (r - 1) → HZ))
          (∀ z : Circle,
              (dec.toLinearMap.baseChange ℂ).comp (DE.complexWeightAction z).toLinearMap =
                (DXT.complexWeightAction z).toLinearMap.comp (dec.toLinearMap.baseChange ℂ)) ∧
          ((∀ P : TauCeti.ClosedSubgroupScheme
                (TauCeti.GeneralLinear.groupScheme ℚ nE),
              circleImageContained (HX × (Fin (r - 1) → HZ)) nE bE DE P ↔
                circleImageContained HT nT bT DXT (C P)) ∧
            hodgeGroup HT DXT = C (hodgeGroup (HX × (Fin (r - 1) → HZ)) DE)) ∧
          (∃! eG : GE ≅ GT,
            eG.hom ≫ (hodgeGroup HT DXT).1.arrow =
              (hodgeGroup (HX × (Fin (r - 1) → HZ)) DE).1.arrow ≫ ambientIso.hom) ∧
          (∀ eG : GE ≅ GT,
            eG.hom ≫ (hodgeGroup HT DXT).1.arrow =
              (hodgeGroup (HX × (Fin (r - 1) → HZ)) DE).1.arrow ≫ ambientIso.hom →
            eG.inv ≫ (hodgeGroup (HX × (Fin (r - 1) → HZ)) DE).1.arrow =
              (hodgeGroup HT DXT).1.arrow ≫ ambientIso.inv ∧
            (∀ (A : Type) [CommRing A] [Algebra ℚ A]
                (pE : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℚ)) ⟶
                  (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj GE),
              let pT := pE ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.hom
              let gE :=
                (Algebra.TensorProduct.basis A bE).toGL.symm
                  ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := nE) (A := A))
                    (pE ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                      (Subobject.arrow (hodgeGroup (HX × (Fin (r - 1) → HZ)) DE).1)))
              let gT :=
                (Algebra.TensorProduct.basis A bT).toGL.symm
                  ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := nT) (A := A))
                    (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                      (Subobject.arrow (hodgeGroup HT DXT).1)))
              (dec.toLinearMap.baseChange A).comp gE.toLinearMap =
                gT.toLinearMap.comp (dec.toLinearMap.baseChange A)) ∧
            (∀ (A : Type) [CommRing A] [Algebra ℚ A]
                (pT : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℚ)) ⟶
                  (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj GT),
              let pE := pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.inv
              let gE :=
                (Algebra.TensorProduct.basis A bE).toGL.symm
                  ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := nE) (A := A))
                    (pE ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                      (Subobject.arrow (hodgeGroup (HX × (Fin (r - 1) → HZ)) DE).1)))
              let gT :=
                (Algebra.TensorProduct.basis A bT).toGL.symm
                  ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := nT) (A := A))
                    (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                      (Subobject.arrow (hodgeGroup HT DXT).1)))
              (dec.toLinearMap.baseChange A).comp gE.toLinearMap =
                gT.toLinearMap.comp (dec.toLinearMap.baseChange A)) ∧
            (∃! φX : GT ⟶ GX,
              AlgebraicGeometry.Surjective φX.hom.hom.left ∧
              ∀ (A : Type) [CommRing A] [Algebra ℚ A]
                  (pT : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℚ)) ⟶
                    (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj GT),
                let gE :=
                  (Algebra.TensorProduct.basis A bE).toGL.symm
                    ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := nE) (A := A))
                      (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.inv ≫
                        (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                          (Subobject.arrow (hodgeGroup (HX × (Fin (r - 1) → HZ)) DE).1)))
                let gX :=
                  (Algebra.TensorProduct.basis A bX).toGL.symm
                    ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := nX) (A := A))
                      (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map φX ≫
                        (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                          (Subobject.arrow (hodgeGroup HX DX).1)))
                (LinearMap.range (inclX.baseChange A)).map gE.toLinearMap =
                    LinearMap.range (inclX.baseChange A) ∧
                  gE.toLinearMap.comp (inclX.baseChange A) =
                    (inclX.baseChange A).comp gX.toLinearMap ∧
                  gX.toLinearMap =
                    (projX.baseChange A).comp (gE.toLinearMap.comp (inclX.baseChange A))) ∧
            (∀ j : Fin (r - 1),
              (projZj j).comp (inclZj j) = LinearMap.id ∧
              Function.Injective (inclZj j) ∧
              Function.Surjective (projZj j) ∧
              (∀ pq : ℤ × ℤ,
                ((tateTwist DZ (-(((j : ℕ) : ℤ) + 1))).piece pq).map
                  ((inclZj j).baseChange ℂ) ≤ DE.piece pq) ∧
              (∀ pq : ℤ × ℤ,
                (DE.piece pq).map ((projZj j).baseChange ℂ) ≤
                  (tateTwist DZ (-(((j : ℕ) : ℤ) + 1))).piece pq)) ∧
            (∃! φZ : GT ⟶ GZ,
              AlgebraicGeometry.Surjective φZ.hom.hom.left ∧
              ∀ (j : Fin (r - 1)) (A : Type) [CommRing A] [Algebra ℚ A]
                  (pT : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℚ)) ⟶
                    (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj GT),
                let gE :=
                  (Algebra.TensorProduct.basis A bE).toGL.symm
                    ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := nE) (A := A))
                      (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.inv ≫
                        (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                          (Subobject.arrow (hodgeGroup (HX × (Fin (r - 1) → HZ)) DE).1)))
                let gZ :=
                  (Algebra.TensorProduct.basis A bZ).toGL.symm
                    ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := nZ) (A := A))
                      (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map φZ ≫
                        (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                          (Subobject.arrow (hodgeGroup HZ DZ).1)))
                (LinearMap.range ((inclZj j).baseChange A)).map gE.toLinearMap =
                    LinearMap.range ((inclZj j).baseChange A) ∧
                  gE.toLinearMap.comp ((inclZj j).baseChange A) =
                    ((inclZj j).baseChange A).comp gZ.toLinearMap ∧
                  gZ.toLinearMap =
                    ((projZj j).baseChange A).comp
                      (gE.toLinearMap.comp ((inclZj j).baseChange A)))) ∧
          (∀ j : Fin (r - 1),
            hodgeGroup HZ (tateTwist DZ (-(((j : ℕ) : ℤ) + 1))) = hodgeGroup HZ DZ ∧
              circle_action (tateTwist DZ (-(((j : ℕ) : ℤ) + 1))) = circle_action DZ) := by
  intro DE dec hdec inclX projX hXsplit hXinj hXsurj hXincl hXproj
  dsimp only
  generalize hα : ((eqToIso (TauCeti.GeneralLinear.groupScheme_def ℚ (Module.finrank ℚ (HX × (Fin (r - 1) → HZ)))) ≪≫
      (AlgebraicGeometry.hopfSpec (CommRingCat.of ℚ)).mapIso
        (TauCeti.GeneralLinear.conjCoordinateIso
          ((Module.finBasis ℚ (HX × (Fin (r - 1) → HZ))).toGL (dec.trans ((Module.finBasis ℚ HT).equiv (Module.finBasis ℚ (HX × (Fin (r - 1) → HZ))) (finCongr (LinearEquiv.finrank_eq dec)).symm)))).op ≪≫
      (eqToIso (TauCeti.GeneralLinear.groupScheme_def ℚ (Module.finrank ℚ (HX × (Fin (r - 1) → HZ))))).symm) ≪≫
      eqToIso (congrArg (TauCeti.GeneralLinear.groupScheme ℚ) (LinearEquiv.finrank_eq dec))) = α
  let inclZj : Fin (r - 1) → (HZ →ₗ[ℚ] (HX × (Fin (r - 1) → HZ))) := fun j =>
    (LinearMap.inr ℚ HX (Fin (r - 1) → HZ)).comp
      (LinearMap.single ℚ (fun _ : Fin (r - 1) => HZ) j)
  let projZj : Fin (r - 1) → ((HX × (Fin (r - 1) → HZ)) →ₗ[ℚ] HZ) := fun j =>
    (LinearMap.proj (R := ℚ) (φ := fun _ : Fin (r - 1) => HZ) j).comp
      (LinearMap.snd ℚ HX (Fin (r - 1) → HZ))
  -- The ambient isomorphism acts on points by conjugation with the matrix of `dec`.
  have gen : ∀ (n m : ℕ) (h : n = m)
      (b1 : Module.Basis (Fin n) ℚ (HX × (Fin (r - 1) → HZ)))
      (b2 : Module.Basis (Fin m) ℚ HT) (A : Type) [CommRing A] [Algebra ℚ A]
      (mE : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (TauCeti.GeneralLinear.groupScheme ℚ n).X),
      (dec.toLinearMap.baseChange A).comp
          ((Algebra.TensorProduct.basis A b1).toGL.symm
            (TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n) (A := A)
              mE)).toLinearMap =
        ((Algebra.TensorProduct.basis A b2).toGL.symm
            (TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := m) (A := A)
              (mE ≫ ((eqToIso (TauCeti.GeneralLinear.groupScheme_def ℚ n) ≪≫
                (AlgebraicGeometry.hopfSpec (CommRingCat.of ℚ)).mapIso
                  (TauCeti.GeneralLinear.conjCoordinateIso
                    (b1.toGL (dec.trans (b2.equiv b1 (finCongr h).symm)))).op ≪≫
                (eqToIso (TauCeti.GeneralLinear.groupScheme_def ℚ n)).symm) ≪≫
                eqToIso (congrArg (TauCeti.GeneralLinear.groupScheme ℚ) h)).hom.hom.hom))).toLinearMap.comp
          (dec.toLinearMap.baseChange A) := by
    intro n m h
    subst h
    intro b1 b2 A _ _ mE
    simp only [finCongr_refl, Equiv.refl_symm, eqToIso_refl, Iso.trans_refl]
    rw [dec_hodge_quotient_conj_points_forward]
    have hM : ∀ {V : Type} [AddCommGroup V] [Module A V] (b : Module.Basis (Fin n) A V)
        (X : Matrix.GeneralLinearGroup (Fin n) A),
        LinearMap.toMatrix b b (b.toGL.symm X).toLinearMap = (X : Matrix (Fin n) (Fin n) A) := by
      intro V _ _ b X
      rw [← Module.Basis.coe_toGL, MulEquiv.apply_symm_apply]
    apply (LinearMap.toMatrix (Algebra.TensorProduct.basis A b1)
      (Algebra.TensorProduct.basis A b2)).injective
    rw [LinearMap.toMatrix_comp _ (Algebra.TensorProduct.basis A b2),
      LinearMap.toMatrix_comp _ (Algebra.TensorProduct.basis A b1), hM, hM,
      LinearMap.toMatrix_baseChange]
    have hP : (LinearMap.toMatrix b1 b2 dec.toLinearMap).map (algebraMap ℚ A) =
        ((Matrix.GeneralLinearGroup.map (algebraMap ℚ A)
          (b1.toGL (dec.trans (b2.equiv b1 (Equiv.refl _))))) :
            Matrix (Fin n) (Fin n) A) := by
      rw [Matrix.GeneralLinearGroup.map, Units.coe_map, Module.Basis.coe_toGL]
      rw [LinearEquiv.coe_trans, LinearMap.toMatrix_comp _ b2, LinearMap.toMatrix_basis_equiv,
        one_mul]
      rfl
    rw [hP, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]
  have hint : ∀ (A : Type) [CommRing A] [Algebra ℚ A]
      (mE : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj (TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ (HX × (Fin (r - 1) → HZ)))))
      (mT : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj (TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ HT))),
      mE ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map α.hom = mT →
      (dec.toLinearMap.baseChange A).comp
          ((Algebra.TensorProduct.basis A (Module.finBasis ℚ (HX × (Fin (r - 1) → HZ)))).toGL.symm
            (TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := (Module.finrank ℚ (HX × (Fin (r - 1) → HZ)))) (A := A)
              mE)).toLinearMap =
        ((Algebra.TensorProduct.basis A (Module.finBasis ℚ HT)).toGL.symm
            (TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := (Module.finrank ℚ HT)) (A := A)
              mT)).toLinearMap.comp (dec.toLinearMap.baseChange A) := by
    intro A _ _ mE mT hm
    subst hm hα
    exact gen (Module.finrank ℚ (HX × (Fin (r - 1) → HZ))) (Module.finrank ℚ HT) (LinearEquiv.finrank_eq dec) (Module.finBasis ℚ (HX × (Fin (r - 1) → HZ))) (Module.finBasis ℚ HT) A mE
  -- `dec` intertwines the complex and the real Hodge circles.
  have hweight := dec_hodge_quotient_equivariance DE DXT (dec.toLinearMap.baseChange ℂ)
    (fun pq => (hdec pq).le)
  have hreal : ∀ z : Circle,
      (dec.toLinearMap.baseChange ℝ).comp (CircleAction.circle_action DE z).toLinearMap =
        (CircleAction.circle_action DXT z).toLinearMap.comp (dec.toLinearMap.baseChange ℝ) := by
    intro z
    apply LinearMap.ext
    intro x
    change (dec.toLinearMap.baseChange ℝ) (CircleAction.circle_action DE z x) =
      CircleAction.circle_action DXT z ((dec.toLinearMap.baseChange ℝ) x)
    apply (CircleAction.rationalRealFormEquiv HT).injective
    apply Subtype.ext
    calc
      (CircleAction.rationalRealFormEquiv HT
          ((dec.toLinearMap.baseChange ℝ) (CircleAction.circle_action DE z x)) : ℂ ⊗[ℚ] HT) =
        (dec.toLinearMap.baseChange ℂ)
          (CircleAction.rationalRealFormEquiv (HX × (Fin (r - 1) → HZ))
            (CircleAction.circle_action DE z x)) :=
          Offline.realFormBaseChangeCommutes dec.toLinearMap _
      _ = (dec.toLinearMap.baseChange ℂ)
          (DE.complexWeightAction z
            (CircleAction.rationalRealFormEquiv (HX × (Fin (r - 1) → HZ)) x)) := by
          rw [CircleAction.circle_action_apply]
      _ = DXT.complexWeightAction z
          ((dec.toLinearMap.baseChange ℂ)
            (CircleAction.rationalRealFormEquiv (HX × (Fin (r - 1) → HZ)) x)) :=
          LinearMap.congr_fun (hweight z) _
      _ = DXT.complexWeightAction z
          (CircleAction.rationalRealFormEquiv HT ((dec.toLinearMap.baseChange ℝ) x)) := by
          rw [Offline.realFormBaseChangeCommutes dec.toLinearMap x]
      _ = CircleAction.rationalRealFormEquiv HT
          (CircleAction.circle_action DXT z ((dec.toLinearMap.baseChange ℝ) x)) := by
          rw [CircleAction.circle_action_apply]
  have hdecR : (dec.toLinearMap.baseChange ℝ).comp (dec.symm.toLinearMap.baseChange ℝ) =
      LinearMap.id := by
    rw [← LinearMap.baseChange_comp]
    simp
  have hcircT : ∀ z : Circle,
      circleActionRealSchemePoint (HX × (Fin (r - 1) → HZ)) (Module.finrank ℚ (HX × (Fin (r - 1) → HZ))) (Module.finBasis ℚ (HX × (Fin (r - 1) → HZ))) DE z ≫
          (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map α.hom =
        circleActionRealSchemePoint HT (Module.finrank ℚ HT) (Module.finBasis ℚ HT) DXT z := by
    intro z
    have h := hint ℝ (circleActionRealSchemePoint (HX × (Fin (r - 1) → HZ)) (Module.finrank ℚ (HX × (Fin (r - 1) → HZ))) (Module.finBasis ℚ (HX × (Fin (r - 1) → HZ))) DE z) _ rfl
    rw [schemePointsMulEquiv_circleActionRealSchemePoint, MulEquiv.symm_apply_apply,
      hreal z] at h
    have h2 := congrArg (fun f => f.comp (dec.symm.toLinearMap.baseChange ℝ)) h
    simp only [LinearMap.comp_assoc, hdecR, LinearMap.comp_id] at h2
    have key : TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := (Module.finrank ℚ HT)) (A := ℝ)
          (circleActionRealSchemePoint (HX × (Fin (r - 1) → HZ)) (Module.finrank ℚ (HX × (Fin (r - 1) → HZ))) (Module.finBasis ℚ (HX × (Fin (r - 1) → HZ))) DE z ≫
            (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map α.hom) =
        TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := (Module.finrank ℚ HT)) (A := ℝ)
          (circleActionRealSchemePoint HT (Module.finrank ℚ HT) (Module.finBasis ℚ HT) DXT z) := by
      rw [schemePointsMulEquiv_circleActionRealSchemePoint, ← MulEquiv.symm_apply_eq]
      exact (LinearEquiv.toLinearMap_injective h2).symm
    open scoped CategoryTheory.MonObj in
    exact (TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := (Module.finrank ℚ HT))
      (A := ℝ)).injective key
  have hcircE : ∀ z : Circle,
      circleActionRealSchemePoint HT (Module.finrank ℚ HT) (Module.finBasis ℚ HT) DXT z ≫
          (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map α.inv =
        circleActionRealSchemePoint (HX × (Fin (r - 1) → HZ)) (Module.finrank ℚ (HX × (Fin (r - 1) → HZ))) (Module.finBasis ℚ (HX × (Fin (r - 1) → HZ))) DE z := by
    intro z
    rw [← hcircT z]
    erw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
  -- Transport of circle containment along `C`.
  have hC : ∀ P : TauCeti.ClosedSubgroupScheme (TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ (HX × (Fin (r - 1) → HZ)))),
      circleImageContained (HX × (Fin (r - 1) → HZ)) (Module.finrank ℚ (HX × (Fin (r - 1) → HZ))) (Module.finBasis ℚ (HX × (Fin (r - 1) → HZ))) DE P ↔
        circleImageContained HT (Module.finrank ℚ HT) (Module.finBasis ℚ HT) DXT (TauCeti.ClosedSubgroupScheme.mapIso α P) := by
    intro P
    obtain ⟨e, he, -⟩ := dec_hodge_quotient_transport α P (TauCeti.ClosedSubgroupScheme.mapIso α P) rfl
    have he' : e.inv ≫ P.1.arrow = (TauCeti.ClosedSubgroupScheme.mapIso α P).1.arrow ≫ α.inv := by
      rw [Iso.eq_comp_inv, Category.assoc, ← he, Iso.inv_hom_id_assoc]
    rw [circleImageContained_iff, circleImageContained_iff]
    constructor
    · intro hE z
      obtain ⟨p, hp⟩ := hE z
      refine ⟨p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e.hom, ?_⟩
      rw [← hcircT z, ← hp]
      calc (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e.hom) ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (TauCeti.ClosedSubgroupScheme.mapIso α P).1.arrow =
            p ≫ ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e.hom ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (TauCeti.ClosedSubgroupScheme.mapIso α P).1.arrow) := Category.assoc _ _ _
        _ = p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (e.hom ≫ (TauCeti.ClosedSubgroupScheme.mapIso α P).1.arrow) := 
          congrArg (fun t => p ≫ t) (Functor.map_comp _ _ _).symm
        _ = p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (P.1.arrow ≫ α.hom) := by rw [he]
        _ = p ≫ ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map P.1.arrow ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map α.hom) := 
          congrArg (fun t => p ≫ t) (Functor.map_comp _ _ _)
        _ = (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map P.1.arrow) ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map α.hom := (Category.assoc _ _ _).symm
    · intro hT z
      obtain ⟨q, hq⟩ := hT z
      refine ⟨q ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e.inv, ?_⟩
      rw [← hcircE z, ← hq]
      calc (q ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e.inv) ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map P.1.arrow =
            q ≫ ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e.inv ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map P.1.arrow) := Category.assoc _ _ _
        _ = q ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (e.inv ≫ P.1.arrow) := 
          congrArg (fun t => q ≫ t) (Functor.map_comp _ _ _).symm
        _ = q ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map ((TauCeti.ClosedSubgroupScheme.mapIso α P).1.arrow ≫ α.inv) := by rw [he']
        _ = q ≫ ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (TauCeti.ClosedSubgroupScheme.mapIso α P).1.arrow ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map α.inv) := 
          congrArg (fun t => q ≫ t) (Functor.map_comp _ _ _)
        _ = (q ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (TauCeti.ClosedSubgroupScheme.mapIso α P).1.arrow) ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map α.inv :=
          (Category.assoc _ _ _).symm
  have hcont : ∀ (H : Type) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
      (D : RationalHodgeStructure H),
      circleImageContained H (Module.finrank ℚ H) (Module.finBasis ℚ H) D (hodgeGroup H D) := by
    intro H _ _ _ D
    rw [circleImageContained_iff]
    intro z
    exact ⟨(hodgeGroupCirclePointLift H D z).1, (hodgeGroupCirclePointLift H D z).2⟩
  have h2b : hodgeGroup HT DXT = TauCeti.ClosedSubgroupScheme.mapIso α (hodgeGroup (HX × (Fin (r - 1) → HZ)) DE) := by
    apply le_antisymm
    · exact minimality_containment HT DXT _ ((hC _).1 (hcont _ DE))
    · rw [← OrderIso.le_symm_apply]
      exact minimality_containment _ DE _
        ((hC _).2 (by rw [OrderIso.apply_symm_apply]; exact hcont HT DXT))
  -- Isomorphisms of group schemes have surjective underlying maps.
  have hsurjComp : ∀ {X Y Z : Grp (Over (Spec (CommRingCat.of ℚ)))} (e : X ≅ Y) (φ : X ⟶ Z),
      AlgebraicGeometry.Surjective φ.hom.hom.left →
        AlgebraicGeometry.Surjective (e.inv ≫ φ).hom.hom.left := by
    intro X Y Z e φ hφ
    have : IsIso e.inv.hom.hom.left :=
      inferInstanceAs (IsIso ((Grp.forget (Over (Spec (CommRingCat.of ℚ))) ⋙
        Over.forget _).map e.inv))
    exact (inferInstance : AlgebraicGeometry.Surjective (e.inv.hom.hom.left ≫ φ.hom.hom.left))
  -- Replacing every twist by zero changes neither the circle nor the Hodge group of `E`.
  let DE0 := prodRationalHodgeStructure DX
    (piRationalHodgeStructure (fun _ : Fin (r - 1) => tateTwist DZ 0))
  have hcircE0 : ∀ z : Circle,
      CircleAction.circle_action DE z = CircleAction.circle_action DE0 z := by
    intro z
    have h1 := circleActionProdPiTwists DX DZ (fun j : Fin (r - 1) => -(((j : ℕ) : ℤ) + 1)) z
    have h2 := circleActionProdPiTwists DX DZ (fun _ : Fin (r - 1) => (0 : ℤ)) z
    dsimp only at h1 h2
    exact h1.trans h2.symm
  have hptE0 : ∀ z : Circle,
      circleActionRealSchemePoint (HX × (Fin (r - 1) → HZ)) (Module.finrank ℚ (HX × (Fin (r - 1) → HZ))) (Module.finBasis ℚ (HX × (Fin (r - 1) → HZ))) DE z =
        circleActionRealSchemePoint (HX × (Fin (r - 1) → HZ)) (Module.finrank ℚ (HX × (Fin (r - 1) → HZ))) (Module.finBasis ℚ (HX × (Fin (r - 1) → HZ))) DE0 z := by
    intro z
    have key : TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := (Module.finrank ℚ (HX × (Fin (r - 1) → HZ)))) (A := ℝ)
          (circleActionRealSchemePoint (HX × (Fin (r - 1) → HZ)) (Module.finrank ℚ (HX × (Fin (r - 1) → HZ))) (Module.finBasis ℚ (HX × (Fin (r - 1) → HZ))) DE z) =
        TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := (Module.finrank ℚ (HX × (Fin (r - 1) → HZ)))) (A := ℝ)
          (circleActionRealSchemePoint (HX × (Fin (r - 1) → HZ)) (Module.finrank ℚ (HX × (Fin (r - 1) → HZ))) (Module.finBasis ℚ (HX × (Fin (r - 1) → HZ))) DE0 z) := by
      rw [schemePointsMulEquiv_circleActionRealSchemePoint,
        schemePointsMulEquiv_circleActionRealSchemePoint, hcircE0]
    open scoped CategoryTheory.MonObj in
    exact (TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := (Module.finrank ℚ (HX × (Fin (r - 1) → HZ))))
      (A := ℝ)).injective key
  have hcontEq : ∀ P : TauCeti.ClosedSubgroupScheme (TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ (HX × (Fin (r - 1) → HZ)))),
      circleImageContained (HX × (Fin (r - 1) → HZ)) (Module.finrank ℚ (HX × (Fin (r - 1) → HZ))) (Module.finBasis ℚ (HX × (Fin (r - 1) → HZ))) DE P ↔
        circleImageContained (HX × (Fin (r - 1) → HZ)) (Module.finrank ℚ (HX × (Fin (r - 1) → HZ))) (Module.finBasis ℚ (HX × (Fin (r - 1) → HZ))) DE0 P := by
    intro P
    rw [circleImageContained_iff, circleImageContained_iff]
    simp only [hptE0]
  have hE0 : hodgeGroup (HX × (Fin (r - 1) → HZ)) DE =
      hodgeGroup (HX × (Fin (r - 1) → HZ)) DE0 :=
    Subtype.ext (le_antisymm
      (minimality_containment _ DE _ ((hcontEq _).2 (hcont _ DE0)))
      (minimality_containment _ DE0 _ ((hcontEq _).1 (hcont _ DE))))
  -- The common center quotient, stated for any subgroup equal to the Hodge group of `DE0`.
  have hZ : ∀ (K : TauCeti.ClosedSubgroupScheme (TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ (HX × (Fin (r - 1) → HZ))))),
      K = hodgeGroup (HX × (Fin (r - 1) → HZ)) DE0 →
      ∀ e : Subobject.underlying.obj K.1 ≅ (Subobject.underlying.obj (hodgeGroup HT DXT).1),
      ∃! φZ : (Subobject.underlying.obj (hodgeGroup HT DXT).1) ⟶ (Subobject.underlying.obj (hodgeGroup HZ DZ).1),
        AlgebraicGeometry.Surjective φZ.hom.hom.left ∧
        ∀ (j : Fin (r - 1)) (A : Type) [CommRing A] [Algebra ℚ A]
            (pT : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℚ)) ⟶
              (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj (Subobject.underlying.obj (hodgeGroup HT DXT).1)),
          let gE :=
            (Algebra.TensorProduct.basis A (Module.finBasis ℚ (HX × (Fin (r - 1) → HZ)))).toGL.symm
              ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := (Module.finrank ℚ (HX × (Fin (r - 1) → HZ)))) (A := A))
                (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e.inv ≫
                  (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (Subobject.arrow K.1)))
          let gZ :=
            (Algebra.TensorProduct.basis A (Module.finBasis ℚ HZ)).toGL.symm
              ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := (Module.finrank ℚ HZ)) (A := A))
                (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map φZ ≫
                  (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
                    (Subobject.arrow (hodgeGroup HZ DZ).1)))
          (LinearMap.range ((inclZj j).baseChange A)).map gE.toLinearMap =
              LinearMap.range ((inclZj j).baseChange A) ∧
            gE.toLinearMap.comp ((inclZj j).baseChange A) =
              ((inclZj j).baseChange A).comp gZ.toLinearMap ∧
            gZ.toLinearMap =
              ((projZj j).baseChange A).comp
                (gE.toLinearMap.comp ((inclZj j).baseChange A)) := by
    intro K hK e
    subst hK
    have htw0 : ∀ pq : ℤ × ℤ, (tateTwist DZ 0).piece pq = DZ.piece pq := by
      intro pq
      rw [(twist_invariance.1 DZ 0).1 pq, add_zero, add_zero]
    have hc0 := dec_hodge_quotient_center DX (fun _ : Fin (r - 1) => tateTwist DZ 0)
    dsimp only at hc0
    have hsplit0 : ∀ j, (projZj j).comp (inclZj j) = LinearMap.id := fun j => (hc0 j).1
    have hinj0 : ∀ j, Function.Injective (inclZj j) := fun j => (hc0 j).2.1
    have hsurj0 : ∀ j, Function.Surjective (projZj j) := fun j => (hc0 j).2.2.1
    have hincl0 : ∀ j (pq : ℤ × ℤ),
        (DZ.piece pq).map ((inclZj j).baseChange ℂ) ≤ DE0.piece pq := by
      intro j pq
      rw [← htw0]
      exact (hc0 j).2.2.2.1 pq
    have hproj0 : ∀ j (pq : ℤ × ℤ),
        (DE0.piece pq).map ((projZj j).baseChange ℂ) ≤ DZ.piece pq := by
      intro j pq
      rw [← htw0]
      exact (hc0 j).2.2.2.2 pq
    have hpp0 : ∀ a b : Fin (r - 1), a ≠ b → (projZj a).comp (inclZj b) = 0 := by
      intro a b hab
      apply LinearMap.ext
      intro z
      simp [projZj, inclZj, hab]
    -- Each center summand is stable, with compression as its action.
    have hstab : ∀ (j : Fin (r - 1)) (A : Type) [CommRing A] [Algebra ℚ A]
        (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
            (Subobject.underlying.obj (hodgeGroup (HX × (Fin (r - 1) → HZ)) DE0).1)),
        let g := ((Algebra.TensorProduct.basis A (Module.finBasis ℚ (HX × (Fin (r - 1) → HZ)))).toGL.symm
          ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := (Module.finrank ℚ (HX × (Fin (r - 1) → HZ)))) (A := A))
            (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
              (Subobject.arrow (hodgeGroup (HX × (Fin (r - 1) → HZ)) DE0).1)))).toLinearMap
        (LinearMap.range ((inclZj j).baseChange A)).map g =
            LinearMap.range ((inclZj j).baseChange A) ∧
          g.comp ((inclZj j).baseChange A) = ((inclZj j).baseChange A).comp
            (((projZj j).baseChange A).comp (g.comp ((inclZj j).baseChange A))) := by
      intro j A _ _ p
      obtain ⟨φ, ⟨-, hφ, -⟩, -⟩ := sub_hodge_group_surjection_summand HZ
        (HX × (Fin (r - 1) → HZ)) DZ DE0 (inclZj j) (projZj j) (hsplit0 j) (hinj0 j)
        (hsurj0 j) (hincl0 j) (hproj0 j)
      obtain ⟨h1, h2, h3⟩ := hφ A p
      exact ⟨h1, h2.trans (congrArg (fun t => ((inclZj j).baseChange A).comp t) h3)⟩
    -- Two equal-twist summands: equal compressions (diagonal argument).
    have halg : ∀ (A : Type) [CommRing A] [Algebra ℚ A]
        (g : (A ⊗[ℚ] (HX × (Fin (r - 1) → HZ))) →ₗ[A] (A ⊗[ℚ] (HX × (Fin (r - 1) → HZ))))
        (g1 : (A ⊗[ℚ] HZ) →ₗ[A] (A ⊗[ℚ] HZ)) (j k : Fin (r - 1)), j ≠ k →
        g.comp ((inclZj j).baseChange A) = ((inclZj j).baseChange A).comp
          (((projZj j).baseChange A).comp (g.comp ((inclZj j).baseChange A))) →
        g.comp ((inclZj k).baseChange A) = ((inclZj k).baseChange A).comp
          (((projZj k).baseChange A).comp (g.comp ((inclZj k).baseChange A))) →
        g.comp ((inclZj j + inclZj k).baseChange A) =
          ((inclZj j + inclZj k).baseChange A).comp g1 →
        ((projZj j).baseChange A).comp (g.comp ((inclZj j).baseChange A)) =
          ((projZj k).baseChange A).comp (g.comp ((inclZj k).baseChange A)) := by
      intro A _ _ g g1 j k hjk hj hk hs
      have hid : ∀ a, ((projZj a).baseChange A).comp ((inclZj a).baseChange A) =
          LinearMap.id := by
        intro a
        rw [← LinearMap.baseChange_comp, hsplit0, LinearMap.baseChange_id]
      have hzero : ∀ a b, a ≠ b →
          ((projZj a).baseChange A).comp ((inclZj b).baseChange A) = 0 := by
        intro a b hab
        rw [← LinearMap.baseChange_comp, hpp0 a b hab, LinearMap.baseChange_zero]
      rw [LinearMap.baseChange_add, LinearMap.comp_add, LinearMap.add_comp, hj, hk] at hs
      set cj := ((projZj j).baseChange A).comp (g.comp ((inclZj j).baseChange A)) with hcj
      set ck := ((projZj k).baseChange A).comp (g.comp ((inclZj k).baseChange A)) with hck
      have e1 := congrArg (fun t => ((projZj j).baseChange A).comp t) hs
      have e2 := congrArg (fun t => ((projZj k).baseChange A).comp t) hs
      simp only [LinearMap.comp_add, ← LinearMap.comp_assoc, hid, hzero j k hjk,
        hzero k j (Ne.symm hjk), LinearMap.id_comp, LinearMap.zero_comp, add_zero,
        zero_add] at e1 e2
      exact e1.trans e2.symm
    have hcomp : ∀ (A : Type) [CommRing A] [Algebra ℚ A]
        (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
            (Subobject.underlying.obj (hodgeGroup (HX × (Fin (r - 1) → HZ)) DE0).1))
        (j k : Fin (r - 1)),
        let g := ((Algebra.TensorProduct.basis A (Module.finBasis ℚ (HX × (Fin (r - 1) → HZ)))).toGL.symm
          ((TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := (Module.finrank ℚ (HX × (Fin (r - 1) → HZ)))) (A := A))
            (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
              (Subobject.arrow (hodgeGroup (HX × (Fin (r - 1) → HZ)) DE0).1)))).toLinearMap
        ((projZj j).baseChange A).comp (g.comp ((inclZj j).baseChange A)) =
          ((projZj k).baseChange A).comp (g.comp ((inclZj k).baseChange A)) := by
      intro A _ _ p j k g
      by_cases hjk : j = k
      · subst hjk
        rfl
      · have hsplitS : (projZj j).comp (inclZj j + inclZj k) = LinearMap.id := by
          rw [LinearMap.comp_add, hsplit0, hpp0 j k hjk, add_zero]
        have hinjS : Function.Injective (inclZj j + inclZj k) :=
          Function.LeftInverse.injective (g := projZj j) (fun x => LinearMap.congr_fun hsplitS x)
        have hinclS : ∀ pq : ℤ × ℤ,
            (DZ.piece pq).map ((inclZj j + inclZj k).baseChange ℂ) ≤ DE0.piece pq := by
          rintro pq _ ⟨x, hx, rfl⟩
          rw [LinearMap.baseChange_add, LinearMap.add_apply]
          exact add_mem (hincl0 j pq ⟨x, hx, rfl⟩) (hincl0 k pq ⟨x, hx, rfl⟩)
        obtain ⟨φs, ⟨-, hφs, -⟩, -⟩ := sub_hodge_group_surjection_summand HZ
          (HX × (Fin (r - 1) → HZ)) DZ DE0 (inclZj j + inclZj k) (projZj j) hsplitS hinjS
          (hsurj0 j) hinclS (hproj0 j)
        obtain ⟨-, hS, -⟩ := hφs A p
        exact halg A g _ j k hjk (hstab j A p).2 (hstab k A p).2 hS
    have hj0 : 0 < r - 1 := by omega
    let j0 : Fin (r - 1) := ⟨0, hj0⟩
    obtain ⟨φ0, ⟨hφ0surj, hφ0pt, -⟩, -⟩ := sub_hodge_group_surjection_summand HZ
      (HX × (Fin (r - 1) → HZ)) DZ DE0 (inclZj j0) (projZj j0) (hsplit0 j0) (hinj0 j0)
      (hsurj0 j0) (hincl0 j0) (hproj0 j0)
    refine ⟨e.inv ≫ φ0, ⟨hsurjComp e φ0 hφ0surj, ?_⟩, ?_⟩
    · intro j A _ _ pT
      have h0 := hφ0pt A (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e.inv)
      have hst := hstab j A (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e.inv)
      have hcp := hcomp A (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e.inv) j0 j
      simp only [Category.assoc, Functor.map_comp] at h0 hst hcp ⊢
      obtain ⟨-, -, h0c⟩ := h0
      exact ⟨hst.1, hst.2.trans (congrArg (fun t => ((inclZj j).baseChange A).comp t)
        (hcp.symm.trans h0c.symm)), h0c.trans hcp⟩
    · rintro φ' ⟨-, hφ'⟩
      have key : e.hom ≫ φ' = φ0 :=
        sub_hodge_group_incl_restriction_unique HZ (HX × (Fin (r - 1) → HZ)) DZ DE0
          (inclZj j0) (hinj0 j0) (hincl0 j0) (e.hom ≫ φ') (fun A _ _ p => by
            have h := hφ' j0 A (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e.hom)
            have m1 : (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e.hom) ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e.inv ≫
                (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (Subobject.arrow (hodgeGroup (HX × (Fin (r - 1) → HZ)) DE0).1) =
                p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (Subobject.arrow (hodgeGroup (HX × (Fin (r - 1) → HZ)) DE0).1) :=
              (Category.assoc _ _ _).trans
                (congrArg (fun t => p ≫ t) (Iso.hom_inv_id_assoc ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).mapIso e) _))
            have m2 : (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map e.hom) ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map φ' ≫
                (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (Subobject.arrow (hodgeGroup HZ DZ).1) =
                p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (e.hom ≫ φ') ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (Subobject.arrow (hodgeGroup HZ DZ).1) :=
              (Category.assoc _ _ _).trans
                (congrArg (fun t => p ≫ t) (Functor.map_comp_assoc _ _ _ _).symm)
            erw [m1, m2] at h
            exact ⟨h.1, h.2.1⟩)
          φ0 (fun A _ _ p => by
            have h := hφ0pt A p
            exact ⟨h.1, h.2.1⟩)
      rw [← key, Iso.inv_hom_id_assoc]
  refine ⟨hweight, ⟨hC, h2b⟩, dec_hodge_quotient_transport α _ _ h2b, ?_, ?_⟩
  · intro eG heG
    have heG' : eG.inv ≫ (hodgeGroup (HX × (Fin (r - 1) → HZ)) DE).1.arrow =
        (hodgeGroup HT DXT).1.arrow ≫ α.inv := by
      rw [Iso.eq_comp_inv, Category.assoc, ← heG, Iso.inv_hom_id_assoc]
    obtain ⟨φ, ⟨hφsurj, hφpt, -⟩, -⟩ := sub_hodge_group_surjection_summand HX
      (HX × (Fin (r - 1) → HZ)) DX DE inclX projX hXsplit hXinj hXsurj hXincl hXproj
    refine ⟨heG', ?_, ?_, ⟨eG.inv ≫ φ, ⟨hsurjComp eG φ hφsurj, ?_⟩, ?_⟩,
      fun j => dec_hodge_quotient_center DX
        (fun j : Fin (r - 1) => tateTwist DZ (-(((j : ℕ) : ℤ) + 1))) j, hZ _ hE0 eG⟩
    · intro A _ _ pE
      apply hint
      calc (pE ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (hodgeGroup (HX × (Fin (r - 1) → HZ)) DE).1.arrow) ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map α.hom
          = pE ≫ ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (hodgeGroup (HX × (Fin (r - 1) → HZ)) DE).1.arrow ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map α.hom) := Category.assoc _ _ _
        _ = pE ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map ((hodgeGroup (HX × (Fin (r - 1) → HZ)) DE).1.arrow ≫ α.hom) :=
          congrArg (fun t => pE ≫ t) (Functor.map_comp _ _ _).symm
        _ = pE ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (eG.hom ≫ (hodgeGroup HT DXT).1.arrow) :=
          congrArg (fun t => pE ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map t) heG.symm
        _ = pE ≫ ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.hom ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (hodgeGroup HT DXT).1.arrow) :=
          congrArg (fun t => pE ≫ t) (Functor.map_comp _ _ _)
        _ = (pE ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.hom) ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (hodgeGroup HT DXT).1.arrow :=
          (Category.assoc _ _ _).symm
    · intro A _ _ pT
      apply hint
      calc ((pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.inv) ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (hodgeGroup (HX × (Fin (r - 1) → HZ)) DE).1.arrow) ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map α.hom
          = (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.inv) ≫ ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (hodgeGroup (HX × (Fin (r - 1) → HZ)) DE).1.arrow ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map α.hom) :=
            Category.assoc _ _ _
        _ = (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.inv) ≫ ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.hom ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (hodgeGroup HT DXT).1.arrow) :=
          congrArg (fun t => (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.inv) ≫ t)
            (((Functor.map_comp _ _ _).symm.trans
              (congrArg (fun t => (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map t) heG.symm)).trans (Functor.map_comp _ _ _))
        _ = pT ≫ ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.inv ≫ ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.hom ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (hodgeGroup HT DXT).1.arrow)) :=
          Category.assoc _ _ _
        _ = pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (hodgeGroup HT DXT).1.arrow :=
          congrArg (fun t => pT ≫ t) (Iso.inv_hom_id_assoc ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).mapIso eG) _)
    · intro A _ _ pT
      have h := hφpt A (pT ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.inv)
      simp only [Category.assoc, Functor.map_comp] at h ⊢
      exact h
    · rintro φ' ⟨-, hφ'⟩
      have key : eG.hom ≫ φ' = φ :=
        sub_hodge_group_incl_restriction_unique HX (HX × (Fin (r - 1) → HZ)) DX DE inclX
          hXinj hXincl (eG.hom ≫ φ') (fun A _ _ p => by
            have h := hφ' A (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.hom)
            have m1 : (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.hom) ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.inv ≫
                (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (Subobject.arrow (hodgeGroup (HX × (Fin (r - 1) → HZ)) DE).1) =
                p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (Subobject.arrow (hodgeGroup (HX × (Fin (r - 1) → HZ)) DE).1) :=
              (Category.assoc _ _ _).trans
                (congrArg (fun t => p ≫ t) (Iso.hom_inv_id_assoc ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).mapIso eG) _))
            have m2 : (p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map eG.hom) ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map φ' ≫
                (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (Subobject.arrow (hodgeGroup HX DX).1) =
                p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (eG.hom ≫ φ') ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (Subobject.arrow (hodgeGroup HX DX).1) :=
              (Category.assoc _ _ _).trans
                (congrArg (fun t => p ≫ t) (Functor.map_comp_assoc _ _ _ _).symm)
            erw [m1, m2] at h
            exact ⟨h.1, h.2.1⟩)
          φ (fun A _ _ p => by
            have h := hφpt A p
            exact ⟨h.1, h.2.1⟩)
      rw [← key, Iso.inv_hom_id_assoc]
  · intro j
    exact ⟨(twist_invariance.1 DZ _).2.2, (twist_invariance.1 DZ _).2.1⟩

end HodgeAtoms

end

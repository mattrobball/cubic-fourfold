module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCup_gradedMonoid_mk_smul_one
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.cup_power
public import Mathlib.CategoryTheory.Monoidal.Ring
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.Topology.ComplexProjectiveSpace.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "H[" F "," k "]" =>
  (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k

/-- In each degree, restrict to the special fixed component and then substitute
`c₁(O(D))` for the weight-one parameter in its finite Borel Künneth expansion. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde"]
def kirwanMapXTilde {X : Over S} {I : X.left.IdealSheafData}
    {g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩}
    (h : DegenerationHyperplaneClasses g) (k : ℕ) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k ⟶
      H[ComplexPoint Bl[X,I],k] := by
  classical
  let Xt := Bl[X,I]
  let W := W[X,I]
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W
  letI : MulAction ℂˣ (ComplexPoint Xt) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint Xt) := ⟨continuous_snd⟩
  let incl : Xt ⟶ (X ⨿ Xt) ⨿ Over.mk (I.subschemeι ≫ X.hom) := coprod.inr ≫ coprod.inl
  let components := coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent
  haveI : IsClosedImmersion components.left := g.fixed_closed
  haveI : Mono components := Over.mono_of_mono_left components
  have hincl : incl ≫ components = g.special := by
    simp [incl, components, coprod.inl_desc, coprod.inr_desc]
  have hfixed := (g.fixed_universal Xt g.special).mpr
    ⟨incl, hincl, fun f hf => (cancel_mono components).mp (hf.trans hincl.symm)⟩
  have hequiv (t : ℂˣ) (x : ComplexPoint Xt) :
      Point.continuousMap g.special (t • x) = t • Point.continuousMap g.special x := by
    change Point.map g.special x = t • Point.map g.special x
    change x ≫ g.special =
      lift (ClosedPointAction.pointsEquiv.symm t) (x ≫ g.special) ≫ g.action.smul
    change (Grp.X T ◁ g.special) ≫ ModObj.smul (M := Grp.X T) (X := W) =
      snd (Grp.X T) Xt ≫ g.special at hfixed
    simpa only [Category.assoc, lift_whiskerLeft_assoc, lift_snd_assoc] using
      (congrArg (fun f => lift (ClosedPointAction.pointsEquiv.symm t) x ≫ f)
        hfixed).symm
  letI := h.ordinaryAmbientSmooth
  letI := h.ordinaryAmbientHausdorff
  letI := h.ordinaryAmbientSecondCountable
  let D : H[ComplexPoint Xt,2] :=
    complexIntegralClass (TopCat.of (ComplexPoint Xt)) 2
      (algebraicLineBundleFirstChernClass Xt h.ordinaryAmbientDimension
        g.ordinaryCartier.toInvertibleSheaf.dual)
  let power := (singularCohomologyCupPower (TopCat.of (ComplexPoint Xt)) D).val
  -- The Künneth theorem specifies the equivalence on every direct-sum generator.
  let K :=
    (kunnethMapBijective (ComplexPoint Xt) (fun _ _ => rfl) ℂ (RingEquiv.refl ℂ)).choose k k
  let eval := DirectSum.toModule ℂ {j : ℕ // j ≤ k ∧ 2 * j ≤ k} H[ComplexPoint Xt,k]
    (fun j => ((TopCat.of (ComplexPoint Xt)).singularCup ℂ
      (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom (k - 2 * j.1) (2 * j.1) k
      (by have hj := j.2.2; omega)).flip (power j.1))
  exact borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hequiv k ≫
    ModuleCat.ofHom (eval.comp K.symm.toLinearMap)

/-- Specializing the finite Borel Künneth inverse on `X̃` at the exceptional divisor class
sends a projection pullback back to the original ordinary class. -/
theorem kirwanMapXTilde_spec_projection {X : Over S} {I : X.left.IdealSheafData}
    {g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩}
    (h : DegenerationHyperplaneClasses g) (k : ℕ) (D : H[ComplexPoint Bl[X,I],2])
    (y : H[ComplexPoint Bl[X,I],k]) :
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) := ⟨continuous_snd⟩
    ((DirectSum.toModule ℂ {j : ℕ // j ≤ k ∧ 2 * j ≤ k} H[ComplexPoint Bl[X,I],k]
        (fun j => ((TopCat.of (ComplexPoint Bl[X,I])).singularCup ℂ
          (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom (k - 2 * j.1) (2 * j.1) k
          (by have hj := j.2.2; omega)).flip
          ((singularCohomologyCupPower (TopCat.of (ComplexPoint Bl[X,I])) D).val j.1))).comp
      ((kunnethMapBijective (ComplexPoint Bl[X,I]) (fun _ _ => rfl) ℂ
        (RingEquiv.refl ℂ)).choose k k).symm.toLinearMap)
      ((TopCat.singularCohomologyMap
        (finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) k) k).hom y) = y := by
  classical
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) := ⟨continuous_snd⟩
  let fam : {j : ℕ // j ≤ k ∧ 2 * j ≤ k} → Type :=
    fun j => H[ComplexPoint Bl[X,I], k - 2 * j.1]
  let Kk := (kunnethMapBijective (ComplexPoint Bl[X,I]) (fun _ _ => rfl) ℂ
    (RingEquiv.refl ℂ)).choose k k
  let evalk := DirectSum.toModule ℂ {j : ℕ // j ≤ k ∧ 2 * j ≤ k} H[ComplexPoint Bl[X,I],k]
    (fun j => ((TopCat.of (ComplexPoint Bl[X,I])).singularCup ℂ
      (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom (k - 2 * j.1) (2 * j.1) k
      (by have hj := j.2.2; omega)).flip
      ((singularCohomologyCupPower (TopCat.of (ComplexPoint Bl[X,I])) D).val j.1))
  let espec := evalk.comp Kk.symm.toLinearMap
  have hcup_unit : ∀ (B : TopCat) (a : B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) k),
      B.singularCup ℂ (λ_ _).inv (λ_ _).hom k 0 k (by omega) a
        ((B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
          (B.constSingularCocycle ℂ (𝟙 _))) = a := by
    intro B a
    have h := singularCup_gradedMonoid_mk_smul_one B ℂ (1 : ℂ) a
    simp only [one_smul] at h
    injection h with h1 h2
  have hfin : espec ((TopCat.singularCohomologyMap
        (finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) k) k).hom y) = y := by
    have hgen := (kunnethMapBijective (ComplexPoint Bl[X,I]) (fun _ _ => rfl) ℂ
      (RingEquiv.refl ℂ)).choose_spec.choose_spec.2.1 k k ⟨0, by omega, by omega⟩ y
    have hK : Kk (DirectSum.of fam ⟨0, by omega, by omega⟩ y) =
        (TopCat.singularCohomologyMap
          (finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) k) k).hom y :=
      hgen.trans (hcup_unit _ _)
    have hsymm : Kk.symm ((TopCat.singularCohomologyMap
          (finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) k) k).hom y) =
        DirectSum.of fam ⟨0, by omega, by omega⟩ y := by
      rw [LinearEquiv.symm_apply_eq]
      exact hK.symm
    show evalk (Kk.symm ((TopCat.singularCohomologyMap
        (finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) k) k).hom y)) = y
    rw [hsymm]
    show (DirectSum.toModule ℂ {j : ℕ // j ≤ k ∧ 2 * j ≤ k} H[ComplexPoint Bl[X,I],k]
        (fun j => ((TopCat.of (ComplexPoint Bl[X,I])).singularCup ℂ
          (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom (k - 2 * j.1) (2 * j.1) k
          (by have hj := j.2.2; omega)).flip
          ((singularCohomologyCupPower (TopCat.of (ComplexPoint Bl[X,I])) D).val j.1)))
      ((DirectSum.lof ℂ {j : ℕ // j ≤ k ∧ 2 * j ≤ k}
        (fun j : {j : ℕ // j ≤ k ∧ 2 * j ≤ k} =>
          (TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
            (𝟙_ (ModuleCat ℂ)) ℂ (𝟙_ (ModuleCat ℂ)) (k - 2 * j.1))
        ⟨0, by omega, by omega⟩) y) = y
    rw [DirectSum.toModule_lof]
    show ((TopCat.of (ComplexPoint Bl[X,I])).singularCup ℂ
        (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom (k - 2 * 0) (2 * 0) k
        (by omega) y
        ((singularCohomologyCupPower (TopCat.of (ComplexPoint Bl[X,I])) D).val 0)) = y
    rw [(singularCohomologyCupPower (TopCat.of (ComplexPoint Bl[X,I])) D).2.1]
    exact hcup_unit _ _
  exact hfin

/-- The Kirwan map on `X̃` sends a Borel pullback of an ordinary class along an equivariant
map `ψ` from `W` to a trivial-action space `Y` to the ordinary pullback along `ψ` composed
with the strict-transform inclusion. -/
theorem kirwanMapXTilde_pullback {X : Over S} {I : X.left.IdealSheafData}
    {g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩}
    (h : DegenerationHyperplaneClasses g) (k : ℕ)
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (htriv : ∀ (t : ℂˣ) (y : Y), t • y = y)
    (ψ : C(ComplexPoint W[X,I], Y)) (a : H[Y,k]) :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    ∀ (hψ : ∀ (t : ℂˣ) (w : ComplexPoint W[X,I]), ψ (t • w) = t • ψ w),
      (kirwanMapXTilde h k).hom
        ((TopCat.singularCohomologyMap
          (borelApproximationMap ψ hψ k ≫ finiteModelProjection Y htriv k) k).hom a) =
      (TopCat.singularCohomologyMap
        (TopCat.ofHom (ψ.comp (Point.continuousMap g.special))) k).hom a := by
  classical
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) := ⟨continuous_snd⟩
  intro hψ
  have hequiv (t : ℂˣ) (x : ComplexPoint Bl[X,I]) :
      Point.continuousMap g.special (t • x) = t • Point.continuousMap g.special x := by
    let incl : Bl[X,I] ⟶ (X ⨿ Bl[X,I]) ⨿ Over.mk (I.subschemeι ≫ X.hom) :=
      coprod.inr ≫ coprod.inl
    let components := coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent
    haveI : IsClosedImmersion components.left := g.fixed_closed
    haveI : Mono components := Over.mono_of_mono_left components
    have hincl : incl ≫ components = g.special := by
      simp [incl, components, coprod.inl_desc, coprod.inr_desc]
    have hfixed := (g.fixed_universal Bl[X,I] g.special).mpr
      ⟨incl, hincl, fun f hf => (cancel_mono components).mp (hf.trans hincl.symm)⟩
    change Point.map g.special x = t • Point.map g.special x
    change x ≫ g.special =
      lift (ClosedPointAction.pointsEquiv.symm t) (x ≫ g.special) ≫ g.action.smul
    change (Grp.X T ◁ g.special) ≫ ModObj.smul (M := Grp.X T) (X := W[X,I]) =
      snd (Grp.X T) Bl[X,I] ≫ g.special at hfixed
    simpa only [Category.assoc, lift_whiskerLeft_assoc, lift_snd_assoc] using
      (congrArg (fun f => lift (ClosedPointAction.pointsEquiv.symm t) x ≫ f)
        hfixed).symm
  letI := h.ordinaryAmbientSmooth
  letI := h.ordinaryAmbientHausdorff
  letI := h.ordinaryAmbientSecondCountable
  let D : H[ComplexPoint Bl[X,I],2] :=
    complexIntegralClass (TopCat.of (ComplexPoint Bl[X,I])) 2
      (algebraicLineBundleFirstChernClass Bl[X,I] h.ordinaryAmbientDimension
        g.ordinaryCartier.toInvertibleSheaf.dual)
  let Kk := (kunnethMapBijective (ComplexPoint Bl[X,I]) (fun _ _ => rfl) ℂ
    (RingEquiv.refl ℂ)).choose k k
  let evalk := DirectSum.toModule ℂ {j : ℕ // j ≤ k ∧ 2 * j ≤ k} H[ComplexPoint Bl[X,I],k]
    (fun j => ((TopCat.of (ComplexPoint Bl[X,I])).singularCup ℂ
      (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom (k - 2 * j.1) (2 * j.1) k
      (by have hj := j.2.2; omega)).flip
      ((singularCohomologyCupPower (TopCat.of (ComplexPoint Bl[X,I])) D).val j.1))
  let espec := evalk.comp Kk.symm.toLinearMap
  have hkirw : kirwanMapXTilde h k =
      borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hequiv k ≫
        ModuleCat.ofHom espec := rfl
  have hrestrict : ∀ x : ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k),
      (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special) hequiv k).hom x =
        (TopCat.singularCohomologyMap
          (borelApproximationMap (Point.continuousMap g.special) hequiv k) k).hom x :=
    fun x => rfl
  have hprojY : ∀ (e : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))) (z : Y),
      finiteModelProjection Y htriv k (TauCeti.BalancedProduct.mk ℂˣ e z) = z :=
    fun e z => TauCeti.MulAction.orbitRelQuotientLift_mk (e, z)
  have hprojXt : ∀ (e : ↥(Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ)))
      (z : ComplexPoint Bl[X,I]),
      finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) k
        (TauCeti.BalancedProduct.mk ℂˣ e z) = z :=
    fun e z => TauCeti.MulAction.orbitRelQuotientLift_mk (e, z)
  have hspace : borelApproximationMap (Point.continuousMap g.special) hequiv k ≫
        (borelApproximationMap ψ hψ k ≫ finiteModelProjection Y htriv k) =
      finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) k ≫
        TopCat.ofHom (ψ.comp (Point.continuousMap g.special)) := by
    ext x
    refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
    show finiteModelProjection Y htriv k (borelApproximationMap ψ hψ k
        (borelApproximationMap (Point.continuousMap g.special) hequiv k
          (TauCeti.BalancedProduct.mk ℂˣ e y))) = _
    rw [borelApproximationMap_mk, borelApproximationMap_mk]
    change finiteModelProjection Y htriv k
        (TauCeti.BalancedProduct.mk ℂˣ e (ψ (Point.continuousMap g.special y))) =
      (ψ.comp (Point.continuousMap g.special))
        (finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) k
          (TauCeti.BalancedProduct.mk ℂˣ e y))
    simp only [hprojY, hprojXt, ContinuousMap.comp_apply]
  have hcomp :
      ∀ {A B C : TopCat} (f : A ⟶ B) (g : B ⟶ C) (a : ↥(C.singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)),
        (TopCat.singularCohomologyMap (f ≫ g) k).hom a =
          (TopCat.singularCohomologyMap f k).hom ((TopCat.singularCohomologyMap g k).hom a) := by
    intro A B C f g a
    rw [TopCat.singularCohomologyMap_comp]
    rfl
  calc (kirwanMapXTilde h k).hom
        ((TopCat.singularCohomologyMap
          (borelApproximationMap ψ hψ k ≫ finiteModelProjection Y htriv k) k).hom a)
      = espec ((borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.special)
            hequiv k).hom
          ((TopCat.singularCohomologyMap
            (borelApproximationMap ψ hψ k ≫ finiteModelProjection Y htriv k) k).hom a)) := by
        rw [hkirw]
        rfl
    _ = espec ((TopCat.singularCohomologyMap
          (borelApproximationMap (Point.continuousMap g.special) hequiv k) k).hom
          ((TopCat.singularCohomologyMap
            (borelApproximationMap ψ hψ k ≫ finiteModelProjection Y htriv k) k).hom a)) := by
        congr 1
    _ = espec ((TopCat.singularCohomologyMap
          (finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) k) k).hom
          ((TopCat.singularCohomologyMap
            (TopCat.ofHom (ψ.comp (Point.continuousMap g.special))) k).hom a)) := by
        rw [← hcomp, hspace, hcomp]
    _ = (TopCat.singularCohomologyMap
          (TopCat.ofHom (ψ.comp (Point.continuousMap g.special))) k).hom a :=
        kirwanMapXTilde_spec_projection h k D _

end HodgeAtoms

end

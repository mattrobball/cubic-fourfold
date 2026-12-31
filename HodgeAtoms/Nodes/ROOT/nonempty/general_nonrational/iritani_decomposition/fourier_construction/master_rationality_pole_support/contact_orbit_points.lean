module
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_cycle_comparison

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts
public import HodgeAtoms.Nodes.«def».iritani.ulift_torus_action
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.lifted_torus_action
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_coordinate_smul

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory

namespace HodgeAtoms

attribute [local instance high] Pi.mulAction SubMulAction.mulAction
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- A unit lifts to a torus point relating the two representatives over the same orbit. -/
theorem contact_orbit_points
    (X : Over S) (act : ModObj (T₀).X X)
    (f : T ⟶ T₀) (hf : f = TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
    (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ)) ≫
  TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
    (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
      (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)) :
    letI := act
    letI : ModObj (T).X X := Mod.scalarRestriction f.hom.hom X
    letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint X) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint X) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ∀ (s : ℕ) (v d : ℤ) (hc : d - v < ((s + 1 : ℕ) : ℤ)),
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
    let B := a.pair.quotient
    let U := a.pair.torsorObject.E
    letI := a.pair.action
    ∀ (Y : Over B.left)
      (coordinates : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (labels : ULift.{0} (Fin a.pair.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
      (cover : U ⊗ X ⟶ (Over.map B.hom).obj Y),
      (∀ u : ComplexPoint U, ∀ j : Fin (s + 1),
        (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((u ≫ a.pair.openTorsor.eps).left.appTop (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩))))) →
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := U))
        (((show T ⟶ T from 𝟙 T).hom.hom ▷ X) ≫ ModObj.smul (M := (T).X) (X := X))
        a.pair.torsorObject.π Y cover →
      ∀ (t : ℂˣ) (u : ComplexPoint U) (x : ComplexPoint X),
        let r := lift u x
        let r' := lift (coordinates.symm (t • coordinates u)) (t • x)
        let g := toUnit (Over.mk (𝟙 S)) ≫ ClosedPointAction.pointsEquiv.symm t
        ∃ h : Over.mk (𝟙 S) ⟶ (T).X, h ≫ f.hom.hom = g ∧
          h • (r ≫ fst U X) = r' ≫ fst U X ∧ r'.left ≫ cover.left = r.left ≫ cover.left := by
  subst f
  intro s v d hc a B U Y coordinates labels cover hcoord halg t u x r r' g
  let _ := act
  let _ := a.pair.action
  let h := ClosedPointAction.pointsEquiv.symm t ≫ uliftFinOneTorusIso.inv.hom.hom
  have ht := closedPointAction_ulift_coordinate t
  change TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
    (sigma := ULift (Fin 1)) (ClosedPointAction.baseIso.hom ≫ h) ⟨0⟩ = t at ht
  have hu := contact_coordinate_smul v d s hc coordinates labels hcoord h u
  rw [ht] at hu
  have hu' := coordinates.injective (hu.trans (coordinates.apply_symm_apply _).symm)
  have hx := liftedTorusAction_coordinates act h x
  rw [ht] at hx
  refine ⟨h, ?_, ?_, ?_⟩
  · have hid : toUnit (Over.mk (𝟙 S)) = 𝟙 (𝟙_ (Over S)) := Subsingleton.elim _ _
    dsimp only [g]
    rw [hid]
    refine Eq.trans ?_ (Category.id_comp (ClosedPointAction.pointsEquiv.symm t)).symm
    let character := TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
      (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
    let psi := (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
      (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)
    let cocharacter := TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1) psi
    let q : 𝟙_ (Over S) ⟶ (T₀).X := h ≫ character.hom.hom ≫ cocharacter.hom.hom
    have hval : TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := Fin 1)
        (ClosedPointAction.baseIso.hom ≫ q) 0 =
        TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ h) ⟨0⟩ := by
      change TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := Fin 1)
        ((ClosedPointAction.baseIso.hom ≫ h ≫ character.hom.hom) ≫ cocharacter.hom.hom) 0 = _
      dsimp only [character, cocharacter]
      rw [TauCeti.SplitTorus.schemePointsMulEquiv_cocharacterGroupSchemeMap]
      rw [← Category.assoc (ClosedPointAction.baseIso.hom) h,
        TauCeti.SplitTorus.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap]
      simp [psi, TauCeti.SplitTorus.cocharEquiv_apply]
    have hq : ClosedPointAction.pointsEquiv.symm
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ h) ⟨0⟩) = q := by
      apply (cancel_epi (ClosedPointAction.baseIso (R := ℂ)).hom).mp
      apply (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := Fin 1)).injective
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp only [ClosedPointAction.schemePointsMulEquiv_baseIso_pointsEquiv_symm]
      exact hval.symm
    rw [ht] at hq
    exact hq.symm
  · simp only [r, r', lift_fst]
    exact hu'
  · have he := congrArg (lift h r ≫ ·) ((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp halg).2
    have hid : (show T ⟶ T from 𝟙 T).hom.hom = 𝟙 (T).X := rfl
    simp only [← Category.assoc, comp_lift, lift_whiskerLeft, lift_snd,
      hid, id_whiskerRight, Category.id_comp] at he
    have hr : r' ≫ cover = r ≫ cover := by
      refine Eq.trans ?_ he
      dsimp only [r, r']
      simp only [lift_fst, lift_snd]
      rw [← hu']
      exact congrArg (fun y => lift _ y ≫ cover) hx
    exact congrArg Over.Hom.left hr

end HodgeAtoms

module

public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.lifted_torus_action
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.complex_point_lift

public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

theorem bigJFixed_const_lift (b : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b})
    (t : 𝟙_ (Over S) ⟶ (T₀).X) :
    ∃ s : 𝟙_ (Over S) ⟶ (T).X,
      s ≫ (b.val ≫ (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ)) ≫
        TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
          (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
            (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom))).hom.hom = t := by
  let character := TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
    (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
  let psi := (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
    (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)
  let cocharacter := TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1) psi
  let tau : T ⟶ T₀ := character ≫ cocharacter
  have htau : tau.hom.hom = character.hom.hom ≫ cocharacter.hom.hom := by simp [tau]
  have hcomp : (b.val ≫ tau).hom.hom = b.val.hom.hom ≫ tau.hom.hom := by simp
  have hcoord : ∀ h : 𝟙_ (Over S) ⟶ (T).X,
      TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := Fin 1)
        (ClosedPointAction.baseIso.hom ≫ h ≫ tau.hom.hom) 0 =
      TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ h) ⟨0⟩ := by
    intro h
    have hqeq : TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := Fin 1)
        (ClosedPointAction.baseIso.hom ≫ h ≫ character.hom.hom ≫ cocharacter.hom.hom) 0 =
        TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ h) ⟨0⟩ := by
      change TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := Fin 1)
        ((ClosedPointAction.baseIso.hom ≫ h ≫ character.hom.hom) ≫ cocharacter.hom.hom) 0 = _
      dsimp only [character, cocharacter]
      rw [TauCeti.SplitTorus.schemePointsMulEquiv_cocharacterGroupSchemeMap]
      rw [← Category.assoc (ClosedPointAction.baseIso.hom) h,
        TauCeti.SplitTorus.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap]
      simp [psi, TauCeti.SplitTorus.cocharEquiv_apply]
    rw [htau] at *
    exact hqeq
  let c : ℂˣ := TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := Fin 1)
    (ClosedPointAction.baseIso.hom ≫ t) 0
  let p0 : 𝟙_ (Over S) ⟶ (T).X := ClosedPointAction.baseIso.inv ≫
    (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))).symm
      (fun _ => c)
  have hp0 : TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
      (ClosedPointAction.baseIso.hom ≫ p0) ⟨0⟩ = c := by
    simp [p0]
  let p : ComplexPoint (T).X := p0
  haveI : Surjective b.val.hom.hom.left :=
    TauCeti.GroupScheme.IsIsogeny.surjective b.property
  haveI : IsFinite b.val.hom.hom.left :=
    TauCeti.GroupScheme.IsIsogeny.isFinite b.property
  obtain ⟨q, hq⟩ := exists_complexPoint_lift_of_surjective (f := b.val.hom.hom) p
  have hqb : q ≫ b.val.hom.hom = p0 := hq
  refine ⟨q, ?_⟩
  show q ≫ (b.val ≫ tau).hom.hom = t
  rw [hcomp]
  have key : ClosedPointAction.baseIso.hom ≫ (q ≫ b.val.hom.hom ≫ tau.hom.hom)
      = ClosedPointAction.baseIso.hom ≫ t := by
    apply (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := Fin 1)).injective
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    calc TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := Fin 1)
          (ClosedPointAction.baseIso.hom ≫ (q ≫ b.val.hom.hom ≫ tau.hom.hom)) 0
        = TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := Fin 1)
          (ClosedPointAction.baseIso.hom ≫ ((q ≫ b.val.hom.hom) ≫ tau.hom.hom)) 0 := by
          simp only [← Category.assoc]
      _ = TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ (q ≫ b.val.hom.hom)) ⟨0⟩ :=
          hcoord (q ≫ b.val.hom.hom)
      _ = TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ p0) ⟨0⟩ := by rw [hqb]
      _ = TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := Fin 1)
          (ClosedPointAction.baseIso.hom ≫ t) 0 := hp0
  exact (cancel_epi ClosedPointAction.baseIso.hom).mp key

end HodgeAtoms

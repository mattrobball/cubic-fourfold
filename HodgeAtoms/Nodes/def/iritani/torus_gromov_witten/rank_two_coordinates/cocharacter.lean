module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Given the isomorphism `e` of the rank-two split torus with the Boolean split torus and its
coordinate formula on scheme-valued points, composing a point `g` with the cocharacter
`loopTorusCocharacter a b` and `e.inv` computes the Boolean coordinates by `loopCocharacter a b`
applied to the rank-one coordinate of `g`. -/
theorem standardPairCocharacter_points
    (e : TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 2)) ≅
        TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} Bool))
    (he : ∀ (p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℂ)) ⟶
          (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 2))).X) (i : Bool),
        TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
          (p ≫ e.hom.hom.hom) ⟨i⟩ =
        TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) p
          ⟨finTwoEquiv.symm i⟩)
    (a b : ℤ)
    (g : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
      (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))).X)
    (i : Bool) :
    TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
      (ClosedPointAction.baseIso.hom ≫ g ≫ (loopTorusCocharacter a b ≫ e.inv).hom.hom)
      ⟨finTwoEquiv.symm i⟩ =
    loopCocharacter a b
      (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
        (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) i := by
  let p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℂ)) ⟶
      (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 2))).X :=
    ClosedPointAction.baseIso.hom ≫ g ≫ (loopTorusCocharacter a b ≫ e.inv).hom.hom
  have hcoord := he p i
  change TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) p
      ⟨finTwoEquiv.symm i⟩ =
    loopCocharacter a b
      (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
        (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) i
  rw [← hcoord]
  have hcancel :
      e.inv.hom.hom ≫ e.hom.hom.hom =
        𝟙 (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} Bool)).X := by
    rw [← CategoryTheory.Grp.comp_hom_hom, e.inv_hom_id, CategoryTheory.Grp.id_hom_hom]
  have hφcancel :
      ((loopTorusCocharacter a b ≫ e.inv).hom.hom) ≫ e.hom.hom.hom =
        (loopTorusCocharacter a b).hom.hom := by
    calc
      ((loopTorusCocharacter a b ≫ e.inv).hom.hom) ≫ e.hom.hom.hom
          = ((loopTorusCocharacter a b).hom.hom ≫ e.inv.hom.hom) ≫ e.hom.hom.hom := by
              rw [CategoryTheory.Grp.comp_hom_hom]
      _ = (loopTorusCocharacter a b).hom.hom ≫ (e.inv.hom.hom ≫ e.hom.hom.hom) := by
              rw [Category.assoc]
      _ = (loopTorusCocharacter a b).hom.hom := by
              rw [hcancel, Category.comp_id]
  have hp :
      p ≫ e.hom.hom.hom =
        ClosedPointAction.baseIso.hom ≫ g ≫ (loopTorusCocharacter a b).hom.hom := by
    calc
      p ≫ e.hom.hom.hom
          = (ClosedPointAction.baseIso.hom ≫ g ≫
              (loopTorusCocharacter a b ≫ e.inv).hom.hom) ≫ e.hom.hom.hom := rfl
      _ = ClosedPointAction.baseIso.hom ≫ g ≫
            (((loopTorusCocharacter a b ≫ e.inv).hom.hom) ≫ e.hom.hom.hom) := by
              simp only [Category.assoc]
      _ = ClosedPointAction.baseIso.hom ≫ g ≫ (loopTorusCocharacter a b).hom.hom := by
              rw [hφcancel]
  rw [hp]
  let ψ : (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))).X ⟶
      (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} Bool)).X :=
    (loopTorusCocharacter a b).hom.hom
  let c : ℂˣ := TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
    (sigma := ULift.{0} (Fin 1)) (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩
  have hpoint : (fun j : Bool => TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
      (sigma := ULift.{0} Bool) (ClosedPointAction.baseIso.hom ≫ (g ≫ ψ)) ⟨j⟩) =
      loopCocharacter a b c := by
    funext j
    let m : ULift.{0} (Fin 1) →₀ ℤ := Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ)
    let χ : Multiplicative (ULift.{0} Bool →₀ ℤ) →* Multiplicative ℤ :=
      AddMonoidHom.toMultiplicative
        (a • Finsupp.applyAddHom (⟨true⟩ : ULift.{0} Bool) +
          b • Finsupp.applyAddHom (⟨false⟩ : ULift.{0} Bool))
    let p₁ : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℂ)) ⟶
        (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))).X :=
      ClosedPointAction.baseIso.hom ≫ g
    have hψ : ψ = (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) m ≫
        TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift.{0} Bool)
          χ).hom.hom := by
      dsimp [ψ]
      rw [loopTorusCocharacter_eq]
      rfl
    have hcomp : ClosedPointAction.baseIso.hom ≫ (g ≫ ψ) =
        (p₁ ≫ (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) m).hom.hom) ≫
          (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift.{0} Bool)
            χ).hom.hom := by
      rw [hψ]
      rfl
    rw [hcomp, TauCeti.SplitTorus.schemePointsMulEquiv_cocharacterGroupSchemeMap,
      TauCeti.SplitTorus.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap,
      TauCeti.SplitTorus.cocharEquiv_apply]
    have hbase : m.prod (fun j n =>
        TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) p₁ j ^ n) = c := by
      dsimp [m]
      rw [Finsupp.prod_single_index (zpow_zero _), zpow_one]
    rw [hbase]
    cases j
    · change c ^ ((a • Finsupp.applyAddHom (⟨true⟩ : ULift.{0} Bool) +
          b • Finsupp.applyAddHom (⟨false⟩ : ULift.{0} Bool) : (ULift.{0} Bool →₀ ℤ) →+ ℤ)
          (Finsupp.single (⟨false⟩ : ULift.{0} Bool) 1)) = c ^ b
      simp
    · change c ^ ((a • Finsupp.applyAddHom (⟨true⟩ : ULift.{0} Bool) +
          b • Finsupp.applyAddHom (⟨false⟩ : ULift.{0} Bool) : (ULift.{0} Bool →₀ ℤ) →+ ℤ)
          (Finsupp.single (⟨true⟩ : ULift.{0} Bool) 1)) = c ^ a
      simp
  have hassoc :
      ClosedPointAction.baseIso.hom ≫ g ≫ (loopTorusCocharacter a b).hom.hom =
        ClosedPointAction.baseIso.hom ≫ (g ≫ ψ) := by
    rfl
  rw [hassoc]
  exact congrFun hpoint i

end HodgeAtoms


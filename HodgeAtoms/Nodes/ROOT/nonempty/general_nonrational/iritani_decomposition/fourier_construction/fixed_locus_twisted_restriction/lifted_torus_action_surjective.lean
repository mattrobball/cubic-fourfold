module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Reading the coordinate of a rank-one split torus and putting it back is the identity. -/
theorem splitTorus_coordinate_comp_cocharacter (J : Type) [Unique J] :
    TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) (Finsupp.single (default : J) (1 : ℤ)) ≫
      TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := J)
        (AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (default : J))) =
      𝟙 (TauCeti.SplitTorus.groupScheme ℂ J) := by
  rw [TauCeti.SplitTorus.characterGroupSchemeMap_def,
    TauCeti.SplitTorus.cocharacterGroupSchemeMap_def,
    TauCeti.DiagonalizableGroup.characterGroupSchemeMap_def
      (TauCeti.SplitTorus.characterGroup J) (Multiplicative.ofAdd (Finsupp.single default 1)),
    TauCeti.DiagonalizableGroup.cocharacterGroupSchemeMap_def,
    ← TauCeti.DiagonalizableGroup.groupSchemeMap_comp,
    ← TauCeti.DiagonalizableGroup.groupSchemeMap_id,
    TauCeti.DiagonalizableGroup.groupSchemeMap_inj (R := ℂ)]
  apply TauCeti.FGCommGrpCat.hom_ext
  simp only [TauCeti.FGCommGrpCat.hom_hom_comp, TauCeti.FGCommGrpCat.hom_hom_ofHom,
    TauCeti.FGCommGrpCat.hom_hom_id]
  refine MonoidHom.ext fun x => ?_
  obtain ⟨p, rfl⟩ := Multiplicative.ofAdd.surjective x
  refine (TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv_apply _ _ _).trans ?_
  change Multiplicative.ofAdd (Finsupp.single (default : J) (1 : ℤ)) ^ (p default) =
    Multiplicative.ofAdd p
  rw [← ofAdd_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact congrArg _ (Finsupp.ext fun i => by
    rw [Subsingleton.elim i default, Finsupp.single_eq_same]; rfl)

/-- Putting a unit in a rank-one split torus and reading its coordinate is the identity. -/
theorem splitTorus_cocharacter_comp_coordinate (J : Type) [Unique J] :
    TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := J)
        (AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (default : J))) ≫
      TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) (Finsupp.single (default : J) (1 : ℤ)) =
      𝟙 (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ) := by
  rw [TauCeti.SplitTorus.cocharacterGroupSchemeMap_comp_characterGroupSchemeMap]
  have hp : TauCeti.SplitTorus.latticePairing (Finsupp.single (default : J) (1 : ℤ))
      (Additive.ofMul (AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (default : J)))) = 1 := by
    rw [TauCeti.SplitTorus.latticePairing_ofMul, TauCeti.SplitTorus.pairing_ofAdd_eq,
      Finsupp.sum_single_index (zero_mul _), one_mul]
    simp [TauCeti.SplitTorus.cocharEquiv_apply, Finsupp.applyAddHom_apply]
  rw [hp]
  refine Eq.trans ?_ (TauCeti.DiagonalizableGroup.groupSchemeMap_id (R := ℂ) _)
  rw [TauCeti.DiagonalizableGroup.powEndGroupSchemeMap_def,
    TauCeti.DiagonalizableGroup.characterGroupSchemeMap_def,
    TauCeti.DiagonalizableGroup.groupSchemeMap_inj (R := ℂ)]
  apply TauCeti.FGCommGrpCat.hom_ext
  simp only [TauCeti.FGCommGrpCat.hom_hom_ofHom, TauCeti.FGCommGrpCat.hom_hom_id]
  have hpow (k : ℤ) :
      ({ down := Multiplicative.ofAdd (1 : ℤ) } : ULift.{0} (Multiplicative ℤ)) ^ k =
        ULift.up (Multiplicative.ofAdd k) := by
    apply ULift.ext
    rw [ULift.pow_down]
    show Multiplicative.ofAdd (1 : ℤ) ^ k = Multiplicative.ofAdd k
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
  ext x
  cases x with
  | up y =>
    simp only [TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv_apply, hpow,
      MonoidHom.id_apply, toAdd_ofAdd]

/-- Every action of the rank-one torus indexed by the lifted one-element type is read from
an action of the torus indexed by `Fin 1`. -/
theorem liftedTorusModObj_surjective (Y : Over S) (a : ModObj (T').X Y) :
    ∃ b : ModObj (T).X Y, @liftedTorusModObj Y b = a := by
  let f : T ⟶ T' := TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
      (Finsupp.single (default : Fin 1) (1 : ℤ)) ≫
    TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift.{0} (Fin 1))
      (AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (default : ULift.{0} (Fin 1))))
  let g : T' ⟶ T := TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
      (Finsupp.single (default : ULift.{0} (Fin 1)) (1 : ℤ)) ≫
    TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
      (AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (default : Fin 1)))
  have hg : g ≫ f = 𝟙 T' := by
    dsimp only [f, g]
    rw [Category.assoc, ← Category.assoc
      (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1) _),
      splitTorus_cocharacter_comp_coordinate, Category.id_comp]
    exact splitTorus_coordinate_comp_cocharacter (ULift.{0} (Fin 1))
  refine ⟨Mod.scalarRestriction f.hom.hom Y, ?_⟩
  apply ModObj.ext
  rw [liftedTorusModObj_def]
  change (g.hom.hom ▷ Y) ≫ (f.hom.hom ▷ Y) ≫ a.smul = a.smul
  rw [← Category.assoc, ← comp_whiskerRight, ← Grp.comp_hom_hom, hg, Grp.id_hom_hom,
    id_whiskerRight, Category.id_comp]

end HodgeAtoms

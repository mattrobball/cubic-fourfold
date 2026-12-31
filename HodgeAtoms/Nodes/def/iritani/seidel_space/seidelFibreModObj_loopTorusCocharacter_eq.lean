module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)

private def seidelFibreModObjPsi (k : ℤ) : T₂ ⟶ T :=
  TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
      (Finsupp.single (⟨true⟩ : ULift.{0} Bool) (1 : ℤ) +
        Finsupp.single (⟨false⟩ : ULift.{0} Bool) (-k)) ≫
    TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift.{0} (Fin 1))
      (AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (⟨0⟩ : ULift.{0} (Fin 1))))

private theorem seidelFibreModObj_smul (k : ℤ) (Y : SmoothProjectiveComplexVariety)
    [hbase : ModObj (T).X Y.over] :
    (seidelFibreModObj k Y).smul =
      MonoidalLeftActionStruct.actionHomLeft (seidelFibreModObjPsi k).hom.hom Y.over ≫
        hbase.smul :=
  rfl

private theorem cocharEquiv_applyAddHom_zsmul_true (a b : ℤ) :
    TauCeti.SplitTorus.cocharEquiv
      (AddMonoidHom.toMultiplicative
        (a • Finsupp.applyAddHom (⟨true⟩ : ULift.{0} Bool) +
          b • Finsupp.applyAddHom (⟨false⟩ : ULift.{0} Bool)))
      ⟨true⟩ = a := by
  rw [TauCeti.SplitTorus.cocharEquiv_apply]
  simp [AddMonoidHom.smul_apply, Finsupp.applyAddHom_apply, toAdd_ofAdd]

private theorem cocharEquiv_applyAddHom_zsmul_false (a b : ℤ) :
    TauCeti.SplitTorus.cocharEquiv
      (AddMonoidHom.toMultiplicative
        (a • Finsupp.applyAddHom (⟨true⟩ : ULift.{0} Bool) +
          b • Finsupp.applyAddHom (⟨false⟩ : ULift.{0} Bool)))
      ⟨false⟩ = b := by
  rw [TauCeti.SplitTorus.cocharEquiv_apply]
  simp [AddMonoidHom.smul_apply, Finsupp.applyAddHom_apply, toAdd_ofAdd]

private theorem latticePairing_applyAddHom_zsmul (p q a b : ℤ) :
    TauCeti.SplitTorus.latticePairing
      (Finsupp.single (⟨true⟩ : ULift.{0} Bool) p + Finsupp.single (⟨false⟩ : ULift.{0} Bool) q)
      (Additive.ofMul
        (AddMonoidHom.toMultiplicative
          (a • Finsupp.applyAddHom (⟨true⟩ : ULift.{0} Bool) +
            b • Finsupp.applyAddHom (⟨false⟩ : ULift.{0} Bool)))) =
      p * a + q * b := by
  rw [TauCeti.SplitTorus.latticePairing_ofMul, TauCeti.SplitTorus.pairing_ofAdd_eq]
  have h0 : (Finsupp.single (⟨true⟩ : ULift.{0} Bool) p +
        Finsupp.single (⟨false⟩ : ULift.{0} Bool) q).sum
      (fun i c => c * TauCeti.SplitTorus.cocharEquiv
        (AddMonoidHom.toMultiplicative
          (a • Finsupp.applyAddHom (⟨true⟩ : ULift.{0} Bool) +
            b • Finsupp.applyAddHom (⟨false⟩ : ULift.{0} Bool))) i) =
      (Finsupp.single (⟨true⟩ : ULift.{0} Bool) p).sum
          (fun i c => c * TauCeti.SplitTorus.cocharEquiv
            (AddMonoidHom.toMultiplicative
          (a • Finsupp.applyAddHom (⟨true⟩ : ULift.{0} Bool) +
            b • Finsupp.applyAddHom (⟨false⟩ : ULift.{0} Bool))) i) +
        (Finsupp.single (⟨false⟩ : ULift.{0} Bool) q).sum
          (fun i c => c * TauCeti.SplitTorus.cocharEquiv
            (AddMonoidHom.toMultiplicative
          (a • Finsupp.applyAddHom (⟨true⟩ : ULift.{0} Bool) +
            b • Finsupp.applyAddHom (⟨false⟩ : ULift.{0} Bool))) i) :=
    Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ x y => add_mul x y _)
  rw [h0, Finsupp.sum_single_index, Finsupp.sum_single_index]
  · rw [cocharEquiv_applyAddHom_zsmul_true, cocharEquiv_applyAddHom_zsmul_false]
  · exact zero_mul _
  · exact zero_mul _

private theorem loopTorusCocharacter_seidelFibreModObjPsi (k a b : ℤ) :
    loopTorusCocharacter a b ≫ seidelFibreModObjPsi k =
      TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ)) ≫
        TauCeti.DiagonalizableGroup.powEndGroupSchemeMap (R := ℂ)
          (TauCeti.SplitTorus.latticePairing
            (Finsupp.single (⟨true⟩ : ULift.{0} Bool) (1 : ℤ) +
              Finsupp.single (⟨false⟩ : ULift.{0} Bool) (-k))
            (Additive.ofMul
              (AddMonoidHom.toMultiplicative
                (a • Finsupp.applyAddHom (⟨true⟩ : ULift.{0} Bool) +
                  b • Finsupp.applyAddHom (⟨false⟩ : ULift.{0} Bool))))) ≫
          TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift.{0} (Fin 1))
            (AddMonoidHom.toMultiplicative
              (Finsupp.applyAddHom (⟨0⟩ : ULift.{0} (Fin 1)))) := by
  rw [loopTorusCocharacter_eq]
  unfold seidelFibreModObjPsi
  conv_lhs =>
    rw [Category.assoc]
    arg 2
    rw [← Category.assoc]
  rw [TauCeti.SplitTorus.cocharacterGroupSchemeMap_comp_characterGroupSchemeMap]

private theorem powEndGroupSchemeMap_one :
    TauCeti.DiagonalizableGroup.powEndGroupSchemeMap (R := ℂ) (1 : ℤ) =
      𝟙 (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ) := by
  have h : TauCeti.DiagonalizableGroup.powEndGroupSchemeMap (R := ℂ) (1 : ℤ) =
      TauCeti.DiagonalizableGroup.groupSchemeMap ℂ
        (𝟙 TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup) := by
    rw [TauCeti.DiagonalizableGroup.powEndGroupSchemeMap_def,
      TauCeti.DiagonalizableGroup.characterGroupSchemeMap_def,
      TauCeti.DiagonalizableGroup.groupSchemeMap_inj (R := ℂ)]
    apply TauCeti.FGCommGrpCat.hom_ext
    simp only [TauCeti.FGCommGrpCat.hom_hom_ofHom, TauCeti.FGCommGrpCat.hom_hom_id]
    have hpow : ∀ k : ℤ,
        ({ down := Multiplicative.ofAdd (1 : ℤ) } : ULift.{0} (Multiplicative ℤ)) ^ k =
          ULift.up (Multiplicative.ofAdd k) := by
      intro k
      apply ULift.ext
      rw [ULift.pow_down]
      show Multiplicative.ofAdd (1 : ℤ) ^ k = Multiplicative.ofAdd k
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
    ext x
    cases x with
    | up y =>
      simp only [TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv_apply, hpow,
        MonoidHom.id_apply, toAdd_ofAdd]
  exact h.trans (TauCeti.DiagonalizableGroup.groupSchemeMap_id (R := ℂ) _)

private theorem seidelFibreModObjPsi_charZero_cocharZero :
    TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
        (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ)) ≫
      TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift.{0} (Fin 1))
        (AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (⟨0⟩ : ULift.{0} (Fin 1)))) =
      𝟙 T := by
  have hsymm : ∀ y : Multiplicative ℤ,
      MulEquiv.ulift.symm.toMonoidHom y = ULift.up y :=
    fun _ => rfl
  have hAc : ∀ p : ULift.{0} (Fin 1) →₀ ℤ,
      (MulEquiv.ulift.symm.toMonoidHom.comp
        (AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (⟨0⟩ : ULift.{0} (Fin 1)))))
        (Multiplicative.ofAdd p)
      = ULift.up (Multiplicative.ofAdd (p ⟨0⟩)) := by
    intro p
    rw [MonoidHom.comp_apply, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd,
      Finsupp.applyAddHom_apply, hsymm]
  have hBc : ∀ p : ULift.{0} (Fin 1) →₀ ℤ,
      (TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv
        ↑(TauCeti.SplitTorus.characterGroup (ULift (Fin 1)))
        (Multiplicative.ofAdd (Finsupp.single ⟨0⟩ (1 : ℤ))))
        (ULift.up (Multiplicative.ofAdd (p ⟨0⟩)))
      = Multiplicative.ofAdd (Finsupp.single ⟨0⟩ (1 : ℤ)) ^ (p ⟨0⟩) := by
    intro p
    exact (TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv_apply _ _ _).trans
      (congrArg (fun n : ℤ => Multiplicative.ofAdd (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ)) ^ n)
        (toAdd_ofAdd (p ⟨0⟩)))
  have hfin : ∀ n : ℤ,
      Multiplicative.ofAdd (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ)) ^ n =
        Multiplicative.ofAdd (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) n) := by
    intro n
    rw [← ofAdd_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hmain : ∀ p : ULift.{0} (Fin 1) →₀ ℤ,
      (TauCeti.DiagonalizableGroup.uliftZPowersMulEquiv
        ↑(TauCeti.SplitTorus.characterGroup (ULift (Fin 1)))
        (Multiplicative.ofAdd (Finsupp.single ⟨0⟩ (1 : ℤ))))
        ((MulEquiv.ulift.symm.toMonoidHom.comp
          (AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (⟨0⟩ : ULift.{0} (Fin 1)))))
          (Multiplicative.ofAdd p))
      = Multiplicative.ofAdd p := by
    intro p
    rw [hAc p, hBc p, hfin (p ⟨0⟩)]
    congr 1
    exact Finsupp.ext fun i => by rw [Subsingleton.elim i ⟨0⟩, Finsupp.single_eq_same]
  rw [TauCeti.SplitTorus.characterGroupSchemeMap_def,
    TauCeti.SplitTorus.cocharacterGroupSchemeMap_def,
    TauCeti.DiagonalizableGroup.characterGroupSchemeMap_def
      (TauCeti.SplitTorus.characterGroup (ULift (Fin 1))) (Multiplicative.ofAdd (Finsupp.single ⟨0⟩ 1)),
    TauCeti.DiagonalizableGroup.cocharacterGroupSchemeMap_def,
    ← TauCeti.DiagonalizableGroup.groupSchemeMap_comp,
    ← TauCeti.DiagonalizableGroup.groupSchemeMap_id,
    TauCeti.DiagonalizableGroup.groupSchemeMap_inj (R := ℂ)]
  apply TauCeti.FGCommGrpCat.hom_ext
  simp only [TauCeti.FGCommGrpCat.hom_hom_comp, TauCeti.FGCommGrpCat.hom_hom_ofHom,
    TauCeti.FGCommGrpCat.hom_hom_id]
  refine MonoidHom.ext fun x => ?_
  rw [show x = Multiplicative.ofAdd (Multiplicative.toAdd x) from (ofAdd_toAdd x).symm]
  exact hmain (Multiplicative.toAdd x)

private theorem loopTorusCocharacter_one_seidelFibreModObjPsi_zero (b : ℤ) :
    loopTorusCocharacter 1 b ≫ seidelFibreModObjPsi 0 = 𝟙 T := by
  rw [loopTorusCocharacter_seidelFibreModObjPsi,
    latticePairing_applyAddHom_zsmul (1) (-(0 : ℤ)) (1) b,
    show (1 : ℤ) * 1 + -(0 : ℤ) * b = 1 by ring,
    powEndGroupSchemeMap_one,
    Category.id_comp]
  exact seidelFibreModObjPsi_charZero_cocharZero

/-- The two algebraic actions of the rank-one torus obtained by restricting the fibre action at
`k` along `loopTorusCocharacter a b` and by restricting the fibre action at `0` along
`loopTorusCocharacter (a - k * b) b` agree. -/
theorem seidelFibreModObj_loopTorusCocharacter_eq (k a b : ℤ) (Y : SmoothProjectiveComplexVariety)
    [hbase : ModObj (T).X Y.over] :
    @Mod.scalarRestriction _ _ _ _ _ _ _ _ _ _
        (loopTorusCocharacter a b).hom.hom _ Y.over (seidelFibreModObj k Y) =
      @Mod.scalarRestriction _ _ _ _ _ _ _ _ _ _
        (loopTorusCocharacter (a - k * b) b).hom.hom _ Y.over (seidelFibreModObj 0 Y) := by
  apply ModObj.ext
  have h1 : (@Mod.scalarRestriction _ _ _ _ _ _ _ _ _ _
        (loopTorusCocharacter a b).hom.hom _ Y.over (seidelFibreModObj k Y)).smul =
      MonoidalLeftActionStruct.actionHomLeft (loopTorusCocharacter a b).hom.hom Y.over ≫
        (seidelFibreModObj k Y).smul :=
    rfl
  have h2 : (@Mod.scalarRestriction _ _ _ _ _ _ _ _ _ _
        (loopTorusCocharacter (a - k * b) b).hom.hom _ Y.over (seidelFibreModObj 0 Y)).smul =
      MonoidalLeftActionStruct.actionHomLeft (loopTorusCocharacter (a - k * b) b).hom.hom Y.over ≫
        (seidelFibreModObj 0 Y).smul :=
    rfl
  rw [h1, h2, seidelFibreModObj_smul, seidelFibreModObj_smul,
    ← Category.assoc, ← Category.assoc,
    ← MonoidalLeftAction.comp_actionHomLeft, ← MonoidalLeftAction.comp_actionHomLeft,
    ← CategoryTheory.Grp.comp_hom_hom, ← CategoryTheory.Grp.comp_hom_hom,
    loopTorusCocharacter_seidelFibreModObjPsi, loopTorusCocharacter_seidelFibreModObjPsi,
    latticePairing_applyAddHom_zsmul, latticePairing_applyAddHom_zsmul,
    show (1 : ℤ) * a + -k * b = a - k * b by ring,
    show (1 : ℤ) * (a - k * b) + -0 * b = a - k * b by ring]

/-- Restricting scalars from the fibre module object of the Seidel fibration at `0` along
`loopTorusCocharacter 1 b` gives the ambient module object over the point: the composite of the
one-parameter subgroup with the fibre character at `0` is the standard character of the rank-one
coordinate cocharacter, and the fibre character is cancelled by the power endomorphism of
exponent one. -/
theorem seidelFibreModObj_zero_loopTorusCocharacter_eq (b : ℤ) (Y : SmoothProjectiveComplexVariety)
    [hbase : ModObj (T).X Y.over] :
    @Mod.scalarRestriction _ _ _ _ _ _ _ _ _ _
        (loopTorusCocharacter 1 b).hom.hom _ Y.over (seidelFibreModObj 0 Y) =
      hbase := by
  apply ModObj.ext
  have h1 : (@Mod.scalarRestriction _ _ _ _ _ _ _ _ _ _
        (loopTorusCocharacter 1 b).hom.hom _ Y.over (seidelFibreModObj 0 Y)).smul =
      MonoidalLeftActionStruct.actionHomLeft (loopTorusCocharacter 1 b).hom.hom Y.over ≫
        (seidelFibreModObj 0 Y).smul :=
    rfl
  rw [h1, seidelFibreModObj_smul, ← Category.assoc,
    ← MonoidalLeftAction.comp_actionHomLeft,
    ← CategoryTheory.Grp.comp_hom_hom,
    loopTorusCocharacter_one_seidelFibreModObjPsi_zero,
    CategoryTheory.Grp.id_hom_hom,
    MonoidalLeftAction.id_actionHomLeft,
    Category.id_comp]

end HodgeAtoms

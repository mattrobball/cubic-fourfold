module

public meta import HodgeAtoms.Blueprint.Attr
public import Oka.AlgebraicGeometry.Modules.CocycleTwist
import Oka.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace HodgeAtoms

/-- Transfer the component of an extended pushforward section back to the original chart
function. -/
@[blueprint "projective_function_pushforward_component"]
theorem projectiveFunctionPushforwardComponent
    {X Y : Scheme.{u}} {ι : Type} (f : X ⟶ Y)
    (U : ι → Y.Opens) (V : ι → X.Opens)
    (hV : ∀ k, V k = f ⁻¹ᵁ U k) (j : ι)
    (a : Γ(X, V j))
    (hpush : Γ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf), U j) =
      Γ(SheafOfModules.unit X.ringCatSheaf, V j))
    (q : Γ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf), U j))
    (hq : q = hpush.symm ▸ (Scheme.Modules.unitSectionsEquiv X (V j)).symm a)
    (c : Scheme.Modules.Cocycle U)
    (σ : Γ(Scheme.Modules.twist
      ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf)) c, ⊤))
    (hσ : Scheme.Modules.twistComp σ j =
      TopCat.Presheaf.restrictOpen q (⊤ ⊓ U j) (by order))
    (comp : Γ(SheafOfModules.unit X.ringCatSheaf, ⊤ ⊓ V j))
    (hcomp : comp = (by
      simpa [hV j] using
        (Scheme.Modules.pushforward_obj_obj (f := f)
          (M := SheafOfModules.unit X.ringCatSheaf) (U := U j) ▸
          (top_inf_eq (U j) ▸ Scheme.Modules.twistComp σ j)))) :
    Scheme.Modules.unitSectionsEquiv X (V j)
      (top_inf_eq (V j) ▸ comp) = a := by
  let F := (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf)
  have castRestriction {W W' : Y.Opens} (e : W' = W) (h : W' ≤ W) (s : Γ(F, W)) :
      (e ▸ TopCat.Presheaf.restrictOpen s W' h) = s := by
    subst W'
    exact Scheme.Modules.mres_self F s
  have hcomponent : (top_inf_eq (U j) ▸ Scheme.Modules.twistComp σ j) = q := by
    rw [hσ]
    exact castRestriction (top_inf_eq (U j)) (by order) q
  have hcast : (top_inf_eq (V j) ▸ comp) =
      (hpush ▸ (top_inf_eq (U j) ▸ Scheme.Modules.twistComp σ j)) := by
    rw [hcomp]
    apply eq_of_heq
    simp only [eqRec_eq_cast, eq_mpr_eq_cast]
    exact (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans
      ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))
  rw [hcast, hcomponent, hq]
  simpa only [eqRec_eq_cast, eq_mpr_eq_cast, cast_cast, cast_eq] using
    (Scheme.Modules.unitSectionsEquiv X (V j)).apply_symm_apply a

open AlgebraicGeometry.Scheme.Modules in
/-- The coordinate ratio of two cocycle-twisted sections on a dense chart is their ratio as a
rational function after trivializing the twist on that chart. -/
@[blueprint "projective_function_ratio_from_chart_data"]
theorem projectiveFunctionRatioFromChartData
    {X : Scheme.{u}} [IsIntegral X] {ι : Type}
    (U : ι → X.Opens) (c : Scheme.Modules.Cocycle U) (j : ι)
    (hU : Dense (U j : Set X))
    [Nonempty (U j)] [IsFractionRing Γ(X, U j) X.functionField]
    (s t : Γ(Scheme.Modules.twist (SheafOfModules.unit X.ringCatSheaf) c, ⊤))
    (a b : Γ(X, U j))
    (hb : b ≠ 0)
    (hsa : Scheme.Modules.unitSectionsEquiv X (U j)
      (top_inf_eq (U j) ▸ Scheme.Modules.twistComp (c := c) s j) = a)
    (htb : Scheme.Modules.unitSectionsEquiv X (U j)
      (top_inf_eq (U j) ▸ Scheme.Modules.twistComp (c := c) t j) = b)
    (g : X.functionField)
    (hg : g ≠ 0)
    (hfrac : X.germToFunctionField (U j) a / X.germToFunctionField (U j) b = g) :
    ∃ (e : SheafOfModules.free (R := X.ringCatSheaf.over (U j)) PUnit ≅
        (Scheme.Modules.twist (SheafOfModules.unit X.ringCatSheaf) c).over (U j))
      (_hs : s ≠ 0) (_ht : t ≠ 0),
      Scheme.Modules.rationalFunction
          (Scheme.Modules.twist (SheafOfModules.unit X.ringCatSheaf) c) e hU ⊤ s =
        g * Scheme.Modules.rationalFunction
          (Scheme.Modules.twist (SheafOfModules.unit X.ringCatSheaf) c) e hU ⊤ t := by
  let W := U j
  let F := SheafOfModules.unit X.ringCatSheaf
  let M := Scheme.Modules.twist F c
  let coordinates : Γ(M, W) ≃ₗ[Γ(X, W)] Γ(X, W) :=
    (twistSectionsEquiv c j le_rfl).trans (unitSectionsEquiv X W)
  let e : SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ M.over W :=
    TauCeti.SheafOfModules.freePUnitIsoUnit (X.ringCatSheaf.over W) ≪≫
      (overEquiv W).fullyFaithfulFunctor.preimageIso
        ((overEquivUnitIso W).symm ≪≫ (restrictUnitIso W.ι).symm ≪≫
          (twistRestrictIso F c j).symm ≪≫ ((overFunctorEquiv W).app M).symm)
  let i : W ⟶ (⊤ : X.Opens) := homOfLE le_top
  have castRestriction {V : X.Opens} (p : V = W) (h : W ≤ V) (q : Γ(F, V)) :
      TopCat.Presheaf.restrictOpen q W h = (p ▸ q : Γ(F, W)) := by
    subst V
    exact mres_self F q
  have coordinateRestriction (z : Γ(M, ⊤)) :
      coordinates (M.presheaf.map i.op z) =
        unitSectionsEquiv X W (top_inf_eq W ▸ twistComp (c := c) z j) := by
    change unitSectionsEquiv X W
        (twistSectionsEquiv c j le_rfl (TopCat.Presheaf.restrictOpen z W le_top)) = _
    apply congrArg (unitSectionsEquiv X W)
    calc
      _ = TopCat.Presheaf.restrictOpen
          (twistComp (c := c) (TopCat.Presheaf.restrictOpen z W le_top) j) W (by order) :=
        twistSectionsEquiv_apply (F := F) c j (le_rfl : W ≤ U j) _
      _ = TopCat.Presheaf.restrictOpen
          (TopCat.Presheaf.restrictOpen (twistComp (c := c) z j) (W ⊓ U j)
            (inf_le_inf_right _ le_top)) W (by order) :=
        congrArg (fun q : Γ(F, W ⊓ U j) => TopCat.Presheaf.restrictOpen q W (by order))
          (twistComp_res (F := F) (c := c) (show W ≤ (⊤ : X.Opens) from le_top) z j)
      _ = TopCat.Presheaf.restrictOpen (twistComp (c := c) z j) W (by order) :=
        mres_res F _ _ _
      _ = _ := castRestriction (top_inf_eq W) _ _
  have hcoordS : coordinates (M.presheaf.map i.op s) = a :=
    (coordinateRestriction s).trans hsa
  have hcoordT : coordinates (M.presheaf.map i.op t) = b :=
    (coordinateRestriction t).trans htb
  have hbK : X.germToFunctionField W b ≠ 0 :=
    (map_ne_zero_iff _ (X.germToFunctionField_injective W)).mpr hb
  have hab : X.germToFunctionField W a = g * X.germToFunctionField W b :=
    (div_eq_iff hbK).mp hfrac
  have ha : a ≠ 0 := by
    intro h
    have hprod := mul_ne_zero hg hbK
    apply hprod
    rw [← hab, h, map_zero]
  have nonzeroOfCoordinate {z : Γ(M, ⊤)} {d : Γ(X, W)}
      (hd : d ≠ 0) (h : coordinates (M.presheaf.map i.op z) = d) : z ≠ 0 := by
    intro hz
    apply hd
    rw [← h, hz, map_zero, map_zero]
  refine ⟨e, nonzeroOfCoordinate ha hcoordS, nonzeroOfCoordinate hb hcoordT, ?_⟩
  let v := coordinates.symm 1
  have sectionOfCoordinate {z : Γ(M, ⊤)} {d : Γ(X, W)}
      (h : coordinates (M.presheaf.map i.op z) = d) : M.presheaf.map i.op z = d • v := by
    apply coordinates.injective
    rw [h, _root_.map_smul coordinates]
    change d = d • coordinates (coordinates.symm 1)
    rw [coordinates.apply_symm_apply]
    exact (mul_one d).symm
  have rationalFunctionOfCoordinate {z : Γ(M, ⊤)} {d : Γ(X, W)}
      (h : coordinates (M.presheaf.map i.op z) = d) :
      rationalFunction M e hU ⊤ z = X.germToFunctionField W d * rationalFunction M e hU W v := by
    rw [← rationalFunction_map M e hU i z, sectionOfCoordinate h, rationalFunction_smul]
  rw [rationalFunctionOfCoordinate hcoordS, rationalFunctionOfCoordinate hcoordT, hab, mul_assoc]

end HodgeAtoms

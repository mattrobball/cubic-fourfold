module

public meta import HodgeAtoms.Blueprint.Attr
public import Oka.AlgebraicGeometry.ProjectiveSpace.Hyperplane

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- A commuting square transports the standard projective hyperplane chart and
coordinate identities to the pullbacks of the charts along its vertical maps. -/
@[blueprint "chart_data_of_commuting_hyperplane"]
theorem chart_data_of_commuting_hyperplane
    {R : Type*} [CommRing R] {m : ℕ} {S T : Scheme}
    (p : S ⟶ ProjectiveSpace m R)
    (q : T ⟶ ProjectiveSpace (m + 1) R)
    (f : S ⟶ T)
    (hcomp : f ≫ q = p ≫ ProjectiveSpace.hyperplane m R) :
    ∃ hPreimage : ∀ i : Fin (m + 1),
        f ⁻¹ᵁ (q ⁻¹ᵁ ProjectiveSpace.U (m + 1) R i.castSucc) =
          p ⁻¹ᵁ ProjectiveSpace.U m R i,
      (f ⁻¹ᵁ (q ⁻¹ᵁ ProjectiveSpace.U (m + 1) R (Fin.last (m + 1))) = ⊥) ∧
      ∀ i k : Fin (m + 1),
        f.appLE (q ⁻¹ᵁ ProjectiveSpace.U (m + 1) R i.castSucc)
          (p ⁻¹ᵁ ProjectiveSpace.U m R i) (hPreimage i).ge
          (q.app _ (ProjectiveSpace.xDiv (R := R) i.castSucc k.castSucc)) =
        p.app _ (ProjectiveSpace.xDiv (R := R) i k) := by
  have hPreimage (i : Fin (m + 1)) :
      f ⁻¹ᵁ (q ⁻¹ᵁ ProjectiveSpace.U (m + 1) R i.castSucc) =
        p ⁻¹ᵁ ProjectiveSpace.U m R i := by
    change (f ≫ q) ⁻¹ᵁ ProjectiveSpace.U (m + 1) R i.castSucc = _
    rw [hcomp]
    change p ⁻¹ᵁ (ProjectiveSpace.hyperplane m R ⁻¹ᵁ ProjectiveSpace.U (m + 1) R i.castSucc) = _
    rw [ProjectiveSpace.hyperplane_preimage_U_castSucc]
  refine ⟨hPreimage, ?_, ?_⟩
  · change (f ≫ q) ⁻¹ᵁ ProjectiveSpace.U (m + 1) R (Fin.last (m + 1)) = ⊥
    rw [hcomp]
    change p ⁻¹ᵁ (ProjectiveSpace.hyperplane m R ⁻¹ᵁ ProjectiveSpace.U (m + 1) R (Fin.last (m + 1))) = _
    rw [ProjectiveSpace.hyperplane_preimage_U_last]; rfl
  · intro i k
    have appLE_of_eq {g g' : S ⟶ ProjectiveSpace (m + 1) R}
        (hg : g = g') (V : (ProjectiveSpace (m + 1) R).Opens) (W : S.Opens)
        (h₁ : W ≤ g ⁻¹ᵁ V) (h₂ : W ≤ g' ⁻¹ᵁ V) :
        g.appLE V W h₁ = g'.appLE V W h₂ := by
      subst g'
      rfl
    let U := ProjectiveSpace.U m R i
    let V := ProjectiveSpace.U (m + 1) R i.castSucc
    have hle : p ⁻¹ᵁ U ≤ (p ≫ ProjectiveSpace.hyperplane m R) ⁻¹ᵁ V := by
      rw [← hcomp]
      exact (hPreimage i).ge
    change (q.app V ≫ f.appLE (q ⁻¹ᵁ V) (p ⁻¹ᵁ U) (hPreimage i).ge)
        (ProjectiveSpace.xDiv (R := R) i.castSucc k.castSucc) =
      p.app U (ProjectiveSpace.xDiv (R := R) i k)
    have hApps : q.app V ≫ f.appLE (q ⁻¹ᵁ V) (p ⁻¹ᵁ U) (hPreimage i).ge =
        (ProjectiveSpace.hyperplane m R).appLE V U
          (ProjectiveSpace.hyperplane_preimage_U_castSucc_le i) ≫ p.app U := by
      calc
        _ = (f ≫ q).appLE V (p ⁻¹ᵁ U) (hPreimage i).ge :=
          (Scheme.Hom.comp_appLE f q V (p ⁻¹ᵁ U) (hPreimage i).ge).symm
        _ = (p ≫ ProjectiveSpace.hyperplane m R).appLE V (p ⁻¹ᵁ U) hle :=
          appLE_of_eq hcomp V (p ⁻¹ᵁ U) _ hle
        _ = _ := by
          rw [p.app_eq_appLE (U := U)]
          exact (Scheme.Hom.appLE_comp_appLE p (ProjectiveSpace.hyperplane m R)
            V U (p ⁻¹ᵁ U) (ProjectiveSpace.hyperplane_preimage_U_castSucc_le i) le_rfl).symm
    rw [hApps]
    exact congrArg (p.app U) (ProjectiveSpace.hyperplane_appLE_xDiv_castSucc i k)

end HodgeAtoms

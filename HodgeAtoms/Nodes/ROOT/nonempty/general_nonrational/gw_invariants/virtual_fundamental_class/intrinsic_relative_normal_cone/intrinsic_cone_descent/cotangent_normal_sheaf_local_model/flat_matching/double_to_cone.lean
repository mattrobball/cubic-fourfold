module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cone_disk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cone_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.truncated_kernel
public section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex CochainComplex.mappingCone
namespace HodgeAtoms.Stack

/-- The homology identification with the smaller cone fixes the degree
minus one term of a two-term model. The sole remaining condition on the
two specified components is commutation with the differential. -/
theorem exists_doubleToConeTruncation {E : Type*} [Category* E] [Abelian E]
    {M G : E} (d : M ⟶ G) {X Y : CochainComplex E ℤ}
    (p : X ⟶ (CochainComplex.singleFunctor E 0).obj G) (u : X ⟶ Y)
    (hT : ∀ i, 0 < i → IsZero ((mappingCone u).X i))
    (ht : IsZero ((mappingCone u).homology 0)) (k : M ≅ (mappingCone u).homology (-1)) :
    let G0 := (CochainComplex.singleFunctor E 0).obj G
    let φ := biprod.lift p u
    let H := mappingCone φ
    let T := mappingCone u
    let K := H.truncGE (-1)
    let π := H.πTruncGE (-1)
    let g := (singleObjXSelf (ComplexShape.up ℤ) 0 G).inv ≫
      (biprod.inl : G0 ⟶ G0 ⊞ Y).f 0 ≫ (inr φ).f 0 ≫ π.f 0
    let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
    ∃ (m : M ⟶ K.X (-1)) (e : K.X (-1) ≅ T.opcycles (-1)),
      m ≫ e.hom = k.hom ≫ T.homologyι (-1) ∧
      (inl φ).v 0 (-1) rfl ≫ π.f (-1) ≫ e.hom =
        (inl u).v 0 (-1) rfl ≫ T.pOpcycles (-1) ∧
      (m ≫ K.d (-1) 0 = d ≫ g →
        ∃ j : double d h ⟶ K, QuasiIso j ∧
          (doubleXIso₀ d h).inv ≫ j.f (-1) = m ∧
          (doubleXIso₁ d h (by decide)).inv ≫ j.f 0 = g) := by
  intro G0 φ H T K π g h
  obtain ⟨q, hq, hs⟩ := exists_coneBiprodProjection p u
  have hi (i : ℤ) (hn : i ≠ 0) : IsIso (q.f i) :=
    (hs i).1 (isZero_single_obj_X (ComplexShape.up ℤ) 0 G i hn)
  obtain ⟨m, r, e, hr, he, hm, wm, sm⟩ := exists_truncatedConeKernel q
    (hi (-2) (by decide)) (hi (-1) (by decide)) (hT 1 (by decide)) ht k
  refine ⟨m, e, hm, ?_, ?_⟩
  · rw [he, ← Category.assoc, hq]
  intro comm
  have hK (i : ℤ) (hn : i ≠ -1) (hz : i ≠ 0) : IsZero (K.X i) := by
    by_cases hneg : i < -1
    · exact K.isZero_of_isStrictlyGE (-1) i hneg
    have hp := Stacks.CochainComplex.isIso_πTruncGE_f_of_lt H (-1) i (by omega)
    have := hi i hz
    exact (hT i (by omega)).of_iso ((asIso (π.f i)).symm ≪≫ asIso (q.f i))
  obtain ⟨wl, sl⟩ := (hs 0).2
  let l := (biprod.inl : G0 ⟶ G0 ⊞ Y) ≫ inr φ
  let a := singleObjXSelf (ComplexShape.up ℤ) 0 G
  have hp := Stacks.CochainComplex.isIso_πTruncGE_f_of_lt H (-1) 0 (by decide)
  have hg : a.inv ≫ l.f 0 ≫ π.f 0 = g := by simp [g, l, a]
  have wg : g ≫ r = 0 := by
    rw [← hg, Category.assoc, Category.assoc, hr, wl, comp_zero]
  have sg : (ShortComplex.mk _ _ wg).ShortExact := by
    have i : ShortComplex.mk _ _ wl ≅ ShortComplex.mk _ _ wg :=
      ShortComplex.isoMk a (asIso (π.f 0)) (Iso.refl _) (by
        change a.hom ≫ g = l.f 0 ≫ π.f 0
        rw [← hg, Iso.hom_inv_id_assoc]) (by
        change π.f 0 ≫ r = q.f 0 ≫ 𝟙 _
        rw [hr, Category.comp_id])
    exact ShortComplex.shortExact_of_iso i sl
  exact exists_quasiIso_double_of_disk d K hK m g r comm wm wg sm sg
end HodgeAtoms.Stack

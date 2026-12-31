module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.right_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.truncated_kernel
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
public section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex CochainComplex.mappingCone
namespace HodgeAtoms.Stack

/-- Passing to the cone of the second component kills the first summand.
The induced factor of the double has the prescribed homology class. -/
theorem exists_signedConeFactor {E : Type*} [Category* E] [Abelian E]
    {M G : E} (d : M ⟶ G) {X Y : CochainComplex E ℤ}
    (u : X ⟶ Y) (p : X ⟶ (single E (ComplexShape.up ℤ) 0).obj G) :
    let G₀ := (single E (ComplexShape.up ℤ) 0).obj G
    let S := (single E (ComplexShape.up ℤ) (-1)).obj M
    let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
    let φ := biprod.lift p u
    let H := mappingCone φ
    let T := mappingCone u
    let r := inr φ
    let πH := H.πTruncGE (-1)
    let πT := T.πTruncGE (-1)
    ∀ (j : double d h ⟶ H.truncGE (-1)) (π : double d h ⟶ S)
      (k : M ⟶ T.homology (-1)),
      (doubleXIso₁ d h (by decide)).inv ≫ j.f 0 =
        (singleObjXSelf (ComplexShape.up ℤ) 0 G).inv ≫
          (biprod.inl : G₀ ⟶ G₀ ⊞ Y).f 0 ≫ r.f 0 ≫ πH.f 0 →
      π.f (-1) = (doubleXIso₀ d h).hom ≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) M).inv →
      (∀ b : (H.truncGE (-1)).X (-1) ⟶ T.opcycles (-1),
        (inl φ).v 0 (-1) rfl ≫ πH.f (-1) ≫ b =
          (inl u).v 0 (-1) rfl ≫ T.pOpcycles (-1) →
        (doubleXIso₀ d h).inv ≫ j.f (-1) ≫ b = k ≫ T.homologyι (-1)) →
      ∃ (a : H.truncGE (-1) ⟶ T.truncGE (-1)) (g : S ⟶ T.truncGE (-1)),
        (biprod.inr ≫ r) ≫ πH ≫ a = inr u ≫ πT ∧ j ≫ a = π ≫ g ∧
        (singleObjHomologySelfIso (ComplexShape.up ℤ) (-1) M).inv ≫
          homologyMap g (-1) = k ≫ homologyMap πT (-1) := by
  intro G₀ S h φ H T r πH πT j π k hj hπ hk
  let q := mappingCone.map φ u (𝟙 X) biprod.snd (by simp [φ])
  let a := CochainComplex.truncGEMap q (-1)
  have ha : πH ≫ a = q ≫ πT := CochainComplex.πTruncGE_naturality q (-1)
  have hr : r ≫ q = biprod.snd ≫ inr u := by
    apply HomologicalComplex.hom_ext
    intro n
    simp only [comp_f, r, q, inr_f_map_f]
  have hz : (j ≫ a).f 0 = 0 := by
    apply (cancel_epi (doubleXIso₁ d h (by decide)).inv).mp
    have z : (biprod.inl : G₀ ⟶ G₀ ⊞ Y) ≫ r ≫ πH ≫ a = 0 := by
      rw [ha, ← Category.assoc r, hr, ← Category.assoc, ← Category.assoc, biprod.inl_snd,
        zero_comp, zero_comp]
    have z₀ := congrArg (fun t => t.f 0) z
    simp only [comp_f, zero_f] at z₀
    rw [comp_f, ← Category.assoc, hj]
    simp only [Category.assoc, z₀, comp_zero]
  obtain ⟨g, hg, hv⟩ := exists_conormalRoofProjection d (j ≫ a) π hz hπ
  refine ⟨a, g, ?_, hg, ?_⟩
  · rw [ha, Category.assoc, ← Category.assoc r, hr, ← Category.assoc, ← Category.assoc,
      biprod.inr_snd, Category.id_comp]
  obtain ⟨e, he⟩ := exists_opcyclesTruncationIso (𝟙 T) (by rw [id_f]; infer_instance) (by rw [id_f]; infer_instance)
  have he' : πT.f (-1) ≫ e.hom = T.pOpcycles (-1) := by simpa [πT] using he
  have hq : (inl φ).v 0 (-1) rfl ≫ q.f (-1) = (inl u).v 0 (-1) rfl := by simp [q]
  have hb := hk (a.f (-1) ≫ e.hom) (by
    rw [← Category.assoc (πH.f _), ← comp_f, ha, comp_f, Category.assoc, he',
      ← Category.assoc, hq])
  apply (cancel_mono ((T.truncGE (-1)).homologyι (-1))).mp
  rw [Category.assoc, hv, Category.assoc, homologyι_naturality]
  simp only [comp_f, Category.assoc]
  have ee : e.hom ≫ opcyclesMap πT (-1) = (T.truncGE (-1)).pOpcycles (-1) := by
    have hE : Epi (πT.f (-1)) := by
      rw [← Iso.eq_comp_inv] at he'
      rw [he']
      infer_instance
    rw [← cancel_epi (πT.f (-1)), ← Category.assoc, he', p_opcyclesMap]
  simpa only [Category.assoc, ee] using congrArg (fun x => x ≫ opcyclesMap πT (-1)) hb
end HodgeAtoms.Stack

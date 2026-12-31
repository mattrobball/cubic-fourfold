module
import TauCeti.CategoryTheory.Preadditive.IsIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cone_lift

public section
open CategoryTheory CategoryTheory.Limits CochainComplex CochainComplex.mappingCone
namespace HodgeAtoms.Stack

/-- A common resolution of the tower quotient and signed transfer cone intertwines the middle inclusions in all degrees and records the shifted homotopy term. -/
theorem exists_coneRelationRoofWithInclusion {E : Type*} [Category* E] [Abelian E]
    {A X Y Z : CochainComplex E ℤ} {S : ShortComplex (CochainComplex E ℤ)}
    (hS : S.ShortExact) (u : X ⟶ Y) (i : A ≅ S.X₁) (e : X ≅ A)
    (b : S.X₂ ⟶ Y) (r : S.X₃ ⟶ Z) [QuasiIso b] [QuasiIso r]
    {f g : A ⟶ Y} (H : Homotopy f g)
    (hf : f = i.hom ≫ S.f ≫ b) (hg : u = e.hom ≫ g) :
    let v := i.hom ≫ S.f
    ∃ (q : mappingCone v ⟶ Z) (t : mappingCone v ⟶ mappingCone (-u)),
      QuasiIso q ∧ QuasiIso t ∧
      inr v ≫ q = S.g ≫ r ∧ inr v ≫ t = b ≫ inr (-u) ∧
      (inl v).v 0 (-1) rfl ≫ q.f (-1) = 0 ∧
      (inr v).f (-1) ≫ q.f (-1) = (S.g ≫ r).f (-1) ∧
      (inl v).v 0 (-1) rfl ≫ t.f (-1) =
        -(e.inv.f 0 ≫ (inl (-u)).v 0 (-1) rfl) + H.hom 0 (-1) ≫ (inr (-u)).f (-1) ∧
      (inr v).f (-1) ≫ t.f (-1) = b.f (-1) ≫ (inr (-u)).f (-1) := by
  intro v
  have h₀ : v ≫ 𝟙 _ = i.hom ≫ S.f := Category.comp_id _
  obtain ⟨q, hq, qr, ql⟩ := exists_coneHomotopyQuotient hS v i.hom (𝟙 _) r (Homotopy.ofEq h₀)
  have h₁ : v ≫ b = f := (Category.assoc _ _ _).trans hf.symm
  have h₂ : g = (-e.inv) ≫ (-u) := by
    rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, hg, e.inv_hom_id_assoc]
  let h := ((Homotopy.ofEq h₁).trans H).trans (Homotopy.ofEq h₂)
  rw [Category.id_comp] at qr
  have ht : inr v ≫ mapOfHomotopy h = b ≫ inr (-u) := by
    ext n
    exact inr_f_mapOfHomotopy_f h n
  refine ⟨q, mapOfHomotopy h, hq, inferInstance, qr, ht, ?_, ?_, ?_, inr_f_mapOfHomotopy_f h _⟩
  · rw [ql]
    simp
  · exact congrArg (fun a => a.f (-1)) qr
  · rw [inl_v_mapOfHomotopy_f]
    simp [h, Preadditive.neg_comp]

/-- The cone of the negative transfer and the quotient of the tower have
a common resolution. The two summand formulas record the sign of the
source and the homotopy contribution to the target. -/
theorem exists_coneRelationRoof {E : Type*} [Category* E] [Abelian E]
    {A X Y Z : CochainComplex E ℤ} {S : ShortComplex (CochainComplex E ℤ)}
    (hS : S.ShortExact) (u : X ⟶ Y) (i : A ≅ S.X₁) (e : X ≅ A)
    (b : S.X₂ ⟶ Y) (r : S.X₃ ⟶ Z) [QuasiIso b] [QuasiIso r]
    {f g : A ⟶ Y} (H : Homotopy f g)
    (hf : f = i.hom ≫ S.f ≫ b) (hg : u = e.hom ≫ g) :
    let v := i.hom ≫ S.f
    ∃ (q : mappingCone v ⟶ Z) (t : mappingCone v ⟶ mappingCone (-u)),
      QuasiIso q ∧ QuasiIso t ∧
      (inl v).v 0 (-1) rfl ≫ q.f (-1) = 0 ∧
      (inr v).f (-1) ≫ q.f (-1) = (S.g ≫ r).f (-1) ∧
      (inl v).v 0 (-1) rfl ≫ t.f (-1) =
        -(e.inv.f 0 ≫ (inl (-u)).v 0 (-1) rfl) + H.hom 0 (-1) ≫ (inr (-u)).f (-1) ∧
      (inr v).f (-1) ≫ t.f (-1) = b.f (-1) ≫ (inr (-u)).f (-1) := by
  intro v
  obtain ⟨q, t, hq, ht, _, _, h⟩ := exists_coneRelationRoofWithInclusion hS u i e b r H hf hg
  exact ⟨q, t, hq, ht, h⟩
end HodgeAtoms.Stack

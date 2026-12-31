module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bridge_change
public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Compare one chart to the conormal of a common refinement, leaving
the common cotangent object in place for comparison with the second chart. -/
theorem bigJFixed_bridge_overlap {A B C D : Type*}
    [Category A] [Category B] [Category C] [Category D]
    (L : A ⥤ B) (H : A ⥤ C) (P : B ⥤ D) (Q : C ⥤ D)
    (χ : H ⋙ Q ≅ L ⋙ P)
    {I M : A} {I' M' : C} {N J : B} {J' : D}
    (E : N ⟶ J) (F : L.obj I ⟶ J) [IsIso E] [IsIso F]
    (F' : Q.obj I' ⟶ J') [IsIso F']
    (k : N ≅ L.obj M) (a : I ⟶ M) (a' : I' ⟶ M') [IsIso a']
    (hk : F ≫ inv E ≫ k.hom = L.map a)
    (r : H.obj I ⟶ I') (c : H.obj M ⟶ M')
    (hr : r ≫ a' = H.map a ≫ c)
    (v : P.obj J ⟶ J')
    (hF : Q.map r ≫ F' = χ.hom.app I ≫ P.map F ≫ v) :
    χ.hom.app M ≫ P.map k.inv ≫ P.map E ≫ v ≫ inv F' ≫ Q.map a' = Q.map c := by
  let k' := (asIso F').symm ≪≫ Q.mapIso (asIso a')
  have h : F' ≫ inv (𝟙 J') ≫ k'.hom = Q.map a' := by simp [k']
  have eq := bigJFixed_bridge_change L H P Q χ E F (𝟙 J') F' k k' a a' hk h r c hr
    (P.map E ≫ v) v (Category.comp_id _) hF
  have w := congrArg (fun z => z ≫ k'.hom) eq
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id] at w
  exact w
end HodgeAtoms.Stack

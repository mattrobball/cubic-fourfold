module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_pair
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- The unshifted comparison is the pullback of the chart isomorphism
followed by the counit and the map of smooth coefficients. -/
theorem bigJFixed_site_explicit
    {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
    [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ] [HasShift F ℤ]
    {U : C ⥤ D} {R : D ⥤ C} (A : U ⊣ R) (W : D ⥤ E) (S : E ⥤ F)
    [U.CommShift ℤ] [R.CommShift ℤ] [A.CommShift ℤ] [W.CommShift ℤ] [S.CommShift ℤ]
    {K L : C} {M G P Z : D} {N J Q Z' : E} {K' L' : F}
    (k : K ≅ R.obj M) (l : L ≅ R.obj G)
    (k' : K' ≅ S.obj N) (l' : L' ≅ S.obj J)
    (a : K ⟶ L) (a' : K' ⟶ L')
    (α : M ⟶ G) (β : N ⟶ J) (i : W.obj M ≅ N) (f : W.obj G ⟶ J)
    (ha : a ≫ l.hom = k.hom ≫ R.map α) (ha' : a' ≫ l'.hom = k'.hom ≫ S.map β)
    (hi : W.map α ≫ f = i.hom ≫ β)
    (b : R.obj P ⟶ K⟦(1 : ℤ)⟧) (b' : S.obj Q ⟶ K'⟦(1 : ℤ)⟧)
    (u : M⟦(1 : ℤ)⟧ ⟶ Z) (v : N⟦(1 : ℤ)⟧ ⟶ Z') [IsIso (S.map v)]
    (d : P ⟶ Z) (e : Q ⟶ Z')
    (hb : b ≫ (k.hom⟦(1 : ℤ)⟧' ≫ (R.commShiftIso 1).inv.app M) ≫ R.map u = R.map d)
    (hb' : b' ≫ (k'.hom⟦(1 : ℤ)⟧' ≫ (S.commShiftIso 1).inv.app N) ≫ S.map v = S.map e)
    (g : W.obj P ⟶ Q) (h : W.obj Z ⟶ Z')
    (hd : W.map d ≫ h = g ≫ e)
    (hu : W.map u ≫ h = ((W.commShiftIso 1).hom.app M ≫ i.hom⟦(1 : ℤ)⟧') ≫ v)
    [IsIso (A.counit.app (M⟦(1 : ℤ)⟧))] :
    let T := U ⋙ W ⋙ S
    let m := S.map (W.map (A.counit.app P) ≫ g)
    let n := S.map (W.map (U.map l.hom) ≫ W.map (A.counit.app G) ≫ f) ≫ l'.inv
    let t := T.map k.hom ≫ S.map (W.map (A.counit.app M) ≫ i.hom) ≫ k'.inv
    IsIso t ∧ T.map b ≫ (T.commShiftIso 1).hom.app K ≫ t⟦(1 : ℤ)⟧' = m ≫ b' ∧
      t ≫ a' = T.map a ≫ n := by
  intro T m n t
  have hx : 𝟙 K ≫ k.hom = k.hom ≫ R.map (𝟙 M) := by simp
  have hy : 𝟙 K' ≫ k'.hom = k'.hom ≫ S.map (𝟙 N) := by simp
  have hz : W.map (𝟙 M) ≫ i.hom = i.hom ≫ 𝟙 N := by simp
  obtain ⟨j,hj,he⟩ := bigJFixed_site_pair A W S k k k' k' (𝟙 K) (𝟙 K') (𝟙 M) (𝟙 N) i
    i.hom hx hy hz b b' u v d e hb hb' g h hd hu
  have ej : j.hom = (T.commShiftIso 1).hom.app K ≫ t⟦(1 : ℤ)⟧' := by
    unfold t
    erw [CategoryTheory.Functor.map_id, Category.comp_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at he
    rw [he, S.map_comp (W.map (U.map k.hom)), Category.assoc]
    rfl
  refine ⟨?_, by rw [← ej]; exact hj, ?_⟩
  · have hi : IsIso ((T.commShiftIso 1).hom.app K ≫ t⟦(1 : ℤ)⟧') := ej ▸ (inferInstance : IsIso j.hom)
    have ht := IsIso.of_isIso_comp_left ((T.commShiftIso 1).hom.app K) (t⟦(1 : ℤ)⟧')
    exact isIso_of_reflects_iso t (shiftFunctor _ (1 : ℤ))
  · apply (cancel_mono l'.hom).mp
    simp only [t, n, Category.assoc, l'.inv_hom_id, Category.comp_id, ha', k'.inv_hom_id_assoc]
    rw [S.map_comp (W.map (U.map l.hom))]
    change _ = T.map a ≫ T.map l.hom ≫ _
    rw [← T.map_comp_assoc, ha, T.map_comp, Category.assoc]
    dsimp only [T, Functor.comp_map]
    simp only [← S.map_comp, Category.assoc, ← hi]
    erw [← Category.assoc (W.map (U.map (R.map α))), ← W.map_comp, A.counit_naturality α, W.map_comp, Category.assoc]

end HodgeAtoms.Stack

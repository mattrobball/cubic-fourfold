module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shifted_counit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.direct_tower

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- The shifted smooth term of a tower has a single comparison preserving
both the connecting map and the shifted first arrow. -/
theorem bigJFixed_site_pair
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
    ∃ j : T.obj (K⟦(1 : ℤ)⟧) ≅ K'⟦(1 : ℤ)⟧,
      T.map b ≫ j.hom = m ≫ b' ∧
      j.hom ≫ a'⟦(1 : ℤ)⟧' = T.map (a⟦(1 : ℤ)⟧') ≫ (T.commShiftIso 1).hom.app L ≫ n⟦(1 : ℤ)⟧' := by
  intro T m n
  let x := (shiftFunctor _ (1 : ℤ)).mapIso k ≪≫ ((R.commShiftIso 1).app M).symm
  let y := (shiftFunctor _ (1 : ℤ)).mapIso k' ≪≫ ((S.commShiftIso 1).app N).symm
  let w := (W.commShiftIso 1).app M ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso i
  let j := T.mapIso x ≪≫ S.mapIso (W.mapIso (asIso (A.counit.app (M⟦(1 : ℤ)⟧))) ≪≫ w) ≪≫ y.symm
  have hq := bigJFixed_direct_tower A W S b b' x y u v d e hb hb' g w h hd hu
  refine ⟨j, ?_, ?_⟩
  · simpa only [j, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_hom,
      Category.assoc, ← S.map_comp] using hq
  unfold n
  have he := bigJFixed_shifted_counit A W S a k.hom l.hom α β i.hom f ha hi
  apply (cancel_mono (l'.hom⟦(1 : ℤ)⟧')).mp
  simp only [
    Category.assoc, ← Functor.map_comp, l'.inv_hom_id, Category.comp_id, ha']
  dsimp only [j, x, y, w, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom,
    Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv, Iso.app_hom]
  simp only [Category.assoc, ← Functor.map_comp, k'.inv_hom_id_assoc]
  rw [S.map_comp (W.map (U.map l.hom))]
  exact he

end HodgeAtoms.Stack

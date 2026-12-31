module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shifted_counit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.direct_tower

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- A comparison of the two site towers transports the absolute source
triangle with its prescribed relative and absolute obstruction arrows. -/
theorem bigJFixed_site_source
    {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
    [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ] [HasShift F ℤ]
    [Preadditive C] [Preadditive F] [HasZeroObject C] [HasZeroObject F]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor F n).Additive]
    [Pretriangulated C] [Pretriangulated F]
    {U : C ⥤ D} {R : D ⥤ C} (A : U ⊣ R) (W : D ⥤ E) (S : E ⥤ F)
    [U.CommShift ℤ] [R.CommShift ℤ] [A.CommShift ℤ] [W.CommShift ℤ] [S.CommShift ℤ]
    [(U ⋙ W ⋙ S).IsTriangulated] [(U ⋙ W ⋙ S).Additive]
    (H : C ⥤ F) (θ : H ⟶ U ⋙ W ⋙ S)
    {X Y K L : C} {M G P Z : D} {N J Q Z' : E} {K' L' : F}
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
    [IsIso (A.counit.app (M⟦(1 : ℤ)⟧))] [IsIso (θ.app X)] [IsIso (θ.app Y)]
    (r : X ⟶ L) (z : Y ⟶ R.obj P) (p : X ⟶ Y) (c : K⟦(1 : ℤ)⟧ ⟶ X⟦(1 : ℤ)⟧)
    (ht : Triangle.mk p (z ≫ b) c ∈ distTriang _)
    (hc : c ≫ r⟦(1 : ℤ)⟧' = -a⟦(1 : ℤ)⟧') :
    let m := θ.app (R.obj P) ≫ S.map (W.map (A.counit.app P) ≫ g)
    let n := θ.app L ≫ S.map (W.map (U.map l.hom) ≫ W.map (A.counit.app G) ≫ f) ≫ l'.inv
    ∃ δ : K'⟦(1 : ℤ)⟧ ⟶ (H.obj X)⟦(1 : ℤ)⟧,
      Triangle.mk (H.map p) ((H.map z ≫ m) ≫ b') δ ∈ distTriang _ ∧
      δ ≫ (H.map r ≫ n)⟦(1 : ℤ)⟧' = -a'⟦(1 : ℤ)⟧' := by
  let T := U ⋙ W ⋙ S
  let x := (shiftFunctor _ (1 : ℤ)).mapIso k ≪≫ ((R.commShiftIso 1).app M).symm
  let y := (shiftFunctor _ (1 : ℤ)).mapIso k' ≪≫ ((S.commShiftIso 1).app N).symm
  let w := (W.commShiftIso 1).app M ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso i
  let j := T.mapIso x ≪≫ S.mapIso (W.mapIso (asIso (A.counit.app (M⟦(1 : ℤ)⟧))) ≪≫ w) ≪≫ y.symm
  have hq := bigJFixed_direct_tower A W S b b' x y u v d e hb hb' g w h hd hu
  refine bigJFixed_site_triangle H T θ ht r _ hc j _ _ b' _ hq ?_
  have he := bigJFixed_shifted_counit A W S a k.hom l.hom α β i.hom f ha hi
  apply (cancel_mono (l'.hom⟦(1 : ℤ)⟧')).mp
  simp only [Functor.map_neg, Preadditive.comp_neg, Preadditive.neg_comp, neg_inj,
    Category.assoc, ← Functor.map_comp, l'.inv_hom_id, Category.comp_id, ha']
  dsimp only [j, x, y, w, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom,
    Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv, Iso.app_hom]
  simp only [Category.assoc, ← Functor.map_comp, k'.inv_hom_id_assoc]
  rw [S.map_comp (W.map (U.map l.hom))]
  exact he.symm

end HodgeAtoms.Stack

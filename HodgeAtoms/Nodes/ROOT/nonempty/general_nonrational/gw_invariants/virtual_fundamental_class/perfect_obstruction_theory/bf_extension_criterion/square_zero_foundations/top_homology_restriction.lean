module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology

/-!
# Restriction of a map to a single module sheaf through its top homology

A map from a derived pullback to a single module sheaf is given by its value on the top homology. For a square of
ringed topoi, the values of a map and of its restriction are compared, when the two values are built from the
values of maps in the next lower degree.
-/

public section

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- The diagram chase for the restriction of a class, in the category of modules over the last topos. -/
private theorem topHomology_chase {MY MT MZ MU : Type*} [Category MY] [Category MT] [Category MZ] [Category MU]
    (Ft : MY ⥤ MT) (Fa : MT ⥤ MU) (Fm : MY ⥤ MZ) (Fs : MZ ⥤ MU) (κ : Ft ⋙ Fa ≅ Fm ⋙ Fs)
    {l d : MY} (o : l ⟶ d) {tl td : MT} (τtl : tl ⟶ Ft.obj l) (τtd : td ≅ Ft.obj d)
    {atl atd : MU} (τal : atl ⟶ Fa.obj tl) (τad : atd ≅ Fa.obj td)
    {ml md : MZ} (τml : ml ≅ Fm.obj l) (τmd : md ≅ Fm.obj d)
    {sml smd : MU} (τsl : sml ⟶ Fs.obj ml) (τsd : smd ≅ Fs.obj md)
    {l' d' : MZ} (o' : l' ⟶ d') {sl' sd' : MU} (τsl' : sl' ⟶ Fs.obj l') (τsd' : sd' ≅ Fs.obj d')
    (φ : ml ⟶ l') (φd : md ⟶ d') (sφ : sml ⟶ sl') (sφd : smd ⟶ sd')
    (n₁ : sφ ≫ τsl' = τsl ≫ Fs.map φ) (n₂ : sφd ≫ τsd'.hom = τsd.hom ≫ Fs.map φd)
    (kl : atl ⟶ sml) (kd : atd ⟶ smd)
    (hl : kl ≫ τsl ≫ Fs.map τml.hom = τal ≫ Fa.map τtl ≫ κ.hom.app l)
    (hd : kd ≫ τsd.hom ≫ Fs.map τmd.hom = τad.hom ≫ Fa.map τtd.hom ≫ κ.hom.app d)
    (N : τml.inv ≫ φ ≫ o' = Fm.map o ≫ τmd.inv ≫ φd)
    {k : MT} {ak k₁ : MU} (c : k ⟶ tl) (ac : ak ⟶ atl) (τak : ak ⟶ Fa.obj k) (n₃ : ac ≫ τal = τak ≫ Fa.map c)
    (c₁ : k₁ ⟶ sl') (e : ak ⟶ k₁) (sq : ac ≫ kl ≫ sφ = e ≫ c₁)
    {j : MT} {j₁ : MU} (α : td ⟶ j) (α₁ : sd' ⟶ j₁) (r : Fa.obj j ⟶ j₁)
    (pr : τad.hom ≫ Fa.map α ≫ r = kd ≫ sφd ≫ α₁) :
    τak ≫ Fa.map (c ≫ τtl ≫ Ft.map o ≫ τtd.inv ≫ α) ≫ r =
      e ≫ c₁ ≫ τsl' ≫ Fs.map o' ≫ τsd'.inv ≫ α₁ := by
  have hα : Fa.map α ≫ r = τad.inv ≫ kd ≫ sφd ≫ α₁ := by rw [Iso.eq_inv_comp, pr]
  have hκ : Fa.map (Ft.map o) ≫ κ.hom.app d = κ.hom.app l ≫ Fs.map (Fm.map o) := κ.hom.naturality o
  have hkd : Fa.map τtd.inv ≫ τad.inv ≫ kd = κ.hom.app d ≫ Fs.map τmd.inv ≫ τsd.inv := by
    have h := congrArg (fun z => Fa.map τtd.inv ≫ τad.inv ≫ z ≫ Fs.map τmd.inv ≫ τsd.inv) hd
    simp only [Category.assoc, Iso.inv_hom_id_assoc] at h
    rw [← Fs.map_comp_assoc, Iso.hom_inv_id, Fs.map_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id,
      ← Fa.map_comp_assoc, Iso.inv_hom_id, Fa.map_id, Category.id_comp] at h
    exact h
  have hφd : τsd.inv ≫ sφd = Fs.map φd ≫ τsd'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← n₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hN : Fs.map τml.hom ≫ Fs.map (Fm.map o) ≫ Fs.map τmd.inv ≫ Fs.map φd = Fs.map φ ≫ Fs.map o' := by
    rw [← Fs.map_comp, ← Fs.map_comp, ← Fs.map_comp, ← Fs.map_comp, ← N, Iso.hom_inv_id_assoc]
  calc
    _ = τak ≫ Fa.map c ≫ Fa.map τtl ≫ Fa.map (Ft.map o) ≫ Fa.map τtd.inv ≫ Fa.map α ≫ r := by
      simp only [Functor.map_comp, Category.assoc]
    _ = ac ≫ τal ≫ Fa.map τtl ≫ Fa.map (Ft.map o) ≫ (Fa.map τtd.inv ≫ τad.inv ≫ kd) ≫ sφd ≫ α₁ := by
      rw [← reassoc_of% n₃, hα]; simp only [Category.assoc]
    _ = ac ≫ (τal ≫ Fa.map τtl ≫ κ.hom.app l) ≫ Fs.map (Fm.map o) ≫ Fs.map τmd.inv ≫ (τsd.inv ≫ sφd) ≫ α₁ := by
      rw [hkd]; simp only [Category.assoc]; rw [reassoc_of% hκ]
    _ = ac ≫ kl ≫ τsl ≫ (Fs.map τml.hom ≫ Fs.map (Fm.map o) ≫ Fs.map τmd.inv ≫ Fs.map φd) ≫ τsd'.inv ≫ α₁ := by
      rw [← hl, hφd]; simp only [Category.assoc]
    _ = (ac ≫ kl ≫ sφ) ≫ τsl' ≫ Fs.map o' ≫ τsd'.inv ≫ α₁ := by
      rw [hN]; simp only [Category.assoc]; rw [reassoc_of% n₁]
    _ = _ := by rw [sq, Category.assoc]

variable {Cy Ct Cz Cu : Type w} [SmallCategory.{w} Cy] [SmallCategory.{w} Ct] [SmallCategory.{w} Cz]
  [SmallCategory.{w} Cu] {Jy : GrothendieckTopology Cy} {Jt : GrothendieckTopology Ct}
  {Jz : GrothendieckTopology Cz} {Ju : GrothendieckTopology Cu}
  {Y : Sheaf Jy CommRingCat.{w}} {T : Sheaf Jt CommRingCat.{w}} {Z : Sheaf Jz CommRingCat.{w}}
  {U : Sheaf Ju CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Y))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf Z))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf U))]

/-- **Restriction of a class given by its value on the top homology.** The class `d` has the value obtained from
`c`, the map `o` and the value of `α` in the next lower degree, and similarly for `d₁`. If `c₁` and `α₁` are the
restrictions of `c` and `α`, then `d₁` is the restriction of `d`. -/
theorem topHomologyClass_restriction (t : Sheaf.RingedToposMorphism Y T) (a : Sheaf.RingedToposMorphism T U)
    (m : Sheaf.RingedToposMorphism Y Z) (s : Sheaf.RingedToposMorphism Z U)
    (κ : modulePullback Y T t ⋙ modulePullback T U a ≅ modulePullback Y Z m ⋙ modulePullback Z U s)
    {L D : DerivedCategory (SheafOfModules.{w} (ringCatSheaf Y))}
    {L' D' : DerivedCategory (SheafOfModules.{w} (ringCatSheaf Z))}
    (hL : L.IsLE 0) (hD : D.IsLE (-1)) (hL' : L'.IsLE 0) (hD' : D'.IsLE (-1))
    (htL : ((ringedToposTotalLeftPullback Y T t).obj L).IsLE 0)
    (htD : ((ringedToposTotalLeftPullback Y T t).obj D).IsLE (-1))
    (hmL : ((ringedToposTotalLeftPullback Y Z m).obj L).IsLE 0)
    (hmD : ((ringedToposTotalLeftPullback Y Z m).obj D).IsLE (-1))
    (hsD' : ((ringedToposTotalLeftPullback Z U s).obj D').IsLE (-1))
    (o : (DerivedCategory.homologyFunctor _ 0).obj L ⟶ (DerivedCategory.homologyFunctor _ (-1)).obj D)
    (o' : (DerivedCategory.homologyFunctor _ 0).obj L' ⟶ (DerivedCategory.homologyFunctor _ (-1)).obj D')
    (φ : (ringedToposTotalLeftPullback Y Z m).obj L ⟶ L') (φd : (ringedToposTotalLeftPullback Y Z m).obj D ⟶ D')
    (N : (derivedPullbackTopHomologyIso m L 0 hL).inv ≫ (DerivedCategory.homologyFunctor _ 0).map φ ≫ o' =
      (modulePullback Y Z m).map o ≫ (derivedPullbackTopHomologyIso m D (-1) hD).inv ≫
        (DerivedCategory.homologyFunctor _ (-1)).map φd)
    (kl : (ringedToposTotalLeftPullback T U a).obj ((ringedToposTotalLeftPullback Y T t).obj L) ⟶
      (ringedToposTotalLeftPullback Z U s).obj ((ringedToposTotalLeftPullback Y Z m).obj L))
    (kd : (ringedToposTotalLeftPullback T U a).obj ((ringedToposTotalLeftPullback Y T t).obj D) ⟶
      (ringedToposTotalLeftPullback Z U s).obj ((ringedToposTotalLeftPullback Y Z m).obj D))
    (hkl : (DerivedCategory.homologyFunctor _ 0).map kl ≫ (derivedPullbackTopHomologyIso s _ 0 hmL).hom ≫
        (modulePullback Z U s).map (derivedPullbackTopHomologyIso m L 0 hL).hom =
      (derivedPullbackTopHomologyIso a _ 0 htL).hom ≫
        (modulePullback T U a).map (derivedPullbackTopHomologyIso t L 0 hL).hom ≫ κ.hom.app _)
    (hkd : (DerivedCategory.homologyFunctor _ (-1)).map kd ≫ (derivedPullbackTopHomologyIso s _ (-1) hmD).hom ≫
        (modulePullback Z U s).map (derivedPullbackTopHomologyIso m D (-1) hD).hom =
      (derivedPullbackTopHomologyIso a _ (-1) htD).hom ≫
        (modulePullback T U a).map (derivedPullbackTopHomologyIso t D (-1) hD).hom ≫ κ.hom.app _)
    {K : DerivedCategory (SheafOfModules.{w} (ringCatSheaf T))} (hK : K.IsLE 0)
    {K₁ : DerivedCategory (SheafOfModules.{w} (ringCatSheaf U))} (hK₁ : K₁.IsLE 0)
    (c : K ⟶ (ringedToposTotalLeftPullback Y T t).obj L) (c₁ : K₁ ⟶ (ringedToposTotalLeftPullback Z U s).obj L')
    (e : (ringedToposTotalLeftPullback T U a).obj K ≅ K₁)
    (sq : (ringedToposTotalLeftPullback T U a).map c ≫ kl ≫ (ringedToposTotalLeftPullback Z U s).map φ =
      e.hom ≫ c₁)
    {I : SheafOfModules.{w} (ringCatSheaf T)} {I₁ : SheafOfModules.{w} (ringCatSheaf U)}
    (r : (modulePullback T U a).obj I ⟶ I₁)
    (α : (ringedToposTotalLeftPullback Y T t).obj D ⟶ (DerivedCategory.singleFunctor _ (-1)).obj I)
    (α₁ : (ringedToposTotalLeftPullback Z U s).obj D' ⟶ (DerivedCategory.singleFunctor _ (-1)).obj I₁)
    (pr : (ringedToposTotalLeftPullback T U a).map α ≫ ringedToposSinglePullbackComparison a (-1) I ≫
        (DerivedCategory.singleFunctor _ (-1)).map r =
      kd ≫ (ringedToposTotalLeftPullback Z U s).map φd ≫ α₁)
    (d : K ⟶ (DerivedCategory.singleFunctor _ 0).obj I) (d₁ : K₁ ⟶ (DerivedCategory.singleFunctor _ 0).obj I₁)
    (hd : homologyToSingleAddEquiv K 0 hK I d =
      (DerivedCategory.homologyFunctor _ 0).map c ≫ (derivedPullbackTopHomologyIso t L 0 hL).hom ≫
        (modulePullback Y T t).map o ≫ (derivedPullbackTopHomologyIso t D (-1) hD).inv ≫
          homologyToSingleAddEquiv _ (-1) htD I α)
    (hd₁ : homologyToSingleAddEquiv K₁ 0 hK₁ I₁ d₁ =
      (DerivedCategory.homologyFunctor _ 0).map c₁ ≫ (derivedPullbackTopHomologyIso s L' 0 hL').hom ≫
        (modulePullback Z U s).map o' ≫ (derivedPullbackTopHomologyIso s D' (-1) hD').inv ≫
          homologyToSingleAddEquiv _ (-1) hsD' I₁ α₁) :
    e.inv ≫ (ringedToposTotalLeftPullback T U a).map d ≫ ringedToposSinglePullbackComparison a 0 I ≫
      (DerivedCategory.singleFunctor _ 0).map r = d₁ := by
  have haK := (derivedPullbackTopHomology_isIso a K 0 hK).choose
  have haD := (derivedPullbackTopHomology_isIso a _ (-1) htD).choose
  have hsD := (derivedPullbackTopHomology_isIso s _ (-1) hmD).choose
  have val : ∀ {M : DerivedCategory (SheafOfModules.{w} (ringCatSheaf T))} (n : ℤ) (hM : M.IsLE n)
      (haM : ((ringedToposTotalLeftPullback T U a).obj M).IsLE n)
      (x : M ⟶ (DerivedCategory.singleFunctor _ n).obj I),
      homologyToSingleAddEquiv _ n haM I₁ ((ringedToposTotalLeftPullback T U a).map x ≫
          ringedToposSinglePullbackComparison a n I ≫ (DerivedCategory.singleFunctor _ n).map r) =
        (derivedPullbackTopHomologyIso a M n hM).hom ≫
          (modulePullback T U a).map (homologyToSingleAddEquiv M n hM I x) ≫ r := by
    intro M n hM haM x
    refine (congrArg _ (Category.assoc _ _ _).symm).trans
      ((homologyToSingleAddEquiv_comp_single n haM _ r).trans ?_)
    exact (congrArg (· ≫ r) (homologyToSingleAddEquiv_pullback a n hM haM x)).trans (Category.assoc _ _ _)
  have hpr := congrArg (homologyToSingleAddEquiv _ (-1) haD I₁) pr
  rw [val (-1) htD haD α, homologyToSingleAddEquiv_comp hsD haD I₁ kd _,
    homologyToSingleAddEquiv_comp hsD' hsD I₁ _ α₁] at hpr
  have hsq := congrArg (DerivedCategory.homologyFunctor _ 0).map sq
  simp only [Functor.map_comp] at hsq
  have key := topHomology_chase (modulePullback Y T t) (modulePullback T U a) (modulePullback Y Z m)
    (modulePullback Z U s) κ o _ (derivedPullbackTopHomologyIso t D (-1) hD) _
    (derivedPullbackTopHomologyIso a _ (-1) htD) (derivedPullbackTopHomologyIso m L 0 hL)
    (derivedPullbackTopHomologyIso m D (-1) hD) _ (derivedPullbackTopHomologyIso s _ (-1) hmD) o' _
    (derivedPullbackTopHomologyIso s D' (-1) hD') _ _ _ _
    (derivedPullbackTopHomologyIso_naturality s φ 0 hmL hL')
    (derivedPullbackTopHomologyIso_naturality s φd (-1) hmD hD') _ _ hkl hkd N _ _ _
    (derivedPullbackTopHomologyIso_naturality a c 0 hK htL) _ _ hsq _ _ r hpr
  rw [Iso.inv_comp_eq]
  apply (homologyToSingleAddEquiv _ 0 haK I₁).injective
  rw [val 0 hK haK d, homologyToSingleAddEquiv_comp hK₁ haK I₁ e.hom d₁, hd, hd₁]
  exact key

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Scheme.Modules

/-- On pulled-back sections, the canonical map from the pullback of an ideal sheaf to the ideal of the
inverse image is the pullback of functions. -/
theorem sheafι_pullbackSheafHom_app_pullbackSections {A B : Scheme.{u}} (g : B ⟶ A)
    (K : A.IdealSheafData) (U : A.Opens) (s : Γ(K.sheaf, U)) :
    (K.comap g).sheafι.app (g ⁻¹ᵁ U) ((K.pullbackSheafHom g).app _ (g.pullbackSections _ U s)) =
      g.app U (K.sheafι.app U s) := by
  rw [Scheme.Hom.pullbackSections_apply, Scheme.IdealSheafData.pullbackSheafHom_app_unit_app,
    Scheme.IdealSheafData.sheafι_app_sectionMk]

/-- A map from the pullback of an ideal sheaf which is given by pullback of functions is so on every
smaller open set. -/
theorem sheafι_app_pullbackSectionsLE {A B : Scheme.{u}} (w : B ⟶ A) (I : A.IdealSheafData)
    (I' : B.IdealSheafData) (δ : (Scheme.Modules.pullback w).obj I.sheaf ⟶ I'.sheaf)
    (hδ : ∀ (U : A.Opens) (s : Γ(I.sheaf, U)),
      I'.sheafι.app (w ⁻¹ᵁ U) (δ.app _ (w.pullbackSections _ U s)) = w.app U (I.sheafι.app U s))
    (U : A.Opens) (W : B.Opens) (hW : W ≤ w ⁻¹ᵁ U) (s : Γ(I.sheaf, U)) :
    I'.sheafι.app W (δ.app W (w.pullbackSectionsLE I.sheaf U W hW s)) =
      w.appLE U W hW (I.sheafι.app U s) := by
  have h1 : δ.app W (w.pullbackSectionsLE I.sheaf U W hW s) =
      I'.sheaf.presheaf.map (homOfLE hW).op (δ.app _ (w.pullbackSections _ U s)) := by
    rw [Scheme.Hom.pullbackSectionsLE_apply]
    exact congr($(δ.mapPresheaf.naturality (homOfLE hW).op) (w.pullbackSections _ U s))
  rw [h1, Scheme.IdealSheafData.sheafι_app_map, hδ U s]
  rfl

/-- If the inverse image of an ideal lies in a second ideal, then pullback of functions is a map from the
pullback of the first ideal sheaf to the second. -/
theorem exists_pullback_sheaf_hom_of_comap_le {A B : Scheme.{u}} (w : B ⟶ A) (I : A.IdealSheafData)
    (I' : B.IdealSheafData) (h : I.comap w ≤ I') :
    ∃ δ : (Scheme.Modules.pullback w).obj I.sheaf ⟶ I'.sheaf,
      ∀ (U : A.Opens) (s : Γ(I.sheaf, U)),
        I'.sheafι.app (w ⁻¹ᵁ U) (δ.app _ (w.pullbackSections _ U s)) =
          w.app U (I.sheafι.app U s) := by
  refine ⟨I.pullbackSheafHom w ≫ (I.comap w).sheafHomOfLE h, fun U s => ?_⟩
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  exact ((I.comap w).sheafι_app_sheafHomOfLE_app h _ _).trans
    (sheafι_pullbackSheafHom_app_pullbackSections w I U s)

/-- A map from the pullback of an ideal sheaf whose composite with the inclusion is the canonical one is
given by pullback of functions. -/
theorem sheafι_app_pullbackSections_of_comp_sheafι {A B : Scheme.{u}} (w : B ⟶ A)
    (I : A.IdealSheafData) (I' : B.IdealSheafData)
    (κ : (Scheme.Modules.pullback w).obj I.sheaf ⟶ I'.sheaf)
    (hκ : κ ≫ I'.sheafι = I.pullbackSheafHom w ≫ (I.comap w).sheafι)
    (U : A.Opens) (s : Γ(I.sheaf, U)) :
    I'.sheafι.app (w ⁻¹ᵁ U) (κ.app _ (w.pullbackSections _ U s)) =
      w.app U (I.sheafι.app U s) := by
  have h := congrArg (fun m => (Scheme.Modules.Hom.app m (w ⁻¹ᵁ U)) (w.pullbackSections _ U s)) hκ
  exact h.trans (sheafι_pullbackSheafHom_app_pullbackSections w I U s)

/-- Functions pulled back along the two sides of a commutative square agree. -/
theorem app_app_map_of_comp_eq {X Y Y' Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'}
    {g' : Y' ⟶ Z} (h : f ≫ g = f' ≫ g') (U : Z.Opens) (x : Γ(Z, U))
    (hU : f ⁻¹ᵁ (g ⁻¹ᵁ U) ≤ f' ⁻¹ᵁ (g' ⁻¹ᵁ U)) :
    X.presheaf.map (homOfLE hU).op (f'.app _ (g'.app U x)) = f.app _ (g.app U x) := by
  have key : ∀ (m m' : X ⟶ Z) (_ : m = m') (le : m ⁻¹ᵁ U ≤ m' ⁻¹ᵁ U),
      X.presheaf.map (homOfLE le).op (m'.app U x) = m.app U x := by
    rintro m _ rfl le
    rw [show (homOfLE le).op = 𝟙 _ from Subsingleton.elim _ _, X.presheaf.map_id]
    rfl
  exact key (f ≫ g) (f' ≫ g') h hU

/-- Regrouping a pullback along a composite `k = l ≫ w` and then applying a map `δ` of modules, on
pulled-back sections. -/
theorem pullback_regroup_app_pullbackSectionsLE {A A' B' : Scheme.{u}} {k : A ⟶ A'} {l : A ⟶ B'}
    {w : B' ⟶ A'} (e : k = l ≫ w) (M : A'.Modules) {N : B'.Modules}
    (δ : (Scheme.Modules.pullback w).obj M ⟶ N) (R : A'.Opens) (W : B'.Opens) (hW : W ≤ w ⁻¹ᵁ R)
    (O : A.Opens) (hO : O ≤ k ⁻¹ᵁ R) (hO' : O ≤ l ⁻¹ᵁ W) (a : Γ(M, R)) :
    ((pullbackCongr e).hom.app M ≫ (pullbackComp l w).inv.app M ≫
        (Scheme.Modules.pullback l).map δ).app O (k.pullbackSectionsLE M R O hO a) =
      l.pullbackSectionsLE N W O hO' (δ.app W (w.pullbackSectionsLE M R W hW a)) := by
  subst e
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Hom.pullbackSectionsLE_congr]
  exact Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE _ _ _ _ _ _ δ hO' a

/-- Regrouping a pullback along the two sides of a commutative square and then applying a map `φ` of
modules, on pulled-back sections. -/
theorem pullback_square_app_pullbackSectionsLE {A T A' T' : Scheme.{u}} {p : A ⟶ T} {i : T ⟶ T'}
    {k : A ⟶ A'} {r : A' ⟶ T'} (h : p ≫ i = k ≫ r) (M : T'.Modules) {N : A'.Modules}
    (φ : (Scheme.Modules.pullback r).obj M ⟶ N) (U : T'.Opens) (Z : T.Opens) (hZ : Z ≤ i ⁻¹ᵁ U)
    (R : A'.Opens) (hR : R ≤ r ⁻¹ᵁ U) (O : A.Opens) (hO : O ≤ p ⁻¹ᵁ Z) (hO' : O ≤ k ⁻¹ᵁ R)
    (s : Γ(M, U)) :
    ((pullbackComp p i).hom.app M ≫ (pullbackCongr h).hom.app M ≫ (pullbackComp k r).inv.app M ≫
        (Scheme.Modules.pullback k).map φ).app O
        (p.pullbackSectionsLE _ Z O hO (i.pullbackSectionsLE M U Z hZ s)) =
      k.pullbackSectionsLE N R O hO' (φ.app R (r.pullbackSectionsLE M U R hR s)) := by
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Hom.pullbackSectionsLE_comp_hom]
  exact pullback_regroup_app_pullbackSectionsLE h M φ U R hR O _ hO' s

/-- Change of ideal and of chart: the comparison of the ideal of the first thickening on a chart,
followed by the map to the ideal on the second chart, is the pullback of the map of ideals on the base
followed by the comparison for the second thickening. -/
theorem idealComparison_change {T T' T'' A A' B' : Scheme.{u}} (i : T ⟶ T') (i' : T ⟶ T'')
    (α : T'' ⟶ T') (ha : i' ≫ α = i) (K : T'.IdealSheafData) (K' : T''.IdealSheafData)
    (κ : (Scheme.Modules.pullback α).obj K.sheaf ⟶ K'.sheaf)
    (hκ : ∀ (U : T'.Opens) (s : Γ(K.sheaf, U)),
      K'.sheafι.app (α ⁻¹ᵁ U) (κ.app _ (α.pullbackSections _ U s)) = α.app U (K.sheafι.app U s))
    (p : A ⟶ T) (k : A ⟶ A') (r : A' ⟶ T') (h : k ≫ r = p ≫ i)
    (l : A ⟶ B') (r' : B' ⟶ T'') (h' : l ≫ r' = p ≫ i')
    (w : B' ⟶ A') (e : l ≫ w = k) (hr : w ≫ r = r' ≫ α)
    (δ : (Scheme.Modules.pullback w).obj (K.comap r).sheaf ⟶ (K'.comap r').sheaf)
    (hδ : ∀ (U : A'.Opens) (s : Γ((K.comap r).sheaf, U)),
      (K'.comap r').sheafι.app (w ⁻¹ᵁ U) (δ.app _ (w.pullbackSections _ U s)) =
        w.app U ((K.comap r).sheafι.app U s)) :
    (((pullbackComp p i).hom.app K.sheaf ≫ (pullbackCongr h.symm).hom.app K.sheaf ≫
        (pullbackComp k r).inv.app K.sheaf ≫ (Scheme.Modules.pullback k).map (K.pullbackSheafHom r)) ≫
      (pullbackCongr e.symm).hom.app (K.comap r).sheaf ≫
        (pullbackComp l w).inv.app (K.comap r).sheaf ≫ (Scheme.Modules.pullback l).map δ) =
    (Scheme.Modules.pullback p).map ((pullbackCongr ha.symm).hom.app K.sheaf ≫
        (pullbackComp i' α).inv.app K.sheaf ≫ (Scheme.Modules.pullback i').map κ) ≫
      (pullbackComp p i').hom.app K'.sheaf ≫ (pullbackCongr h'.symm).hom.app K'.sheaf ≫
        (pullbackComp l r').inv.app K'.sheaf ≫
          (Scheme.Modules.pullback l).map (K'.pullbackSheafHom r') := by
  apply (cancel_epi ((pullbackComp p i).inv.app K.sheaf)).mp
  apply pullback_hom_ext
  intro U s
  let Z := i ⁻¹ᵁ U
  let R := r ⁻¹ᵁ U
  let P := α ⁻¹ᵁ U
  let O := p ⁻¹ᵁ Z
  have hOR : O ≤ k ⁻¹ᵁ R := (show (p ≫ i) ⁻¹ᵁ U ≤ (k ≫ r) ⁻¹ᵁ U by rw [h])
  have hZP : Z ≤ i' ⁻¹ᵁ P := (show i ⁻¹ᵁ U ≤ (i' ≫ α) ⁻¹ᵁ U by rw [ha])
  have hOw : O ≤ l ⁻¹ᵁ (w ⁻¹ᵁ R) := (show O ≤ (l ≫ w) ⁻¹ᵁ R by rw [e]; exact hOR)
  have hOP : O ≤ p ⁻¹ᵁ (i' ⁻¹ᵁ P) := p.preimage_mono hZP
  have hOr' : O ≤ l ⁻¹ᵁ (r' ⁻¹ᵁ P) :=
    (show O ≤ (l ≫ r') ⁻¹ᵁ P by rw [h']; exact hOP)
  have hWW : w ⁻¹ᵁ R ≤ r' ⁻¹ᵁ P := (show (w ≫ r) ⁻¹ᵁ U ≤ (r' ≫ α) ⁻¹ᵁ U by rw [hr])
  let x := i.pullbackSectionsLE K.sheaf U Z le_rfl s
  let x₁ := p.pullbackSectionsLE _ Z O le_rfl x
  let a := (K.pullbackSheafHom r).app R (r.pullbackSectionsLE K.sheaf U R le_rfl s)
  let b := κ.app P (α.pullbackSectionsLE K.sheaf U P le_rfl s)
  let c₁ := δ.app (w ⁻¹ᵁ R) (w.pullbackSectionsLE _ R (w ⁻¹ᵁ R) le_rfl a)
  let c₂ := (K'.pullbackSheafHom r').app (r' ⁻¹ᵁ P)
    (r'.pullbackSectionsLE K'.sheaf P (r' ⁻¹ᵁ P) le_rfl b)
  have hx₁ : ((pullbackComp p i).inv.app K.sheaf).app O
      ((p ≫ i).pullbackSections K.sheaf U s) = x₁ := by
    rw [← Scheme.Hom.pullbackSectionsLE_self]
    exact Scheme.Hom.pullbackSectionsLE_comp _ _ _ _ _ _ _ _
  have hold : ((pullbackComp p i).hom.app K.sheaf ≫ (pullbackCongr h.symm).hom.app K.sheaf ≫
        (pullbackComp k r).inv.app K.sheaf ≫
          (Scheme.Modules.pullback k).map (K.pullbackSheafHom r)).app O x₁ =
      k.pullbackSectionsLE _ R O hOR a :=
    pullback_square_app_pullbackSectionsLE h.symm K.sheaf (K.pullbackSheafHom r) U Z le_rfl R le_rfl O
      le_rfl hOR s
  have hχ : ((pullbackCongr e.symm).hom.app (K.comap r).sheaf ≫
        (pullbackComp l w).inv.app (K.comap r).sheaf ≫ (Scheme.Modules.pullback l).map δ).app O
        (k.pullbackSectionsLE _ R O hOR a) =
      l.pullbackSectionsLE _ (w ⁻¹ᵁ R) O hOw c₁ :=
    pullback_regroup_app_pullbackSectionsLE e.symm _ δ R _ le_rfl O hOR hOw a
  have hv : ((pullbackCongr ha.symm).hom.app K.sheaf ≫
        (pullbackComp i' α).inv.app K.sheaf ≫ (Scheme.Modules.pullback i').map κ).app Z x =
      i'.pullbackSectionsLE _ P Z hZP b :=
    pullback_regroup_app_pullbackSectionsLE ha.symm _ κ U P le_rfl Z le_rfl hZP s
  have hnew : ((pullbackComp p i').hom.app K'.sheaf ≫ (pullbackCongr h'.symm).hom.app K'.sheaf ≫
        (pullbackComp l r').inv.app K'.sheaf ≫
          (Scheme.Modules.pullback l).map (K'.pullbackSheafHom r')).app O
        (p.pullbackSectionsLE _ Z O le_rfl (i'.pullbackSectionsLE _ P Z hZP b)) =
      l.pullbackSectionsLE _ (r' ⁻¹ᵁ P) O hOr' c₂ :=
    pullback_square_app_pullbackSectionsLE h'.symm K'.sheaf (K'.pullbackSheafHom r') P Z hZP _ le_rfl O
      le_rfl hOr' b
  have hc : (K'.comap r').sheaf.presheaf.map (homOfLE hWW).op c₂ = c₁ := by
    apply (K'.comap r').sheafι_app_injective
    rw [Scheme.IdealSheafData.sheafι_app_map]
    have h1 : (K'.comap r').sheafι.app _ c₁ = w.app R (r.app U (K.sheafι.app U s)) := by
      dsimp only [c₁, a]
      rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self, hδ,
        sheafι_pullbackSheafHom_app_pullbackSections]
    have h2 : (K'.comap r').sheafι.app _ c₂ = r'.app P (α.app U (K.sheafι.app U s)) := by
      dsimp only [c₂, b]
      rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self,
        sheafι_pullbackSheafHom_app_pullbackSections, hκ]
    refine (congrArg (B'.presheaf.map (homOfLE hWW).op) h2).trans (Eq.trans ?_ h1.symm)
    exact app_app_map_of_comp_eq hr U (K.sheafι.app U s) hWW
  have hl : l.pullbackSectionsLE _ (w ⁻¹ᵁ R) O hOw c₁ =
      l.pullbackSectionsLE _ (r' ⁻¹ᵁ P) O hOr' c₂ := by
    rw [← hc]
    exact Scheme.Hom.pullbackSectionsLE_map _ _ _ _ _ (homOfLE hWW) hOw c₂
  have key : ∀ {M₁ M₂ M₃ M₄ : A.Modules} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) (g' : M₃ ⟶ M₄) (t : Γ(M₁, O)),
      (f ≫ g ≫ g').app O t = g'.app O (g.app O (f.app O t)) := fun _ _ _ _ => rfl
  refine (key _ _ _ _).trans (Eq.trans ?_ (key _ _ _ _).symm)
  rw [hx₁, hold, hχ, hl, ← hnew]
  refine congrArg _ ?_
  exact ((Scheme.Hom.pullbackSectionsLE_naturality _ _ _ _ _ _ x).trans
    (congrArg (p.pullbackSectionsLE _ Z O le_rfl) hv)).symm

/-- If a map between two pullbacks carries one pulled-back section to another over an open set, then it
does so over every smaller open set. -/
theorem app_pullbackSectionsLE_of_app_pullbackSections {A A' Y : Scheme.{u}} {a : A ⟶ Y}
    {k : A ⟶ A'} {M : Y.Modules} {N : A'.Modules}
    (θ : (Scheme.Modules.pullback a).obj M ⟶ (Scheme.Modules.pullback k).obj N)
    (U : Y.Opens) (R : A'.Opens) (hR : k ⁻¹ᵁ R ≤ a ⁻¹ᵁ U) (m : Γ(M, U)) (v : Γ(N, R))
    (h : θ.app (k ⁻¹ᵁ R) (a.pullbackSectionsLE M U _ hR m) = k.pullbackSections N R v)
    (O : A.Opens) (hO : O ≤ k ⁻¹ᵁ R) (hO' : O ≤ a ⁻¹ᵁ U) :
    θ.app O (a.pullbackSectionsLE M U O hO' m) = k.pullbackSectionsLE N R O hO v := by
  rw [Scheme.Hom.pullbackSectionsLE_apply k, ← h,
    ← Scheme.Hom.presheaf_map_pullbackSectionsLE a M U _ hR (homOfLE hO) m]
  exact congr($(θ.mapPresheaf.naturality (homOfLE hO).op) (a.pullbackSectionsLE M U _ hR m))

end HodgeAtoms.Stack

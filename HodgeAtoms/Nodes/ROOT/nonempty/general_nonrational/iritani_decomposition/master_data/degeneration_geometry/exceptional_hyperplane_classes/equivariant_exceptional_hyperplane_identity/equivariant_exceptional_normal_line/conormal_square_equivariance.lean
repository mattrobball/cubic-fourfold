module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_flat_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_weight

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped AlgebraicGeometry

namespace HodgeAtoms

universe u

local notation "pback" => Scheme.Modules.pullback

private theorem linearizedSquareChase {A B C E : Type*} [Category A] [Category B] [Category C]
    [Category E] {Fj : B ⥤ A} {Fa Fq : A ⥤ C} {FaW FqW : B ⥤ E} {Fj' : E ⥤ C}
    {Ga Gq : B ⥤ C} {Ha Hq : B ⥤ C}
    (α1 : Fj ⋙ Fa ⟶ Ga) (α2 : Ga ⟶ Ha) (α3 : Ha ⟶ FaW ⋙ Fj')
    (β1 : Fj ⋙ Fq ⟶ Gq) (β2 : Gq ⟶ Hq) (β3 : Hq ⟶ FqW ⋙ Fj')
    (γ3 : FqW ⋙ Fj' ⟶ Hq) (γ2 : Hq ⟶ Gq) (γ1 : Gq ⟶ Fj ⋙ Fq)
    (hβ : γ3 ≫ γ2 ≫ γ1 ≫ β1 ≫ β2 ≫ β3 = 𝟙 _)
    {K L : B} (e0 : K ≅ L) {M : A} (c : M ≅ Fj.obj K) (lw : FaW.obj L ⟶ FqW.obj L) {N : E}
    {N' : C} (Φa : FaW.obj K ⟶ N) (Φq : FqW.obj K ⟶ N) (d : Fj'.obj N ⟶ N')
    (h : FaW.map e0.hom ≫ lw ≫ FqW.map e0.inv ≫ Φq = Φa) :
    Fa.map (c.hom ≫ Fj.map e0.hom) ≫
        (α1.app L ≫ α2.app L ≫ α3.app L ≫ Fj'.map lw ≫ γ3.app L ≫ γ2.app L ≫ γ1.app L) ≫
        Fq.map (Fj.map e0.inv ≫ c.inv) ≫
        (Fq.map c.hom ≫ β1.app K ≫ β2.app K ≫ β3.app K ≫ Fj'.map Φq ≫ d) =
      Fa.map c.hom ≫ α1.app K ≫ α2.app K ≫ α3.app K ≫ Fj'.map Φa ≫ d := by
  have h1 : Fa.map (Fj.map e0.hom) ≫ α1.app L ≫ α2.app L ≫ α3.app L =
      α1.app K ≫ α2.app K ≫ α3.app K ≫ Fj'.map (FaW.map e0.hom) := by
    have := (α1 ≫ α2 ≫ α3).naturality e0.hom
    simpa only [Functor.comp_map, NatTrans.comp_app, Category.assoc] using this
  have h2 : γ3.app L ≫ γ2.app L ≫ γ1.app L ≫ Fq.map (Fj.map e0.inv) =
      Fj'.map (FqW.map e0.inv) ≫ γ3.app K ≫ γ2.app K ≫ γ1.app K := by
    have := (γ3 ≫ γ2 ≫ γ1).naturality e0.inv
    simpa only [Functor.comp_map, NatTrans.comp_app, Category.assoc] using this.symm
  have h3 : Fq.map c.inv ≫ Fq.map c.hom = 𝟙 _ := by
    rw [← Fq.map_comp, c.inv_hom_id, Fq.map_id]
  have h4 : γ3.app K ≫ γ2.app K ≫ γ1.app K ≫ β1.app K ≫ β2.app K ≫ β3.app K = 𝟙 _ := by
    have := NatTrans.congr_app hβ K
    simpa only [NatTrans.comp_app, NatTrans.id_app] using this
  rw [← h]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h3, reassoc_of% h2, reassoc_of% h4]

private theorem idealMapChase {C : Type*} [Category C] {A B D E F G H H' : C} (e : A ⟶ B)
    (lw : B ⟶ D) (f : D ⟶ E) (Φq : E ⟶ F) (m : F ⟶ G) [Mono m] (Φa : A ⟶ F) (g : E ⟶ H)
    (uq : H ⟶ G) (k : D ⟶ H) (ka : B ⟶ H') (ua : H' ⟶ G) (ja : A ⟶ H')
    (hΦq : Φq ≫ m = g ≫ uq) (h1 : f ≫ g = k) (hlw : lw ≫ k ≫ uq = ka ≫ ua)
    (h2 : e ≫ ka = ja) (hΦa : Φa ≫ m = ja ≫ ua) : e ≫ lw ≫ f ≫ Φq = Φa := by
  rw [← cancel_mono m]
  simp only [Category.assoc]
  rw [hΦq, reassoc_of% h1, hlw, reassoc_of% h2, hΦa]

private theorem equivariantSquareChase {A C : Type*} [Category A] [Category C] (Fa Fq : A ⥤ C)
    {K M M' : A} (κ : K ⟶ M) (e : M ≅ M') (linM : Fa.obj M' ⟶ Fq.obj M') {N : C}
    (k : Fq.obj M ⟶ N) [IsIso k] (ka : Fa.obj M ⟶ N)
    (hk : Fa.map e.hom ≫ linM ≫ Fq.map e.inv ≫ k = ka) (cmp : Fa.obj K ⟶ Fq.obj K)
    (h : Fa.map κ ≫ ka = cmp ≫ Fq.map κ ≫ k) :
    Fa.map (κ ≫ e.hom) ≫ linM = cmp ≫ Fq.map (κ ≫ e.hom) := by
  rw [← cancel_mono (Fq.map e.inv ≫ k)]
  have h3 : Fq.map e.hom ≫ Fq.map e.inv = 𝟙 _ := by
    rw [← Fq.map_comp, e.hom_inv_id, Fq.map_id]
  simp only [Functor.map_comp, Category.assoc]
  rw [hk, reassoc_of% h3]
  exact h

private theorem insertIsoChase {C : Type*} [Category C] {A B D E F : C} (p : A ⟶ B)
    (c : B ⟶ D) (i : D ≅ E) (x : D ⟶ F) : p ≫ c ≫ x = (p ≫ c ≫ i.hom) ≫ i.inv ≫ x := by
  simp only [Category.assoc, i.hom_inv_id_assoc]

private theorem pasteUnit {C E : Type*} [Category C] [Category E] (Fa : C ⥤ E) {U V W : C}
    (v : U ⟶ V) (k : V ⟶ W) {Z U' V' : E} (h : Fa.obj W ⟶ Z) (αU : Fa.obj U ⟶ U')
    (αV : Fa.obj V ⟶ V') (v' : U' ⟶ V') (k' : V' ⟶ Z) (hp : Fa.map k ≫ h = αV ≫ k')
    (hn : Fa.map v ≫ αV = αU ≫ v') : Fa.map (v ≫ k) ≫ h = αU ≫ v' ≫ k' := by
  rw [Fa.map_comp, Category.assoc, hp, reassoc_of% hn]

private theorem congrNat {C : Type*} [Category C] {X X' Y Y' Z : C} (x : X ⟶ Y)
    (c : Y ⟶ Y') (c' : X ⟶ X') (x' : X' ⟶ Y') (k : Y' ⟶ Z) (hn : x ≫ c = c' ≫ x') :
    x ≫ c ≫ k = c' ≫ x' ≫ k := by
  rw [reassoc_of% hn]

private theorem weightedChase {C : Type*} [Category C] {A₁ A₂ A₃ A₄ N : C} (p : A₁ ⟶ A₂)
    (c : A₂ ⟶ A₃) (i : A₄ ≅ A₃) (v : A₃ ⟶ N) (σ₄ : A₄ ⟶ A₄) (σ₃ : A₃ ⟶ A₃) (σ : N ⟶ N)
    (h₁ : σ₄ ≫ i.hom = i.hom ≫ σ₃) (h₂ : σ₃ ≫ v = v ≫ σ) :
    p ≫ c ≫ v ≫ σ = ((p ≫ c ≫ i.inv) ≫ σ₄) ≫ i.hom ≫ v := by
  simp only [Category.assoc]
  rw [reassoc_of% h₁, i.inv_hom_id_assoc, h₂]

/-- A linearization of the ideal sheaf of a closed immersion which is compatible with the
inclusion into the structure sheaf, pulled back to the closed subscheme, matches the conormal maps
of the action square and the projection square. -/
theorem conormalSquareMap_linearization {W D P W' : Scheme.{u}}
    {j : D ⟶ W} {j' : P ⟶ W'} {a q : P ⟶ D} {aW qW : W' ⟶ W}
    [IsClosedImmersion j] [IsClosedImmersion j']
    (ha : j' ≫ aW = a ≫ j) (hq : j' ≫ qW = q ≫ j)
    {L : W.Modules} (e0 : j.ker.sheaf ≅ L) (ι : L ⟶ 𝟙_ W.Modules)
    (hι : e0.hom ≫ ι = j.ker.sheafι)
    (lw : (pback aW).obj L ⟶ (pback qW).obj L)
    (hlw : lw ≫ (pback qW).map ι ≫ (Scheme.Modules.pullbackObjUnitIso qW).hom =
      (pback aW).map ι ≫ (Scheme.Modules.pullbackObjUnitIso aW).hom)
    (linM : (pback a).obj ((pback j).obj L) ⟶ (pback q).obj ((pback j).obj L))
    (hlinM : linM = (Scheme.Modules.pullbackComp a j).hom.app L ≫
      (Scheme.Modules.pullbackCongr ha.symm).hom.app L ≫
      (Scheme.Modules.pullbackComp j' aW).inv.app L ≫ (pback j').map lw ≫
      (Scheme.Modules.pullbackComp j' qW).hom.app L ≫
      (Scheme.Modules.pullbackCongr hq).hom.app L ≫
      (Scheme.Modules.pullbackComp q j).inv.app L) :
    (pback a).map (j.conormalObjIsoPullbackKer.hom ≫ (pback j).map e0.hom) ≫ linM ≫
        (pback q).map ((pback j).map e0.inv ≫ j.conormalObjIsoPullbackKer.inv) ≫
          Stack.conormalSquareMap hq =
      Stack.conormalSquareMap ha := by
  obtain ⟨Φa, hΦa, hda⟩ := Stack.conormalSquareMap_spec ha
  obtain ⟨Φq, hΦq, hdq⟩ := Stack.conormalSquareMap_spec hq
  have hinv : e0.inv ≫ j.ker.sheafι = ι := by
    rw [← hι]
    exact Iso.inv_hom_id_assoc e0 ι
  have h1 : (pback qW).map e0.inv ≫ (pback qW).map j.ker.sheafι = (pback qW).map ι :=
    ((pback qW).map_comp _ _).symm.trans (congrArg (pback qW).map hinv)
  have h2 : (pback aW).map e0.hom ≫ (pback aW).map ι = (pback aW).map j.ker.sheafι :=
    ((pback aW).map_comp _ _).symm.trans (congrArg (pback aW).map hι)
  have h : (pback aW).map e0.hom ≫ lw ≫ (pback qW).map e0.inv ≫ Φq = Φa :=
    idealMapChase _ _ _ _ j'.ker.sheafι _ _ _ _ _ _ _ hΦq h1 hlw h2 hΦa
  have hβ : (Scheme.Modules.pullbackComp j' qW).hom ≫
      (Scheme.Modules.pullbackCongr hq).hom ≫ (Scheme.Modules.pullbackComp q j).inv ≫
      (Scheme.Modules.pullbackComp q j).hom ≫ (Scheme.Modules.pullbackCongr hq.symm).hom ≫
      (Scheme.Modules.pullbackComp j' qW).inv = 𝟙 _ := by
    have hc : (Scheme.Modules.pullbackCongr hq).hom ≫
        (Scheme.Modules.pullbackCongr hq.symm).hom = 𝟙 _ := by
      simp [Scheme.Modules.pullbackCongr]
    rw [Iso.inv_hom_id_assoc, reassoc_of% hc, Iso.hom_inv_id]
  rw [hlinM, hdq, hda]
  exact linearizedSquareChase (Scheme.Modules.pullbackComp a j).hom
    (Scheme.Modules.pullbackCongr ha.symm).hom (Scheme.Modules.pullbackComp j' aW).inv
    (Scheme.Modules.pullbackComp q j).hom (Scheme.Modules.pullbackCongr hq.symm).hom
    (Scheme.Modules.pullbackComp j' qW).inv (Scheme.Modules.pullbackComp j' qW).hom
    (Scheme.Modules.pullbackCongr hq).hom (Scheme.Modules.pullbackComp q j).inv hβ e0
    j.conormalObjIsoPullbackKer lw Φa Φq j'.conormalObjIsoPullbackKer.inv h

/-- The conormal map of a square over a map that the action does not move is equivariant for the
linearization of the ideal sheaf. -/
theorem conormalSquareMap_equivariant {W D P W' Z X : Scheme.{u}}
    {j : D ⟶ W} {j' : P ⟶ W'} {a q : P ⟶ D} {aW qW : W' ⟶ W}
    [IsClosedImmersion j] [IsClosedImmersion j'] [Flat qW]
    (ha : j' ≫ aW = a ≫ j) (sq : IsPullback j' q qW j)
    {L : W.Modules} (e0 : j.ker.sheaf ≅ L)
    (linM : (pback a).obj ((pback j).obj L) ⟶ (pback q).obj ((pback j).obj L))
    (hk : (pback a).map (j.conormalObjIsoPullbackKer.hom ≫ (pback j).map e0.hom) ≫ linM ≫
        (pback q).map ((pback j).map e0.inv ≫ j.conormalObjIsoPullbackKer.inv) ≫
          Stack.conormalSquareMap sq.w = Stack.conormalSquareMap ha)
    {θ : D ⟶ Z} {β : W ⟶ X} {ζ : Z ⟶ X} [IsClosedImmersion ζ] (hc : j ≫ β = θ ≫ ζ)
    (hθ : a ≫ θ = q ≫ θ) (hβ : aW ≫ β = qW ≫ β) :
    (pback a).map (Stack.conormalSquareMap hc ≫ j.conormalObjIsoPullbackKer.hom ≫
          (pback j).map e0.hom) ≫ linM =
      (Scheme.Modules.pullbackComp a θ).hom.app ζ.conormal.obj ≫
        (Scheme.Modules.pullbackCongr hθ).hom.app ζ.conormal.obj ≫
        (Scheme.Modules.pullbackComp q θ).inv.app ζ.conormal.obj ≫
        (pback q).map (Stack.conormalSquareMap hc ≫ j.conormalObjIsoPullbackKer.hom ≫
          (pback j).map e0.hom) := by
  have hiso : IsIso (Stack.conormalSquareMap sq.w) := conormalSquareFlatIso sq
  let e : j.conormal.obj ≅ (pback j).obj L :=
    j.conormalObjIsoPullbackKer ≪≫ (pback j).mapIso e0
  change (pback a).map (Stack.conormalSquareMap hc ≫ e.hom) ≫ linM =
    (Scheme.Modules.pullbackComp a θ).hom.app ζ.conormal.obj ≫
      (Scheme.Modules.pullbackCongr hθ).hom.app ζ.conormal.obj ≫
      (Scheme.Modules.pullbackComp q θ).inv.app ζ.conormal.obj ≫
      (pback q).map (Stack.conormalSquareMap hc ≫ e.hom)
  have ca : j' ≫ (aW ≫ β) = (a ≫ θ) ≫ ζ := by
    rw [reassoc_of% ha, hc, Category.assoc]
  have cq : j' ≫ (qW ≫ β) = (q ≫ θ) ≫ ζ := by
    rw [reassoc_of% sq.w, hc, Category.assoc]
  let cmp := (Scheme.Modules.pullbackComp a θ).hom.app ζ.conormal.obj ≫
    (Scheme.Modules.pullbackCongr hθ).hom.app ζ.conormal.obj ≫
    (Scheme.Modules.pullbackComp q θ).inv.app ζ.conormal.obj
  refine (equivariantSquareChase (pback a) (pback q) (Stack.conormalSquareMap hc) e linM
    (Stack.conormalSquareMap sq.w) (Stack.conormalSquareMap ha) hk cmp ?_).trans ?_
  · refine (conormalSquareMap_pasting hc ha ca).trans (Eq.trans ?_
      (congrArg (fun z => cmp ≫ z) (conormalSquareMap_pasting hc sq.w cq)).symm)
    rw [conormalSquareMap_congr ca cq hβ hθ]
    exact insertIsoChase _ _ ((Scheme.Modules.pullbackComp q θ).symm.app ζ.conormal.obj) _
  · simp only [cmp, Category.assoc]

/-- On the normal direction of a square over a closed point the linearization of the ideal sheaf
acts by the weight by which the action scales the equation of that point. -/
theorem conormalSquareMap_weighted_equivariant {W D P W' S0 L1 : Scheme.{u}}
    {j : D ⟶ W} {j' : P ⟶ W'} {a q : P ⟶ D} {aW qW : W' ⟶ W}
    [IsClosedImmersion j] [IsClosedImmersion j'] [Flat qW]
    (ha : j' ≫ aW = a ≫ j) (sq : IsPullback j' q qW j)
    {L : W.Modules} (e0 : j.ker.sheaf ≅ L)
    (linM : (pback a).obj ((pback j).obj L) ⟶ (pback q).obj ((pback j).obj L))
    (hk : (pback a).map (j.conormalObjIsoPullbackKer.hom ≫ (pback j).map e0.hom) ≫ linM ≫
        (pback q).map ((pback j).map e0.inv ≫ j.conormalObjIsoPullbackKer.inv) ≫
          Stack.conormalSquareMap sq.w = Stack.conormalSquareMap ha)
    {s : D ⟶ S0} {γ : W ⟶ L1} {z : S0 ⟶ L1} [IsClosedImmersion z] (ht : j ≫ γ = s ≫ z)
    (hs : a ≫ s = q ≫ s)
    (U0 : L1.Opens) (g : Γ(z.ker.sheaf, U0)) (hz : ⊤ ≤ z ⁻¹ᵁ U0)
    (v : 𝟙_ S0.Modules ⟶ z.conormal.obj)
    (hv : Scheme.Modules.Hom.app v ⊤ (1 : Γ(S0, ⊤)) =
      Scheme.Modules.Hom.app z.conormalObjIsoPullbackKer.inv ⊤
        (z.pullbackSectionsLE z.ker.sheaf U0 ⊤ hz g))
    (w : Γ(W', ⊤)) (hle : (qW ≫ γ) ⁻¹ᵁ U0 ≤ (aW ≫ γ) ⁻¹ᵁ U0)
    (hw : ((aW ≫ γ).appLE U0 ((qW ≫ γ) ⁻¹ᵁ U0) hle).hom
        ((z.ker.sheafι.val.app (Opposite.op U0)).hom g) =
      W'.presheaf.map ((qW ≫ γ) ⁻¹ᵁ U0).leTop.op w *
        ((qW ≫ γ).appLE U0 ((qW ≫ γ) ⁻¹ᵁ U0) le_rfl).hom
          ((z.ker.sheafι.val.app (Opposite.op U0)).hom g)) :
    (pback a).map (((pback s).map v ≫ Stack.conormalSquareMap ht) ≫
          j.conormalObjIsoPullbackKer.hom ≫ (pback j).map e0.hom) ≫ linM =
      (((Scheme.Modules.pullbackComp a s).hom.app (𝟙_ S0.Modules) ≫
          (Scheme.Modules.pullbackCongr hs).hom.app (𝟙_ S0.Modules) ≫
          (Scheme.Modules.pullbackComp q s).inv.app (𝟙_ S0.Modules)) ≫
        Scheme.Modules.globalSectionsSmul ((pback q).obj ((pback s).obj (𝟙_ S0.Modules)))
          (j'.appTop w)) ≫
        (pback q).map (((pback s).map v ≫ Stack.conormalSquareMap ht) ≫
          j.conormalObjIsoPullbackKer.hom ≫ (pback j).map e0.hom) := by
  have hiso : IsIso (Stack.conormalSquareMap sq.w) := conormalSquareFlatIso sq
  let e : j.conormal.obj ≅ (pback j).obj L :=
    j.conormalObjIsoPullbackKer ≪≫ (pback j).mapIso e0
  let κ : (pback s).obj (𝟙_ S0.Modules) ⟶ j.conormal.obj :=
    (pback s).map v ≫ Stack.conormalSquareMap ht
  have ca : j' ≫ (aW ≫ γ) = (a ≫ s) ≫ z := by
    rw [reassoc_of% ha, ht, Category.assoc]
  have ca' : j' ≫ (aW ≫ γ) = (q ≫ s) ≫ z := by rw [ca, hs]
  have cq : j' ≫ (qW ≫ γ) = (q ≫ s) ≫ z := by
    rw [reassoc_of% sq.w, ht, Category.assoc]
  have hweight := conormalSquareMap_weight ca' cq U0 g hz v hv w hle hw
  refine equivariantSquareChase (pback a) (pback q) κ e linM
    (Stack.conormalSquareMap sq.w) (Stack.conormalSquareMap ha) hk _ ?_
  have left : (pback a).map κ ≫ Stack.conormalSquareMap ha =
      (Scheme.Modules.pullbackComp a s).hom.app (𝟙_ S0.Modules) ≫
        (Scheme.Modules.pullbackCongr hs).hom.app (𝟙_ S0.Modules) ≫
        ((pback (q ≫ s)).map v ≫ Stack.conormalSquareMap cq) ≫
          Scheme.Modules.globalSectionsSmul j'.conormal.obj (j'.appTop w) := by
    have h1 : (pback a).map κ ≫ Stack.conormalSquareMap ha =
        (Scheme.Modules.pullbackComp a s).hom.app (𝟙_ S0.Modules) ≫
          (pback (a ≫ s)).map v ≫ Stack.conormalSquareMap ca :=
      pasteUnit _ _ _ _ _ _ _ _ (conormalSquareMap_pasting ht ha ca)
        ((Scheme.Modules.pullbackComp a s).hom.naturality v)
    have h2 : (pback (a ≫ s)).map v ≫ Stack.conormalSquareMap ca =
        (Scheme.Modules.pullbackCongr hs).hom.app (𝟙_ S0.Modules) ≫
          (pback (q ≫ s)).map v ≫ Stack.conormalSquareMap ca' := by
      rw [conormalSquareMap_congr ca ca' rfl hs]
      exact congrNat _ _ _ _ _ ((Scheme.Modules.pullbackCongr hs).hom.naturality v)
    rw [h1, h2, hweight]
  have right : (pback q).map κ ≫ Stack.conormalSquareMap sq.w =
      (Scheme.Modules.pullbackComp q s).hom.app (𝟙_ S0.Modules) ≫
        (pback (q ≫ s)).map v ≫ Stack.conormalSquareMap cq :=
    pasteUnit _ _ _ _ _ _ _ _ (conormalSquareMap_pasting ht sq.w cq)
      ((Scheme.Modules.pullbackComp q s).hom.naturality v)
  rw [left, right]
  exact weightedChase _ _ ((Scheme.Modules.pullbackComp q s).app (𝟙_ S0.Modules)) _ _ _ _
    (Scheme.Modules.globalSectionsSmul_naturality _ _)
    (Scheme.Modules.globalSectionsSmul_naturality _ _)

end HodgeAtoms

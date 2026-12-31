module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.hilbert_point.api
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.CategoryTheory.Comma.Over

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf)

namespace HodgeAtoms.HilbertGraph

/-- A closed immersion whose ideal is the inverse image of an ideal is the base change of the
closed subscheme cut out by that ideal. -/
private theorem exists_isPullback_of_ker {X Y C : Scheme.{0}} (δ : C ⟶ X) [IsClosedImmersion δ]
    (m : X ⟶ Y) (I : Y.IdealSheafData) (h : I.comap m = δ.ker) :
    ∃ γ : C ⟶ I.subscheme, IsPullback δ γ m I.subschemeι := by
  have h1 : ∀ J : X.IdealSheafData, J = δ.ker →
      ∃ κ : C ≅ J.subscheme, κ.hom ≫ J.subschemeι = δ := by
    rintro _ rfl
    exact ⟨asIso δ.toImage, δ.toImage_imageι⟩
  obtain ⟨κ, hκ⟩ := h1 _ h
  have hfst : (κ ≪≫ I.comapIso m).hom ≫ pullback.fst m I.subschemeι = δ := by
    rw [Iso.trans_hom, Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst, hκ]
  refine ⟨(κ ≪≫ I.comapIso m).hom ≫ pullback.snd m I.subschemeι,
    IsPullback.of_iso_pullback ⟨?_⟩ (κ ≪≫ I.comapIso m) hfst rfl⟩
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, hfst]

variable {S : Scheme.{0}} (W : Scheme.{0}) (w : W ⟶ S)
  [IsGrothendieckProjective w] [LocallyOfFinitePresentation w] (L₁ L₂ : InvertibleSheaf W)
  (hA : HodgeAtoms.IsSheafRelativelyAmple w (InvertibleSheaf.tensorProduct L₁ L₂))
  (poly : MvPolynomial (Fin 2) ℚ)

/-- A closed subscheme with the Hilbert condition over a test scheme is the base change of the
universal closed subscheme along a map to the Hilbert scheme. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.hilbert_family_exists"]
theorem exists_hilbert_family (T : Over S) {C : Scheme.{0}} (δ : C ⟶ pullback T.hom w)
    [IsClosedImmersion δ] (h : hilbertFiberCondition W w L₁ L₂ poly T δ.ker) :
    ∃ (a : T ⟶ bihomogeneousHilbertScheme W w L₁ L₂ hA poly)
      (γ : C ⟶ (universalIdeal W w L₁ L₂ hA poly).1.subscheme),
      IsPullback δ γ ((Over.pullback w).map a).left
        (universalIdeal W w L₁ L₂ hA poly).1.subschemeι := by
  obtain ⟨a, ha, -⟩ := existsUnique_comap_universalIdeal W w L₁ L₂ hA poly T δ.ker h
  exact ⟨a, exists_isPullback_of_ker δ _ _ ha⟩

/-- The map to the Hilbert scheme is determined by the closed subscheme which it pulls back. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.hilbert_family_unique"]
theorem hilbert_family_unique (T : Over S) {C : Scheme.{0}} (δ : C ⟶ pullback T.hom w)
    (a₁ a₂ : T ⟶ bihomogeneousHilbertScheme W w L₁ L₂ hA poly)
    (γ₁ γ₂ : C ⟶ (universalIdeal W w L₁ L₂ hA poly).1.subscheme)
    (h₁ : IsPullback δ γ₁ ((Over.pullback w).map a₁).left
      (universalIdeal W w L₁ L₂ hA poly).1.subschemeι)
    (h₂ : IsPullback δ γ₂ ((Over.pullback w).map a₂).left
      (universalIdeal W w L₁ L₂ hA poly).1.subschemeι) : a₁ = a₂ := by
  have key : ∀ (a : T ⟶ bihomogeneousHilbertScheme W w L₁ L₂ hA poly)
      (γ : C ⟶ (universalIdeal W w L₁ L₂ hA poly).1.subscheme),
      IsPullback δ γ ((Over.pullback w).map a).left
        (universalIdeal W w L₁ L₂ hA poly).1.subschemeι →
      (universalIdeal W w L₁ L₂ hA poly).1.comap ((Over.pullback w).map a).left = δ.ker := by
    intro a γ hγ
    have h3 := Scheme.IdealSheafData.ker_eq_comap_of_isPullback _ hγ
    rw [Scheme.IdealSheafData.ker_subschemeι] at h3
    exact h3.symm
  exact hom_ext_comap_universalIdeal W w L₁ L₂ hA poly T a₁ a₂
    ((key a₁ γ₁ h₁).trans (key a₂ γ₂ h₂).symm)

/-- An embedded family with the Hilbert condition is the pullback of the universal family along a
map to the Hilbert scheme over the base. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.hilbert_graph_point"]
theorem exists_hilbertGraph_point {T C : Scheme.{0}} (t : T ⟶ S) (δ : C ⟶ pullback t w)
    [IsClosedImmersion δ] (h : hilbertFiberCondition W w L₁ L₂ poly (Over.mk t) δ.ker)
    {π : C ⟶ T} (hπ : δ ≫ pullback.fst t w = π) {f : C ⟶ W} (hf : δ ≫ pullback.snd t w = f) :
    ∃ (a₀ : T ⟶ (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).left)
      (_ : a₀ ≫ (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom = t)
      (γ : C ⟶ (universalIdeal W w L₁ L₂ hA poly).1.subscheme),
      IsPullback γ π ((universalIdeal W w L₁ L₂ hA poly).1.subschemeι ≫
        pullback.fst (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom w) a₀ ∧
      γ ≫ (universalIdeal W w L₁ L₂ hA poly).1.subschemeι ≫
        pullback.snd (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom w = f := by
  subst hπ
  subst hf
  obtain ⟨a, γ, hγ⟩ := exists_hilbert_family W w L₁ L₂ hA poly (Over.mk t) δ h
  refine ⟨a.left, Over.w a, γ, hγ.flip.paste_vert (Over.isPullback_pullback_map_left w a), ?_⟩
  have h₂ : ((Over.pullback w).map a).left ≫
      pullback.snd (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom w =
        pullback.snd (Over.mk t).hom w := by
    exact Over.w ((Over.pullback w).map a)
  rw [← Category.assoc, ← hγ.w, Category.assoc]
  exact congrArg (δ ≫ ·) h₂

/-- A map to the Hilbert scheme over the base is determined by the pullback of the universal family
together with its projection to the ambient scheme. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.hilbert_graph_point_unique"]
theorem hilbertGraph_point_unique {T C : Scheme.{0}} (π : C ⟶ T)
    (b b' : T ⟶ (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).left)
    (γ γ' : C ⟶ (universalIdeal W w L₁ L₂ hA poly).1.subscheme)
    (hb : b ≫ (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom =
      b' ≫ (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom)
    (h : IsPullback γ π ((universalIdeal W w L₁ L₂ hA poly).1.subschemeι ≫
      pullback.fst (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom w) b)
    (h' : IsPullback γ' π ((universalIdeal W w L₁ L₂ hA poly).1.subschemeι ≫
      pullback.fst (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom w) b')
    (hγ : γ ≫ (universalIdeal W w L₁ L₂ hA poly).1.subschemeι ≫
        pullback.snd (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom w =
      γ' ≫ (universalIdeal W w L₁ L₂ hA poly).1.subschemeι ≫
        pullback.snd (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom w) : b = b' := by
  let Z := bihomogeneousHilbertScheme W w L₁ L₂ hA poly
  let ι := (universalIdeal W w L₁ L₂ hA poly).1.subschemeι
  let T' : Over S := Over.mk (b ≫ Z.hom)
  let f := γ ≫ ι ≫ pullback.snd Z.hom w
  have hf : π ≫ b ≫ Z.hom = f ≫ w := by
    have h1 := congrArg (· ≫ Z.hom) h.w
    simp only [Category.assoc] at h1
    rw [← h1, pullback.condition]
    simp only [f, Category.assoc]
    rfl
  let δ : C ⟶ pullback T'.hom w := pullback.lift π f hf
  have hδ₁ : δ ≫ pullback.fst T'.hom w = π := pullback.lift_fst _ _ _
  have hδ₂ : δ ≫ pullback.snd T'.hom w = f := pullback.lift_snd _ _ _
  have key : ∀ (a : T' ⟶ Z) (γ₀ : C ⟶ (universalIdeal W w L₁ L₂ hA poly).1.subscheme)
      (_ : IsPullback γ₀ π (ι ≫ pullback.fst Z.hom w) a.left)
      (_ : γ₀ ≫ ι ≫ pullback.snd Z.hom w = f),
      IsPullback δ γ₀ ((Over.pullback w).map a).left ι := by
    intro a γ₀ h₀ hf₀
    have hp := Over.isPullback_pullback_map_left w a
    have h₂ : ((Over.pullback w).map a).left ≫ pullback.snd Z.hom w = pullback.snd T'.hom w := by
      exact Over.w ((Over.pullback w).map a)
    have h3 : IsPullback γ₀ (δ ≫ pullback.fst T'.hom w) (ι ≫ pullback.fst Z.hom w) a.left := by
      rw [hδ₁]
      exact h₀
    refine (IsPullback.of_bot h3 ?_ hp).flip
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hp.w, ← Category.assoc δ, hδ₁]
      exact h₀.w
    · rw [Category.assoc, Category.assoc, h₂, hδ₂]
      exact hf₀
  have he := hilbert_family_unique W w L₁ L₂ hA poly T' δ (Over.homMk b rfl)
    (Over.homMk b' hb.symm) γ γ' (key _ γ h rfl) (key _ γ' h' hγ.symm)
  exact congrArg (fun q : T' ⟶ Z => q.left) he

end HodgeAtoms.HilbertGraph

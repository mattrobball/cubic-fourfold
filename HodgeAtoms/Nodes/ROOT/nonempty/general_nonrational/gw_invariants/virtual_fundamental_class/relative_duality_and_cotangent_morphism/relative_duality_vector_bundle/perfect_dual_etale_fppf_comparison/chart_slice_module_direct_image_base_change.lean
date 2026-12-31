module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_data_public.ChartSliceData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.Sheafification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.slice_extend_unique
import HodgeAtoms.Nodes.Concepts.ringed_lax_module_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_site_over_sheaf_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_site_over_sheaf_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.ringedTwoMorphism_underlying
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification.api
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import TauCeti.CategoryTheory.Sites.Continuous

public noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
open MonoidalCategory

namespace HodgeAtoms.Stack

universe w

section SliceGeneral

variable {𝒳 𝒞 𝒟 : Type*} [Category 𝒳] [Category 𝒞] [Category 𝒟] [HasTerminal 𝒳]

/-- A natural transformation between pullback-preserving functors out of a slice-like
category, in which every object is the fibre of a restricted object over a fixed section,
is invertible as soon as it is invertible on restricted objects and on the terminal object.
Step of chart_slice_module_direct_image_base_change. -/
private theorem slice_isIso_app_of_restricted
    {ι : 𝒞 ⥤ 𝒳} {j : 𝒳 ⥤ 𝒞} (adj : j ⊣ ι) {A : 𝒞} (p : ∀ X, j.obj X ⟶ A)
    (t : ⊤_ 𝒳 ⟶ ι.obj A)
    (hFS : ∀ X, IsPullback (adj.unit.app X) (terminal.from X) (ι.map (p X)) t)
    {F G : 𝒳 ⥤ 𝒟} [PreservesLimitsOfShape WalkingCospan F]
    [PreservesLimitsOfShape WalkingCospan G] (α : F ⟶ G)
    (hι : ∀ Y, IsIso (α.app (ι.obj Y))) (htop : IsIso (α.app (⊤_ 𝒳))) (X : 𝒳) :
    IsIso (α.app X) := by
  have hF := (hFS X).map F
  have hG := (hFS X).map G
  have i1 : IsIso (α.app ((j ⋙ ι).obj X)) := hι (j.obj X)
  have hF' : IsPullback (F.map (adj.unit.app X) ≫ α.app _)
      (F.map (terminal.from X) ≫ α.app _) (G.map (ι.map (p X))) (G.map t) :=
    hF.of_iso (Iso.refl _) (asIso (α.app _)) (asIso (α.app _)) (asIso (α.app _))
      (by simp) (by simp) (by simp) (by simp)
  have e : α.app X = (hF'.isoIsPullback _ _ hG).hom := by
    apply hG.hom_ext
    · rw [IsPullback.isoIsPullback_hom_fst, α.naturality]
      rfl
    · rw [IsPullback.isoIsPullback_hom_snd, α.naturality]
      rfl
  rw [e]
  infer_instance

/-- Extension of a transformation given on restricted objects to a whole slice-like
category, through the fibre description of its objects: the extension agrees with the
given transformation on restricted objects. Step of
chart_slice_module_direct_image_base_change. -/
private theorem slice_extend
    {ι : 𝒞 ⥤ 𝒳} {j : 𝒳 ⥤ 𝒞} (adj : j ⊣ ι) {A : 𝒞} (p : ∀ X, j.obj X ⟶ A)
    (t : ⊤_ 𝒳 ⟶ ι.obj A)
    (hFS : ∀ X, IsPullback (adj.unit.app X) (terminal.from X) (ι.map (p X)) t)
    (hPD : ∀ Y, Nonempty (IsLimit (BinaryFan.mk (adj.counit.app Y) (p (ι.obj Y)))))
    {F G : 𝒳 ⥤ 𝒟} [PreservesLimitsOfShape WalkingCospan G]
    [∀ Y, PreservesLimit (pair Y A) (ι ⋙ G)]
    (hG : IsTerminal (G.obj (⊤_ 𝒳)))
    (σ : ι ⋙ F ⟶ ι ⋙ G)
    (hσ : F.map t ≫ σ.app A = hG.from _ ≫ G.map t) :
    ∃ ν : F ⟶ G, ∀ Y, ν.app (ι.obj Y) = σ.app Y := by
  have hw : ∀ X, (F.map (adj.unit.app X) ≫ σ.app (j.obj X)) ≫ G.map (ι.map (p X)) =
      hG.from (F.obj X) ≫ G.map t := by
    intro X
    have h1 : F.map (adj.unit.app X) ≫ F.map (ι.map (p X)) =
        F.map (terminal.from X) ≫ F.map t := by
      rw [← F.map_comp, ← F.map_comp, (hFS X).w]
    have h2 : F.map (ι.map (p X)) ≫ σ.app A = σ.app (j.obj X) ≫ G.map (ι.map (p X)) :=
      σ.naturality (p X)
    rw [Category.assoc, ← h2, ← Category.assoc, h1, Category.assoc, hσ, ← Category.assoc]
    congr 1
    exact hG.hom_ext _ _
  let νapp : ∀ X, F.obj X ⟶ G.obj X := fun X => ((hFS X).map G).lift _ _ (hw X)
  have hνfst : ∀ X, νapp X ≫ G.map (adj.unit.app X) =
      F.map (adj.unit.app X) ≫ σ.app (j.obj X) := fun X => IsPullback.lift_fst _ _ _ _
  refine ⟨{ app := νapp, naturality := ?_ }, ?_⟩
  · intro X X' h
    apply ((hFS X').map G).hom_ext
    · have e3 : F.map (ι.map (j.map h)) ≫ σ.app (j.obj X') =
          σ.app (j.obj X) ≫ G.map (ι.map (j.map h)) := σ.naturality (j.map h)
      have e4 : adj.unit.app X ≫ ι.map (j.map h) = h ≫ adj.unit.app X' :=
        adj.unit_naturality h
      calc (F.map h ≫ νapp X') ≫ G.map (adj.unit.app X')
          = F.map h ≫ F.map (adj.unit.app X') ≫ σ.app (j.obj X') := by
            rw [Category.assoc, hνfst]
        _ = F.map (adj.unit.app X) ≫ F.map (ι.map (j.map h)) ≫ σ.app (j.obj X') := by
            rw [← Category.assoc, ← F.map_comp, ← e4, F.map_comp, Category.assoc]
        _ = (F.map (adj.unit.app X) ≫ σ.app (j.obj X)) ≫ G.map (ι.map (j.map h)) := by
            rw [e3, Category.assoc]
        _ = (νapp X ≫ G.map h) ≫ G.map (adj.unit.app X') := by
            rw [← hνfst, Category.assoc, Category.assoc, ← G.map_comp, ← G.map_comp, e4]
    · exact hG.hom_ext _ _
  · intro Y
    have hl := mapIsLimitOfPreservesOfIsLimit (ι ⋙ G) _ _ (hPD Y).some
    show νapp (ι.obj Y) = σ.app Y
    apply ((hFS (ι.obj Y)).map G).hom_ext
    · rw [hνfst]
      refine BinaryFan.IsLimit.hom_ext hl ?_ ?_
      · change (F.map (adj.unit.app (ι.obj Y)) ≫ σ.app (j.obj (ι.obj Y))) ≫
            G.map (ι.map (adj.counit.app Y)) =
          (σ.app Y ≫ G.map (adj.unit.app (ι.obj Y))) ≫ G.map (ι.map (adj.counit.app Y))
        have e5 : F.map (ι.map (adj.counit.app Y)) ≫ σ.app Y =
            σ.app (j.obj (ι.obj Y)) ≫ G.map (ι.map (adj.counit.app Y)) :=
          σ.naturality (adj.counit.app Y)
        rw [Category.assoc, ← e5, ← Category.assoc, ← F.map_comp, Category.assoc,
          ← G.map_comp, adj.right_triangle_components]
        simp
      · change (F.map (adj.unit.app (ι.obj Y)) ≫ σ.app (j.obj (ι.obj Y))) ≫
            G.map (ι.map (p (ι.obj Y))) =
          (σ.app Y ≫ G.map (adj.unit.app (ι.obj Y))) ≫ G.map (ι.map (p (ι.obj Y)))
        rw [hw, Category.assoc, ← G.map_comp, (hFS (ι.obj Y)).w, G.map_comp,
          ← Category.assoc]
        congr 1
        exact hG.hom_ext _ _
    · exact hG.hom_ext _ _

end SliceGeneral

/-- In a cartesian monoidal category, the graph of `p : E ⟶ A` is the pullback of
`p ▷ A` along the diagonal of `A`. Step of chart_slice_module_direct_image_base_change. -/
private theorem graph_isPullback {𝒞 : Type*} [Category 𝒞] [CartesianMonoidalCategory 𝒞]
    {E A : 𝒞} (p : E ⟶ A) :
    IsPullback (CartesianMonoidalCategory.lift (𝟙 E) p) p
      (p ▷ A) (CartesianMonoidalCategory.lift (𝟙 A) (𝟙 A)) := by
  refine ⟨⟨by ext <;> simp⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => s.fst ≫ SemiCartesianMonoidalCategory.fst E A) ?_ ?_ ?_⟩⟩
  · intro s
    have hc := s.condition
    have h1 := congrArg (· ≫ SemiCartesianMonoidalCategory.fst A A) hc
    have h2 := congrArg (· ≫ SemiCartesianMonoidalCategory.snd A A) hc
    simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_snd, Category.comp_id] at h1 h2
    ext
    · simp
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd]
      rw [h1, h2]
  · intro s
    have hc := s.condition
    have h1 := congrArg (· ≫ SemiCartesianMonoidalCategory.fst A A) hc
    simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      CartesianMonoidalCategory.lift_fst, Category.comp_id] at h1
    simpa [Category.assoc] using h1
  · intro s m h₁ _
    rw [← h₁]
    simp

section Kit

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C} [HasWeakSheafify J (Type w)]

/-- The slice toolkit at an object `U`: a left adjoint `j` of the inverse image of a slice
projection, the structure maps `p` to the sheafified representable, the fibre description of
every slice sheaf over the tautological section, the product description of `j` on restricted
sheaves, invertibility of `p` on terminal sheaves, and pullback preservation of `j`.
Step of chart_slice_module_direct_image_base_change. -/
private theorem sliceKit (U : C) (r : GeometricMorphism J (J.over U))
    (e₀ : r.L ≅ J.overPullback (Type w) U)
    (t : ⊤_ (Sheaf (J.over U) (Type w)) ⟶
      r.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
    (ht : ∀ (B : Over U) x,
      ((t ≫ e₀.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app (op B)) x =
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op B.left) B.hom) :
    ∃ (j : Sheaf (J.over U) (Type w) ⥤ Sheaf J (Type w)) (adj : j ⊣ r.L)
      (p : ∀ X, j.obj X ⟶ (presheafToSheaf J (Type w)).obj (yoneda.obj U)),
      (∀ {X X' : Sheaf (J.over U) (Type w)} (h : X ⟶ X'), j.map h ≫ p X' = p X) ∧
      (∀ X, IsPullback (adj.unit.app X) (terminal.from X) (r.L.map (p X)) t) ∧
      (∀ Y, Nonempty (IsLimit (BinaryFan.mk (adj.counit.app Y) (p (r.L.obj Y))))) ∧
      (∀ X, IsTerminal X → IsIso (p X)) ∧
      Nonempty (PreservesLimitsOfShape WalkingCospan j) := by
  obtain ⟨⟨e, κ, hTop, hsec⟩⟩ := sliceSiteOverSheafEquiv (J := J) U
  let A := (presheafToSheaf J (Type w)).obj (yoneda.obj U)
  let κ' : toOver A ⋙ e.inverse ≅ r.L :=
    Functor.isoWhiskerRight κ.symm e.inverse ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ e.unitIso.symm ≪≫ Functor.rightUnitor _ ≪≫ e₀.symm
  have hκ'hom : ∀ Z, κ'.hom.app Z =
      e.inverse.map (κ.inv.app Z) ≫ e.unitIso.inv.app _ ≫ e₀.inv.app Z := by
    intro Z
    simp [κ']
  have hκ'inv : ∀ Z, κ'.inv.app Z =
      e₀.hom.app Z ≫ e.unitIso.hom.app _ ≫ e.inverse.map (κ.hom.app Z) := by
    intro Z
    simp [κ']
    rfl
  let adj : e.functor ⋙ Over.forget A ⊣ r.L :=
    (e.toAdjunction.comp (forgetAdjToOver A)).ofNatIsoRight κ'
  let p : ∀ X, (e.functor ⋙ Over.forget A).obj X ⟶ A := fun X => (e.functor.obj X).hom
  have hunit : ∀ X, adj.unit.app X =
      e.unit.app X ≫ e.inverse.map ((forgetAdjToOver A).unit.app (e.functor.obj X)) ≫
        e.inverse.map (κ.inv.app _) ≫ e.unitIso.inv.app _ ≫ e₀.inv.app _ := by
    intro X
    rw [Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app,
      Adjunction.comp_unit_app, hκ'hom]
    simp
  have hcounit : ∀ Y, adj.counit.app Y =
      (e.functor.map (e₀.hom.app Y) ≫ κ.hom.app Y).left ≫
        SemiCartesianMonoidalCategory.fst Y A := by
    intro Y
    have h1 : e.functor.map (e.inverse.map (κ.hom.app Y)) ≫ e.counit.app ((toOver A).obj Y) =
        e.counit.app (e.functor.obj ((J.overPullback (Type w) U).obj Y)) ≫ κ.hom.app Y :=
      e.counit_naturality (κ.hom.app Y)
    have h2 : e.functor.map (e.unitIso.hom.app ((J.overPullback (Type w) U).obj Y)) ≫
        e.counit.app (e.functor.obj ((J.overPullback (Type w) U).obj Y)) = 𝟙 _ :=
      e.functor_unit_comp _
    have key : e.functor.map (e₀.hom.app Y ≫
        e.unitIso.hom.app ((J.overPullback (Type w) U).obj Y) ≫
          e.inverse.map (κ.hom.app Y)) ≫ e.counit.app ((toOver A).obj Y) =
        e.functor.map (e₀.hom.app Y) ≫ κ.hom.app Y := by
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, h1,
        ← Category.assoc (e.functor.map (e.unitIso.hom.app _)), h2, Category.id_comp]
    rw [Adjunction.ofNatIsoRight_counit, NatTrans.comp_app, Functor.whiskerRight_app,
      Adjunction.comp_counit_app, hκ'inv, ← key]
    simp only [Functor.comp_map, Over.forget_map, Over.comp_left,
      forgetAdjToOver_counit_app, Equivalence.toAdjunction_counit]
    rfl
  have hTopT : IsTerminal (e.functor.obj (⊤_ (Sheaf (J.over U) (Type w)))) :=
    terminalIsTerminal.ofIso hTop.symm
  -- the graph square in the slice category
  have hgraph : ∀ Z : Over A, IsPullback ((forgetAdjToOver A).unit.app Z)
      (Over.homMk Z.hom (by simp) : Z ⟶ Over.mk (𝟙 A))
      ((toOver A).map Z.hom)
      (Over.homMk (CartesianMonoidalCategory.lift (𝟙 A) (𝟙 A))
        (CartesianMonoidalCategory.lift_snd _ _) :
        Over.mk (𝟙 A) ⟶ (toOver A).obj A) := by
    intro Z
    refine IsPullback.of_map (Over.forget A) ?_ (graph_isPullback Z.hom)
    apply Over.OverMorphism.ext
    simp only [Over.comp_left]
    exact (graph_isPullback Z.hom).w
  have hdiag : chartDiagonalSection (J := J) U = Over.mkIdTerminal.from _ ≫
      (Over.homMk (CartesianMonoidalCategory.lift (𝟙 A) (𝟙 A))
        (CartesianMonoidalCategory.lift_snd _ _) :
        Over.mk (𝟙 A) ⟶ (toOver A).obj A) := by
    apply Over.OverMorphism.ext
    apply CartesianMonoidalCategory.hom_ext
    · have h := chartDiagonalSection_fst (J := J) U
      dsimp only at h
      refine h.trans ?_
      have e2 : CartesianMonoidalCategory.lift (𝟙 A) (𝟙 A) ≫
          SemiCartesianMonoidalCategory.fst A A = 𝟙 A := CartesianMonoidalCategory.lift_fst _ _
      simp only [Over.comp_left, Over.mkIdTerminal_from_left]
      exact (Category.comp_id _).symm.trans
        (congrArg (fun x => (⊤_ (Over A)).hom ≫ x) e2.symm)
    · exact (Over.w (chartDiagonalSection (J := J) U)).trans (Over.w _).symm
  have hsec' : hTop.inv ≫ e.functor.map (t ≫ e₀.hom.app A) ≫ κ.hom.app A =
      chartDiagonalSection (J := J) U := hsec (t ≫ e₀.hom.app A) ht
  refine ⟨e.functor ⋙ Over.forget A, adj, p, ?_, ?_, ?_, ?_, ⟨inferInstance⟩⟩
  · intro X X' h
    exact Over.w (e.functor.map h)
  · intro X
    let e₂ : (toOver A).obj (e.functor.obj X).left ≅
        e.functor.obj (r.L.obj (e.functor.obj X).left) :=
      (κ.app (e.functor.obj X).left).symm ≪≫
        e.functor.mapIso (e₀.app (e.functor.obj X).left).symm
    let e₄ : (toOver A).obj A ≅ e.functor.obj (r.L.obj A) :=
      (κ.app A).symm ≪≫ e.functor.mapIso (e₀.app A).symm
    let e₃ : Over.mk (𝟙 A) ≅ e.functor.obj (⊤_ (Sheaf (J.over U) (Type w))) :=
      Over.mkIdTerminal.uniqueUpToIso hTopT
    have H : IsPullback (e.functor.map (adj.unit.app X)) (e.functor.map (terminal.from X))
        (e.functor.map (r.L.map (p X))) (e.functor.map t) := by
      refine (hgraph (e.functor.obj X)).of_iso (Iso.refl _) e₂ e₃ e₄ ?_ ?_ ?_ ?_
      · rw [Iso.refl_hom, Category.id_comp, hunit X]
        simp only [e₂, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom]
        simp
      · exact hTopT.hom_ext _ _
      · simp only [e₂, e₄, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
          Category.assoc]
        have h1 := κ.inv.naturality (e.functor.obj X).hom
        have h2 := e₀.inv.naturality (e.functor.obj X).hom
        simp only [Functor.comp_map] at h1
        rw [reassoc_of% h1, ← Functor.map_comp, h2, Functor.map_comp]
      · simp only [e₃, e₄, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom]
        have hs := hsec'
        rw [hdiag] at hs
        have hs2 : e.functor.map t = hTop.hom ≫ Over.mkIdTerminal.from _ ≫
            (Over.homMk (CartesianMonoidalCategory.lift (𝟙 A) (𝟙 A))
              (CartesianMonoidalCategory.lift_snd _ _) :
              Over.mk (𝟙 A) ⟶ (toOver A).obj A) ≫
            κ.inv.app A ≫ e.functor.map (e₀.inv.app A) := by
          rw [← reassoc_of% hs]
          simp only [Iso.hom_inv_id_assoc, Iso.hom_inv_id_app_assoc, Functor.map_comp,
            Category.assoc]
          rw [← Functor.map_comp, Iso.hom_inv_id_app]
          erw [CategoryTheory.Functor.map_id, Category.comp_id]
        have ht3 : (Over.mkIdTerminal.uniqueUpToIso hTopT).hom ≫ hTop.hom ≫
            Over.mkIdTerminal.from _ = 𝟙 _ := Over.mkIdTerminal.hom_ext _ _
        rw [hs2, reassoc_of% ht3]
    refine IsPullback.of_map e.functor ?_ H
    apply e.functor.map_injective
    rw [Functor.map_comp, Functor.map_comp]
    exact H.w
  · intro Y
    let ψ := e.functor.mapIso (e₀.app Y) ≪≫ κ.app Y
    have hψ : ψ.inv ≫ (e.functor.map (e₀.hom.app Y) ≫ κ.hom.app Y) = 𝟙 _ := ψ.inv_hom_id
    refine ⟨IsLimit.ofIsoLimit (CartesianMonoidalCategory.tensorProductIsBinaryProduct Y A)
      (BinaryFan.ext ((Over.forget A).mapIso ψ).symm ?_ ?_)⟩
    · change SemiCartesianMonoidalCategory.fst Y A = ψ.inv.left ≫ adj.counit.app Y
      rw [hcounit Y]
      erw [← Category.assoc, ← Over.comp_left, hψ]
      exact (Category.id_comp _).symm
    · change SemiCartesianMonoidalCategory.snd Y A = ψ.inv.left ≫ (e.functor.obj (r.L.obj Y)).hom
      exact (Over.w ψ.inv).symm
  · intro X hX
    have hX' : IsTerminal (e.functor.obj X) := hX.isTerminalObj e.functor
    let i := hX'.uniqueUpToIso (Over.mkIdTerminal (X := A))
    have hw := Over.w i.hom
    have : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget A).map i.hom))
    have : IsIso ((Over.mk (𝟙 A)).hom) := inferInstanceAs (IsIso (𝟙 A))
    show IsIso (e.functor.obj X).hom
    rw [← hw]
    infer_instance

/-- A natural transformation out of sheaves on a slice site, into a functor which preserves
finite limits, is determined by its components at the restrictions of sheaves on the whole
site. -/
theorem slice_natTrans_ext (U : C) (r : GeometricMorphism J (J.over U))
    (e₀ : r.L ≅ J.overPullback (Type w) U)
    (t : ⊤_ (Sheaf (J.over U) (Type w)) ⟶
      r.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
    (ht : ∀ (B : Over U) x,
      ((t ≫ e₀.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app (op B)) x =
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op B.left) B.hom)
    {D : Type*} [Category* D] {F G : Sheaf (J.over U) (Type w) ⥤ D} [PreservesFiniteLimits G]
    {ν₁ ν₂ : F ⟶ G} (h : ∀ Y, ν₁.app (r.L.obj Y) = ν₂.app (r.L.obj Y)) : ν₁ = ν₂ := by
  obtain ⟨j, adj, p, -, hPull, -⟩ := sliceKit U r e₀ t ht
  exact slice_extend_unique r.L adj _ p t hPull h

end Kit

section ChartSlice

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]

/-- The Beck-Chevalley comparison of a chart-slice square is invertible: restriction to the
slice commutes with direct image along a slice lift that carries the tautological section
to the tautological section through an invertible chart map. Step of
chart_slice_module_direct_image_base_change. -/
private theorem chartSlice_mate_isIso
    (v : GeometricMorphism J K) {U : C} {V : D}
    (chartMap : v.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V)) [IsIso chartMap]
    (rEt : GeometricMorphism J (J.over U)) (rFl : GeometricMorphism K (K.over V))
    (eEt : rEt.L ≅ J.overPullback (Type w) U) (eFl : rFl.L ≅ K.overPullback (Type w) V)
    (vA : GeometricMorphism (J.over U) (K.over V))
    (s : TwoSquare rEt.L v.L vA.L rFl.L) [IsIso s]
    (tEt : ⊤_ (Sheaf (J.over U) (Type w)) ⟶
      rEt.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
    (tFl : ⊤_ (Sheaf (K.over V) (Type w)) ⟶
      rFl.L.obj ((presheafToSheaf K (Type w)).obj (yoneda.obj V)))
    (hTautEt : ∀ (B : Over U) x,
      ((tEt ≫ eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app (op B)) x =
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op B.left) B.hom)
    (hTautFl : ∀ (B : Over V) x,
      ((tFl ≫ eFl.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V))).hom.app (op B)) x =
      ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj V)).app (op B.left) B.hom)
    (hSection : vA.L.map tEt ≫ s.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
      rFl.L.map chartMap = terminal.from _ ≫ tFl) :
    IsIso (mateEquiv v.adj vA.adj s) := by
  have := v.preservesFiniteLimits
  have := vA.preservesFiniteLimits
  obtain ⟨jU, adjU, pU, hpU, hFSU, hPDU, htermU, ⟨hpresU⟩⟩ :=
    sliceKit U rEt eEt tEt hTautEt
  obtain ⟨jV, adjV, pV, hpV, hFSV, hPDV, htermV, ⟨hpresV⟩⟩ :=
    sliceKit V rFl eFl tFl hTautFl
  let α : TwoSquare vA.L jU jV v.L := (mateEquiv adjU adjV).symm s
  have hα : mateEquiv adjU adjV α = s := Equiv.apply_symm_apply _ _
  have CL2 : ∀ X, α.app X ≫ v.L.map (pU X) ≫ chartMap = pV (vA.L.obj X) := by
    intro X
    have hu : adjV.unit.app (vA.L.obj X) ≫ rFl.L.map (α.app X) =
        vA.L.map (adjU.unit.app X) ≫ s.app (jU.obj X) :=
      (unit_mateEquiv_symm adjU adjV s X).symm
    have hn : s.app (jU.obj X) ≫ rFl.L.map (v.L.map (pU X)) =
        vA.L.map (rEt.L.map (pU X)) ≫
          s.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
      (s.naturality (pU X)).symm
    apply (adjV.homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, (hFSV (vA.L.obj X)).w,
      Functor.map_comp, ← Category.assoc, hu, Category.assoc, Functor.map_comp,
      reassoc_of% hn, ← Functor.map_comp_assoc, (hFSU X).w, Functor.map_comp,
      Category.assoc, hSection, ← Category.assoc]
    congr 1
    exact terminal.hom_ext _ _
  have CL1 : ∀ Y, jV.map (s.app Y) ≫ adjV.counit.app (v.L.obj Y) =
      α.app (rEt.L.obj Y) ≫ v.L.map (adjU.counit.app Y) := fun Y =>
    mateEquiv_counit_symm adjU adjV s Y
  have hα_iso : IsIso α := by
    have : PreservesLimitsOfShape WalkingCospan jV := hpresV
    have : PreservesLimitsOfShape WalkingCospan jU := hpresU
    have hι : ∀ Y, IsIso (α.app (rEt.L.obj Y)) := by
      intro Y
      have l₁ := (hPDV (v.L.obj Y)).some
      have l₂ := BinaryFan.isLimitCompRightIso _ chartMap
        (mapIsLimitOfPreservesOfIsLimit v.L _ _ (hPDU Y).some)
      have e : α.app (rEt.L.obj Y) =
          jV.map (s.app Y) ≫ (l₁.conePointUniqueUpToIso l₂).hom := by
        apply BinaryFan.IsLimit.hom_ext l₂
        · have h1 := IsLimit.conePointUniqueUpToIso_hom_comp l₁ l₂ ⟨WalkingPair.left⟩
          simp only [BinaryFan.mk_fst, BinaryFan.π_app_left] at h1 ⊢
          rw [Category.assoc, h1]
          exact (CL1 Y).symm
        · have h2 := IsLimit.conePointUniqueUpToIso_hom_comp l₁ l₂ ⟨WalkingPair.right⟩
          simp only [BinaryFan.mk_snd, BinaryFan.π_app_right] at h2 ⊢
          rw [Category.assoc, h2, CL2]
          exact (hpV (s.app Y)).symm
      rw [e]
      infer_instance
    have htop : IsIso (α.app (⊤_ _)) := by
      have h1 : IsIso (pU (⊤_ (Sheaf (J.over U) (Type w)))) := htermU _ terminalIsTerminal
      have h2 : IsIso (pV (vA.L.obj (⊤_ (Sheaf (J.over U) (Type w))))) :=
        htermV _ (terminalIsTerminal.isTerminalObj vA.L)
      have h3 : IsIso (α.app (⊤_ (Sheaf (J.over U) (Type w))) ≫
          v.L.map (pU (⊤_ (Sheaf (J.over U) (Type w)))) ≫ chartMap) := by
        rw [CL2]
        exact h2
      exact IsIso.of_isIso_comp_right (α.app (⊤_ (Sheaf (J.over U) (Type w))))
        (v.L.map (pU (⊤_ (Sheaf (J.over U) (Type w)))) ≫ chartMap)
    have hall : ∀ X, IsIso (α.app X) := fun X =>
      slice_isIso_app_of_restricted adjU pU tEt hFSU α hι htop X
    exact NatIso.isIso_of_isIso_app α
  have hfin := iterated_mateEquiv_conjugateEquiv adjU adjV vA.adj v.adj α
  rw [hα] at hfin
  rw [hfin]
  infer_instance

/-- The tautological section of the slice at `U`, restricted along `Over.map a`, is the
tautological section of the slice at `U'` followed by the map of sheafified representables
induced by `a`. Step of chart_slice_module_direct_image_base_change. -/
private theorem taut_restrict {U U' : C} (a : U' ⟶ U)
    (τ : ⊤_ (Sheaf (J.over U) (Type w)) ⟶
      (J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
    (τ' : ⊤_ (Sheaf (J.over U') (Type w)) ⟶
      (J.overPullback (Type w) U').obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U')))
    (hτ : ∀ (B : Over U) x, (τ.hom.app (op B)) x =
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op B.left) B.hom)
    (hτ' : ∀ (B : Over U') x, (τ'.hom.app (op B)) x =
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U')).app (op B.left)
        B.hom) :
    ((Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U)).map τ =
      terminal.from _ ≫ τ' ≫ (J.overPullback (Type w) U').map
        ((presheafToSheaf J (Type w)).map (yoneda.map a)) := by
  apply Sheaf.hom_ext
  ext B x
  have hu := ConcreteCategory.congr_hom
    (NatTrans.congr_app ((sheafificationAdjunction J (Type w)).unit.naturality
      (yoneda.map a)) (op B.unop.left)) B.unop.hom
  simp only [NatTrans.comp_app_apply, Functor.id_map, Functor.comp_map,
    yoneda_map_app, TypeCat.ofHom_apply] at hu
  have h1 := hτ ((Over.map a).obj B.unop) x
  have h2 := hτ' B.unop
    (ConcreteCategory.hom ((terminal.from
      (((Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U)).obj
        (⊤_ (Sheaf (J.over U) (Type w))))).hom.app B) x)
  refine h1.trans (hu.trans ?_)
  rw [← h2]
  rfl

end ChartSlice

section Underlying

/-- The underlying map of the ring-sheaf comparison of an invertible two-morphism is its
component on the underlying set sheaf. Step of
chart_slice_module_direct_image_base_change. -/
private theorem cmp_underlying {C' D' : Type w} [SmallCategory C'] [SmallCategory D']
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {g₁ g₂ : GeometricMorphism J' K'} (t : GeometricMorphism.Iso g₁ g₂)
    (R' : Sheaf J' CommRingCat.{w}) :
    (sheafCompose K' (forget CommRingCat.{w})).map
        ((Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison t).hom.app R') =
      t.alpha.hom.app ((sheafCompose J' (forget CommRingCat.{w})).obj R') := by
  have h := ringedTwoMorphism_underlying (R := R') t
  dsimp only at h
  rw [Sheaf.RingedToposMorphism.underlyingInverseImageIdentification_hom_app_id,
    Sheaf.RingedToposMorphism.underlyingInverseImageIdentification_hom_app_id] at h
  exact (Category.id_comp _).symm.trans (h.trans (Category.comp_id _))

end Underlying

section ChartSliceRing

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]

/-- On underlying set sheaves, the structure map of the slice morphism of a chart-slice
datum is the transported structure map of the ringed-topos morphism. Step of
chart_slice_module_direct_image_base_change. -/
private theorem chartSlice_underlying_structureMap
    {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
    {v : Sheaf.RingedToposMorphism R T} {U : C} {V : D}
    {chartMap : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V)}
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (dat : ChartSliceData R T v U V chartMap)
    (sf : TwoSquare dat.rEt.geometric.L v.geometric.L dat.vA.geometric.L
      dat.rFl.geometric.L)
    (hsf : sf = dat.square.toGeometricIso.alpha.hom) :
    dat.vA.geometric.L.map (dat.eEt.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)) ≫
        (sheafCompose (K.over V) (forget CommRingCat.{w})).map dat.vA.structureMap =
      sf.app ((sheafCompose J (forget CommRingCat.{w})).obj R) ≫
        dat.rFl.geometric.L.map ((sheafCompose K (forget CommRingCat.{w})).map v.structureMap) ≫
        dat.eFl.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T) := by
  subst hsf
  have h0 := congrArg (sheafCompose (K.over V) (forget CommRingCat.{w})).map
    dat.square.structureMap_compat
  rw [Functor.map_comp, cmp_underlying, ringedComposite_underlyingStructureMap,
    ringedComposite_underlyingStructureMap] at h0
  have hE : (sheafCompose (J.over U) (forget CommRingCat.{w})).map dat.rEt.structureMap =
      dat.eEt.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R) := by
    have h := dat.hStructEt
    rw [Sheaf.RingedToposMorphism.underlyingInverseImageIdentification_hom_app_id] at h
    exact (Category.id_comp _).symm.trans h
  have hF : (sheafCompose (K.over V) (forget CommRingCat.{w})).map dat.rFl.structureMap =
      dat.eFl.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T) := by
    have h := dat.hStructFl
    rw [Sheaf.RingedToposMorphism.underlyingInverseImageIdentification_hom_app_id] at h
    exact (Category.id_comp _).symm.trans h
  rw [hE, hF] at h0
  exact h0.symm

/-- Sets-level base change for chart slices: a transformation from restriction-then-slice-image
to slice-image-then-restriction, prescribed on restricted sheaves by the two slice squares,
whose Beck-Chevalley mate is invertible. Step of chart_slice_module_direct_image_base_change. -/
private theorem chartSlice_setsBaseChange
    (v : GeometricMorphism J K) {U U' : C} {V V' : D} (a : U' ⟶ U) (b : V' ⟶ V)
    (chartMap : v.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V)) [IsIso chartMap]
    (chartMap' : v.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U')) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V')) [IsIso chartMap']
    (hnat : v.L.map ((presheafToSheaf J (Type w)).map (yoneda.map a)) ≫ chartMap =
      chartMap' ≫ (presheafToSheaf K (Type w)).map (yoneda.map b))
    (rEt : GeometricMorphism J (J.over U)) (rFl : GeometricMorphism K (K.over V))
    (rEt' : GeometricMorphism J (J.over U')) (rFl' : GeometricMorphism K (K.over V'))
    (eEt : rEt.L ≅ J.overPullback (Type w) U) (eFl : rFl.L ≅ K.overPullback (Type w) V)
    (eEt' : rEt'.L ≅ J.overPullback (Type w) U') (eFl' : rFl'.L ≅ K.overPullback (Type w) V')
    (f : GeometricMorphism (J.over U) (K.over V))
    (g : GeometricMorphism (J.over U') (K.over V'))
    (sf : TwoSquare rEt.L v.L f.L rFl.L) [IsIso sf]
    (sg : TwoSquare rEt'.L v.L g.L rFl'.L) [IsIso sg]
    (tEt : ⊤_ (Sheaf (J.over U) (Type w)) ⟶
      rEt.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
    (tFl : ⊤_ (Sheaf (K.over V) (Type w)) ⟶
      rFl.L.obj ((presheafToSheaf K (Type w)).obj (yoneda.obj V)))
    (tEt' : ⊤_ (Sheaf (J.over U') (Type w)) ⟶
      rEt'.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U')))
    (tFl' : ⊤_ (Sheaf (K.over V') (Type w)) ⟶
      rFl'.L.obj ((presheafToSheaf K (Type w)).obj (yoneda.obj V')))
    (hTautEt : ∀ (B : Over U) x,
      ((tEt ≫ eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app (op B)) x =
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op B.left) B.hom)
    (hTautFl : ∀ (B : Over V) x,
      ((tFl ≫ eFl.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V))).hom.app (op B)) x =
      ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj V)).app (op B.left) B.hom)
    (hTautEt' : ∀ (B : Over U') x,
      ((tEt' ≫ eEt'.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U'))).hom.app
        (op B)) x =
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U')).app (op B.left) B.hom)
    (hTautFl' : ∀ (B : Over V') x,
      ((tFl' ≫ eFl'.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V'))).hom.app
        (op B)) x =
      ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj V')).app (op B.left) B.hom)
    (hSection : f.L.map tEt ≫ sf.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
      rFl.L.map chartMap = terminal.from _ ≫ tFl)
    (hSection' : g.L.map tEt' ≫ sg.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U')) ≫
      rFl'.L.map chartMap' = terminal.from _ ≫ tFl')
    (C₀ : Sheaf (J.over U) (Type w) ⥤ Sheaf (J.over U') (Type w))
    (D₀ : Sheaf (K.over V) (Type w) ⥤ Sheaf (K.over V') (Type w))
    [PreservesFiniteLimits C₀] [PreservesFiniteLimits D₀]
    (ρU : rEt.L ⋙ C₀ ≅ rEt'.L) (ρV : rFl.L ⋙ D₀ ≅ rFl'.L)
    (hTRU : C₀.map tEt ≫ ρU.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
      terminal.from _ ≫ tEt' ≫ rEt'.L.map ((presheafToSheaf J (Type w)).map (yoneda.map a)))
    (hTRV : D₀.map tFl ≫ ρV.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V)) =
      terminal.from _ ≫ tFl' ≫ rFl'.L.map ((presheafToSheaf K (Type w)).map (yoneda.map b))) :
    ∃ ν : C₀ ⋙ g.L ⟶ f.L ⋙ D₀,
      (∀ Y, ν.app (rEt.L.obj Y) = g.L.map (ρU.hom.app Y) ≫ sg.app Y ≫
        ρV.inv.app (v.L.obj Y) ≫ D₀.map (inv (sf.app Y))) ∧
      IsIso (mateEquiv f.adj g.adj ν) := by
  have := v.preservesFiniteLimits
  have := f.preservesFiniteLimits
  have := g.preservesFiniteLimits
  have := rEt.preservesFiniteLimits
  have := rFl.preservesFiniteLimits
  obtain ⟨jU, adjU, pU, hpU, hFSU, hPDU, htermU, ⟨hpresU⟩⟩ :=
    sliceKit U rEt eEt tEt hTautEt
  let σ : rEt.L ⋙ (C₀ ⋙ g.L) ⟶ rEt.L ⋙ (f.L ⋙ D₀) :=
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight ρU.hom g.L ≫ sg ≫
      Functor.whiskerLeft v.L ρV.inv ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (inv sf) D₀ ≫ (Functor.associator _ _ _).hom
  have hσapp : ∀ Y, σ.app Y = g.L.map (ρU.hom.app Y) ≫ sg.app Y ≫
      ρV.inv.app (v.L.obj Y) ≫ D₀.map (inv (sf.app Y)) := by
    intro Y
    simp [σ]
  have hG : IsTerminal ((f.L ⋙ D₀).obj (⊤_ (Sheaf (J.over U) (Type w)))) :=
    terminalIsTerminal.isTerminalObj (f.L ⋙ D₀)
  have hσ : (C₀ ⋙ g.L).map tEt ≫ σ.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
      hG.from ((C₀ ⋙ g.L).obj (⊤_ (Sheaf (J.over U) (Type w)))) ≫ (f.L ⋙ D₀).map tEt := by
    have h1 : D₀.map (inv (sf.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))) ≫
        D₀.map (sf.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
          rFl.L.map chartMap) ≫ ρV.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V)) =
        D₀.map (rFl.L.map chartMap) ≫
          ρV.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V)) := by
      rw [← Functor.map_comp_assoc, IsIso.inv_hom_id_assoc]
    have h2 : ρV.inv.app (v.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
        D₀.map (rFl.L.map chartMap) ≫
          ρV.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V)) =
        rFl'.L.map chartMap := by
      have hn : rFl'.L.map chartMap ≫
          ρV.inv.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V)) =
          ρV.inv.app (v.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
            D₀.map (rFl.L.map chartMap) := ρV.inv.naturality chartMap
      rw [← Category.assoc, ← hn, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    have h3 : g.L.map (C₀.map tEt) ≫
        g.L.map (ρU.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) =
        g.L.map (terminal.from _) ≫ g.L.map tEt' ≫
          g.L.map (rEt'.L.map ((presheafToSheaf J (Type w)).map (yoneda.map a))) := by
      rw [← Functor.map_comp, hTRU, Functor.map_comp, Functor.map_comp]
    have h4 : g.L.map (rEt'.L.map ((presheafToSheaf J (Type w)).map (yoneda.map a))) ≫
        sg.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
        sg.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U')) ≫
          rFl'.L.map (v.L.map ((presheafToSheaf J (Type w)).map (yoneda.map a))) :=
      sg.naturality _
    have h5 : rFl'.L.map (v.L.map ((presheafToSheaf J (Type w)).map (yoneda.map a))) ≫
        rFl'.L.map chartMap =
        rFl'.L.map chartMap' ≫ rFl'.L.map ((presheafToSheaf K (Type w)).map (yoneda.map b)) := by
      rw [← Functor.map_comp, hnat, Functor.map_comp]
    have lhs : (C₀ ⋙ g.L).map tEt ≫ σ.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
        D₀.map (sf.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
          rFl.L.map chartMap) ≫ ρV.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V)) =
        (g.L.map (terminal.from _) ≫ terminal.from _) ≫ tFl' ≫
          rFl'.L.map ((presheafToSheaf K (Type w)).map (yoneda.map b)) := by
      rw [hσapp, Functor.comp_map]
      simp only [Category.assoc]
      rw [h1, h2, reassoc_of% h3, reassoc_of% h4, h5, reassoc_of% hSection']
    have rhs : hG.from ((C₀ ⋙ g.L).obj (⊤_ (Sheaf (J.over U) (Type w)))) ≫ (f.L ⋙ D₀).map tEt ≫
        D₀.map (sf.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
          rFl.L.map chartMap) ≫ ρV.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V)) =
        (hG.from ((C₀ ⋙ g.L).obj (⊤_ (Sheaf (J.over U) (Type w)))) ≫
          D₀.map (terminal.from _) ≫ terminal.from _) ≫ tFl' ≫
          rFl'.L.map ((presheafToSheaf K (Type w)).map (yoneda.map b)) := by
      rw [Functor.comp_map, ← Functor.map_comp_assoc, hSection,
        Functor.map_comp, Category.assoc, hTRV]
      simp only [Category.assoc]
    rw [← cancel_mono (D₀.map (sf.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
      rFl.L.map chartMap) ≫ ρV.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V))),
      Category.assoc, Category.assoc, lhs, rhs]
    congr 1
    exact terminal.hom_ext _ _
  obtain ⟨ν, hν⟩ := slice_extend adjU pU tEt hFSU hPDU (F := C₀ ⋙ g.L) (G := f.L ⋙ D₀)
    hG σ hσ
  have hνr : ∀ Y, ν.app (rEt.L.obj Y) = g.L.map (ρU.hom.app Y) ≫ sg.app Y ≫
      ρV.inv.app (v.L.obj Y) ≫ D₀.map (inv (sf.app Y)) := fun Y => (hν Y).trans (hσapp Y)
  refine ⟨ν, hνr, ?_⟩
  have : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
  have : PreservesLimitsOfSize.{0, 0} g.R := g.adj.rightAdjoint_preservesLimits
  have hABCf : IsIso (mateEquiv v.adj f.adj sf) :=
    chartSlice_mate_isIso v chartMap rEt rFl eEt eFl f sf tEt tFl hTautEt hTautFl hSection
  have hABCg : IsIso (mateEquiv v.adj g.adj sg) :=
    chartSlice_mate_isIso v chartMap' rEt' rFl' eEt' eFl' g sg tEt' tFl' hTautEt' hTautFl'
      hSection'
  obtain ⟨jV, adjV, pV, hpV, hFSV, hPDV, htermV, ⟨hpresV⟩⟩ :=
    sliceKit V rFl eFl tFl hTautFl
  have KI : ∀ Z, C₀.map ((mateEquiv v.adj f.adj sf).app Z) ≫
      (mateEquiv f.adj g.adj ν).app (rFl.L.obj Z) =
      ρU.hom.app (v.R.obj Z) ≫ (mateEquiv v.adj g.adj sg).app Z ≫ g.R.map (ρV.inv.app Z) := by
    intro Z
    have hcf : g.L.map ((mateEquiv f.adj g.adj ν).app (rFl.L.obj Z)) ≫
        g.adj.counit.app (D₀.obj (rFl.L.obj Z)) =
        ν.app (f.R.obj (rFl.L.obj Z)) ≫ D₀.map (f.adj.counit.app (rFl.L.obj Z)) :=
      mateEquiv_counit _ _ _ _
    have hnatν : g.L.map (C₀.map ((mateEquiv v.adj f.adj sf).app Z)) ≫
        ν.app (f.R.obj (rFl.L.obj Z)) =
        ν.app (rEt.L.obj (v.R.obj Z)) ≫ D₀.map (f.L.map ((mateEquiv v.adj f.adj sf).app Z)) :=
      ν.naturality _
    have hcABCf : f.L.map ((mateEquiv v.adj f.adj sf).app Z) ≫ f.adj.counit.app (rFl.L.obj Z) =
        sf.app (v.R.obj Z) ≫ rFl.L.map (v.adj.counit.app Z) :=
      mateEquiv_counit _ _ _ _
    have hcounitnat : g.L.map (g.R.map (ρV.inv.app Z)) ≫
        g.adj.counit.app (D₀.obj (rFl.L.obj Z)) =
        g.adj.counit.app (rFl'.L.obj Z) ≫ ρV.inv.app Z :=
      g.adj.counit.naturality _
    have hcABCg : g.L.map ((mateEquiv v.adj g.adj sg).app Z) ≫ g.adj.counit.app (rFl'.L.obj Z) =
        sg.app (v.R.obj Z) ≫ rFl'.L.map (v.adj.counit.app Z) :=
      mateEquiv_counit _ _ _ _
    have hρnat : rFl'.L.map (v.adj.counit.app Z) ≫ ρV.inv.app Z =
        ρV.inv.app (v.L.obj (v.R.obj Z)) ≫ D₀.map (rFl.L.map (v.adj.counit.app Z)) :=
      ρV.inv.naturality _
    have hL : g.L.map (C₀.map ((mateEquiv v.adj f.adj sf).app Z) ≫
        (mateEquiv f.adj g.adj ν).app (rFl.L.obj Z)) ≫ g.adj.counit.app (D₀.obj (rFl.L.obj Z)) =
        g.L.map (ρU.hom.app (v.R.obj Z)) ≫ sg.app (v.R.obj Z) ≫
          ρV.inv.app (v.L.obj (v.R.obj Z)) ≫ D₀.map (rFl.L.map (v.adj.counit.app Z)) := by
      rw [Functor.map_comp, Category.assoc, hcf, ← Category.assoc, hnatν, Category.assoc,
        ← Functor.map_comp, hcABCf, hνr]
      simp only [Category.assoc]
      rw [← Functor.map_comp, IsIso.inv_hom_id_assoc]
    have hR : g.L.map (ρU.hom.app (v.R.obj Z) ≫ (mateEquiv v.adj g.adj sg).app Z ≫
        g.R.map (ρV.inv.app Z)) ≫ g.adj.counit.app (D₀.obj (rFl.L.obj Z)) =
        g.L.map (ρU.hom.app (v.R.obj Z)) ≫ sg.app (v.R.obj Z) ≫
          ρV.inv.app (v.L.obj (v.R.obj Z)) ≫ D₀.map (rFl.L.map (v.adj.counit.app Z)) := by
      rw [Functor.map_comp, Functor.map_comp]
      simp only [Category.assoc]
      rw [hcounitnat, reassoc_of% hcABCg, hρnat]
    apply (g.adj.homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    exact hL.trans hR.symm
  have hι : ∀ Z, IsIso ((mateEquiv f.adj g.adj ν).app (rFl.L.obj Z)) := by
    intro Z
    have h : IsIso (C₀.map ((mateEquiv v.adj f.adj sf).app Z) ≫
        (mateEquiv f.adj g.adj ν).app (rFl.L.obj Z)) := by
      rw [KI Z]
      infer_instance
    exact IsIso.of_isIso_comp_left (C₀.map ((mateEquiv v.adj f.adj sf).app Z)) _
  have htop : IsIso ((mateEquiv f.adj g.adj ν).app (⊤_ (Sheaf (K.over V) (Type w)))) := by
    have hT1 : IsTerminal ((f.R ⋙ C₀).obj (⊤_ (Sheaf (K.over V) (Type w)))) :=
      terminalIsTerminal.isTerminalObj (f.R ⋙ C₀)
    have hT2 : IsTerminal ((D₀ ⋙ g.R).obj (⊤_ (Sheaf (K.over V) (Type w)))) :=
      terminalIsTerminal.isTerminalObj (D₀ ⋙ g.R)
    exact ⟨⟨hT1.from _, hT1.hom_ext _ _, hT2.hom_ext _ _⟩⟩
  have hall : ∀ X, IsIso ((mateEquiv f.adj g.adj ν).app X) := fun X =>
    slice_isIso_app_of_restricted adjV pV tFl hFSV _ hι htop X
  exact NatIso.isIso_of_isIso_app _

end ChartSliceRing

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism behind `chartSliceModuleDirectImageBaseChangeIso`, packaged with
its pinning equations: an isomorphism `i` and a transformation `ν` of sheaves of sets,
with the sets-level equation (A) at all `Y` and the mate (homEquiv) equation (B) at all
modules `M`. Private: no name of this theorem escapes; the public statement is
`chartSliceModuleDirectImageBaseChangeIso_spec`. -/
private theorem chartSliceModuleDirectImageBaseChangeIso_exists
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
    (v : Sheaf.RingedToposMorphism R T)
    {U U' : C} {V V' : D}
    (a : U' ⟶ U) (b : V' ⟶ V)
    (chartMap : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V))
    (chartMap' : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U')) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V'))
    [IsIso chartMap] [IsIso chartMap']
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V').WEqualsLocallyBijective AddCommGrpCat.{w}]
    (dat : ChartSliceData R T v U V chartMap)
    (dat' : ChartSliceData R T v U' V' chartMap')
    (hnat : v.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map a)) ≫
        chartMap = chartMap' ≫
        (presheafToSheaf K (Type w)).map (yoneda.map b)) :
    ∃ i : SheafOfModules.overMap.{w} (ringCatSheaf T) b ⋙
        Sheaf.moduleDirectImage dat'.vA ≅
      Sheaf.moduleDirectImage dat.vA ⋙
        SheafOfModules.overMap.{w} (ringCatSheaf R) a,
      ∃ ν : (Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U) ⋙
          dat'.vA.geometric.L ⟶
        dat.vA.geometric.L ⋙
          (Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V),
        (∀ Y, ν.app (dat.rEt.geometric.L.obj Y) =
          dat'.vA.geometric.L.map
            (((Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U)).map
              (dat.eEt.hom.app Y) ≫ dat'.eEt.inv.app Y) ≫
          dat'.square.toGeometricIso.alpha.hom.app Y ≫
          dat'.eFl.hom.app (v.geometric.L.obj Y) ≫
          ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
            (dat.eFl.inv.app (v.geometric.L.obj Y)) ≫
          ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
            (inv (dat.square.toGeometricIso.alpha.hom.app Y))) ∧
        ∀ M, (SheafOfModules.toSheaf (ringCatSheaf (R.over U')) ⋙
            sheafCompose (J.over U') (forget AddCommGrpCat.{w})).map
            (i.inv.app M) =
          dat'.vA.geometric.adj.homEquiv _ _
            (ν.app (dat.vA.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf (T.over V)) ⋙
                sheafCompose (K.over V) (forget AddCommGrpCat.{w})).obj M)) ≫
              ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
                (dat.vA.geometric.adj.counit.app ((SheafOfModules.toSheaf (ringCatSheaf (T.over V)) ⋙
                  sheafCompose (K.over V) (forget AddCommGrpCat.{w})).obj M))) := by
  classical
  have : PreservesFiniteLimits
      ((Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U)) :=
    ⟨fun _ _ _ => inferInstance⟩
  have : PreservesFiniteLimits
      ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)) :=
    ⟨fun _ _ _ => inferInstance⟩
  let ρU : dat.rEt.geometric.L ⋙
      (Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U) ≅
      dat'.rEt.geometric.L :=
    NatIso.ofComponents (fun Y =>
      ((Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U)).mapIso
        (dat.eEt.app Y) ≪≫ dat'.eEt.symm.app Y) (by
      intro Y Y' h
      simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
        Iso.symm_hom, Category.assoc]
      rw [← Functor.map_comp_assoc, dat.eEt.hom.naturality, Functor.map_comp, Category.assoc]
      congr 1
      exact dat'.eEt.inv.naturality h)
  let ρV : dat.rFl.geometric.L ⋙
      (Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V) ≅
      dat'.rFl.geometric.L :=
    NatIso.ofComponents (fun Y =>
      ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).mapIso
        (dat.eFl.app Y) ≪≫ dat'.eFl.symm.app Y) (by
      intro Y Y' h
      simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
        Iso.symm_hom, Category.assoc]
      rw [← Functor.map_comp_assoc, dat.eFl.hom.naturality, Functor.map_comp, Category.assoc]
      congr 1
      exact dat'.eFl.inv.naturality h)
  have hTRU : ((Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U)).map
        dat.tEt ≫ ρU.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
      terminal.from _ ≫ dat'.tEt ≫
        dat'.rEt.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map a)) := by
    have h := taut_restrict a _ _ dat.hTautEt dat'.hTautEt
    have hn : dat'.eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U')) ≫
        (J.overPullback (Type w) U').map ((presheafToSheaf J (Type w)).map (yoneda.map a)) =
        dat'.rEt.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map a)) ≫
          dat'.eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
      (dat'.eEt.hom.naturality _).symm
    simp only [ρU, NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom,
      Iso.app_hom, Iso.symm_hom]
    rw [← Functor.map_comp_assoc, h]
    simp only [Category.assoc]
    rw [reassoc_of% hn, Iso.hom_inv_id_app, Category.comp_id]
  have hTRV : ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
        dat.tFl ≫ ρV.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V)) =
      terminal.from _ ≫ dat'.tFl ≫
        dat'.rFl.geometric.L.map ((presheafToSheaf K (Type w)).map (yoneda.map b)) := by
    have h := taut_restrict b _ _ dat.hTautFl dat'.hTautFl
    have hn : dat'.eFl.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V')) ≫
        (K.overPullback (Type w) V').map ((presheafToSheaf K (Type w)).map (yoneda.map b)) =
        dat'.rFl.geometric.L.map ((presheafToSheaf K (Type w)).map (yoneda.map b)) ≫
          dat'.eFl.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V)) :=
      (dat'.eFl.hom.naturality _).symm
    simp only [ρV, NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom,
      Iso.app_hom, Iso.symm_hom]
    rw [← Functor.map_comp_assoc, h]
    simp only [Category.assoc]
    rw [reassoc_of% hn, Iso.hom_inv_id_app, Category.comp_id]
  let sf : TwoSquare dat.rEt.geometric.L v.geometric.L dat.vA.geometric.L
      dat.rFl.geometric.L := dat.square.toGeometricIso.alpha.hom
  have hsf : sf = dat.square.toGeometricIso.alpha.hom := rfl
  let sg : TwoSquare dat'.rEt.geometric.L v.geometric.L dat'.vA.geometric.L
      dat'.rFl.geometric.L := dat'.square.toGeometricIso.alpha.hom
  have hsg : sg = dat'.square.toGeometricIso.alpha.hom := rfl
  have : IsIso sf := by
    rw [hsf]
    infer_instance
  have : IsIso sg := by
    rw [hsg]
    infer_instance
  have hSecF : dat.vA.geometric.L.map dat.tEt ≫
      sf.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
      dat.rFl.geometric.L.map chartMap = terminal.from _ ≫ dat.tFl := by
    rw [hsf]
    exact dat.hSection
  have hSecG : dat'.vA.geometric.L.map dat'.tEt ≫
      sg.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U')) ≫
      dat'.rFl.geometric.L.map chartMap' = terminal.from _ ≫ dat'.tFl := by
    rw [hsg]
    exact dat'.hSection
  let ν := (chartSlice_setsBaseChange v.geometric a b chartMap chartMap' hnat
    dat.rEt.geometric dat.rFl.geometric dat'.rEt.geometric dat'.rFl.geometric
    dat.eEt dat.eFl dat'.eEt dat'.eFl dat.vA.geometric dat'.vA.geometric sf sg
    dat.tEt dat.tFl dat'.tEt dat'.tFl dat.hTautEt dat.hTautFl dat'.hTautEt dat'.hTautFl
    hSecF hSecG _ _ ρU ρV hTRU hTRV).choose
  have hνr := (chartSlice_setsBaseChange v.geometric a b chartMap chartMap' hnat
    dat.rEt.geometric dat.rFl.geometric dat'.rEt.geometric dat'.rFl.geometric
    dat.eEt dat.eFl dat'.eEt dat'.eFl dat.vA.geometric dat'.vA.geometric sf sg
    dat.tEt dat.tFl dat'.tEt dat'.tFl dat.hTautEt dat.hTautFl dat'.hTautEt dat'.hTautFl
    hSecF hSecG _ _ ρU ρV hTRU hTRV).choose_spec.1
  haveI hθ := (chartSlice_setsBaseChange v.geometric a b chartMap chartMap' hnat
    dat.rEt.geometric dat.rFl.geometric dat'.rEt.geometric dat'.rFl.geometric
    dat.eEt dat.eFl dat'.eEt dat'.eFl dat.vA.geometric dat'.vA.geometric sf sg
    dat.tEt dat.tFl dat'.tEt dat'.tFl dat.hTautEt dat.hTautFl dat'.hTautEt dat'.hTautFl
    hSecF hSecG _ _ ρU ρV hTRU hTRV).choose_spec.2
  -- the ring-structure condition
  have starF := chartSlice_underlying_structureMap dat sf hsf
  have starG := chartSlice_underlying_structureMap dat' sg hsg
  have hcore : ν.app ((sheafCompose (J.over U) (forget CommRingCat.{w})).obj (R.over U)) ≫
      ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
        ((sheafCompose (K.over V) (forget CommRingCat.{w})).map dat.vA.structureMap) =
      (sheafCompose (K.over V') (forget CommRingCat.{w})).map dat'.vA.structureMap := by
    have hn : dat'.vA.geometric.L.map
        (((Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U)).map
          (dat.eEt.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R))) ≫
        ν.app ((sheafCompose (J.over U) (forget CommRingCat.{w})).obj (R.over U)) =
        ν.app (dat.rEt.geometric.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj R)) ≫
          ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
            (dat.vA.geometric.L.map
              (dat.eEt.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R))) :=
      ν.naturality _
    have hν0 : ν.app ((sheafCompose (J.over U) (forget CommRingCat.{w})).obj (R.over U)) =
        dat'.vA.geometric.L.map
          (((Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U)).map
            (dat.eEt.inv.app ((sheafCompose J (forget CommRingCat.{w})).obj R))) ≫
        ν.app (dat.rEt.geometric.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj R)) ≫
          ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
            (dat.vA.geometric.L.map
              (dat.eEt.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R))) := by
      rw [← hn, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
        Iso.inv_hom_id_app]
      simp only [CategoryTheory.Functor.map_id, Category.id_comp]
    have h7 : ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
          (inv (sf.app ((sheafCompose J (forget CommRingCat.{w})).obj R))) ≫
        ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
          (dat.vA.geometric.L.map
            (dat.eEt.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R))) ≫
        ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
          ((sheafCompose (K.over V) (forget CommRingCat.{w})).map dat.vA.structureMap) =
        ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
          (dat.rFl.geometric.L.map ((sheafCompose K (forget CommRingCat.{w})).map
            v.structureMap)) ≫
        ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
          (dat.eFl.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T)) := by
      rw [← Functor.map_comp, ← Functor.map_comp, starF, IsIso.inv_hom_id_assoc,
        Functor.map_comp]
    have h8 : ρV.inv.app (v.geometric.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj R)) ≫
        ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
          (dat.rFl.geometric.L.map ((sheafCompose K (forget CommRingCat.{w})).map
            v.structureMap)) =
        dat'.rFl.geometric.L.map ((sheafCompose K (forget CommRingCat.{w})).map
          v.structureMap) ≫ ρV.inv.app ((sheafCompose K (forget CommRingCat.{w})).obj T) :=
      (ρV.inv.naturality _).symm
    have h9 : ρV.inv.app ((sheafCompose K (forget CommRingCat.{w})).obj T) ≫
        ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
          (dat.eFl.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T)) =
        dat'.eFl.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T) := by
      simp [ρV]
    have h10 : dat'.vA.geometric.L.map
          (((Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U)).map
            (dat.eEt.inv.app ((sheafCompose J (forget CommRingCat.{w})).obj R))) ≫
        dat'.vA.geometric.L.map
          (ρU.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)) =
        dat'.vA.geometric.L.map
          (dat'.eEt.inv.app ((sheafCompose J (forget CommRingCat.{w})).obj R)) := by
      rw [← Functor.map_comp]
      congr 1
      simp [ρU]
    rw [hν0, hνr]
    simp only [Category.assoc]
    rw [h7, reassoc_of% h8, h9, reassoc_of% h10, ← starG, ← Functor.map_comp_assoc,
      Iso.inv_hom_id_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
  have hring : dat'.vA.geometric.L.map ((sheafCompose (J.over U') (forget CommRingCat.{w})).map
        (Sheaf.pushforwardOverMapIso R a).inv) ≫
      ν.app ((sheafCompose (J.over U) (forget CommRingCat.{w})).obj (R.over U)) ≫
      ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
        ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
            dat.vA.geometric).hom.app (R.over U) ≫
          (sheafCompose (K.over V) (forget CommRingCat.{w})).map dat.vA.structureMap) =
      ((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
            dat'.vA.geometric).hom.app (R.over U') ≫
          (sheafCompose (K.over V') (forget CommRingCat.{w})).map dat'.vA.structureMap) ≫
        (sheafCompose (K.over V') (forget CommRingCat.{w})).map
          (Sheaf.pushforwardOverMapIso T b).inv := by
    have haR : (sheafCompose (J.over U') (forget CommRingCat.{w})).map
        (Sheaf.pushforwardOverMapIso R a).inv = 𝟙 _ := by
      apply InducedCategory.hom_ext
      ext V x
      rfl
    have hbR : (sheafCompose (K.over V') (forget CommRingCat.{w})).map
        (Sheaf.pushforwardOverMapIso T b).inv = 𝟙 _ := by
      apply InducedCategory.hom_ext
      ext V x
      rfl
    rw [Sheaf.RingedToposMorphism.underlyingInverseImageIdentification_hom_app_id,
      Sheaf.RingedToposMorphism.underlyingInverseImageIdentification_hom_app_id, haR, hbR]
    erw [CategoryTheory.Functor.map_id]
    erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]
    exact hcore
  let μ := (ringedLaxModuleDirectImage dat.vA dat'.vA (Over.map a) (Over.map b)
    (Sheaf.pushforwardOverMapIso R a).inv (Sheaf.pushforwardOverMapIso T b).inv ν hring).choose
  have hμ := (ringedLaxModuleDirectImage dat.vA dat'.vA (Over.map a) (Over.map b)
    (Sheaf.pushforwardOverMapIso R a).inv (Sheaf.pushforwardOverMapIso T b).inv ν hring).choose_spec.1
  have hθapp : ∀ Z, (mateEquiv dat.vA.geometric.adj dat'.vA.geometric.adj ν).app Z =
      dat'.vA.geometric.adj.homEquiv _ _ (ν.app (dat.vA.geometric.R.obj Z) ≫
        ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
          (dat.vA.geometric.adj.counit.app Z)) := by
    intro Z
    refine (Equiv.symm_apply_eq _).mp ?_
    erw [Adjunction.homEquiv_counit]
    exact mateEquiv_counit _ _ _ _
  have hμiso : ∀ M, IsIso (μ.app M) := by
    intro M
    have h : IsIso ((SheafOfModules.toSheaf (ringCatSheaf (R.over U')) ⋙
        sheafCompose (J.over U') (forget AddCommGrpCat.{w})).map (μ.app M)) := by
      rw [hμ M, ← hθapp]
      exact NatIso.isIso_app_of_isIso _ _
    exact isIso_of_reflects_iso (μ.app M) (SheafOfModules.toSheaf (ringCatSheaf (R.over U')) ⋙
        sheafCompose (J.over U') (forget AddCommGrpCat.{w}))
  have : IsIso μ := NatIso.isIso_of_isIso_app μ
  have hA : ∀ Y, ν.app (dat.rEt.geometric.L.obj Y) =
      dat'.vA.geometric.L.map
        (((Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U)).map
          (dat.eEt.hom.app Y) ≫ dat'.eEt.inv.app Y) ≫
      dat'.square.toGeometricIso.alpha.hom.app Y ≫
      dat'.eFl.hom.app (v.geometric.L.obj Y) ≫
      ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
        (dat.eFl.inv.app (v.geometric.L.obj Y)) ≫
      ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
        (inv (dat.square.toGeometricIso.alpha.hom.app Y)) := by
    intro Y
    rw [hνr Y]
    rfl
  exact ⟨(asIso μ).symm, ν, hA, hμ⟩

set_option backward.isDefEq.respectTransparency false in
/-- The canonical mate isomorphism for module direct image base change along a
chart transition, exposed as a definition (the proof of
`chartSlice_moduleDirectImage_base_change`). -/
noncomputable def chartSliceModuleDirectImageBaseChangeIso
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
    (v : Sheaf.RingedToposMorphism R T)
    {U U' : C} {V V' : D}
    (a : U' ⟶ U) (b : V' ⟶ V)
    (chartMap : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V))
    (chartMap' : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U')) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V'))
    [IsIso chartMap] [IsIso chartMap']
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V').WEqualsLocallyBijective AddCommGrpCat.{w}]
    (dat : ChartSliceData R T v U V chartMap)
    (dat' : ChartSliceData R T v U' V' chartMap')
    (hnat : v.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map a)) ≫
        chartMap = chartMap' ≫
        (presheafToSheaf K (Type w)).map (yoneda.map b)) :
    SheafOfModules.overMap.{w} (ringCatSheaf T) b ⋙
        Sheaf.moduleDirectImage dat'.vA ≅
      Sheaf.moduleDirectImage dat.vA ⋙
        SheafOfModules.overMap.{w} (ringCatSheaf R) a :=
  (chartSliceModuleDirectImageBaseChangeIso_exists v a b chartMap chartMap' dat dat' hnat).choose

set_option backward.isDefEq.respectTransparency false in
/-- The base-change isomorphism for module direct image along a chart-slice
morphism is pinned down by two equations. There is a transformation `ν` of the two
direct-image functors on sheaves of sets whose restriction along the slice at `U` is
the slide of the canonical square across `a` and `b` — at every object `Y`, the
component of `ν` at `dat.rEt.geometric.L.obj Y` expands to the `a`-restriction of
`dat.eEt` followed by the `dat'` square, the `b`-restriction of `dat.eFl` and the
`inv` at `Y` — and whose mate is the inverse of the isomorphism on modules: for every
module `M`, the map on underlying sheaves `X.map ((chartSliceModuleDirectImageBaseChangeIso ..).inv.app M)`
is the adjoint transpose of `ν` at the direct image of `Y.obj M` followed by the
counit of `dat.vA`. -/
theorem chartSliceModuleDirectImageBaseChangeIso_spec
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
    (v : Sheaf.RingedToposMorphism R T)
    {U U' : C} {V V' : D}
    (a : U' ⟶ U) (b : V' ⟶ V)
    (chartMap : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V))
    (chartMap' : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U')) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V'))
    [IsIso chartMap] [IsIso chartMap']
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V').WEqualsLocallyBijective AddCommGrpCat.{w}]
    (dat : ChartSliceData R T v U V chartMap)
    (dat' : ChartSliceData R T v U' V' chartMap')
    (hnat : v.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map a)) ≫
        chartMap = chartMap' ≫
        (presheafToSheaf K (Type w)).map (yoneda.map b)) :
    ∃ ν : (Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U) ⋙
        dat'.vA.geometric.L ⟶
      dat.vA.geometric.L ⋙
        (Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V),
      (∀ Y, ν.app (dat.rEt.geometric.L.obj Y) =
        dat'.vA.geometric.L.map
          (((Over.map a).sheafPushforwardContinuous (Type w) (J.over U') (J.over U)).map
            (dat.eEt.hom.app Y) ≫ dat'.eEt.inv.app Y) ≫
        dat'.square.toGeometricIso.alpha.hom.app Y ≫
        dat'.eFl.hom.app (v.geometric.L.obj Y) ≫
        ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
          (dat.eFl.inv.app (v.geometric.L.obj Y)) ≫
        ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
          (inv (dat.square.toGeometricIso.alpha.hom.app Y))) ∧
      ∀ M, (SheafOfModules.toSheaf (ringCatSheaf (R.over U')) ⋙
          sheafCompose (J.over U') (forget AddCommGrpCat.{w})).map
          ((chartSliceModuleDirectImageBaseChangeIso v a b chartMap chartMap' dat dat' hnat).inv.app M) =
        dat'.vA.geometric.adj.homEquiv _ _
          (ν.app (dat.vA.geometric.R.obj ((SheafOfModules.toSheaf (ringCatSheaf (T.over V)) ⋙
              sheafCompose (K.over V) (forget AddCommGrpCat.{w})).obj M)) ≫
            ((Over.map b).sheafPushforwardContinuous (Type w) (K.over V') (K.over V)).map
              (dat.vA.geometric.adj.counit.app ((SheafOfModules.toSheaf (ringCatSheaf (T.over V)) ⋙
                sheafCompose (K.over V) (forget AddCommGrpCat.{w})).obj M))) :=
  let p := chartSliceModuleDirectImageBaseChangeIso_exists v a b chartMap chartMap' dat dat' hnat
  ⟨p.choose_spec.choose, p.choose_spec.choose_spec.1, p.choose_spec.choose_spec.2⟩

/-- Base change for the module direct image along a chart-slice morphism: for two
chart-slice data over the same ringed-topos morphism whose chart comparison maps
are natural along `a` and `b`, restriction of modules along `b` followed by direct
image along the source slice is naturally isomorphic to direct image along the
target slice followed by restriction along `a`. -/
@[blueprint "chart_slice_module_direct_image_base_change"]
theorem chartSlice_moduleDirectImage_base_change
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
    (v : Sheaf.RingedToposMorphism R T)
    {U U' : C} {V V' : D}
    (a : U' ⟶ U) (b : V' ⟶ V)
    (chartMap : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V))
    (chartMap' : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U')) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V'))
    [IsIso chartMap] [IsIso chartMap']
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U') AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V') AddCommGrpCat.{w}]
    [(J.over U').WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V').WEqualsLocallyBijective AddCommGrpCat.{w}]
    (dat : ChartSliceData R T v U V chartMap)
    (dat' : ChartSliceData R T v U' V' chartMap')
    (hnat : v.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map a)) ≫
        chartMap = chartMap' ≫
        (presheafToSheaf K (Type w)).map (yoneda.map b)) :
    Nonempty (SheafOfModules.overMap.{w} (ringCatSheaf T) b ⋙
        Sheaf.moduleDirectImage dat'.vA ≅
      Sheaf.moduleDirectImage dat.vA ⋙
        SheafOfModules.overMap.{w} (ringCatSheaf R) a) := by
  exact ⟨chartSliceModuleDirectImageBaseChangeIso v a b chartMap chartMap' dat dat' hnat⟩

end HodgeAtoms.Stack

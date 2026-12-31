module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.projective_completion_conormal_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.scheme_tautological_line_basechange_incl
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_line_trans_coherence
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory Scheme.Modules Opposite
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "pback" => Scheme.Modules.pullback

set_option backward.isDefEq.respectTransparency false in
theorem projectiveCompletion_graph_zero {Z Y : Scheme.{0}} (b : Y ⟶ Z)
    {E L : FiniteLocallyFreeSheaf Z} (q : E ⟶ L) :
    let E' := (FiniteLocallyFreeSheaf.pullback b).obj E
    let D := Stack.dualQuasicoherent E
    let D' := Stack.dualQuasicoherent E'
    let p := Scheme.Modules.projectiveBundleπ (D.obj : Z.Modules)
    let p' := Scheme.Modules.projectiveBundleπ (D'.obj : Y.Modules)
    let q' := (FiniteLocallyFreeSheaf.pullback b).map q
    ∃ f : Scheme.Modules.projectiveBundle (D'.obj : Y.Modules) ⟶
        Scheme.Modules.projectiveBundle (D.obj : Z.Modules),
      ∀ t : Y ⟶ Scheme.Modules.projectiveBundle (D.obj : Z.Modules), t ≫ p = b →
      (pback t).map (Stack.schemeTautologicalIncl E ≫ (pback p).map q.hom) = 0 →
      ∃ u : Y ⟶ Scheme.Modules.projectiveBundle (D'.obj : Y.Modules), u ≫ p' = 𝟙 Y ∧
        (pback u).map (Stack.schemeTautologicalIncl E' ≫ (pback p').map q'.hom) = 0 ∧
        u ≫ f = t := by
  intro E' D D' p p' q'
  let L' := (FiniteLocallyFreeSheaf.pullback b).obj L
  let e : (pback b).obj D.obj ≅ D'.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj b E.dual).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso b E ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso (Iso.refl E').op).symm)
  let f : Scheme.Modules.projectiveBundle (D'.obj : Y.Modules) ⟶
      Scheme.Modules.projectiveBundle (D.obj : Z.Modules) :=
    @Scheme.Modules.projectiveBundleMap.{0} Z Y b D.obj D'.obj D.property D'.property
      e.hom (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e))
  have hpb : IsPullback f p' p b :=
    Stack.projectiveBundleMap_ofIso_isPullback b D.obj D'.obj e
  have hsq : f ≫ p = p' ≫ b := hpb.w
  let αE : (FiniteLocallyFreeSheaf.pullback f).obj
        ((FiniteLocallyFreeSheaf.pullback p).obj E) ≅
      (FiniteLocallyFreeSheaf.pullback p').obj E' :=
    (FiniteLocallyFreeSheaf.pullbackComp f p).app E ≪≫
      Stack.finiteLocallyFreePullbackCongr hsq E ≪≫
      ((FiniteLocallyFreeSheaf.pullbackComp p' b).app E).symm ≪≫
      (FiniteLocallyFreeSheaf.pullback p').mapIso (Iso.refl E')
  let αL : (FiniteLocallyFreeSheaf.pullback f).obj
        ((FiniteLocallyFreeSheaf.pullback p).obj L) ≅
      (FiniteLocallyFreeSheaf.pullback p').obj L' :=
    (FiniteLocallyFreeSheaf.pullbackComp f p).app L ≪≫
      Stack.finiteLocallyFreePullbackCongr hsq L ≪≫
      ((FiniteLocallyFreeSheaf.pullbackComp p' b).app L).symm
  let inclf : (InvertibleSheaf.toFiniteLocallyFree _).obj (Stack.schemeTautologicalLine D) ⟶
      (FiniteLocallyFreeSheaf.pullback p).obj E :=
    ObjectProperty.homMk (Stack.schemeTautologicalIncl E ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p E).symm)
  let inclf' : (InvertibleSheaf.toFiniteLocallyFree _).obj (Stack.schemeTautologicalLine D') ⟶
      (FiniteLocallyFreeSheaf.pullback p').obj E' :=
    ObjectProperty.homMk (Stack.schemeTautologicalIncl E' ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p' E').symm)
  have hincl : (FiniteLocallyFreeSheaf.pullback f).map inclf ≫ αE.hom =
      (Stack.schemeTautologicalLineBaseChange b D D' e).hom ≫ inclf' :=
    Stack.schemeTautologicalLineBaseChange_incl b E E' (Iso.refl E')
  let g : (InvertibleSheaf.toFiniteLocallyFree _).obj (Stack.schemeTautologicalLine D) ⟶
      (FiniteLocallyFreeSheaf.pullback p).obj L :=
    inclf ≫ (FiniteLocallyFreeSheaf.pullback p).map q
  let g' : (InvertibleSheaf.toFiniteLocallyFree _).obj (Stack.schemeTautologicalLine D') ⟶
      (FiniteLocallyFreeSheaf.pullback p').obj L' :=
    inclf' ≫ (FiniteLocallyFreeSheaf.pullback p').map q'
  have hα_nat : (FiniteLocallyFreeSheaf.pullback f).map ((FiniteLocallyFreeSheaf.pullback p).map q) ≫
      αL.hom = αE.hom ≫ (FiniteLocallyFreeSheaf.pullback p').map q' := by
    have h1 := (FiniteLocallyFreeSheaf.pullbackComp f p).hom.naturality q
    have h2 : (FiniteLocallyFreeSheaf.pullback (f ≫ p)).map q ≫
        (Stack.finiteLocallyFreePullbackCongr hsq L).hom =
        (Stack.finiteLocallyFreePullbackCongr hsq E).hom ≫
          (FiniteLocallyFreeSheaf.pullback (p' ≫ b)).map q := by
      rw [Stack.finiteLocallyFreePullbackCongr_eq_eqToIso,
        Stack.finiteLocallyFreePullbackCongr_eq_eqToIso]
      exact Stack.flfPullback_map_eqToHom hsq q
    have h3 := (FiniteLocallyFreeSheaf.pullbackComp p' b).inv.naturality q
    dsimp only [Functor.comp_map] at h1 h3
    have hid : (FiniteLocallyFreeSheaf.pullback p').map (𝟙 E') ≫
        (FiniteLocallyFreeSheaf.pullback p').map q' =
        (FiniteLocallyFreeSheaf.pullback p').map q' := by
      rw [← CategoryTheory.Functor.map_comp, Category.id_comp]
    dsimp only [αE, αL, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
      Functor.mapIso_hom, Iso.refl_hom]
    simp only [Category.assoc]
    rw [reassoc_of% h1, reassoc_of% h2, h3]
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hid.symm))
  have hg_sq : (Stack.schemeTautologicalLineBaseChange b D D' e).hom ≫ g' =
      (FiniteLocallyFreeSheaf.pullback f).map g ≫ αL.hom := by
    dsimp only [g, g']
    rw [← Category.assoc, ← hincl, Category.assoc, ← hα_nat, ← Category.assoc, ← Functor.map_comp]
  refine ⟨f, fun t ht ht0 => ?_⟩
  let u : Y ⟶ Scheme.Modules.projectiveBundle (D'.obj : Y.Modules) :=
    hpb.lift t (𝟙 Y) (ht.trans (Category.id_comp b).symm)
  have hu_f : u ≫ f = t := hpb.lift_fst t (𝟙 Y) (ht.trans (Category.id_comp b).symm)
  have hu_p' : u ≫ p' = 𝟙 Y := hpb.lift_snd t (𝟙 Y) (ht.trans (Category.id_comp b).symm)
  refine ⟨u, hu_p', ?_, hu_f⟩
  have hg_hom : g.hom = (Stack.schemeTautologicalIncl E ≫ (pback p).map q.hom) ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p L).symm := by
    dsimp only [g, inclf]
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have htg_mod : (pback t).map g.hom = 0 := by
    rw [hg_hom, Functor.map_comp, ht0, zero_comp]
  have htg : (FiniteLocallyFreeSheaf.pullback t).map g = 0 := by
    apply ObjectProperty.hom_ext
    rw [FiniteLocallyFreeSheaf.pullback_map_hom, htg_mod, zero_comp, comp_zero]
    rfl
  have hufg : (FiniteLocallyFreeSheaf.pullback (u ≫ f)).map g = 0 := by
    have hnat := Stack.flfPullback_map_eqToHom hu_f g
    rw [htg, comp_zero] at hnat
    exact (cancel_mono (eqToHom _)).mp (hnat.trans zero_comp.symm)
  have hu_fg : (FiniteLocallyFreeSheaf.pullback u).map
      ((FiniteLocallyFreeSheaf.pullback f).map g) = 0 := by
    have hnat := (FiniteLocallyFreeSheaf.pullbackComp u f).hom.naturality g
    dsimp only [Functor.comp_map] at hnat
    have hzero : (FiniteLocallyFreeSheaf.pullback u).map
        ((FiniteLocallyFreeSheaf.pullback f).map g) ≫
        (FiniteLocallyFreeSheaf.pullbackComp u f).hom.app _ = 0 :=
      hnat.trans ((congrArg (_ ≫ ·) hufg).trans comp_zero)
    exact (cancel_mono ((FiniteLocallyFreeSheaf.pullbackComp u f).hom.app _)).mp
      (hzero.trans zero_comp.symm)
  have hu_g' : (FiniteLocallyFreeSheaf.pullback u).map g' = 0 := by
    have h1 := congrArg (FiniteLocallyFreeSheaf.pullback u).map hg_sq
    simp only [Functor.map_comp] at h1
    rw [hu_fg, zero_comp] at h1
    exact (cancel_epi ((FiniteLocallyFreeSheaf.pullback u).map
      (Stack.schemeTautologicalLineBaseChange b D D' e).hom)).mp (h1.trans comp_zero.symm)
  have hu_g'_mod : (pback u).map g'.hom = 0 := by
    have h1 : ((FiniteLocallyFreeSheaf.pullback u).map g').hom = 0 :=
      congrArg (·.hom) hu_g'
    rw [FiniteLocallyFreeSheaf.pullback_map_hom] at h1
    exact (Preadditive.IsIso.comp_left_eq_zero _ _).mp
      ((Preadditive.IsIso.comp_right_eq_zero _ _).mp ((Category.assoc _ _ _).trans h1))
  have hg'_hom : g'.hom = (Stack.schemeTautologicalIncl E' ≫ (pback p').map q'.hom) ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p' L').symm := by
    dsimp only [g', inclf']
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [hg'_hom, Functor.map_comp] at hu_g'_mod
  exact (cancel_mono ((pback u).map
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj p' L').symm))).mp
    (hu_g'_mod.trans zero_comp.symm)

end HodgeAtoms

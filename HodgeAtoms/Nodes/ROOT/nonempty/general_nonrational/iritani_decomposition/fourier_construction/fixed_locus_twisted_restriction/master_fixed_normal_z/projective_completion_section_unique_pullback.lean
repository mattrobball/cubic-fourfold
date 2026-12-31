module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.projective_completion_conormal_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_zero_incl
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_zero_factor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.dual_weight_support
import TauCeti.AlgebraicGeometry.ProjectiveBundle.RankOne
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Basic
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory Scheme.Modules Opposite
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "pback" => Scheme.Modules.pullback

set_option backward.isDefEq.respectTransparency false in
theorem projectiveCompletion_section_unique_pullback {Z Y : Scheme.{0}} (b : Y ⟶ Z)
    (L : FiniteLocallyFreeSheaf Z)
    (hE : Scheme.Modules.isFiniteLocallyFree Z (L.obj ⊞ 𝟙_ Z.Modules)) :
    let E : FiniteLocallyFreeSheaf Z := ⟨L.obj ⊞ 𝟙_ Z.Modules, hE⟩
    let q : E ⟶ L := ObjectProperty.homMk biprod.fst
    let E' := (FiniteLocallyFreeSheaf.pullback b).obj E
    let D' := Stack.dualQuasicoherent E'
    let p' := Scheme.Modules.projectiveBundleπ (D'.obj : Y.Modules)
    let q' := (FiniteLocallyFreeSheaf.pullback b).map q
    ∀ u v : Y ⟶ Scheme.Modules.projectiveBundle (D'.obj : Y.Modules),
      u ≫ p' = 𝟙 Y → v ≫ p' = 𝟙 Y →
      (pback u).map (Stack.schemeTautologicalIncl E' ≫ (pback p').map q'.hom) = 0 →
      (pback v).map (Stack.schemeTautologicalIncl E' ≫ (pback p').map q'.hom) = 0 →
      u = v := by
  intro E q E' D' p' q' u v hu hv hu0 hv0
  let O : FiniteLocallyFreeSheaf Z :=
    ⟨𝟙_ Z.Modules, (Scheme.Modules.isMonoidal_isFiniteLocallyFree Z).prop_unit⟩
  let iL : L ⟶ E := ObjectProperty.homMk biprod.inl
  let pO : E ⟶ O := ObjectProperty.homMk biprod.snd
  let iO : O ⟶ E := ObjectProperty.homMk biprod.inr
  have hiLq : iL ≫ q = 𝟙 L := ObjectProperty.hom_ext _ biprod.inl_fst
  have hiOpO : iO ≫ pO = 𝟙 O := ObjectProperty.hom_ext _ biprod.inr_snd
  have hiOq : iO ≫ q = 0 := ObjectProperty.hom_ext _ biprod.inr_fst
  let L' : FiniteLocallyFreeSheaf Y := (FiniteLocallyFreeSheaf.pullback b).obj L
  let O' : FiniteLocallyFreeSheaf Y := (FiniteLocallyFreeSheaf.pullback b).obj O
  let iL' : L' ⟶ E' := (FiniteLocallyFreeSheaf.pullback b).map iL
  let pO' : E' ⟶ O' := (FiniteLocallyFreeSheaf.pullback b).map pO
  let iO' : O' ⟶ E' := (FiniteLocallyFreeSheaf.pullback b).map iO
  have hiLq' : iL' ≫ q' = 𝟙 L' := by
    dsimp only [iL', q', L']
    rw [← Functor.map_comp, hiLq, CategoryTheory.Functor.map_id]
  have hiOpO' : iO' ≫ pO' = 𝟙 O' := by
    dsimp only [iO', pO', O']
    rw [← Functor.map_comp, hiOpO, CategoryTheory.Functor.map_id]
  have hiOq' : iO' ≫ q' = 0 := by
    apply ObjectProperty.hom_ext
    dsimp only [iO', q']
    rw [← Functor.map_comp, hiOq, FiniteLocallyFreeSheaf.pullback_map_hom]
    change eqToHom _ ≫ (pback b).map (0 : O.obj ⟶ L.obj) ≫ eqToHom _ = 0
    rw [Functor.map_zero, zero_comp, comp_zero]
  have htotal' : q' ≫ iL' + pO' ≫ iO' = 𝟙 E' := by
    apply ObjectProperty.hom_ext
    have h1 : (q' ≫ iL').hom = ((FiniteLocallyFreeSheaf.pullback b).map (q ≫ iL)).hom := by
      dsimp only [q', iL']
      rw [Functor.map_comp]
    have h2 : (pO' ≫ iO').hom = ((FiniteLocallyFreeSheaf.pullback b).map (pO ≫ iO)).hom := by
      dsimp only [pO', iO']
      rw [Functor.map_comp]
    have hsum : (q ≫ iL).hom + (pO ≫ iO).hom = 𝟙 E.obj := biprod.total
    calc (q' ≫ iL' + pO' ≫ iO').hom
        = ((FiniteLocallyFreeSheaf.pullback b).map (q ≫ iL)).hom +
            ((FiniteLocallyFreeSheaf.pullback b).map (pO ≫ iO)).hom := by
          rw [← h1, ← h2]; rfl
      _ = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj b E) ≫
            ((pback b).map (q ≫ iL).hom + (pback b).map (pO ≫ iO).hom) ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj b E).symm := by
          rw [FiniteLocallyFreeSheaf.pullback_map_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
            Preadditive.add_comp, Preadditive.comp_add]
      _ = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj b E) ≫
            (pback b).map (𝟙 E.obj) ≫
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj b E).symm := by
          rw [← Functor.map_add, hsum]
      _ = 𝟙 E'.obj := by
          rw [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  let k : L'.dual.obj ⟶ E'.dual.obj := (FiniteLocallyFreeSheaf.dualFunctor.map q'.op).hom
  let r : E'.dual.obj ⟶ L'.dual.obj := (FiniteLocallyFreeSheaf.dualFunctor.map iL'.op).hom
  let g : E'.dual.obj ⟶ O'.dual.obj := (FiniteLocallyFreeSheaf.dualFunctor.map iO'.op).hom
  let s : O'.dual.obj ⟶ E'.dual.obj := (FiniteLocallyFreeSheaf.dualFunctor.map pO'.op).hom
  have hkg : k ≫ g = 0 := by
    change (FiniteLocallyFreeSheaf.dualFunctor.map q'.op ≫
      FiniteLocallyFreeSheaf.dualFunctor.map iO'.op).hom = 0
    rw [← Functor.map_comp, ← op_comp, hiOq', FiniteLocallyFreeSheaf.dualFunctor_map_hom]
    exact MonoidalClosed.pre_app_zero (𝟙_ Y.Modules)
  have hkr : k ≫ r = 𝟙 L'.dual.obj := by
    change (FiniteLocallyFreeSheaf.dualFunctor.map q'.op ≫
      FiniteLocallyFreeSheaf.dualFunctor.map iL'.op).hom = 𝟙 _
    rw [← Functor.map_comp, ← op_comp, hiLq', op_id, CategoryTheory.Functor.map_id]
    rfl
  have hsg : s ≫ g = 𝟙 O'.dual.obj := by
    change (FiniteLocallyFreeSheaf.dualFunctor.map pO'.op ≫
      FiniteLocallyFreeSheaf.dualFunctor.map iO'.op).hom = 𝟙 _
    rw [← Functor.map_comp, ← op_comp, hiOpO', op_id, CategoryTheory.Functor.map_id]
    rfl
  have hid : r ≫ k + g ≫ s = 𝟙 E'.dual.obj := by
    have h1 : r ≫ k = (MonoidalClosed.pre (q' ≫ iL').hom).app (𝟙_ Y.Modules) := by
      change (FiniteLocallyFreeSheaf.dualFunctor.map iL'.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map q'.op).hom = _
      rw [← Functor.map_comp, ← op_comp, FiniteLocallyFreeSheaf.dualFunctor_map_hom]
      rfl
    have h2 : g ≫ s = (MonoidalClosed.pre (pO' ≫ iO').hom).app (𝟙_ Y.Modules) := by
      change (FiniteLocallyFreeSheaf.dualFunctor.map iO'.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map pO'.op).hom = _
      rw [← Functor.map_comp, ← op_comp, FiniteLocallyFreeSheaf.dualFunctor_map_hom]
      rfl
    rw [h1, h2, ← HodgeAtoms.pre_add_app_unit]
    have hsum : (q' ≫ iL').hom + (pO' ≫ iO').hom = 𝟙 E'.obj :=
      congrArg (·.hom) htotal'
    rw [hsum, MonoidalClosed.pre_id, NatTrans.id_app]
  have hex : (ShortComplex.mk k g hkg).ShortExact :=
    (ShortComplex.Splitting.mk (S := ShortComplex.mk k g hkg) r s hkr hsg hid).shortExact
  let e := Stack.projectiveBundleIsoRelativeProj D'
  let π_rel := TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection Y E'.dual.obj
  have hrel0 : ∀ (w : Y ⟶ Scheme.Modules.projectiveBundle (D'.obj : Y.Modules))
      (hw : w ≫ p' = 𝟙 Y),
      (pback w).map (Stack.schemeTautologicalIncl E' ≫ (pback p').map q'.hom) = 0 →
      (pback (w ≫ e.hom)).map
        ((pback π_rel).map k ≫
          TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.universalQuotient Y
            E'.dual.obj) = 0 := by
    intro w hw hw0
    have hmove :
        (pback w).map (Stack.schemeTautologicalIncl E') ≫
          (Scheme.Modules.pullbackComp w p').hom.app E'.obj ≫
          (Scheme.Modules.pullbackCongr hw).hom.app E'.obj ≫
          (Scheme.Modules.pullbackId Y).hom.app E'.obj ≫ q'.hom = 0 := by
      let isoL := (Scheme.Modules.pullbackComp w p').app L'.obj ≪≫
        (Scheme.Modules.pullbackCongr hw).app L'.obj ≪≫
        (Scheme.Modules.pullbackId Y).app L'.obj
      have hnat : (pback w).map (Stack.schemeTautologicalIncl E' ≫ (pback p').map q'.hom) ≫
          isoL.hom =
          (pback w).map (Stack.schemeTautologicalIncl E') ≫
            (Scheme.Modules.pullbackComp w p').hom.app E'.obj ≫
            (Scheme.Modules.pullbackCongr hw).hom.app E'.obj ≫
            (Scheme.Modules.pullbackId Y).hom.app E'.obj ≫ q'.hom := by
        have hn1 := (Scheme.Modules.pullbackComp w p').hom.naturality q'.hom
        have hn2 := (Scheme.Modules.pullbackCongr hw).hom.naturality q'.hom
        have hn3 := (Scheme.Modules.pullbackId Y).hom.naturality q'.hom
        dsimp only [Functor.comp_map, Functor.id_map] at hn1 hn2 hn3
        dsimp only [isoL, Iso.trans_hom, Iso.app_hom]
        rw [Functor.map_comp, Category.assoc]
        exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn1).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) hn2).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hn3))))))))
      rw [← hnat, hw0, zero_comp]
    exact (Stack.schemeTautologicalIncl_comp_eq_zero_iff_relProj q' w hw).mp hmove
  have heπ : e.hom ≫ π_rel = p' := by
    dsimp only [e, π_rel, p']
    rw [TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection_def]
    exact Stack.projectiveBundleIsoRelativeProj_toBase D'
  have hu_rel : (u ≫ e.hom) ≫ π_rel = 𝟙 Y := by
    rw [Category.assoc, heπ, hu]
  have hv_rel : (v ≫ e.hom) ≫ π_rel = 𝟙 Y := by
    rw [Category.assoc, heπ, hv]
  obtain ⟨u', hu'p, hu'i⟩ :=
    (Stack.projectiveBundle_section_factors_mapOfEpi_iff k g hkg hex (u ≫ e.hom) hu_rel).mpr
      (hrel0 u hu hu0)
  obtain ⟨v', hv'p, hv'i⟩ :=
    (Stack.projectiveBundle_section_factors_mapOfEpi_iff k g hkg hex (v ≫ e.hom) hv_rel).mpr
      (hrel0 v hv hv0)
  have hO'inv : SheafOfModules.isInvertible Y O'.dual.obj := by
    have hO' : SheafOfModules.isInvertible Y O'.obj := by
      rw [FiniteLocallyFreeSheaf.pullback_obj_obj b O]
      exact SheafOfModules.isInvertible_pullback b (𝟙_ Z.Modules)
    let M : _root_.SheafOfModules Y.ringCatSheaf := O'.obj
    have : TauCeti.SheafOfModules.IsInvertible M := hO'
    exact _root_.SheafOfModules.IsInvertible.dual M
  have : SheafOfModules.isInvertible Y O'.dual.obj := hO'inv
  have : IsIso (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection Y
      O'.dual.obj) :=
    TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.isIso_projection_of_isInvertible
  have huv' : u' = v' :=
    (cancel_mono (TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection Y
      O'.dual.obj)).mp (hu'p.trans hv'p.symm)
  have huve : u ≫ e.hom = v ≫ e.hom := by
    rw [← hu'i, huv', hv'i]
  exact (cancel_mono e.hom).mp huve

end HodgeAtoms

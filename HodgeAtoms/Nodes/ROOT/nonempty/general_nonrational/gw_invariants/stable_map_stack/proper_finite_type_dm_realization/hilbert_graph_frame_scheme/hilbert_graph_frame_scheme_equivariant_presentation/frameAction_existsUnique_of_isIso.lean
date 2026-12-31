module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.data_leaf1.data_leaf1
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
public import Mathlib.Data.Complex.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_graph_frame_scheme_equivariant_presentation.exists_glPoint_freeMatrixHom

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace HodgeAtoms

local notation "CSch" => Over (Spec (CommRingCat.of ℂ))

/-- If every marked map classified by a framed fine moduli scheme (with no marked points) has
an isomorphism as its map, and the stabilizers of the frame-change action are the images of
automorphism groups, then frame change is free and transitive on test points. -/
@[blueprint "frameAction_existsUnique_of_isIso"]
theorem frameAction_existsUnique_of_isIso
    (Y : CSch) (H : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of ℂ)),
      letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
      IsVeryAmple K (Limits.pullback Y.hom s)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (Limits.pullback.fst Y.hom s)).obj H))
    (d : ℕ) (hd : 3 ≤ 3 * d + 0)
    (pol : Stack.StableMapPolarizationData Y H hH 0 d hd)
    (D : Stack.FineModuliSchemeOfFramedStableMapsData Y H hH 0 d hd pol)
    (F : Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.data_leaf1.FrameChangeTransformation
      Y H hH 0 d hd pol D)
    (hstab : ∀ (S : CSch) (p : S ⟶ D.P),
      ∃ ρ : Aut (D.pullbackObj S p) →*
          (S ⟶ (TauCeti.GeneralLinear.groupScheme ℂ (3 * d + 0 - 1)).X),
        ∀ g : S ⟶ (TauCeti.GeneralLinear.groupScheme ℂ (3 * d + 0 - 1)).X,
          F.act S g p = p ↔ g ∈ MonoidHom.range ρ)
    (hmap : ∀ (S : CSch) (p : S ⟶ D.P), IsIso (D.pullbackObj S p).of.obj.map) :
    ∀ (S : CSch) (x y : S ⟶ D.P),
      ∃! g : S ⟶ (TauCeti.GeneralLinear.groupScheme ℂ (3 * d + 0 - 1)).X, F.act S g x = y := by
  intro S x y
  have := hmap S x
  have := hmap S y
  have aut1 : ∀ a : Aut (D.pullbackObj S x), a = 1 := by
    intro a
    have h1 : a.asIso.hom.iso.hom.hom.curve.hom = 𝟙 (D.pullbackObj S x).of.obj.curve.total := by
      rw [← cancel_mono (D.pullbackObj S x).of.obj.map, Category.id_comp]
      exact a.asIso.hom.iso.hom.hom.hom_comp_map
    apply Aut.ext
    apply Iso.ext
    apply CoreHom.ext
    apply Iso.ext
    apply ObjectProperty.hom_ext
    apply TauCeti.AlgebraicGeometry.PrestableMap.hom_ext
    apply TauCeti.AlgebraicGeometry.PointedPrestableFamily.hom_ext
    exact h1
  have uniq : ∀ g g' : S ⟶ (TauCeti.GeneralLinear.groupScheme ℂ (3 * d + 0 - 1)).X,
      F.act S g x = y → F.act S g' x = y → g = g' := by
    intro g g' h h'
    letI := F.isModObjAction
    have hfix : F.act S (g'⁻¹ * g) x = x := by
      change (g'⁻¹ * g) • x = x
      change g • x = y at h
      change g' • x = y at h'
      rw [mul_smul, h, ← h', inv_smul_smul]
    obtain ⟨ρ, hρ⟩ := hstab S x
    obtain ⟨a, ha⟩ := (hρ _).mp hfix
    rw [aut1 a, map_one] at ha
    exact (inv_mul_eq_one.mp ha.symm).symm
  let c : (D.pullbackObj S x).of.obj.curve.total ⟶ (D.pullbackObj S y).of.obj.curve.total :=
    (D.pullbackObj S x).of.obj.map ≫ inv (D.pullbackObj S y).of.obj.map
  have hbase : c ≫ (D.pullbackObj S y).of.obj.curve.toBase =
      (D.pullbackObj S x).of.obj.curve.toBase := by
    show ((D.pullbackObj S x).of.obj.map ≫ inv (D.pullbackObj S y).of.obj.map) ≫
      (D.pullbackObj S y).of.obj.curve.toBase = (D.pullbackObj S x).of.obj.curve.toBase
    rw [Category.assoc, ← (D.pullbackObj S y).of.obj.w, IsIso.inv_hom_id_assoc]
    exact (D.pullbackObj S x).of.obj.w
  have hcmap : c ≫ (D.pullbackObj S y).of.obj.map = (D.pullbackObj S x).of.obj.map := by
    simp [c]
  have hcIso : IsIso c := inferInstanceAs
    (IsIso ((D.pullbackObj S x).of.obj.map ≫ inv (D.pullbackObj S y).of.obj.map))
  let e : (D.pullbackObj S x).of.obj.curve ≅ (D.pullbackObj S y).of.obj.curve :=
    TauCeti.AlgebraicGeometry.PointedPrestableFamily.isoMk (asIso c) hbase (fun i => i.elim0)
  have he : e.hom.hom = c :=
    TauCeti.AlgebraicGeometry.PointedPrestableFamily.isoMk_hom_hom _ _ _
  let e' : (D.pullbackObj S x).of.obj ≅ (D.pullbackObj S y).of.obj :=
    TauCeti.AlgebraicGeometry.PrestableMap.isoMk e (by rw [he]; exact hcmap)
  let e'' : (D.pullbackObj S x).of ≅ (D.pullbackObj S y).of := ObjectProperty.isoMk _ e'
  let b : D.pullbackObj S y ≅ D.pullbackObj S x := (Core.isoMk e'').symm
  have hc : c = b.inv.iso.hom.hom.curve.hom := by
    change c = e'.hom.curve.hom
    rw [show e'.hom.curve = e.hom from
      TauCeti.AlgebraicGeometry.PrestableMap.isoMk_hom_curve _ _]
    exact he.symm
  have h_pb : IsPullback c (D.pullbackObj S x).of.obj.curve.toBase
      (D.pullbackObj S y).of.obj.curve.toBase (CommaMorphism.left (𝟙 S)) := by
    apply IsPullback.of_horiz_isIso
    exact ⟨by simpa using hbase⟩
  have h_mark : ∀ i : Fin 0, (D.pullbackObj S x).of.obj.curve.marking i ≫ c =
      CommaMorphism.left (𝟙 S) ≫ (D.pullbackObj S y).of.obj.curve.marking i := fun i => i.elim0
  have hc_f : c ≫ ((D.pullbackObj S y).of.obj.map ≫ Limits.pullback.fst _ _) =
      ((D.pullbackObj S x).of.obj.map ≫ Limits.pullback.fst _ _) := by
    rw [← Category.assoc, hcmap]
  have := Scheme.Modules.isEquivalence_pullback c
  have hunit : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app
      (pol.sheaf S (D.pullbackObj S y)).obj) := by infer_instance
  let frame_v := D.pullbackFrame S y ≪≫
    (Scheme.Modules.pushforward (D.pullbackObj S y).of.obj.curve.toBase).mapIso
      (asIso ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app
          (pol.sheaf S (D.pullbackObj S y)).obj) ≪≫
        (Scheme.Modules.pushforward c).mapIso ((ObjectProperty.ι _).mapIso
          (pol.pullbackIso (𝟙 S) (D.pullbackObj S x) (D.pullbackObj S y) c h_pb h_mark hc_f))) ≪≫
    (Scheme.Modules.pushforwardComp c (D.pullbackObj S y).of.obj.curve.toBase).app
      (pol.sheaf S (D.pullbackObj S x)).obj ≪≫
    (Scheme.Modules.pushforwardCongr hbase).app (pol.sheaf S (D.pullbackObj S x)).obj
  let α := D.pullbackFrame S x ≪≫ frame_v.symm
  obtain ⟨g, hg⟩ := exists_glPoint_freeMatrixHom ℂ (3 * d + 0 - 1) S α
  have hglAut : F.glAut S g = α := Iso.ext ((F.glAut_matrix S g).trans hg)
  obtain ⟨⟨a₀, -, huniq⟩, -⟩ := D.universal_bijection S (D.pullbackObj S x)
    (D.pullback_stable S x) (fun K _ _ s => D.pullback_degree S x K s) frame_v
  have hy : y = a₀ := huniq y ⟨⟨b, c, hc, h_pb, h_mark, hc_f, hbase, rfl⟩⟩
  have hgx : F.act S g x = a₀ := by
    obtain ⟨⟨iso, c', hc', h_pb', h_mark', hc_f', hc_base', h_eq⟩⟩ := F.act_eq S g x
    refine huniq _ ⟨⟨iso, c', hc', h_pb', h_mark', hc_f', hc_base', ?_⟩⟩
    refine h_eq.trans ?_
    rw [hglAut]
    change (frame_v.hom ≫ (D.pullbackFrame S x).inv) ≫ (D.pullbackFrame S x).hom = frame_v.hom
    erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ⟨g, hgx.trans hy.symm, fun g' hg' => uniq g' g hg' (hgx.trans hy.symm)⟩

end HodgeAtoms

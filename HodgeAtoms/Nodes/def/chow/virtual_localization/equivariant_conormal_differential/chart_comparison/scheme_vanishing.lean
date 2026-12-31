module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.scheme_side
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.scheme_conormal_lift_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.QuotientSequence
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FaithfullyFlatSections
import StacksFrontier.AlgebraicGeometry.Artin.ContractionEtaleDescent
import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.PullbackStalk
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.AlmostBlowUp.SupportedSections

/-!
# A vanishing conormal section has its function in the square of the ideal

For a closed immersion `j`, an étale `ρ` and a commutative square `t ≫ ρ = q ≫ j` with `q` étale,
if the conormal section built from a section of `ρ^* ker j` vanishes, then near every point of the
image of `t` the function of the section lies in the square of the inverse-image ideal.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open AlgebraicGeometry.Scheme

universe u

namespace HodgeAtoms

/-- The global function of a section of `ρ^* ker j`. -/
local notation3 (prettyPrint := false) "fb(" W ", " ρ ", " j ") " s:max =>
  (show Γ(W, ⊤) from Scheme.Modules.Hom.app
    (CategoryStruct.comp
      (CategoryTheory.Functor.map (Scheme.Modules.pullback ρ)
        (Scheme.IdealSheafData.sheafι (Scheme.Hom.ker j)))
      (Iso.hom (Scheme.Modules.pullbackObjUnitIso ρ))) ⊤ s)

/-- The conormal section on the source of `t` built from a section of `ρ^* ker j`. -/
local notation3 (prettyPrint := false) "cs(" t ", " ρ ", " q ", " j ", " w ") " s:max =>
  Scheme.Modules.Hom.app
    (CategoryTheory.Functor.map (Scheme.Modules.pullback q)
      (Iso.inv (Scheme.Hom.conormalObjIsoPullbackKer j))) ⊤
    (Scheme.Modules.Hom.app
      (schemeModulePullbackSquare t ρ q j w (Scheme.IdealSheafData.sheaf (Scheme.Hom.ker j))) ⊤
      (Scheme.Hom.pullbackSections t
        (CategoryTheory.Functor.obj (Scheme.Modules.pullback ρ)
          (Scheme.IdealSheafData.sheaf (Scheme.Hom.ker j))) ⊤ s))

set_option backward.isDefEq.respectTransparency false in
/-- A global section of a module sheaf that vanishes after pullback along a flat surjective
morphism of schemes is zero. -/
private lemma pullbackSections_eq_zero_of_flat_surjective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Flat f] (hf : Function.Surjective f) (M : Y.Modules)
    (s : Γ(M, ⊤)) (h : f.pullbackSections M ⊤ s = 0) : s = 0 := by
  have hsmap : M.presheaf.map (homOfLE (le_rfl : (⊤ : Y.Opens) ≤ ⊤)).op s = 0 := by
    rw [Stacks.AlgebraicGeometry.section_map_eq_zero_iff_germs M ⊤ ⊤ le_rfl s]
    intro y _
    obtain ⟨x, rfl⟩ := hf y
    have hunit : ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app
        (⊤ : Y.Opens) s = 0 := by
      rw [← Scheme.Hom.pullbackSections_apply (g := f) (M := M) (U := ⊤) s]
      exact h
    have hgerm : TopCat.Presheaf.germ (C := Ab.{u})
        ((Scheme.Modules.pullback f).obj M).val.presheaf (f ⁻¹ᵁ (⊤ : Y.Opens)) x
        (by simp) (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app
          (⊤ : Y.Opens) s) = 0 := by
      rw [hunit]
      exact map_zero _
    letI : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
      (f.stalkMap x).hom.toAlgebra
    haveI : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
      AlgebraicGeometry.Flat.stalkMap f x
    haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
      inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
    haveI : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom
    have hten : TensorProduct.mk (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)
        (TopCat.Presheaf.stalk (C := Ab.{u}) M.val.presheaf (f x)) 1
        (TopCat.Presheaf.germ (C := Ab.{u}) M.val.presheaf ⊤ (f x) (by simp) s) = 0 := by
      change (1 : X.presheaf.stalk x) ⊗ₜ[Y.presheaf.stalk (f x)]
        TopCat.Presheaf.germ (C := Ab.{u}) M.val.presheaf ⊤ (f x) (by simp) s = 0
      rw [← Stacks.AlgebraicGeometry.Scheme.Modules.pullbackStalkEquiv_germ f M x ⊤ (by simp) s]
      erw [hgerm]
      exact map_zero _
    have hinj : Function.Injective
        (TensorProduct.mk (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)
          (TopCat.Presheaf.stalk (C := Ab.{u}) M.val.presheaf (f x)) 1) :=
      Module.FaithfullyFlat.tensorProduct_mk_injective _
    apply hinj
    change TensorProduct.mk (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)
        (TopCat.Presheaf.stalk (C := Ab.{u}) M.val.presheaf (f x)) 1
        (TopCat.Presheaf.germ (C := Ab.{u}) M.val.presheaf ⊤ (f x) (by simp) s) =
      TensorProduct.mk (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)
        (TopCat.Presheaf.stalk (C := Ab.{u}) M.val.presheaf (f x)) 1 0
    erw [hten]
    exact (map_zero _).symm
  simpa using hsmap

/-- Pullback of sections along equal morphisms vanishes together. -/
private lemma pullbackSections_eq_zero_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (hfg : f = g)
    (M : Y.Modules) (s : Γ(M, ⊤)) (h : f.pullbackSections M ⊤ s = 0) :
    g.pullbackSections M ⊤ s = 0 := by
  cases hfg
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- A section that vanishes after pullback along a closed immersion vanishes on the closed
subscheme cut out by its kernel. -/
private lemma ker_subschemeι_pullbackSections_eq_zero_of {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] (M : Y.Modules) (g : Γ(M, ⊤))
    (h : f.pullbackSections M ⊤ g = 0) :
    f.ker.subschemeι.pullbackSections M ⊤ g = 0 := by
  have hker : f.ker.subschemeι.ker = f.ker :=
    Scheme.IdealSheafData.ker_subschemeι (I := f.ker)
  have hle : f.ker.subschemeι.ker ≤ f.ker := hker.le
  let eHom : X ⟶ f.ker.subscheme := IsClosedImmersion.lift f.ker.subschemeι f hle
  haveI : IsIso eHom := IsClosedImmersion.isIso_lift f.ker.subschemeι f hker
  let e : X ≅ f.ker.subscheme := asIso eHom
  have he : e.hom ≫ f.ker.subschemeι = f :=
    IsClosedImmersion.lift_fac f.ker.subschemeι f hle
  have hc0 : Scheme.Hom.pullbackSections (e.hom ≫ f.ker.subschemeι) M ⊤ g = 0 :=
    pullbackSections_eq_zero_of_eq he.symm M g h
  have hcomp := Scheme.Hom.pullbackSections_comp (f := e.hom) (g := f.ker.subschemeι)
    (M := M) (U := ⊤) (s := g)
  have hL0 : ((Scheme.Modules.pullbackComp e.hom f.ker.subschemeι).inv.app M).app
      ((e.hom ≫ f.ker.subschemeι) ⁻¹ᵁ ⊤)
      ((Scheme.Hom.pullbackSections (e.hom ≫ f.ker.subschemeι) M ⊤) g) = 0 := by
    rw [hc0]
    exact map_zero _
  have hR0 : Scheme.Hom.pullbackSections e.hom
      ((Scheme.Modules.pullback f.ker.subschemeι).obj M) (f.ker.subschemeι ⁻¹ᵁ ⊤)
      (Scheme.Hom.pullbackSections f.ker.subschemeι M ⊤ g) = 0 := by
    rw [← hcomp]
    exact hL0
  haveI : IsOpenImmersion e.hom := inferInstance
  have hbij := Scheme.Hom.bijective_pullbackSections_of_le_opensRange e.hom
    ((Scheme.Modules.pullback f.ker.subschemeι).obj M) (f.ker.subschemeι ⁻¹ᵁ ⊤)
    (by rw [Scheme.Hom.opensRange_of_isIso e.hom]; exact le_top)
  apply hbij.1
  rw [hR0]
  exact (LinearMap.map_zero _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The conormal square map carries the conormal section of a section of `q^* ker(i)` to that of
its image under the comparison of ideal sheaves. -/
private lemma conormalSquareMap_app_raw {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {q : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i']
    (comm : i' ≫ q = h ≫ i)
    (s : Γ((Scheme.Modules.pullback q).obj i.ker.sheaf, ⊤)) :
    ∃ Φ : (Scheme.Modules.pullback q).obj i.ker.sheaf ⟶ i'.ker.sheaf,
      Φ ≫ i'.ker.sheafι =
          (Scheme.Modules.pullback q).map i.ker.sheafι ≫
            (Scheme.Modules.pullbackObjUnitIso q).hom ∧
      (HodgeAtoms.Stack.conormalSquareMap comm).app ⊤
          (((Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv).app ⊤
            ((schemeModulePullbackSquare i' q h i comm i.ker.sheaf).app ⊤
              (Scheme.Hom.pullbackSections i'
                ((Scheme.Modules.pullback q).obj i.ker.sheaf) ⊤ s))) =
        Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.inv ⊤
          (i'.pullbackSections i'.ker.sheaf ⊤ (Φ.app ⊤ s)) := by
  obtain ⟨Φ, hΦ, hdef⟩ := HodgeAtoms.Stack.conormalSquareMap_spec comm
  refine ⟨Φ, hΦ, ?_⟩
  have hmorph : schemeModulePullbackSquare i' q h i comm i.ker.sheaf ≫
        (Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv ≫
        HodgeAtoms.Stack.conormalSquareMap comm =
      (Scheme.Modules.pullback i').map Φ ≫ i'.conormalObjIsoPullbackKer.inv := by
    rw [hdef, schemeModulePullbackSquare_eq_pullbackCompIsoOfCommSq,
      Scheme.Modules.pullbackCompIsoOfCommSq_hom_app]
    rw [← Category.assoc (f := (Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv)
      (g := (Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.hom)]
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [Category.assoc, Category.assoc]
    rw [← Category.assoc (f := (Scheme.Modules.pullbackComp h i).inv.app i.ker.sheaf)
      (g := (Scheme.Modules.pullbackComp h i).hom.app i.ker.sheaf)]
    rw [Iso.inv_hom_id_app, Category.id_comp]
    have hcongr : ∀ {X Y : Scheme.{u}} {f g : X ⟶ Y} (hf : f = g) (M : Y.Modules),
        (Scheme.Modules.pullbackCongr hf).hom.app M ≫
          (Scheme.Modules.pullbackCongr hf.symm).hom.app M =
            𝟙 ((Scheme.Modules.pullback f).obj M) := by
      intro X Y f g hf M
      cases hf
      rfl
    rw [← Category.assoc
      (f := (Scheme.Modules.pullbackCongr comm).hom.app i.ker.sheaf)
      (g := (Scheme.Modules.pullbackCongr comm.symm).hom.app i.ker.sheaf)]
    rw [hcongr comm i.ker.sheaf, Category.id_comp]
    rw [← Category.assoc
      (f := (Scheme.Modules.pullbackComp i' q).hom.app i.ker.sheaf)
      (g := (Scheme.Modules.pullbackComp i' q).inv.app i.ker.sheaf)]
    rw [Iso.hom_inv_id_app, Category.id_comp]
  let x := Scheme.Hom.pullbackSections i'
    ((Scheme.Modules.pullback q).obj i.ker.sheaf) ⊤ s
  change ((schemeModulePullbackSquare i' q h i comm i.ker.sheaf ≫
      (Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv ≫
      HodgeAtoms.Stack.conormalSquareMap comm).app ⊤) x = _
  rw [hmorph]
  rw [Scheme.Modules.Hom.comp_app]
  dsimp only [x]
  simp only [ConcreteCategory.comp_apply]
  erw [Scheme.Hom.pullbackSections_naturality (g := i')
    (M := (Scheme.Modules.pullback q).obj i.ker.sheaf) (U := ⊤) Φ s]

/-- If the conormal section built from `s` vanishes on a test scheme that maps surjectively to
`W ×_U U_F`, then the function of `s` lies in the product of the inverse-image ideal with itself. -/
private theorem conormalFunction_mem_mul_of_conormalSection_eq_zero {U UF W T : Scheme.{u}}
    (j : UF ⟶ U) [IsClosedImmersion j] (ρ : W ⟶ U) [Etale ρ] (t : T ⟶ W) (q : T ⟶ UF) [Etale q]
    (w : t ≫ ρ = q ≫ j) (s : Γ((Scheme.Modules.pullback ρ).obj j.ker.sheaf, ⊤))
    (hzero : cs(t, ρ, q, j, w) s = 0)
    (hsurj : Function.Surjective ⇑(pullback.lift t q w : T ⟶ pullback ρ j)) :
    fb(W, ρ, j) s ∈ (j.ker.comap ρ * j.ker.comap ρ).sections (⊤ : W.Opens) := by
  let p1 : pullback ρ j ⟶ W := pullback.fst ρ j
  let p2 : pullback ρ j ⟶ UF := pullback.snd ρ j
  have comm : p1 ≫ ρ = p2 ≫ j := pullback.condition
  have : Flat ρ := (Etale.iff_flat_and_formallyUnramified.mp inferInstance).1
  let r' : T ⟶ pullback ρ j := pullback.lift t q w
  have hr1 : r' ≫ p1 = t := pullback.lift_fst t q w
  have hr2 : r' ≫ p2 = q := pullback.lift_snd t q w
  have : Etale p2 := inferInstance
  have hEt_r : Etale r' := by
    have hq : Etale (r' ≫ p2) := by rw [hr2]; infer_instance
    exact Etale.of_comp (f := r') (g := p2)
  have : Flat r' := (Etale.iff_flat_and_formallyUnramified.mp hEt_r).1
  have hsurj' : Function.Surjective ⇑r' := hsurj
  have hsecP : cs(p1, ρ, p2, j, comm) s = 0 := by
    have key : ∀ (t₂ : T ⟶ W) (q₂ : T ⟶ UF) (w₂ : t₂ ≫ ρ = q₂ ≫ j), t₂ = t → q₂ = q →
        cs(t₂, ρ, q₂, j, w₂) s = 0 := by
      rintro t₂ q₂ w₂ rfl rfl
      exact hzero
    have w₂ : (r' ≫ p1) ≫ ρ = (r' ≫ p2) ≫ j := by
      rw [Category.assoc, comm, ← Category.assoc]
    have h0 := (conormalSection_naturality j ρ p1 p2 comm r' w₂ s).trans
      (key _ _ w₂ hr1 hr2)
    have hIso₀ : IsIso ((Scheme.Modules.pullbackComp r' p2).hom.app j.conormal.obj) :=
      ((Scheme.Modules.pullbackComp r' p2).app j.conormal.obj).isIso_hom
    have hIso : IsIso (((Scheme.Modules.pullbackComp r' p2).hom.app j.conormal.obj).app
        (⊤ : T.Opens)) :=
      (Scheme.Modules.Hom.isIso_iff_isIso_app.mp hIso₀) ⊤
    have hinj := (ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.pullbackComp r' p2).hom.app j.conormal.obj).app (⊤ : T.Opens))).1
    refine pullbackSections_eq_zero_of_flat_surjective r' hsurj'
      ((Scheme.Modules.pullback p2).obj j.conormal.obj) (cs(p1, ρ, p2, j, comm) s) ?_
    apply hinj
    exact h0.trans (map_zero _).symm
  obtain ⟨Φ, hΦ, hraw⟩ := conormalSquareMap_app_raw comm s
  have hβ : Scheme.Modules.Hom.app p1.ker.sheafι (⊤ : W.Opens) (Φ.app ⊤ s) = fb(W, ρ, j) s := by
    have h := congrArg (fun φ => Scheme.Modules.Hom.app φ (⊤ : W.Opens) s) hΦ
    exact h
  have hmap : (HodgeAtoms.Stack.conormalSquareMap comm).app (⊤ : (pullback ρ j).Opens)
      (cs(p1, ρ, p2, j, comm) s) = 0 := by
    rw [hsecP]
    exact map_zero _
  have hraw' : Scheme.Modules.Hom.app p1.conormalObjIsoPullbackKer.inv (⊤ : (pullback ρ j).Opens)
      (p1.pullbackSections p1.ker.sheaf (⊤ : W.Opens) (Φ.app ⊤ s)) = 0 :=
    hraw.symm.trans hmap
  have : IsIso (Scheme.Modules.Hom.app p1.conormalObjIsoPullbackKer.inv
      (⊤ : (pullback ρ j).Opens)) :=
    (Scheme.Modules.Hom.isIso_iff_isIso_app.mp (Iso.isIso_inv _)) ⊤
  have hinv_inj := (ConcreteCategory.bijective_of_isIso
    (Scheme.Modules.Hom.app p1.conormalObjIsoPullbackKer.inv (⊤ : (pullback ρ j).Opens))).1
  have hpullg : p1.pullbackSections p1.ker.sheaf (⊤ : W.Opens) (Φ.app ⊤ s) = 0 := by
    apply hinv_inj
    rw [hraw']
    exact (map_zero _).symm
  have hzero_subι : p1.ker.subschemeι.pullbackSections p1.ker.sheaf
      (⊤ : W.Opens) (Φ.app ⊤ s) = 0 :=
    ker_subschemeι_pullbackSections_eq_zero_of p1 p1.ker.sheaf (Φ.app ⊤ s) hpullg
  have hmem_g : Scheme.Modules.Hom.app p1.ker.sheafι (⊤ : W.Opens) (Φ.app ⊤ s) ∈
      (p1.ker * p1.ker).sections (⊤ : W.Opens) :=
    (Scheme.IdealSheafData.pullbackSections_sheaf_eq_zero_iff
      (I := p1.ker) (J := p1.ker) (U := ⊤) (s := Φ.app ⊤ s)).mp hzero_subι
  have hker : p1.ker = j.ker.comap ρ :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback j
      (CategoryTheory.IsPullback.of_hasPullback ρ j)
  rw [← hker, ← hβ]
  exact hmem_g

/-- If the conormal section built from `s` vanishes, then every point of the image of `t` has an
affine open neighbourhood on which the function of `s` lies in the square of the inverse-image
ideal. -/
public theorem exists_isAffineOpen_conormalFunction_mem_sq {U UF W T : Scheme.{u}}
    (j : UF ⟶ U) [IsClosedImmersion j] (ρ : W ⟶ U) [Etale ρ] (t : T ⟶ W) (q : T ⟶ UF) [Etale q]
    (w : t ≫ ρ = q ≫ j) (s : Γ((Scheme.Modules.pullback ρ).obj j.ker.sheaf, ⊤))
    (h : cs(t, ρ, q, j, w) s = 0) (x : T) :
    ∃ W' : W.Opens, IsAffineOpen W' ∧ t x ∈ W' ∧
      W'.ι.appTop (fb(W, ρ, j) s) ∈ ((j.ker.comap (W'.ι ≫ ρ)).sections ⊤) ^ 2 := by
  have step : ∀ O : W.Opens, ∃ (s' : Γ((Scheme.Modules.pullback (O.ι ≫ ρ)).obj j.ker.sheaf, ⊤))
      (w' : t.resLE O (t ⁻¹ᵁ O) le_rfl ≫ O.ι ≫ ρ = ((t ⁻¹ᵁ O).ι ≫ q) ≫ j),
      fb(O, O.ι ≫ ρ, j) s' = O.ι.appTop (fb(W, ρ, j) s) ∧
        cs(t.resLE O (t ⁻¹ᵁ O) le_rfl, O.ι ≫ ρ, (t ⁻¹ᵁ O).ι ≫ q, j, w') s' = 0 := by
    intro O
    have hres : t.resLE O (t ⁻¹ᵁ O) le_rfl ≫ O.ι = (t ⁻¹ᵁ O).ι ≫ t :=
      Scheme.Hom.resLE_comp_ι _ _
    have wι : ((t ⁻¹ᵁ O).ι ≫ t) ≫ ρ = ((t ⁻¹ᵁ O).ι ≫ q) ≫ j := by
      rw [Category.assoc, w, Category.assoc]
    have w'' : (t.resLE O (t ⁻¹ᵁ O) le_rfl ≫ O.ι) ≫ ρ = ((t ⁻¹ᵁ O).ι ≫ q) ≫ j := by
      rw [hres]
      exact wι
    have w' : t.resLE O (t ⁻¹ᵁ O) le_rfl ≫ O.ι ≫ ρ = ((t ⁻¹ᵁ O).ι ≫ q) ≫ j := by
      rw [← Category.assoc]
      exact w''
    obtain ⟨s', hf, hc⟩ := exists_conormalSection_refine j ρ ((t ⁻¹ᵁ O).ι ≫ q) O.ι
      (t.resLE O (t ⁻¹ᵁ O) le_rfl) w' w'' s
    refine ⟨s', w', hf, hc.trans ?_⟩
    have h0 : cs((t ⁻¹ᵁ O).ι ≫ t, ρ, (t ⁻¹ᵁ O).ι ≫ q, j, wι) s = 0 := by
      refine (conormalSection_naturality j ρ t q w (t ⁻¹ᵁ O).ι wι s).symm.trans ?_
      rw [h]
      erw [map_zero, map_zero]
    have key : ∀ (k : (t ⁻¹ᵁ O).toScheme ⟶ W) (wk : k ≫ ρ = ((t ⁻¹ᵁ O).ι ≫ q) ≫ j),
        k = (t ⁻¹ᵁ O).ι ≫ t → cs(k, ρ, (t ⁻¹ᵁ O).ι ≫ q, j, wk) s = 0 := by
      rintro k wk rfl
      exact h0
    exact key _ w'' hres
  obtain ⟨W₀, hW₀, hx₀, -⟩ := exists_isAffineOpen_mem_and_subset
    (show t x ∈ (⊤ : W.Opens) from trivial)
  obtain ⟨s₀, w₀, -, -⟩ := step W₀
  let r : (t ⁻¹ᵁ W₀).toScheme ⟶ pullback (W₀.ι ≫ ρ) j :=
    pullback.lift (t.resLE W₀ (t ⁻¹ᵁ W₀) le_rfl) ((t ⁻¹ᵁ W₀).ι ≫ q) w₀
  have hr1 : r ≫ pullback.fst (W₀.ι ≫ ρ) j = t.resLE W₀ (t ⁻¹ᵁ W₀) le_rfl :=
    pullback.lift_fst _ _ _
  have hr2 : r ≫ pullback.snd (W₀.ι ≫ ρ) j = (t ⁻¹ᵁ W₀).ι ≫ q := pullback.lift_snd _ _ _
  have : Etale r := by
    have hq : Etale (r ≫ pullback.snd (W₀.ι ≫ ρ) j) := by rw [hr2]; infer_instance
    exact Etale.of_comp (f := r) (g := pullback.snd (W₀.ι ≫ ρ) j)
  obtain ⟨V, hV, hVr⟩ := (pullback.fst (W₀.ι ≫ ρ) j).isClosedEmbedding.isInducing.isOpen_iff.mp
    r.isOpenMap.isOpen_range
  let V₀ : W₀.toScheme.Opens := ⟨V, hV⟩
  have hres₀ : ∀ y, W₀.ι (t.resLE W₀ (t ⁻¹ᵁ W₀) le_rfl y) = t ((t ⁻¹ᵁ W₀).ι y) := by
    intro y
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Scheme.Hom.resLE_comp_ι]
  have htx : t x ∈ W₀.ι ''ᵁ V₀ := by
    let x₁ : (t ⁻¹ᵁ W₀).toScheme := ⟨x, hx₀⟩
    refine ⟨t.resLE W₀ (t ⁻¹ᵁ W₀) le_rfl x₁, ?_, hres₀ x₁⟩
    have hmem : r x₁ ∈ (pullback.fst (W₀.ι ≫ ρ) j) ⁻¹' V := by
      rw [hVr]
      exact ⟨x₁, rfl⟩
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, hr1] at hmem
    exact hmem
  obtain ⟨W₂, hW₂, hx₂, hsub⟩ := exists_isAffineOpen_mem_and_subset htx
  refine ⟨W₂, hW₂, hx₂, ?_⟩
  obtain ⟨s₂, w₂, hf₂, h₂⟩ := step W₂
  have hsurj : Function.Surjective ⇑(pullback.lift (t.resLE W₂ (t ⁻¹ᵁ W₂) le_rfl)
      ((t ⁻¹ᵁ W₂).ι ≫ q) w₂ : (t ⁻¹ᵁ W₂).toScheme ⟶ pullback (W₂.ι ≫ ρ) j) := by
    intro z
    have hle : W₂ ≤ W₀ := hsub.trans (Scheme.Opens.ι_image_le _ _)
    have hm : (pullback.fst (W₂.ι ≫ ρ) j ≫ W.homOfLE hle) ≫ W₀.ι ≫ ρ =
        pullback.snd (W₂.ι ≫ ρ) j ≫ j := by
      rw [Category.assoc, ← Category.assoc (W.homOfLE hle), Scheme.homOfLE_ι, pullback.condition]
    let m : pullback (W₂.ι ≫ ρ) j ⟶ pullback (W₀.ι ≫ ρ) j :=
      pullback.lift (pullback.fst (W₂.ι ≫ ρ) j ≫ W.homOfLE hle) (pullback.snd (W₂.ι ≫ ρ) j) hm
    have hmz : W₀.ι (pullback.fst (W₀.ι ≫ ρ) j (m z)) =
        W₂.ι (pullback.fst (W₂.ι ≫ ρ) j z) := by
      have e : m ≫ pullback.fst (W₀.ι ≫ ρ) j ≫ W₀.ι = pullback.fst (W₂.ι ≫ ρ) j ≫ W₂.ι := by
        rw [← Category.assoc, pullback.lift_fst, Category.assoc, Scheme.homOfLE_ι]
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, e]
    have hmV : m z ∈ (pullback.fst (W₀.ι ≫ ρ) j) ⁻¹' V := by
      have h1 : W₀.ι (pullback.fst (W₀.ι ≫ ρ) j (m z)) ∈ W₀.ι ''ᵁ V₀ := by
        rw [hmz]
        exact hsub (pullback.fst (W₂.ι ≫ ρ) j z).2
      obtain ⟨v, hv, hvz⟩ := h1
      have := W₀.ι.isOpenEmbedding.injective hvz
      rw [Set.mem_preimage, ← this]
      exact hv
    rw [hVr] at hmV
    obtain ⟨y, hy⟩ := hmV
    have hty : t ((t ⁻¹ᵁ W₀).ι y) = W₂.ι (pullback.fst (W₂.ι ≫ ρ) j z) := by
      rw [← hmz, ← hy, ← hres₀, ← Scheme.Hom.comp_apply r, hr1]
    have hyW₂ : (t ⁻¹ᵁ W₀).ι y ∈ t ⁻¹ᵁ W₂ := by
      change t ((t ⁻¹ᵁ W₀).ι y) ∈ W₂
      rw [hty]
      exact (pullback.fst (W₂.ι ≫ ρ) j z).2
    refine ⟨⟨_, hyW₂⟩, ?_⟩
    apply (pullback.fst (W₂.ι ≫ ρ) j).isClosedEmbedding.injective
    apply W₂.ι.isOpenEmbedding.injective
    have e : pullback.lift (t.resLE W₂ (t ⁻¹ᵁ W₂) le_rfl) ((t ⁻¹ᵁ W₂).ι ≫ q) w₂ ≫
        pullback.fst (W₂.ι ≫ ρ) j ≫ W₂.ι = (t ⁻¹ᵁ W₂).ι ≫ t := by
      rw [← Category.assoc, pullback.lift_fst, Scheme.Hom.resLE_comp_ι]
    exact (congrArg (fun f : (t ⁻¹ᵁ W₂).toScheme ⟶ W => f ⟨_, hyW₂⟩) e).trans hty
  have hmem := conormalFunction_mem_mul_of_conormalSection_eq_zero j (W₂.ι ≫ ρ)
    (t.resLE W₂ (t ⁻¹ᵁ W₂) le_rfl) ((t ⁻¹ᵁ W₂).ι ≫ q) w₂ s₂ h₂ hsurj
  rw [hf₂] at hmem
  have : IsAffine W₂.toScheme := hW₂
  let top : W₂.toScheme.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  rw [Scheme.IdealSheafData.sections_eq_ideal (I := j.ker.comap (W₂.ι ≫ ρ) *
    j.ker.comap (W₂.ι ≫ ρ)) top, Scheme.IdealSheafData.ideal_mul] at hmem
  rw [pow_two, Scheme.IdealSheafData.sections_eq_ideal (I := j.ker.comap (W₂.ι ≫ ρ)) top]
  exact hmem

end HodgeAtoms

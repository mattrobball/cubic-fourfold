module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.scheme_conormal_lift_api.api
public import TauCeti.AlgebraicGeometry.IdealSheaf.TensorProduct
public import TauCeti.AlgebraicGeometry.IdealSheaf.QuotientSequence
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.scheme_vanishing
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.scheme_side
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_flat_iso
import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.PullbackStalk
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FaithfullyFlatSections
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.AlmostBlowUp.SupportedSections

/-!
# Descent for the conormal section on a chart of a closed immersion

The conormal section on a test scheme built from a section of `π^* ker(j)` vanishes exactly
when, locally on the test scheme, the image of the section under `beta` is a finite sum of
products of `beta`-images. This is the converse of the local lifting statement on main
(`scheme_conormal_lift.lean`) and is used to compare the conormal base-change map with the map of
conormal sheaves of the Cartesian square of schemes.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open AlgebraicGeometry.Scheme

namespace HodgeAtoms

universe u

/-- A global section of a module sheaf that vanishes after pullback along a flat surjective
morphism of schemes is zero. -/
public lemma pullbackSections_eq_zero_of_flat_surjective {X Y : Scheme.{u}} (f : X ⟶ Y)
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
public lemma pullbackSections_eq_zero_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (hfg : f = g)
    (M : Y.Modules) (s : Γ(M, ⊤)) (h : f.pullbackSections M ⊤ s = 0) :
    g.pullbackSections M ⊤ s = 0 := by
  cases hfg
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- A section that vanishes after pullback along a closed immersion vanishes on the closed
subscheme cut out by its kernel. -/
public lemma ker_subschemeι_pullbackSections_eq_zero_of {X Y : Scheme.{u}} (f : X ⟶ Y)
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
public lemma conormalSquareMap_app_raw {U U' P P' : Scheme.{u}}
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

/-- Restriction of a global section of `π^* ker(j)` to an open `W'` of `W`, viewed as a section
over `π' = W'.ι ≫ π`. -/
def schemeConormalRestrict {U UF W : Scheme.{u}} (j : UF ⟶ U) [IsClosedImmersion j]
    (π : W ⟶ U) (W' : W.Opens)
    (s : Γ((Scheme.Modules.pullback π).obj j.ker.sheaf, ⊤)) :
    Γ((Scheme.Modules.pullback (W'.ι ≫ π)).obj j.ker.sheaf, ⊤) :=
  ((Scheme.Modules.pullbackComp W'.ι π).hom.app j.ker.sheaf).app ⊤
    (Scheme.Hom.pullbackSectionsLE W'.ι ((Scheme.Modules.pullback π).obj j.ker.sheaf) ⊤ ⊤
      (le_of_eq (Scheme.Hom.preimage_top (f := W'.ι)).symm) s)

/-- Pulling the composite-pullback comparison around a square along a further morphism `i` of
the source gives the comparison for the square composed with `i`. -/
lemma schemeModulePullbackSquare_pull_left {A B C D T' : Scheme.{u}}
    (a : A ⟶ B) (b : B ⟶ D) (c : A ⟶ C) (d : C ⟶ D) (w : a ≫ b = c ≫ d)
    (M : D.Modules) (i : T' ⟶ A) :
    (Scheme.Modules.pullbackComp i a).inv.app ((Scheme.Modules.pullback b).obj M) ≫
        (Scheme.Modules.pullback i).map (schemeModulePullbackSquare a b c d w M) ≫
        (Scheme.Modules.pullbackComp i c).hom.app ((Scheme.Modules.pullback d).obj M) =
      schemeModulePullbackSquare (i ≫ a) b (i ≫ c) d
        (by rw [Category.assoc, w, ← Category.assoc]) M := by
  simp only [schemeModulePullbackSquare_eq_pullbackCompIsoOfCommSq,
    Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Functor.map_comp, Category.assoc]
  rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc]
  rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc]
  rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc]
  simp [Scheme.Modules.pullbackCongr]

lemma schemeModulePullbackSquare_factor {X Y Z C D : Scheme.{u}}
    (a : X ⟶ Y) (jW : Y ⟶ Z) (b : Z ⟶ D) (c : X ⟶ C) (d : C ⟶ D)
    (w : (a ≫ jW) ≫ b = c ≫ d) (M : D.Modules) :
    (Scheme.Modules.pullbackComp a jW).inv.app ((Scheme.Modules.pullback b).obj M) ≫
        (Scheme.Modules.pullback a).map ((Scheme.Modules.pullbackComp jW b).hom.app M) ≫
        schemeModulePullbackSquare a (jW ≫ b) c d
          (by rw [← Category.assoc]; exact w) M =
      schemeModulePullbackSquare (a ≫ jW) b c d w M := by
  simp only [schemeModulePullbackSquare_eq_pullbackCompIsoOfCommSq,
    Scheme.Modules.pullbackCompIsoOfCommSq_hom_app]
  rw [Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc]
  simp [Scheme.Modules.pullbackCongr]

/-- The raw section `(t ≫ π)^* ker(j) = (q ≫ j)^* ker(j)` on `T` built from a section of
`π^* ker(j)` on `W`, before the identification of `j`-conormal with `j^* ker(j)`. -/
def schemeConormalRaw {U UF W T : Scheme.{u}} (j : UF ⟶ U) [IsClosedImmersion j]
    (π : W ⟶ U) (t : T ⟶ W) (q : T ⟶ UF) (h : t ≫ π = q ≫ j)
    (s : Γ((Scheme.Modules.pullback π).obj j.ker.sheaf, ⊤)) :
    Γ((Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback j).obj j.ker.sheaf), ⊤) :=
  (schemeModulePullbackSquare t π q j h j.ker.sheaf).app ⊤
    (Scheme.Hom.pullbackSections t ((Scheme.Modules.pullback π).obj j.ker.sheaf) ⊤ s)

/-- The section of `q^*` conormal of `j` on `T` built from a section `s` of `π^* ker(j)`,
exactly as the right-hand side of `IsDmConormalChartComparison`. -/
def schemeConormalSection {U UF W T : Scheme.{u}} (j : UF ⟶ U) [IsClosedImmersion j]
    (π : W ⟶ U) (t : T ⟶ W) (q : T ⟶ UF) (h : t ≫ π = q ≫ j)
    (s : Γ((Scheme.Modules.pullback π).obj j.ker.sheaf, ⊤)) :
    Γ((Scheme.Modules.pullback q).obj j.conormal.obj, ⊤) :=
  ((Scheme.Modules.pullback q).map j.conormalObjIsoPullbackKer.inv).app ⊤
    (schemeConormalRaw j π t q h s)

lemma schemeConormalRaw_restrict {U UF W T' : Scheme.{u}}
    {j : UF ⟶ U} [IsClosedImmersion j]
    (π : W ⟶ U) (W' : W.Opens)
    (t' : T' ⟶ W') (q' : T' ⟶ UF)
    (h' : t' ≫ (W'.ι ≫ π) = q' ≫ j)
    (s : Γ((Scheme.Modules.pullback π).obj j.ker.sheaf, ⊤)) :
    schemeConormalRaw j (W'.ι ≫ π) t' q' h'
        (schemeConormalRestrict j π W' s) =
      schemeConormalRaw j π (t' ≫ W'.ι) q'
        (by rw [Category.assoc]; exact h') s := by
  let M := (Scheme.Modules.pullback π).obj j.ker.sheaf
  let I := j.ker.sheaf
  let P := (Scheme.Modules.pullback (W'.ι ≫ π)).obj I
  let sq2 := schemeModulePullbackSquare t' (W'.ι ≫ π) q' j h' I
  let sq1 := schemeModulePullbackSquare (t' ≫ W'.ι) π q' j
    (by rw [Category.assoc]; exact h') I
  have hs' : schemeConormalRestrict j π W' s =
      ((Scheme.Modules.pullbackComp W'.ι π).hom.app I).app ⊤
        (W'.ι.pullbackSections M ⊤ s) := by
    simp only [schemeConormalRestrict, Scheme.Hom.pullbackSectionsLE_top]
    rfl
  have hnat : t'.pullbackSections P ⊤
        (((Scheme.Modules.pullbackComp W'.ι π).hom.app I).app ⊤
          (W'.ι.pullbackSections M ⊤ s)) =
      ((Scheme.Modules.pullback t').map
        ((Scheme.Modules.pullbackComp W'.ι π).hom.app I)).app ⊤
        (t'.pullbackSections ((Scheme.Modules.pullback W'.ι).obj M) ⊤
          (W'.ι.pullbackSections M ⊤ s)) :=
    (Scheme.Hom.pullbackSections_naturality (g := t')
      (M := (Scheme.Modules.pullback W'.ι).obj M) (U := ⊤)
      ((Scheme.Modules.pullbackComp W'.ι π).hom.app I)
      (W'.ι.pullbackSections M ⊤ s)).symm
  have hcomp : t'.pullbackSections ((Scheme.Modules.pullback W'.ι).obj M) ⊤
        (W'.ι.pullbackSections M ⊤ s) =
      ((Scheme.Modules.pullbackComp t' W'.ι).inv.app M).app ⊤
        ((t' ≫ W'.ι).pullbackSections M ⊤ s) := by
    have h := Scheme.Hom.pullbackSections_comp (f := t') (g := W'.ι)
      (M := M) (U := ⊤) (s := s)
    exact h.symm
  simp only [schemeConormalRaw]
  rw [hs', hnat, hcomp]
  change (((Scheme.Modules.pullbackComp t' W'.ι).inv.app M ≫
      (Scheme.Modules.pullback t').map ((Scheme.Modules.pullbackComp W'.ι π).hom.app I) ≫
      schemeModulePullbackSquare t' (W'.ι ≫ π) q' j h' I).app ⊤)
    ((t' ≫ W'.ι).pullbackSections M ⊤ s) =
    ((schemeModulePullbackSquare (t' ≫ W'.ι) π q' j
      (by rw [Category.assoc]; exact h') I).app ⊤)
      ((t' ≫ W'.ι).pullbackSections M ⊤ s)
  rw [schemeModulePullbackSquare_factor t' W'.ι π q' j
    (by rw [Category.assoc]; exact h') I]

lemma schemeConormalRaw_left_pullback {U UF W T T' : Scheme.{u}}
    {j : UF ⟶ U} [IsClosedImmersion j]
    (π : W ⟶ U) (t : T ⟶ W) (q : T ⟶ UF) (h : t ≫ π = q ≫ j)
    (s : Γ((Scheme.Modules.pullback π).obj j.ker.sheaf, ⊤))
    (i : T' ⟶ T) :
    ((Scheme.Modules.pullbackComp i q).hom.app ((Scheme.Modules.pullback j).obj j.ker.sheaf)).app ⊤
        (i.pullbackSections
          ((Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback j).obj j.ker.sheaf)) ⊤
          (schemeConormalRaw j π t q h s)) =
      schemeConormalRaw j π (i ≫ t) (i ≫ q)
        (by rw [Category.assoc, h, ← Category.assoc]) s := by
  let M := (Scheme.Modules.pullback π).obj j.ker.sheaf
  let A := (Scheme.Modules.pullback j).obj j.ker.sheaf
  let X : Γ((Scheme.Modules.pullback t).obj M, ⊤) :=
    Scheme.Hom.pullbackSections t M ⊤ s
  let sq := schemeModulePullbackSquare t π q j h j.ker.sheaf
  have hnat : i.pullbackSections ((Scheme.Modules.pullback q).obj A) ⊤ (sq.app ⊤ X) =
      ((Scheme.Modules.pullback i).map sq).app ⊤
        (i.pullbackSections ((Scheme.Modules.pullback t).obj M) ⊤ X) :=
    (Scheme.Hom.pullbackSections_naturality (g := i) (M := (Scheme.Modules.pullback t).obj M)
      (U := ⊤) sq X).symm
  have hcomp : i.pullbackSections ((Scheme.Modules.pullback t).obj M) ⊤ X =
      ((Scheme.Modules.pullbackComp i t).inv.app M).app ⊤
        ((i ≫ t).pullbackSections M ⊤ s) := by
    have h := Scheme.Hom.pullbackSections_comp (f := i) (g := t) (M := M) (U := ⊤) (s := s)
    exact h.symm
  change ((Scheme.Modules.pullbackComp i q).hom.app A).app ⊤
      (i.pullbackSections ((Scheme.Modules.pullback q).obj A) ⊤ (sq.app ⊤ X)) =
    ((schemeModulePullbackSquare (i ≫ t) π (i ≫ q) j
      (by rw [Category.assoc, h, ← Category.assoc]) j.ker.sheaf).app ⊤)
      ((i ≫ t).pullbackSections M ⊤ s)
  rw [hnat, hcomp]
  change (((Scheme.Modules.pullbackComp i t).inv.app M ≫
      (Scheme.Modules.pullback i).map sq ≫
      (Scheme.Modules.pullbackComp i q).hom.app A).app ⊤)
    ((i ≫ t).pullbackSections M ⊤ s) =
    ((schemeModulePullbackSquare (i ≫ t) π (i ≫ q) j
      (by rw [Category.assoc, h, ← Category.assoc]) j.ker.sheaf).app ⊤)
      ((i ≫ t).pullbackSections M ⊤ s)
  rw [schemeModulePullbackSquare_pull_left t π q j h j.ker.sheaf i]

lemma schemeConormalRaw_pullback_restrict {U UF W T : Scheme.{u}}
    {j : UF ⟶ U} [IsClosedImmersion j]
    (π : W ⟶ U) (t : T ⟶ W) (q : T ⟶ UF) (h : t ≫ π = q ≫ j)
    (s : Γ((Scheme.Modules.pullback π).obj j.ker.sheaf, ⊤))
    (W' : W.Opens) (T' : T.Opens)
    (t' : T'.toScheme ⟶ W'.toScheme)
    (hteq : T'.ι ≫ t = t' ≫ W'.ι)
    (h' : t' ≫ (W'.ι ≫ π) = (T'.ι ≫ q) ≫ j) :
    ((Scheme.Modules.pullbackComp T'.ι q).hom.app
        ((Scheme.Modules.pullback j).obj j.ker.sheaf)).app ⊤
      (T'.ι.pullbackSections
        ((Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback j).obj j.ker.sheaf)) ⊤
        (schemeConormalRaw j π t q h s)) =
    schemeConormalRaw j (W'.ι ≫ π) t' (T'.ι ≫ q) h'
      (schemeConormalRestrict j π W' s) := by
  rw [schemeConormalRaw_left_pullback π t q h s T'.ι]
  simp only [hteq]
  exact (schemeConormalRaw_restrict π W' t' (T'.ι ≫ q) h' s).symm

lemma schemeModule_pullbackComp_pullbackSections_map {X Y Z : Scheme.{u}}
    (i : X ⟶ Y) (q : Y ⟶ Z) {B C : Z.Modules} (f : B ⟶ C)
    (x : Γ((Scheme.Modules.pullback q).obj B, ⊤)) :
    ((Scheme.Modules.pullbackComp i q).hom.app C).app ⊤
        (i.pullbackSections ((Scheme.Modules.pullback q).obj C) ⊤
          (((Scheme.Modules.pullback q).map f).app ⊤ x)) =
      ((Scheme.Modules.pullback (i ≫ q)).map f).app ⊤
        (((Scheme.Modules.pullbackComp i q).hom.app B).app ⊤
          (i.pullbackSections ((Scheme.Modules.pullback q).obj B) ⊤ x)) := by
  have hnatS := (Scheme.Hom.pullbackSections_naturality (g := i)
    (M := (Scheme.Modules.pullback q).obj B) (U := ⊤)
    ((Scheme.Modules.pullback q).map f) x).symm
  have hnatC := (Scheme.Modules.pullbackComp i q).hom.naturality f
  have hnatC' := congrArg (fun φ => φ.app ⊤
    (i.pullbackSections ((Scheme.Modules.pullback q).obj B) ⊤ x)) hnatC
  simp only [Scheme.Modules.Hom.comp_app] at hnatC'
  rw [hnatS]
  exact hnatC'

lemma schemeConormalSection_pullback_restrict {U UF W T : Scheme.{u}}
    {j : UF ⟶ U} [IsClosedImmersion j]
    (π : W ⟶ U) (t : T ⟶ W) (q : T ⟶ UF) (h : t ≫ π = q ≫ j)
    (s : Γ((Scheme.Modules.pullback π).obj j.ker.sheaf, ⊤))
    (W' : W.Opens) (T' : T.Opens)
    (t' : T'.toScheme ⟶ W'.toScheme)
    (hteq : T'.ι ≫ t = t' ≫ W'.ι)
    (h' : t' ≫ (W'.ι ≫ π) = (T'.ι ≫ q) ≫ j) :
    ((Scheme.Modules.pullbackComp T'.ι q).hom.app j.conormal.obj).app ⊤
        (T'.ι.pullbackSections ((Scheme.Modules.pullback q).obj j.conormal.obj) ⊤
          (@schemeConormalSection U UF W T j inferInstance π t q h s)) =
      ((Scheme.Modules.pullback (T'.ι ≫ q)).map j.conormalObjIsoPullbackKer.inv).app ⊤
        (schemeConormalRaw j (W'.ι ≫ π) t' (T'.ι ≫ q) h'
          (@schemeConormalRestrict U UF W j inferInstance π W' s)) := by
  have hL : schemeConormalSection j π t q h s =
      ((Scheme.Modules.pullback q).map j.conormalObjIsoPullbackKer.inv).app ⊤
        (schemeConormalRaw j π t q h s) := rfl
  rw [hL]
  rw [schemeModule_pullbackComp_pullbackSections_map
    T'.ι q j.conormalObjIsoPullbackKer.inv
    (schemeConormalRaw j π t q h s)]
  rw [schemeConormalRaw_pullback_restrict π t q h s W' T' t' hteq h']

lemma schemeConormalSection_pullback {U UF W T T' : Scheme.{u}}
    {j : UF ⟶ U} [IsClosedImmersion j]
    (π : W ⟶ U) (t : T ⟶ W) (q : T ⟶ UF) (h : t ≫ π = q ≫ j)
    (s : Γ((Scheme.Modules.pullback π).obj j.ker.sheaf, ⊤))
    (i : T' ⟶ T) :
    ((Scheme.Modules.pullbackComp i q).hom.app j.conormal.obj).app ⊤
        (i.pullbackSections ((Scheme.Modules.pullback q).obj j.conormal.obj) ⊤
          (schemeConormalSection j π t q h s)) =
      schemeConormalSection j π (i ≫ t) (i ≫ q)
        (by rw [Category.assoc, h, ← Category.assoc]) s := by
  let invC := j.conormalObjIsoPullbackKer.inv
  let raw := schemeConormalRaw j π t q h s
  have hL : schemeConormalSection j π t q h s =
      ((Scheme.Modules.pullback q).map invC).app ⊤ raw := rfl
  rw [hL]
  rw [schemeModule_pullbackComp_pullbackSections_map i q invC raw]
  rw [schemeConormalRaw_left_pullback π t q h s i]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- For a closed immersion, a section of an ideal sheaf pulls back to zero along the immersion
if and only if it does so along the canonical identification with the closed subscheme it cuts
out. -/
lemma pullbackSections_eq_zero_of_ker_subschemeι {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] (M : Y.Modules) (g : Γ(M, ⊤))
    (h : f.ker.subschemeι.pullbackSections M ⊤ g = 0) :
    f.pullbackSections M ⊤ g = 0 := by
  have hker : f.ker.subschemeι.ker = f.ker :=
    Scheme.IdealSheafData.ker_subschemeι (I := f.ker)
  have hle : f.ker.subschemeι.ker ≤ f.ker := hker.le
  let eHom : X ⟶ f.ker.subscheme := IsClosedImmersion.lift f.ker.subschemeι f hle
  haveI : IsIso eHom := IsClosedImmersion.isIso_lift f.ker.subschemeι f hker
  let e : X ≅ f.ker.subscheme := asIso eHom
  have he : e.hom ≫ f.ker.subschemeι = f :=
    IsClosedImmersion.lift_fac f.ker.subschemeι f hle
  let I := Scheme.Modules.pullbackComp e.hom f.ker.subschemeι
  have hcomp := Scheme.Hom.pullbackSections_comp (f := e.hom) (g := f.ker.subschemeι)
    (M := M) (U := ⊤) (s := g)
  rw [h] at hcomp
  rw [show (Scheme.Hom.pullbackSections e.hom
      ((Scheme.Modules.pullback f.ker.subschemeι).obj M)
      (f.ker.subschemeι ⁻¹ᵁ ⊤)) 0 = 0 from LinearMap.map_zero _] at hcomp
  have hcancel : ∀ (U : X.Opens)
      (x : Γ((Scheme.Modules.pullback (e.hom ≫ f.ker.subschemeι)).obj M, U)),
      ((I.hom.app M).app U) (((I.inv.app M).app U) x) = x := by
    intro U x
    have hIH : (I.inv.app M).app U ≫ (I.hom.app M).app U = 𝟙 _ := by
      simp
    have hx := congrArg (fun φ : Γ((Scheme.Modules.pullback (e.hom ≫ f.ker.subschemeι)).obj M, U) ⟶
        Γ((Scheme.Modules.pullback (e.hom ≫ f.ker.subschemeι)).obj M, U) =>
      (ConcreteCategory.hom (C := Ab.{u}) φ) x) hIH
    rw [ConcreteCategory.comp_apply] at hx
    simpa using hx
  let U0 : X.Opens := (e.hom ≫ f.ker.subschemeι) ⁻¹ᵁ ⊤
  have h' : ((I.hom.app M).app U0)
      (((I.inv.app M).app U0)
        ((Scheme.Hom.pullbackSections (e.hom ≫ f.ker.subschemeι) M ⊤) g)) = 0 := by
    rw [hcomp]
    exact map_zero _
  rw [hcancel U0] at h'
  rw [← he] at ⊢
  exact h'

set_option backward.isDefEq.respectTransparency false in
lemma schemeConormalSection_eq_zero_iff_of_eq {U UF W T : Scheme.{u}}
    {j : UF ⟶ U} [IsClosedImmersion j]
    (π : W ⟶ U) (t₁ t₂ : T ⟶ W) (q₁ q₂ : T ⟶ UF)
    (h₁ : t₁ ≫ π = q₁ ≫ j) (h₂ : t₂ ≫ π = q₂ ≫ j)
    (ht : t₁ = t₂) (hq : q₁ = q₂)
    (s : Γ((Scheme.Modules.pullback π).obj j.ker.sheaf, ⊤)) :
    (schemeConormalSection j π t₁ q₁ h₁ s = 0) ↔
      (schemeConormalSection j π t₂ q₂ h₂ s = 0) := by
  cases ht
  cases hq
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- If the image under `beta` of a section `s'` of `π'^* ker(j)` on `W'` is a finite sum of
products of images under `beta`, then the conormal section on any test scheme over `W'` built from
`s'` vanishes. -/
lemma schemeConormalSection_eq_zero_of_beta_eq_sum {U UF W T' : Scheme.{u}}
    {j : UF ⟶ U} [IsClosedImmersion j]
    {π : W ⟶ U} [Etale π] (W' : W.Opens)
    (t' : T' ⟶ W'.toScheme) (q' : T' ⟶ UF)
    (h' : t' ≫ (W'.ι ≫ π) = q' ≫ j)
    (s' : Γ((Scheme.Modules.pullback (W'.ι ≫ π)).obj j.ker.sheaf, ⊤))
    {n : ℕ}
    (a b : Fin n → Γ((Scheme.Modules.pullback (W'.ι ≫ π)).obj j.ker.sheaf, ⊤))
    (hsum : schemeConormalBeta j π W' s' =
      ∑ i, schemeConormalBeta j π W' (a i) * schemeConormalBeta j π W' (b i)) :
    schemeConormalSection j (W'.ι ≫ π) t' q' h' s' = 0 := by
  let π' := W'.ι ≫ π
  let P := pullback π' j
  let p1 : P ⟶ W'.toScheme := pullback.fst π' j
  let p2 : P ⟶ UF := pullback.snd π' j
  have comm : p1 ≫ π' = p2 ≫ j := pullback.condition
  haveI : Etale π' := inferInstance
  haveI : Flat π' := (Etale.iff_flat_and_formallyUnramified.mp inferInstance).1
  obtain ⟨Φ, hΦ, hraw⟩ := conormalSquareMap_app_raw comm s'
  have hβ : ∀ x : Γ((Scheme.Modules.pullback π').obj j.ker.sheaf, ⊤),
      Scheme.Modules.Hom.app p1.ker.sheafι (⊤ : W'.toScheme.Opens) (Φ.app ⊤ x) =
        schemeConormalBeta j π W' x := by
    intro x
    have h := congrArg (fun φ => Scheme.Modules.Hom.app φ (⊤ : W'.toScheme.Opens) x) hΦ
    change Scheme.Modules.Hom.app (Φ ≫ p1.ker.sheafι) (⊤ : W'.toScheme.Opens) x =
      schemeConormalBeta j π W' x
    rw [h]
    exact (schemeConormalBeta_apply j π W' x).symm
  have hmem_elem : ∀ x : Γ((Scheme.Modules.pullback π').obj j.ker.sheaf, ⊤),
      schemeConormalBeta j π W' x ∈ p1.ker.sections (⊤ : W'.toScheme.Opens) := by
    intro x
    rw [← hβ x]
    exact p1.ker.sheafι_app_mem (⊤ : W'.toScheme.Opens) (Φ.app ⊤ x)
  have hmem : schemeConormalBeta j π W' s' ∈
      (p1.ker * p1.ker).sections (⊤ : W'.toScheme.Opens) := by
    rw [hsum]
    apply Ideal.sum_mem
    intro i _
    exact Scheme.IdealSheafData.mul_mem_sections_mul
      (hmem_elem (a i)) (hmem_elem (b i))
  have hmemg : Scheme.Modules.Hom.app p1.ker.sheafι (⊤ : W'.toScheme.Opens) (Φ.app ⊤ s') ∈
      (p1.ker * p1.ker).sections (⊤ : W'.toScheme.Opens) := by
    rw [hβ s']
    exact hmem
  have hzero_sub : p1.ker.subschemeι.pullbackSections p1.ker.sheaf (⊤ : W'.toScheme.Opens)
      (Φ.app ⊤ s') = 0 :=
    (Scheme.IdealSheafData.pullbackSections_sheaf_eq_zero_iff
      (I := p1.ker) (J := p1.ker) (U := ⊤) (s := Φ.app ⊤ s')).mpr hmemg
  have hpull_zero : p1.pullbackSections p1.ker.sheaf (⊤ : W'.toScheme.Opens)
      (Φ.app ⊤ s') = 0 :=
    pullbackSections_eq_zero_of_ker_subschemeι p1 p1.ker.sheaf (Φ.app ⊤ s') hzero_sub
  have hmap : (HodgeAtoms.Stack.conormalSquareMap comm).app (⊤ : P.Opens)
      (schemeConormalSection j π' p1 p2 comm s') = 0 := by
    have h : (HodgeAtoms.Stack.conormalSquareMap comm).app (⊤ : P.Opens)
        (schemeConormalSection j π' p1 p2 comm s') =
        Scheme.Modules.Hom.app p1.conormalObjIsoPullbackKer.inv (⊤ : P.Opens)
          (p1.pullbackSections p1.ker.sheaf (⊤ : W'.toScheme.Opens) (Φ.app ⊤ s')) :=
      hraw
    rw [hpull_zero] at h
    exact h.trans (map_zero _)
  have hsecP : schemeConormalSection j π' p1 p2 comm s' = 0 := by
    have hIso : IsIso (HodgeAtoms.Stack.conormalSquareMap comm) :=
      HodgeAtoms.conormalSquareFlatIso (sq := CategoryTheory.IsPullback.of_hasPullback π' j)
    have hIsoApp : IsIso
        ((HodgeAtoms.Stack.conormalSquareMap comm).app (⊤ : P.Opens)) :=
      (Scheme.Modules.Hom.isIso_iff_isIso_app.mp hIso) ⊤
    have hinj := (ConcreteCategory.bijective_of_isIso
      ((HodgeAtoms.Stack.conormalSquareMap comm).app (⊤ : P.Opens))).1
    apply hinj
    rw [hmap]
    exact (map_zero _).symm
  let r' : T' ⟶ P := pullback.lift t' q' h'
  have hr1 : r' ≫ p1 = t' := pullback.lift_fst t' q' h'
  have hr2 : r' ≫ p2 = q' := pullback.lift_snd t' q' h'
  have hnat := schemeConormalSection_pullback (j := j) (π := π') (t := p1) (q := p2)
    (h := comm) (s := s') (i := r')
  have hL : ((Scheme.Modules.pullbackComp r' p2).hom.app j.conormal.obj).app (⊤ : T'.Opens)
      (r'.pullbackSections ((Scheme.Modules.pullback p2).obj j.conormal.obj) (⊤ : P.Opens)
        (schemeConormalSection j π' p1 p2 comm s')) = 0 := by
    rw [hsecP]
    rw [show (Scheme.Hom.pullbackSections r' ((Scheme.Modules.pullback p2).obj j.conormal.obj)
        (⊤ : P.Opens)) 0 = 0 from LinearMap.map_zero _]
    exact map_zero _
  have hR : schemeConormalSection j π' (r' ≫ p1) (r' ≫ p2)
      (by rw [Category.assoc, comm, ← Category.assoc]) s' = 0 := hnat.symm.trans hL
  have hiff := schemeConormalSection_eq_zero_iff_of_eq (j := j) (π := π')
    (t₁ := r' ≫ p1) (t₂ := t') (q₁ := r' ≫ p2) (q₂ := q')
    (by rw [Category.assoc, comm, ← Category.assoc]) h' hr1 hr2 s'
  simpa [π'] using hiff.mp hR

open scoped Pointwise in
lemma exists_sum_mul_of_mem_ideal_mul {R : Type*} [CommRing R] {I J : Ideal R} {x : R}
    (hx : x ∈ I * J) :
    ∃ (n : ℕ) (a b : Fin n → R), (∀ i, a i ∈ I) ∧ (∀ i, b i ∈ J) ∧
      x = ∑ i, a i * b i := by
  rw [Submodule.mul_def] at hx
  obtain ⟨n, f, g, hfg⟩ := (Submodule.mem_span_set' (R := R)).mp hx
  have hchoice : ∀ i : Fin n, ∃ (a : R) (_ : a ∈ I) (b : R) (_ : b ∈ J),
      a * b = (g i : R) := by
    intro i
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp (g i).property
    exact ⟨a, SetLike.mem_coe.mp ha, b, SetLike.mem_coe.mp hb, hab⟩
  choose a ha b hb hab using hchoice
  refine ⟨n, fun i => f i * a i, b, fun i => I.mul_mem_left (f i) (ha i), hb, ?_⟩
  rw [← hfg]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_eq_mul, ← hab i, mul_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Over affine `W'`, a `beta`-image in the square of the inverse-image ideal sheaf is a finite
sum of products of `beta`-images. -/
lemma schemeConormalBeta_exists_sum_of_mem_mul {U UF W : Scheme.{u}}
    {j : UF ⟶ U} [IsClosedImmersion j]
    {π : W ⟶ U} [Etale π] (W' : W.Opens) [IsAffine W'.toScheme]
    (s' : Γ((Scheme.Modules.pullback (W'.ι ≫ π)).obj j.ker.sheaf, ⊤))
    (hmem : schemeConormalBeta j π W' s' ∈
      (j.ker.comap (W'.ι ≫ π) * j.ker.comap (W'.ι ≫ π)).sections
        (⊤ : W'.toScheme.Opens)) :
    ∃ (n : ℕ) (a b : Fin n → Γ((Scheme.Modules.pullback (W'.ι ≫ π)).obj j.ker.sheaf, ⊤)),
      schemeConormalBeta j π W' s' =
        ∑ i, schemeConormalBeta j π W' (a i) * schemeConormalBeta j π W' (b i) := by
  let π' := W'.ι ≫ π
  let I : (W'.toScheme).IdealSheafData := j.ker.comap π'
  let top : (W'.toScheme).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  haveI : Etale π' := inferInstance
  haveI : Flat π' := (Etale.iff_flat_and_formallyUnramified.mp inferInstance).1
  have hmem' : schemeConormalBeta j π W' s' ∈ (I * I).ideal top := by
    have h := hmem
    rw [Scheme.IdealSheafData.sections_eq_ideal (I := I * I) top] at h
    exact h
  rw [Scheme.IdealSheafData.ideal_mul] at hmem'
  obtain ⟨n, c, d, hc, hd, hx⟩ := exists_sum_mul_of_mem_ideal_mul hmem'
  have hc_mem : ∀ i, c i ∈ (j.ker.comap (W'.ι ≫ π)).sections
      (⊤ : W'.toScheme.Opens) := by
    intro i
    have hsec : c i ∈ I.sections (⊤ : W'.toScheme.Opens) := by
      rw [Scheme.IdealSheafData.sections_eq_ideal (I := I) top]
      exact hc i
    simpa [I, π'] using hsec
  have hd_mem : ∀ i, d i ∈ (j.ker.comap (W'.ι ≫ π)).sections
      (⊤ : W'.toScheme.Opens) := by
    intro i
    have hsec : d i ∈ I.sections (⊤ : W'.toScheme.Opens) := by
      rw [Scheme.IdealSheafData.sections_eq_ideal (I := I) top]
      exact hd i
    simpa [I, π'] using hsec
  choose a ha using fun i =>
    (schemeConormalBeta_range j π W' (c i)).mpr (hc_mem i)
  choose b hb using fun i =>
    (schemeConormalBeta_range j π W' (d i)).mpr (hd_mem i)
  refine ⟨n, a, b, ?_⟩
  rw [hx]
  apply Finset.sum_congr rfl
  intro i _
  rw [← ha i, ← hb i]

/-- **P2.** For a section `s` of `π^* ker(j)` on `W`, the conormal section on `T` built from `s`
vanishes if and only if `T` is covered by opens `T'` on which, after shrinking `W` to an open `W'`
containing the image of `T'`, the image of `s` under `beta` is a finite sum of products of images of
sections of `π'^* ker(j)`. -/

lemma schemeConormalBeta_restrict {U UF W : Scheme.{u}} (j : UF ⟶ U) [IsClosedImmersion j]
    (π : W ⟶ U) (W' : W.Opens)
    (s : Γ((Scheme.Modules.pullback π).obj j.ker.sheaf, ⊤)) :
    schemeConormalBeta j π W' (schemeConormalRestrict j π W' s) =
      W'.ι.appTop
        (((Scheme.Modules.pullback π).map j.ker.sheafι ≫
            (Scheme.Modules.pullbackObjUnitIso π).hom).app ⊤ s) := by
  have hs' : schemeConormalRestrict j π W' s =
      ((Scheme.Modules.pullbackComp W'.ι π).hom.app j.ker.sheaf).app ⊤
        (W'.ι.pullbackSections ((Scheme.Modules.pullback π).obj j.ker.sheaf) ⊤ s) := by
    simp only [schemeConormalRestrict, Scheme.Hom.pullbackSectionsLE_top]
  have hm : (Scheme.Modules.pullbackComp W'.ι π).hom.app j.ker.sheaf ≫
      (Scheme.Modules.pullback (W'.ι ≫ π)).map j.ker.sheafι ≫
        (Scheme.Modules.pullbackObjUnitIso (W'.ι ≫ π)).hom =
    (Scheme.Modules.pullback W'.ι).map ((Scheme.Modules.pullback π).map j.ker.sheafι ≫
        (Scheme.Modules.pullbackObjUnitIso π).hom) ≫
      (Scheme.Modules.pullbackObjUnitIso W'.ι).hom := by
    have hn := (Scheme.Modules.pullbackComp W'.ι π).hom.naturality j.ker.sheafι
    rw [← Scheme.Modules.pullbackObjUnitIso_comp W'.ι π, Functor.map_comp, Category.assoc]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (fun m => m ≫ ((Scheme.Modules.pullbackComp W'.ι π).inv.app _ ≫
      (Scheme.Modules.pullback W'.ι).map (Scheme.Modules.pullbackObjUnitIso π).hom ≫
        (Scheme.Modules.pullbackObjUnitIso W'.ι).hom)) hn.symm).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg _ ?_)
    erw [Iso.hom_inv_id_app_assoc]
  simp only [schemeConormalBeta_apply, hs']
  refine (congr($(hm).app ⊤ (W'.ι.pullbackSections ((Scheme.Modules.pullback π).obj j.ker.sheaf) ⊤ s))).trans ?_
  refine (congrArg ((Scheme.Modules.pullbackObjUnitIso W'.ι).hom.app ⊤)
    (Scheme.Hom.pullbackSections_naturality W'.ι _ ⊤
      ((Scheme.Modules.pullback π).map j.ker.sheafι ≫
        (Scheme.Modules.pullbackObjUnitIso π).hom) s)).trans ?_
  have h := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε W'.ι ⊤
    (((Scheme.Modules.pullback π).map j.ker.sheafι ≫
      (Scheme.Modules.pullbackObjUnitIso π).hom).app ⊤ s)
  simp only [Scheme.Modules.sectionsFunctor_ε] at h
  exact h

/-- A `beta`-image lying in the square of the inverse-image ideal sheaf is a finite sum of
products of `beta`-images. -/
lemma schemeConormalBeta_exists_sum_of_mem_sq {U UF W : Scheme.{u}} {j : UF ⟶ U}
    [IsClosedImmersion j] {π : W ⟶ U} [Etale π] (W' : W.Opens)
    (s' : Γ((Scheme.Modules.pullback (W'.ι ≫ π)).obj j.ker.sheaf, ⊤))
    (hmem : schemeConormalBeta j π W' s' ∈
      ((j.ker.comap (W'.ι ≫ π)).sections ⊤) ^ 2) :
    ∃ (n : ℕ) (a b : Fin n → Γ((Scheme.Modules.pullback (W'.ι ≫ π)).obj j.ker.sheaf, ⊤)),
      schemeConormalBeta j π W' s' =
        ∑ i, schemeConormalBeta j π W' (a i) * schemeConormalBeta j π W' (b i) := by
  haveI : Etale (W'.ι ≫ π) := inferInstance
  haveI : Flat (W'.ι ≫ π) :=
    (Etale.iff_flat_and_formallyUnramified.mp inferInstance).1
  rw [pow_two] at hmem
  obtain ⟨n, c, d, hc, hd, hx⟩ := exists_sum_mul_of_mem_ideal_mul hmem
  choose a ha using fun i => (schemeConormalBeta_range j π W' (c i)).mpr (hc i)
  choose b hb using fun i => (schemeConormalBeta_range j π W' (d i)).mpr (hd i)
  refine ⟨n, a, b, ?_⟩
  rw [hx]
  apply Finset.sum_congr rfl
  intro i _
  rw [← ha i, ← hb i]

/-- **P2.** For a section `s` of `π^* ker(j)` on `W`, the conormal section on `T` built from `s`
vanishes if and only if `T` is covered by opens `T'` on which, after shrinking `W` to an open `W'`
containing the image of `T'`, the image of `s` under `beta` is a finite sum of products of images
of sections of `π'^* ker(j)`. -/
theorem schemeConormalSection_eq_zero_iff {U UF W T : Scheme.{u}}
    {j : UF ⟶ U} [IsClosedImmersion j]
    {π : W ⟶ U} [Etale π]
    {t : T ⟶ W} {q : T ⟶ UF} [Etale q]
    (h : t ≫ π = q ≫ j)
    (s : Γ((Scheme.Modules.pullback π).obj j.ker.sheaf, ⊤)) :
    schemeConormalSection j π t q h s = 0 ↔
      ∀ x : T, ∃ (T' : T.Opens), x ∈ T' ∧
        ∃ (W' : W.Opens), (∀ y : T'.toScheme, t (T'.ι y) ∈ W') ∧
          ∃ (n : ℕ)
            (a b : Fin n → Γ((Scheme.Modules.pullback (W'.ι ≫ π)).obj j.ker.sheaf, ⊤)),
            schemeConormalBeta j π W' (schemeConormalRestrict j π W' s) =
              ∑ i, schemeConormalBeta j π W' (a i) * schemeConormalBeta j π W' (b i) := by
  refine ⟨fun h0 x => ?_, fun hcover => ?_⟩
  · obtain ⟨W', -, hxW', hmem⟩ :=
      exists_isAffineOpen_conormalFunction_mem_sq j π t q h s h0 x
    refine ⟨t ⁻¹ᵁ W', hxW', W', ?_, ?_⟩
    · intro y
      exact y.2
    have hrestr : schemeConormalBeta j π W' (schemeConormalRestrict j π W' s) ∈
        ((j.ker.comap (W'.ι ≫ π)).sections ⊤) ^ 2 := by
      rw [schemeConormalBeta_restrict j π W' s]
      exact hmem
    exact schemeConormalBeta_exists_sum_of_mem_sq W' _ hrestr
  · let M := (Scheme.Modules.pullback q).obj j.conormal.obj
    have hpre : ∀ x : T, ∃ T' : T.Opens, ∃ _ : x ∈ T',
        M.presheaf.map (homOfLE (le_top : T' ≤ (⊤ : T.Opens))).op
          (schemeConormalSection j π t q h s) = 0 := by
      intro x
      obtain ⟨T', hxT', W', hW'img, n, a, b, hsum⟩ := hcover x
      have hbopends : T' ≤ t ⁻¹ᵁ W' := by
        intro z hz
        have hy := hW'img ⟨z, hz⟩
        exact hy
      let t'' := t.resLE W' T' hbopends
      have hteq : T'.ι ≫ t = t'' ≫ W'.ι :=
        (Scheme.Hom.resLE_comp_ι (f := t) (U := W') (V := T') hbopends).symm
      have h' : t'' ≫ (W'.ι ≫ π) = (T'.ι ≫ q) ≫ j := by
        rw [← Category.assoc, ← hteq, Category.assoc, h, ← Category.assoc]
      have hzero' : schemeConormalSection j (W'.ι ≫ π) t'' (T'.ι ≫ q) h'
          (schemeConormalRestrict j π W' s) = 0 :=
        schemeConormalSection_eq_zero_of_beta_eq_sum (j := j) (π := π) W' t'' (T'.ι ≫ q) h'
          (schemeConormalRestrict j π W' s) a b hsum
      have hloc : ((Scheme.Modules.pullbackComp T'.ι q).hom.app j.conormal.obj).app
            (⊤ : T'.toScheme.Opens)
            (T'.ι.pullbackSections M ⊤ (schemeConormalSection j π t q h s)) = 0 := by
        rw [schemeConormalSection_pullback_restrict π t q h s W' T' t'' hteq h']
        exact hzero'
      haveI hIsoApp : IsIso (((Scheme.Modules.pullbackComp T'.ι q).hom.app
          j.conormal.obj).app (⊤ : T'.toScheme.Opens)) :=
        (Scheme.Modules.Hom.isIso_iff_isIso_app.mp
          ((Scheme.Modules.pullbackComp T'.ι q).app j.conormal.obj).isIso_hom) ⊤
      have hpull0 : T'.ι.pullbackSections M ⊤ (schemeConormalSection j π t q h s) = 0 := by
        have hinj := (ConcreteCategory.bijective_of_isIso
          (((Scheme.Modules.pullbackComp T'.ι q).hom.app j.conormal.obj).app
            (⊤ : T'.toScheme.Opens))).1
        apply hinj
        rw [hloc]
        exact (map_zero _).symm
      have hrest := (Scheme.Hom.pullbackSections_restrict (g := T'.ι) (M := M)
        (i := homOfLE (le_top : T' ≤ (⊤ : T.Opens))) (s := schemeConormalSection j π t q h s))
      rw [hpull0] at hrest
      simp only [map_zero] at hrest
      have hbij := Scheme.Hom.bijective_pullbackSections_of_le_opensRange (g := T'.ι) (M := M)
        (U := T') (by rw [Scheme.Opens.opensRange_ι])
      have hpre' : M.presheaf.map (homOfLE (le_top : T' ≤ (⊤ : T.Opens))).op
          (schemeConormalSection j π t q h s) = 0 := by
        apply hbij.1
        rw [← hrest]
        exact (LinearMap.map_zero _).symm
      exact ⟨T', hxT', hpre'⟩
    have hgerm : ∀ x : T, ∀ hx : x ∈ (⊤ : T.Opens),
        TopCat.Presheaf.germ (C := Ab.{u}) M.presheaf ⊤ x hx
          (schemeConormalSection j π t q h s) = 0 := by
      intro x hx
      obtain ⟨T', hxT', hpre'x⟩ := hpre x
      have hle : T' ≤ (⊤ : T.Opens) := le_top
      have hres := TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE hle) x hxT'
        (schemeConormalSection j π t q h s)
      rw [hpre'x, map_zero] at hres
      exact hres.symm
    have hsmap : M.presheaf.map (homOfLE (le_rfl : (⊤ : T.Opens) ≤ ⊤)).op
        (schemeConormalSection j π t q h s) = 0 := by
      rw [Stacks.AlgebraicGeometry.section_map_eq_zero_iff_germs M ⊤ ⊤ le_rfl
        (schemeConormalSection j π t q h s)]
      exact hgerm
    simpa using hsmap

end HodgeAtoms

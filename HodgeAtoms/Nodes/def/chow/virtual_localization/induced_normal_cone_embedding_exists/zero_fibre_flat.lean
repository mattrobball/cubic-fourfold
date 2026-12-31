module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Basic
import HodgeAtoms.Nodes.«def».chow.deformation_space.comparison_symbol
import HodgeAtoms.Nodes.«def».chow.deformation_space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.chart_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_degree_one_injective.associated_graded_degree_one_ext

/-!
# The zero fibre of a deformation space under flat base change

The comparison of the deformation spaces of a closed immersion and of its base change along a flat map
restricts on the zero fibres to the comparison of the normal cones.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Two morphisms to the spectrum of an associated graded ring are equal if they agree over the base ring
and on the classes of degree one. -/
private theorem spec_associatedGraded_hom_ext {R : CommRingCat.{u}} (I : Ideal R) {Q : Scheme.{u}}
    (χ₁ χ₂ : Q ⟶ Spec (CommRingCat.of I.AssociatedGraded))
    (h : χ₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap R I.AssociatedGraded)) =
      χ₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap R I.AssociatedGraded)))
    (h1 : ∀ x : ↥(I ^ 1), χ₁.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk I 1 x)) =
      χ₂.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk I 1 x))) : χ₁ = χ₂ := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of I.AssociatedGraded)).inv]
  apply CommRingCat.hom_ext
  refine associatedGradedDegreeOneExt I (fun x => ?_) h1
  have h2 := congrArg (fun f => (Scheme.ΓSpecIso R).inv ≫ f.appTop) h
  simp only [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality] at h2
  simp only [Category.assoc] at h2
  have h3 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h2) x.1
  have hx : Ideal.AssociatedGraded.mk I 0 x = algebraMap R I.AssociatedGraded x.1 :=
    Ideal.AssociatedGraded.mk_zero x
  rw [hx]
  exact h3

/-- A morphism to a relative spectrum over `X` which lies over an affine open `W` factors through the
chart of `W`. -/
private theorem exists_chart_factor {X : Scheme.{u}} {F : X.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u}}
    {α : (Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ X.presheaf ⟶ F}
    (H : NatTrans.Coequifibered α) (W : X.AffineZariskiSite) {Q : Scheme.{u}}
    (c : Q ⟶ (Scheme.AffineZariskiSite.relativeGluingData H).glued) (b : Q ⟶ W.1.toScheme)
    (h : c ≫ (Scheme.AffineZariskiSite.relativeGluingData H).toBase = b ≫ W.1.ι) :
    ∃ χ : Q ⟶ Spec (F.obj (op W)),
      c = χ ≫ (Scheme.AffineZariskiSite.relativeGluingData H).cover.f W ∧
      χ ≫ Spec.map (α.app (op W)) = b ≫ W.2.isoSpec.hom := by
  have hp := Scheme.AffineZariskiSite.isPullback_relativeGluingData_cover H W
  refine ⟨hp.lift b c h.symm, (hp.lift_snd _ _ _).symm, ?_⟩
  refine (cancel_mono W.2.isoSpec.inv).1
    ((Category.assoc _ _ _).trans ((hp.lift_fst _ _ _).trans ?_))
  exact ((Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (Iso.hom_inv_id _)).trans
    (Category.comp_id _))).symm

/-- The comparison of the normal cone with the glued associated graded scheme lies over the ambient scheme
and is a monomorphism. -/
private theorem normalConeAmbientComparison_mono_and_over {U T : Scheme.{u}} (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i] :
    Mono (HodgeAtoms.normalConeAmbientComparison i) ∧
      HodgeAtoms.normalConeAmbientComparison i ≫ (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).toBase = i.normalConeToBase ≫ i := by
  let G := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
  let e := (Over.forget U).mapIso (HodgeAtoms.normalConeAmbientGluingIso i)
  have he : HodgeAtoms.normalConeAmbientComparison i = e.hom ≫ pullback.fst G.toBase i :=
    (HodgeAtoms.normalConeAmbientGluingIso_spec i).symm
  have hw : e.hom ≫ pullback.snd G.toBase i = i.normalConeToBase :=
    Over.w (HodgeAtoms.normalConeAmbientGluingIso i).hom
  constructor
  · rw [he]
    infer_instance
  · rw [he, Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ i) hw

/-- On a Cartesian square of closed immersions, pullback of functions maps the ideal of `i` to the ideal
of `i'`. -/
private theorem appLE_mem_ker {U U' T T' : Scheme.{u}} {i : U ⟶ T} {i' : U' ⟶ T'} {g : U' ⟶ U}
    {r : T' ⟶ T} [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i']
    (w : i' ≫ r = g ≫ i) (W : T.affineOpens) (V : T'.affineOpens) (hVW : V.1 ≤ r ⁻¹ᵁ W.1)
    (x : Γ(T, W.1)) (hx : x ∈ i.ker.ideal W) : r.appLE W.1 V.1 hVW x ∈ i'.ker.ideal V := by
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at hx ⊢
  have h₀ : i' ⁻¹ᵁ V.1 ≤ (g ≫ i) ⁻¹ᵁ W.1 := by
    rw [← w]
    exact i'.preimage_mono hVW
  have hg : i' ⁻¹ᵁ V.1 ≤ g ⁻¹ᵁ (i ⁻¹ᵁ W.1) := h₀
  have h₁ : r.appLE W.1 V.1 hVW ≫ i'.app V.1 = i.app W.1 ≫ g.appLE (i ⁻¹ᵁ W.1) (i' ⁻¹ᵁ V.1) hg := by
    have e₁ : r.appLE W.1 V.1 hVW ≫ i'.app V.1 =
        (i' ≫ r).appLE W.1 (i' ⁻¹ᵁ V.1) (i'.preimage_mono hVW) := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    have e₂ : i.app W.1 ≫ g.appLE (i ⁻¹ᵁ W.1) (i' ⁻¹ᵁ V.1) hg =
        (g ≫ i).appLE W.1 (i' ⁻¹ᵁ V.1) h₀ := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    have e₃ : ∀ (k k' : U' ⟶ T) (_ : k = k') (h : i' ⁻¹ᵁ V.1 ≤ k ⁻¹ᵁ W.1)
        (h' : i' ⁻¹ᵁ V.1 ≤ k' ⁻¹ᵁ W.1), k.appLE W.1 (i' ⁻¹ᵁ V.1) h =
          k'.appLE W.1 (i' ⁻¹ᵁ V.1) h' := by
      intro k k' hk h h'
      subst hk
      rfl
    exact e₁.trans ((e₃ _ _ w _ _).trans e₂.symm)
  have h₂ := congrArg (fun k => k.hom x) h₁
  exact h₂.trans ((congrArg (g.appLE (i ⁻¹ᵁ W.1) (i' ⁻¹ᵁ V.1) hg).hom hx).trans (map_zero _))

/-- The zero sections of the affine lines are compatible with maps of the bases. -/
private theorem zeroSection_map {T T' : Scheme.{u}} (r : T' ⟶ T) :
    (AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 T') fun _ => 0) ≫ AffineSpace.map PUnit.{u + 1} r =
      r ≫ AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 T) fun _ => 0 := by
  refine AffineSpace.hom_ext ?_ fun k => ?_
  · rw [Category.assoc, Category.assoc, AffineSpace.map_over, AffineSpace.homOfVector_over,
      AffineSpace.homOfVector_over_assoc, Category.id_comp, Category.comp_id]
  · rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply, AffineSpace.map_appTop_coord, AffineSpace.homOfVector_appTop_coord,
      AffineSpace.homOfVector_appTop_coord, map_zero]

/-- The comparison of the normal cones restricts the comparison of the deformation spaces. -/
theorem canonicalSpecialFibre_flat_comparison {U U' T T' : Scheme.{u}}
    {i : U ⟶ T} {i' : U' ⟶ T'} {g : U' ⟶ U} {r : T' ⟶ T}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i']
    (sq : IsPullback i' g r i)
    (p : (Over.map g).obj (Over.mk i'.normalConeToBase) ⟶ Over.mk i.normalConeToBase)
    (hp : ∀ (S : Over U') (c : S ⟶ Over.mk i'.normalConeToBase),
      relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal ((Over.map g).obj S)
          (((Over.map g).map c ≫ p) ≫
            (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) =
        (Scheme.Modules.pullbackComp S.hom g).inv.app i.conormal.obj ≫
          (Scheme.Modules.pullback S.hom).map (conormalCartesianMap sq) ≫
            relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal S
              (c ≫ (MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver))
    (m : (Scheme.IdealSheafData.deformationSpace i'.ker).left ⟶
      (Scheme.IdealSheafData.deformationSpace i.ker).left)
    (hm : m ≫ (Scheme.IdealSheafData.deformationSpace i.ker).hom =
      (Scheme.IdealSheafData.deformationSpace i'.ker).hom ≫ AffineSpace.map PUnit.{u + 1} r)
    (s : (Over.mk i.normalConeToBase).left ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left)
    (hs : IsCanonicalDeformationSpecialFibre i s)
    (hsp : IsPullback s (i.normalConeToBase ≫ i) (Scheme.IdealSheafData.deformationSpace i.ker).hom
      (AffineSpace.homOfVector (𝟙 T) fun _ => 0))
    (s' : (Over.mk i'.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace i'.ker).left)
    (hs' : IsCanonicalDeformationSpecialFibre i' s') :
    p.left ≫ s = s' ≫ m := by
  obtain ⟨hsb, hsc⟩ := (isCanonicalDeformationSpecialFibre_iff i s).1 hs
  obtain ⟨hsb', hsc'⟩ := (isCanonicalDeformationSpecialFibre_iff i' s').1 hs'
  obtain ⟨hκ, hκb⟩ := normalConeAmbientComparison_mono_and_over i
  obtain ⟨-, hκb'⟩ := normalConeAmbientComparison_mono_and_over i'
  let κ := HodgeAtoms.normalConeAmbientComparison i
  let κ' := HodgeAtoms.normalConeAmbientComparison i'
  let π := i.normalConeToBase
  let π' := i'.normalConeToBase
  let D := Scheme.IdealSheafData.deformationSpace i.ker
  let D' := Scheme.IdealSheafData.deformationSpace i'.ker
  have hw : (s' ≫ m) ≫ D.hom = (π' ≫ g ≫ i) ≫ AffineSpace.homOfVector (𝟙 T) fun _ => 0 := by
    have h₁ : (s' ≫ m) ≫ D.hom = (s' ≫ D'.hom) ≫ AffineSpace.map PUnit.{u + 1} r :=
      (Category.assoc _ _ _).trans ((congrArg (s' ≫ ·) hm).trans (Category.assoc _ _ _).symm)
    have h₂ : (s' ≫ D'.hom) ≫ AffineSpace.map PUnit.{u + 1} r =
        (π' ≫ i' ≫ AffineSpace.homOfVector (𝟙 T') fun _ => 0) ≫ AffineSpace.map PUnit.{u + 1} r :=
      congrArg (· ≫ AffineSpace.map PUnit.{u + 1} r) hsb'
    refine h₁.trans (h₂.trans ?_)
    rw [Category.assoc, Category.assoc, zeroSection_map, ← Category.assoc i', sq.w, Category.assoc,
      Category.assoc, Category.assoc]
  let p' : (Over.mk i'.normalConeToBase).left ⟶ (Over.mk i.normalConeToBase).left := hsp.lift _ _ hw
  have h₁ : p' ≫ s = s' ≫ m := hsp.lift_fst _ _ hw
  have h₂ : p' ≫ π ≫ i = π' ≫ g ≫ i := hsp.lift_snd _ _ hw
  have h₂' : p.left ≫ π ≫ i = π' ≫ g ≫ i := by
    have h : p.left ≫ π = π' ≫ g := Over.w p
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i) h).trans (Category.assoc _ _ _))
  suffices hpp : p.left = p' from (congrArg (· ≫ s) hpp).trans h₁
  let b' : (Over.mk i'.normalConeToBase).left ⟶ T' := π' ≫ i'
  have hb : b' ≫ r = π' ≫ g ≫ i :=
    (Category.assoc _ _ _).trans (congrArg (π' ≫ ·) sq.w)
  let ι := { V : T'.affineOpens // ∃ W : T.affineOpens, V.1 ≤ r ⁻¹ᵁ W.1 }
  have hcov : TopologicalSpace.IsOpenCover (fun V : ι => b' ⁻¹ᵁ V.1.1) := by
    refine TopologicalSpace.IsOpenCover.mk (eq_top_iff.2 fun y _ => ?_)
    obtain ⟨W, hW, hyW, -⟩ := exists_isAffineOpen_mem_and_subset (x := r (b' y)) (U := ⊤) trivial
    obtain ⟨V, hV, hyV, hVW⟩ := exists_isAffineOpen_mem_and_subset (x := b' y) (U := r ⁻¹ᵁ W) hyW
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨⟨V, hV⟩, ⟨W, hW⟩, hVW⟩, hyV⟩
  refine Scheme.Cover.hom_ext (Scheme.openCoverOfIsOpenCover _ _ hcov) _ _ fun V => ?_
  obtain ⟨V, W, hVW⟩ := V
  let N := b' ⁻¹ᵁ V.1
  change N.ι ≫ p.left = N.ι ≫ p'
  let j := N.ι
  let W₀ : T.AffineZariskiSite := ⟨W.1, W.2⟩
  let V₀ : T'.AffineZariskiSite := ⟨V.1, V.2⟩
  let bV : N.toScheme ⟶ V.1.toScheme := b' ∣_ V.1
  have hbV : bV ≫ V.1.ι = j ≫ b' := morphismRestrict_ι b' V.1
  let bW : N.toScheme ⟶ W.1.toScheme := bV ≫ r.resLE W.1 V.1 hVW
  have hbW : bW ≫ W.1.ι = j ≫ π' ≫ g ≫ i := by
    have h : r.resLE W.1 V.1 hVW ≫ W.1.ι = V.1.ι ≫ r := Scheme.Hom.resLE_comp_ι r hVW
    exact (Category.assoc _ _ _).trans ((congrArg (bV ≫ ·) h).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) hbV).trans
        ((Category.assoc _ _ _).trans (congrArg (j ≫ ·) hb)))))
  let HG := gradedStructureMap_coequifibered i.ker
  let HG' := gradedStructureMap_coequifibered i'.ker
  let HE := Scheme.IdealSheafData.extReesStructureMap_coequifibered i.ker
  let HE' := Scheme.IdealSheafData.extReesStructureMap_coequifibered i'.ker
  have hκp : ∀ q : (Over.mk i'.normalConeToBase).left ⟶ (Over.mk i.normalConeToBase).left,
      q ≫ π ≫ i = π' ≫ g ≫ i →
      ((j ≫ q) ≫ κ) ≫ (Scheme.AffineZariskiSite.relativeGluingData HG).toBase = bW ≫ W₀.1.ι := by
    intro q hq
    refine (Category.assoc _ _ _).trans ((congrArg ((j ≫ q) ≫ ·) hκb).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hq).trans hbW.symm)
  obtain ⟨χ₁, hχ₁, hχ₁b⟩ := exists_chart_factor HG W₀ ((j ≫ p') ≫ κ) bW (hκp p' h₂)
  obtain ⟨χ₂, hχ₂, hχ₂b⟩ := exists_chart_factor HG W₀ ((j ≫ p.left) ≫ κ) bW (hκp p.left h₂')
  obtain ⟨χ', hχ', -⟩ := exists_chart_factor HG' V₀ (j ≫ κ') bV
    ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hκb').trans hbV.symm))
  have hDb : D.hom ≫ (𝔸(PUnit.{u + 1}; T) ↘ T) =
      (Scheme.AffineZariskiSite.relativeGluingData HE).toBase :=
    Scheme.IdealSheafData.deformationSpace_base i.ker
  have hDb' : D'.hom ≫ (𝔸(PUnit.{u + 1}; T') ↘ T') =
      (Scheme.AffineZariskiSite.relativeGluingData HE').toBase :=
    Scheme.IdealSheafData.deformationSpace_base i'.ker
  have hsT : s ≫ (Scheme.AffineZariskiSite.relativeGluingData HE).toBase = π ≫ i := by
    rw [← hDb, ← Category.assoc]
    refine (congrArg (· ≫ (𝔸(PUnit.{u + 1}; T) ↘ T)) hsb).trans ?_
    rw [Category.assoc, Category.assoc, AffineSpace.homOfVector_over, Category.comp_id]
    rfl
  have hsT' : s' ≫ (Scheme.AffineZariskiSite.relativeGluingData HE').toBase = b' := by
    rw [← hDb', ← Category.assoc]
    refine (congrArg (· ≫ (𝔸(PUnit.{u + 1}; T') ↘ T')) hsb').trans ?_
    rw [Category.assoc, Category.assoc, AffineSpace.homOfVector_over, Category.comp_id]
    rfl
  obtain ⟨ξ, hξ, -⟩ := exists_chart_factor HE W₀ ((j ≫ p') ≫ s) bW
    ((Category.assoc _ _ _).trans ((congrArg ((j ≫ p') ≫ ·) hsT).trans
      ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) h₂).trans hbW.symm))))
  obtain ⟨ξ', hξ', -⟩ := exists_chart_factor HE' V₀ (j ≫ s') bV
    ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) hsT').trans hbV.symm))
  have hχ : χ₂ = χ₁ := by
    refine spec_associatedGraded_hom_ext (R := Γ(T, W.1)) (i.ker.ideal W) χ₂ χ₁
      (hχ₂b.trans hχ₁b.symm) fun x => ?_
    let x' : ↥(i'.ker.ideal V ^ 1) := ⟨r.appLE W.1 V.1 hVW x.1, by
      have hx : x.1 ∈ i.ker.ideal W := by simpa only [pow_one] using x.2
      simpa only [pow_one] using appLE_mem_ker sq.w W V hVW x.1 hx⟩
    let S : Over U' := Over.mk (j ≫ π')
    let c : S ⟶ Over.mk i'.normalConeToBase := Over.homMk j rfl
    have e₁ : χ₂.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x)) =
        χ'.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x')) :=
      degreeOne_class_base_change sq S c ((Over.map g).map c ≫ p) (hp S c) W V hVW
        (fun y _ => y.2) χ₂ hχ₂ χ' hχ' x x' rfl
    have e₂ := hsc W₀ N.toScheme (j ≫ p') χ₁ ξ hχ₁ hξ x
    have e₃ := hsc' V₀ N.toScheme j χ' ξ' hχ' hξ' x'
    have hξm : (j ≫ s') ≫ m = ξ ≫ (Scheme.AffineZariskiSite.relativeGluingData HE).cover.f W₀ :=
      (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) h₁.symm).trans
        ((Category.assoc _ _ _).symm.trans hξ))
    exact e₁.trans (e₃.symm.trans ((Scheme.IdealSheafData.appTop_single_of_comparison r i.ker i'.ker
      m hm W₀ V₀ hVW (j ≫ s') ξ ξ' hξm hξ' x x' rfl _ rfl _ rfl).symm.trans e₂))
  refine (cancel_mono κ).1 (hχ₂.trans ?_)
  exact (congrArg (· ≫ (Scheme.AffineZariskiSite.relativeGluingData HG).cover.f W₀) hχ).trans hχ₁.symm

end HodgeAtoms.Stack

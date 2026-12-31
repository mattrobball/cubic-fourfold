module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.deformed_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.graded_iso
import HodgeAtoms.Nodes.Concepts.torsor_total_space_classifying_square
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.iso_test
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import Mathlib.AlgebraicGeometry.Morphisms.Flat
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

set_option backward.isDefEq.respectTransparency false in
/-- In prescribed affine coordinates, the deformation and its marked special fibre are
represented by the extended Rees and graded spectra, preserving every marked cone square. -/
theorem coneSpecialization_reesChart {B₀ : CommRingCat.{0}} {W V : StackOver (Spec B₀)}
    {w : StackOver.Hom W V} (D : StackDeformationSpace w)
    {U : Scheme.{0}} {R : Type} [CommRing R] (i : U ⟶ Spec (.of R))
    [AlgebraicGeometry.IsClosedImmersion i] (b : Spec (.of R) ⟶ Spec B₀)
    (t : StackInGroupoids.Hom (schemeStack (Spec (.of R))) V.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) (J : Ideal R) :
    let T := Spec (.of R)
    let Δ := Scheme.IdealSheafData.deformationSpace i.ker
    let C := (Over.mk i.normalConeToBase).left
    let I := i.ker.ideal ⟨⊤, isAffineOpen_top T⟩
    let G := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
    let O : T.AffineZariskiSite := ⟨⊤, isAffineOpen_top T⟩
    ∀ (s : C ⟶ Δ.left) (_ : IsCanonicalDeformationSpecialFibre i s)
      (a : StackInGroupoids.Hom (schemeStack Δ.left) D.total.X)
      (c : StackInGroupoids.Hom (schemeStack C) D.zero.toStack)
      (_ : IsTwoCartesian a (schemeStackMap (Δ.hom ≫ (𝔸(PUnit.{1}; T) ↘ T))) D.projection.left t)
      (_ : a.vcomp D.parameter = schemeStackMap (Δ.hom ≫ AffineSpace.map PUnit.{1} b))
      (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (c.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap s).vcomp a)))
      (ej : I.map (Scheme.ΓSpecIso (.of R)).hom.hom = J),
      let H := extendedReesAlgebra J
      let π := Spec.map (CommRingCat.ofHom (algebraMap R H))
      let σ := Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol J).toRingHom)
      ∃ (u : StackInGroupoids.Hom (schemeStack (Spec (.of H))) D.total.X)
        (_ : IsRepresentableWith (HoldsViaSome @Smooth) u)
        (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (u.vcomp D.projection.left) ((schemeStackMap π).vcomp t)))
        (p : Spec (.of H) ⟶ 𝔸(PUnit.{1}; (Spec B₀)))
        (_ : u.vcomp D.parameter = schemeStackMap p)
        (_ : p.appTop (AffineSpace.coord (Spec B₀) PUnit.unit) =
          (Scheme.ΓSpecIso (.of H)).inv (extendedReesAlgebra.param J))
        (l : Spec (.of J.AssociatedGraded) ≅ C)
        (_ : l.hom ≫ normalConeAmbientComparison i =
          Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map (Scheme.ΓSpecIso (.of R)).hom.hom
            (Ideal.map_le_iff_le_comap.mp ej.le))) ≫ G.cover.f O)
        (g : StackInGroupoids.Hom (schemeStack (Spec (.of J.AssociatedGraded))) D.zero.toStack)
        (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (g.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap σ).vcomp u))),
        ∀ {N : StackInGroupoids.{0}} {Y : Scheme.{0}}
          (embed : StackInGroupoids.Hom D.zero.toStack N)
          (v : StackInGroupoids.Hom (schemeStack Y) N) (h : C ⟶ Y),
          IsTwoCartesian c (schemeStackMap h) embed v →
          IsTwoCartesian g (schemeStackMap (l.hom ≫ h)) embed v := by
  intro T Δ C I G O s hs a c sq hp hc ej H π σ
  let e := Scheme.ΓSpecIso (.of R)
  let f := e.hom.hom
  have sm : Smooth (Spec.map (CommRingCat.ofHom f)) := inferInstanceAs (Smooth (Spec.map e.hom))
  have fl : f.Flat := Flat.SpecMap_iff.mp (inferInstanceAs (Flat (Spec.map e.hom)))
  have hg : I ≤ J.comap f := Ideal.map_le_iff_le_comap.mp ej.le
  obtain ⟨pb, pt⟩ := regularSpecialization_reesCartesian I J f fl ej
  obtain ⟨q, l, hq, hπ, hpar, hσ, hl⟩ := regularSpecialization_reesLift i b s hs f sm J ej hg pb pt
  have hr : Spec.map (CommRingCat.ofHom f) ≫ T.isoSpec.inv = 𝟙 T := by
    change Spec.map (Scheme.ΓSpecIso (.of R)).hom ≫ T.isoSpec.inv = _
    rw [SpecMap_ΓSpecIso_hom]
    exact T.isoSpec.hom_inv_id
  rw [hr] at hπ
  obtain ⟨hu, iso, he, hm⟩ := regularSpecialization_stackRees D t ht a c _ _ s sq hp hc q (𝟙 T) π l σ hπ hσ
  have hli : IsIso l := by
    obtain ⟨m, hm', -⟩ := normalConeAmbientComparison_spec i
    let E := (Over.forget U).mapIso (eqToIso (normalConeOverEqAmbientRelSpec i))
    have hi : IsIso (normalConeAmbientComparison i) := by
      rw [show normalConeAmbientComparison i = E.hom ≫ m.inv from (Iso.eq_comp_inv m).mpr hm']
      infer_instance
    obtain ⟨k, hk, -⟩ := regularSpecialization_gradedTop i s hs
    let α := RingEquiv.ofBijective _ (coneSpecialization_gradedIso e I J ej hg)
    have el : l = Spec.map α.toCommRingCatIso.hom ≫ k.hom := by
      apply (cancel_mono (normalConeAmbientComparison i)).mp
      rw [Category.assoc, hk]
      exact hl
    rw [el]
    infer_instance
  refine ⟨_, hu, ?_, _, he, hpar, asIso l, hl, _, hm, ?_⟩
  · rw [schemeStackMap_id_eq] at iso
    let π₁ : (schemeStack (Spec (.of H))).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor := schemeStackMap π
    let t₁ : (schemeStack T).toSchPseudofunctor ⟶ V.X.toSchPseudofunctor := t
    exact ⟨iso.some ≪≫ Bicategory.whiskerLeftIso π₁ (λ_ t₁)⟩
  · intro N Y embed v h cart
    rw [schemeStackMap_comp_eq]
    exact isTwoCartesian_vcomp_fiberwiseEquiv (schemeStackMap_isFiberwiseEquiv_of_isIso (asIso l)) cart

end HodgeAtoms.Stack

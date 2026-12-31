module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_functorial_map.chart_pairs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_functorial_map.chart_component

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

universe u

local notation "GradedChart" j:arg =>
  Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered (Scheme.Hom.ker j))

variable {U U' P P' : Scheme.{u}}
  {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {q : P' ⟶ P}
  [IsClosedImmersion i] [IsClosedImmersion i'] [Etale h] [Smooth q]
  (eq : i' ≫ q = h ≫ i)

set_option backward.isDefEq.respectTransparency false in
/-- The glued chart map `G' ⟶ G` over `q` between the schemes obtained by gluing the
associated graded affine charts of `i'` and `i`: on every chart pair it is the spectrum
of `Ideal.AssociatedGraded.map` of the ring map of `q`. -/
private theorem exists_beta_chartMap :
    ∃ β : (GradedChart i').glued ⟶ (GradedChart i).glued,
      β ≫ (GradedChart i).toBase = (GradedChart i').toBase ≫ q ∧
      ∀ (O : P.affineOpens) (O' : P'.affineOpens) (le : O'.1 ≤ q ⁻¹ᵁ O.1),
        (GradedChart i').cover.f O' ≫ β =
          Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map
            ((q.app O.1 ≫ P'.presheaf.map (homOfLE le).op).hom)
            (ideal_le_comap_pair eq O O' le))) ≫ (GradedChart i).cover.f O := by
  classical
  have hcomp0 : ∀ O'' : P'.AffineZariskiSite,
      ∃ comp : Spec (CommRingCat.of (i'.ker.ideal O'').AssociatedGraded) ⟶
          (GradedChart i).glued,
        ∀ (O : P.affineOpens) (O''' : P'.AffineZariskiSite) (k : O''' ⟶ O'')
          (h₂ : O'''.toOpens ≤ q ⁻¹ᵁ O.1),
          (GradedChart i').functor.map k ≫ comp =
            Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map
              ((q.app O.1 ≫ P'.presheaf.map (homOfLE h₂).op).hom)
              (ideal_le_comap_pair eq O O''' h₂))) ≫ (GradedChart i).cover.f O :=
    fun O'' => exists_chart_component eq ⟨O''.toOpens, O''.property⟩
  choose comp hcomp using hcomp0
  set β : (GradedChart i').glued ⟶ (GradedChart i).glued :=
    colimit.desc (GradedChart i').functor
      { pt := (GradedChart i).glued
        ι := { app := comp
               naturality := by
                 intro a b k
                 simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
                 exact chart_hom_ext_pair (q := q) (O' := ⟨a.toOpens, a.property⟩)
                   (fun O O''' k₁ h₂ => by
                     rw [←Category.assoc, ←Functor.map_comp, hcomp b O O''' (k₁ ≫ k) h₂,
                       hcomp a O O''' k₁ h₂]) } } with hβdef
  refine ⟨β, ?_, ?_⟩
  · apply colimit.hom_ext
    intro O''
    rw [colimit.ι_desc_assoc]
    have e1 : colimit.ι (GradedChart i').functor O'' ≫ (GradedChart i').toBase ≫ q =
        ((GradedChart i').natTrans.app O'' ≫
          (Scheme.AffineZariskiSite.directedCover P').f O'') ≫ q := by
      rw [←Category.assoc, (GradedChart i').ι_toBase]
    rw [e1]
    apply chart_hom_ext_pair (q := q) (O' := ⟨O''.toOpens, O''.property⟩)
    intro O O''' k₁ h₂
    calc (GradedChart i').functor.map k₁ ≫ (comp O'' ≫ (GradedChart i).toBase)
        = Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map
            ((q.app O.1 ≫ P'.presheaf.map (homOfLE h₂).op).hom)
            (ideal_le_comap_pair eq O O''' h₂))) ≫
          (GradedChart i).cover.f O ≫ (GradedChart i).toBase := by
          rw [←Category.assoc, hcomp O'' O O''' k₁ h₂, Category.assoc]
      _ = (GradedChart i').natTrans.app O''' ≫
            (Scheme.AffineZariskiSite.directedCover P').f O''' ≫ q :=
          chart_toBase_eq eq O O''' h₂
      _ = ((GradedChart i').natTrans.app O''' ≫
            (Scheme.AffineZariskiSite.directedCover P').f O''') ≫ q := by
          rw [Category.assoc]
      _ = (GradedChart i').functor.map k₁ ≫
            ((GradedChart i').natTrans.app O'' ≫
              (Scheme.AffineZariskiSite.directedCover P').f O'' ≫ q) := by
          have hn := (GradedChart i').natTrans.naturality k₁
          rw [Scheme.Cover.functorOfLocallyDirected_map] at hn
          have htrans : (Scheme.AffineZariskiSite.directedCover P').trans k₁ ≫
                (Scheme.AffineZariskiSite.directedCover P').f O'' =
              (Scheme.AffineZariskiSite.directedCover P').f O''' :=
            Scheme.Cover.trans_map _ k₁
          conv_lhs => rw [←htrans, ←Category.assoc, ←hn]
          rw [←Category.assoc, ←Category.assoc]
          rfl
  · intro O O' le
    have hβ : (GradedChart i').cover.f O' ≫ β = comp (O' : P'.AffineZariskiSite) := by
      rw [hβdef]
      simp only [Scheme.Cover.RelativeGluingData.cover_f, colimit.ι_desc]
    rw [hβ]
    have hcomp' := hcomp (O' : P'.AffineZariskiSite) O (O' : P'.AffineZariskiSite) (𝟙 _) le
    simpa using hcomp'

/-- The normal-cone comparison morphism `α : C' ⟶ h^* C` defined through the chosen
ambient-gluing isomorphisms and the glued chart map: on every affine chart pair it is
induced by `Spec` of `Ideal.AssociatedGraded.map`. -/
theorem exists_alpha_of_chart (eq : i' ≫ q = h ≫ i) :
    ∃ α : (Over.mk i'.normalConeToBase) ⟶ (Over.pullback h).obj (Over.mk i.normalConeToBase),
      ∀ (O : P.affineOpens) (O' : P'.affineOpens) (le : O'.1 ≤ q ⁻¹ᵁ O.1),
        let φ := (q.app O.1 ≫ P'.presheaf.map (homOfLE le).op).hom
        ∃ hφ : i.ker.ideal O ≤ (i'.ker.ideal O').comap φ,
          ∀ (T : Scheme.{u}) (c : T ⟶ i'.normalCone)
            (χ : T ⟶ Spec (CommRingCat.of (i'.ker.ideal O').AssociatedGraded)),
            c ≫ (HodgeAtoms.normalConeAmbientGluingIso i').hom.left ≫
              pullback.fst (GradedChart i').toBase i' = χ ≫ (GradedChart i').cover.f O' →
            c ≫ α.left ≫ pullback.fst i.normalConeToBase h ≫
              (HodgeAtoms.normalConeAmbientGluingIso i).hom.left ≫
              pullback.fst (GradedChart i).toBase i =
              χ ≫ Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map φ hφ)) ≫
                (GradedChart i).cover.f O := by
  obtain ⟨β, hβbase, hβchart⟩ := exists_beta_chartMap eq
  have hCi : i.normalConeToBase ≫ i =
      HodgeAtoms.normalConeAmbientComparison i ≫ (GradedChart i).toBase := by
    rw [← HodgeAtoms.normalConeAmbientGluingIso_spec i, Category.assoc,
      pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ i) (Over.w (HodgeAtoms.normalConeAmbientGluingIso i).hom)).symm
  have hCi' : i'.normalConeToBase ≫ i' =
      HodgeAtoms.normalConeAmbientComparison i' ≫ (GradedChart i').toBase := by
    rw [← HodgeAtoms.normalConeAmbientGluingIso_spec i', Category.assoc,
      pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ i') (Over.w (HodgeAtoms.normalConeAmbientGluingIso i').hom)).symm
  have hfst : IsIso (pullback.fst (GradedChart i).toBase i) := by
    have hm2 := (Classical.choose_spec (HodgeAtoms.normalConeAmbientComparison_spec i)).2.1
    rw [← hm2, ← Category.assoc]
    apply pullback_fst_iso_of_left_factors_mono
  haveI : IsIso (HodgeAtoms.normalConeAmbientComparison i) := by
    rw [← HodgeAtoms.normalConeAmbientGluingIso_spec i]
    infer_instance
  let a₁ : i'.normalCone ⟶ i.normalCone :=
    HodgeAtoms.normalConeAmbientComparison i' ≫ β ≫
      inv (HodgeAtoms.normalConeAmbientComparison i)
  have hkey : a₁ ≫ HodgeAtoms.normalConeAmbientComparison i =
      HodgeAtoms.normalConeAmbientComparison i' ≫ β := by
    simp only [a₁, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hbase : a₁ ≫ i.normalConeToBase = i'.normalConeToBase ≫ h := by
    apply (cancel_mono i).mp
    calc (a₁ ≫ i.normalConeToBase) ≫ i
        = a₁ ≫ (i.normalConeToBase ≫ i) := Category.assoc ..
      _ = a₁ ≫ (HodgeAtoms.normalConeAmbientComparison i ≫ (GradedChart i).toBase) := by
          rw [hCi]
      _ = (a₁ ≫ HodgeAtoms.normalConeAmbientComparison i) ≫ (GradedChart i).toBase :=
          (Category.assoc ..).symm
      _ = (HodgeAtoms.normalConeAmbientComparison i' ≫ β) ≫ (GradedChart i).toBase := by
          rw [hkey]
      _ = HodgeAtoms.normalConeAmbientComparison i' ≫ (β ≫ (GradedChart i).toBase) :=
          Category.assoc ..
      _ = HodgeAtoms.normalConeAmbientComparison i' ≫ ((GradedChart i').toBase ≫ q) := by
          rw [hβbase]
      _ = (HodgeAtoms.normalConeAmbientComparison i' ≫ (GradedChart i').toBase) ≫ q :=
          (Category.assoc ..).symm
      _ = (i'.normalConeToBase ≫ i') ≫ q := by rw [hCi']
      _ = (i'.normalConeToBase ≫ h) ≫ i :=
          (Category.assoc _ _ _).trans
            ((congrArg (i'.normalConeToBase ≫ ·) eq).trans
              (Category.assoc _ _ _).symm)
  let α : (Over.mk i'.normalConeToBase) ⟶ (Over.pullback h).obj (Over.mk i.normalConeToBase) :=
    Over.homMk (pullback.lift a₁ i'.normalConeToBase hbase) (by
      simp only [Over.pullback_obj_hom]
      simpa using pullback.lift_snd a₁ i'.normalConeToBase hbase)
  refine ⟨α, ?_⟩
  intro O O' le
  refine ⟨ideal_le_comap_pair eq O O' le, ?_⟩
  intro T c χ hc
  have hα : α.left ≫ pullback.fst i.normalConeToBase h = a₁ := by
    simp only [α, Over.homMk_left]
    exact pullback.lift_fst _ _ _
  have hgoal : c ≫ α.left ≫ pullback.fst i.normalConeToBase h ≫
      (HodgeAtoms.normalConeAmbientGluingIso i).hom.left ≫
      pullback.fst (GradedChart i).toBase i =
      c ≫ a₁ ≫ HodgeAtoms.normalConeAmbientComparison i := by
    rw [← Category.assoc (α.left), hα, HodgeAtoms.normalConeAmbientGluingIso_spec i]
  rw [hgoal]
  have step1 : c ≫ a₁ ≫ HodgeAtoms.normalConeAmbientComparison i =
      c ≫ HodgeAtoms.normalConeAmbientComparison i' ≫ β := by
    rw [hkey]
  have step2 : c ≫ HodgeAtoms.normalConeAmbientComparison i' ≫ β =
      c ≫ ((HodgeAtoms.normalConeAmbientGluingIso i').hom.left ≫
        pullback.fst (GradedChart i').toBase i') ≫ β := by
    rw [← HodgeAtoms.normalConeAmbientGluingIso_spec i']
  have step3 : c ≫ ((HodgeAtoms.normalConeAmbientGluingIso i').hom.left ≫
        pullback.fst (GradedChart i').toBase i') ≫ β =
      (χ ≫ (GradedChart i').cover.f O') ≫ β := by
    rw [← Category.assoc, hc]
  have step4 : (χ ≫ (GradedChart i').cover.f O') ≫ β =
      χ ≫ Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map
        ((q.app O.1 ≫ P'.presheaf.map (homOfLE le).op).hom)
        (ideal_le_comap_pair eq O O' le))) ≫
        (GradedChart i).cover.f O :=
    (Category.assoc _ _ _).trans (congrArg (χ ≫ ·) (hβchart O O' le))
  exact step1.trans (step2.trans (step3.trans step4))

end HodgeAtoms.Stack.SmoothAmbientConeGeometry

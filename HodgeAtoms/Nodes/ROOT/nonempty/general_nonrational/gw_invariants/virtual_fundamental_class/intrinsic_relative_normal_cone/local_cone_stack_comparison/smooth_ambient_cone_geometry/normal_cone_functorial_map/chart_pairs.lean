module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_functorial_map.chart_points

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

/-- On a pair of affine opens `O' ≤ q ⁻¹ᵁ O`, the ideal of `i` on `O` maps into the
ideal of `i'` on `O'` under the ring map of `q`. -/
theorem ideal_le_comap_pair (eq : i' ≫ q = h ≫ i) (O : P.affineOpens) (O' : P'.affineOpens)
    (le : O'.1 ≤ q ⁻¹ᵁ O.1) :
    i.ker.ideal O ≤ (i'.ker.ideal O').comap
      ((q.app O.1 ≫ P'.presheaf.map (homOfLE le).op).hom) := by
  intro x hx
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at hx
  rw [Ideal.mem_comap, Scheme.Hom.ker_apply, RingHom.mem_ker]
  have e1 : (q.app O.1 ≫ P'.presheaf.map (homOfLE le).op) = q.appLE O.1 O'.1 le := rfl
  have e2 : i'.app O'.1 = i'.appLE O'.1 (i' ⁻¹ᵁ O'.1) le_rfl :=
    (Scheme.Hom.appLE_eq_app i').symm
  rw [← CommRingCat.comp_apply, e1, e2, Scheme.Hom.appLE_comp_appLE]
  simp only [eq]
  rw [← Scheme.Hom.appLE_comp_appLE h i O.1 (i ⁻¹ᵁ O.1) (i' ⁻¹ᵁ O'.1) le_rfl
    (le_trans (i'.preimage_mono le)
      (le_of_eq (congrArg (fun f : U' ⟶ P => f ⁻¹ᵁ O.1) eq)))]
  have hi : ∀ (W : U.Opens) (eW : W ≤ i ⁻¹ᵁ O.1), (i.appLE O.1 W eW).hom x = 0 := by
    intro W eW
    show ((i.app O.1) ≫ (U.presheaf.map (homOfLE eW).op)).hom x = 0
    rw [CommRingCat.comp_apply, hx, map_zero]
  show (h.appLE _ _ _).hom ((i.appLE _ _ _).hom x) = 0
  rw [hi]
  exact map_zero _

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a chart map in the source chart `P'` corresponds, under
`Ideal.AssociatedGraded.map`, to restricting the chart over `P`. -/
theorem specMap_grMap_restr_source (O : P.affineOpens) {O₁'' O'' : P'.AffineZariskiSite}
    (k₁ : O'' ⟶ O₁'') (le₁ : O₁''.toOpens ≤ q ⁻¹ᵁ O.1) (le : O''.toOpens ≤ q ⁻¹ᵁ O.1) :
    (GradedChart i').functor.map k₁ ≫
      (Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map
        ((q.app O.1 ≫ P'.presheaf.map (homOfLE le₁).op).hom)
        (ideal_le_comap_pair eq O O₁'' le₁))) :
        Spec (CommRingCat.of (i'.ker.ideal O₁'').AssociatedGraded) ⟶
          Spec (CommRingCat.of (i.ker.ideal O).AssociatedGraded)) =
      (Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map
        ((q.app O.1 ≫ P'.presheaf.map (homOfLE le).op).hom)
        (ideal_le_comap_pair eq O O'' le))) :
        Spec (CommRingCat.of (i'.ker.ideal O'').AssociatedGraded) ⟶
          Spec (CommRingCat.of (i.ker.ideal O).AssociatedGraded)) := by
  obtain ⟨hr, hfun⟩ := functor_map_homOfLE i'.ker k₁
  have hle1 : O''.toOpens ≤ O₁''.toOpens := Scheme.AffineZariskiSite.toOpens_mono (leOfHom k₁)
  have hring : ((P'.presheaf.map (homOfLE hle1).op).hom).comp
        ((q.app O.1 ≫ P'.presheaf.map (homOfLE le₁).op).hom) =
      (q.app O.1 ≫ P'.presheaf.map (homOfLE le).op).hom := by
    apply RingHom.ext
    intro r
    simp only [RingHom.comp_apply, ←CommRingCat.comp_apply]
    rw [Category.assoc, ←Functor.map_comp,
      show (homOfLE le₁).op ≫ (homOfLE hle1).op = (homOfLE le).op from Subsingleton.elim _ _]
  rw [hfun, ← Spec.map_comp]
  congr 1
  rw [←CommRingCat.ofHom_comp]
  rw [Ideal.AssociatedGraded.map_comp _ _ hr (ideal_le_comap_pair eq O O₁'' le₁)
    (by rw [hring]; exact ideal_le_comap_pair eq O O'' le)]
  simp only [hring]

/-- The ring map of `q` on a smaller affine chart of `P` followed by the
associated graded map is the ring map of `q` on the larger chart. -/
theorem grMap_comp_restr_ring {O O₁ : P.affineOpens} (hO : O.1 ≤ O₁.1)
    {O'' : P'.AffineZariskiSite} (le₁ : O''.toOpens ≤ q ⁻¹ᵁ O₁.1)
    (le : O''.toOpens ≤ q ⁻¹ᵁ O.1) :
    ((q.app O.1 ≫ P'.presheaf.map (homOfLE le).op).hom).comp
        ((P.presheaf.map (homOfLE hO).op).hom) =
      (q.app O₁.1 ≫ P'.presheaf.map (homOfLE le₁).op).hom := by
  have hcat : (P.presheaf.map (homOfLE hO).op ≫
        (q.app O.1 ≫ P'.presheaf.map (homOfLE le).op)) =
      (q.app O₁.1 ≫ P'.presheaf.map (homOfLE le₁).op) := by
    rw [←Category.assoc, q.naturality, Category.assoc, ←Functor.map_comp]
    congr 2
  exact congrArg CommRingCat.Hom.hom hcat

/-- The chart map of `Ideal.AssociatedGraded.map` over `q` commutes with the
structure maps to the ambient schemes: after the chart map, the base point in
`P` is the image under `q` of the base point in `P'`. -/
theorem chart_toBase_eq (O : P.affineOpens) (O'' : P'.AffineZariskiSite)
    (le : O''.toOpens ≤ q ⁻¹ᵁ O.1) :
    (Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map
        ((q.app O.1 ≫ P'.presheaf.map (homOfLE le).op).hom)
        (ideal_le_comap_pair eq O O'' le))) :
        Spec (CommRingCat.of (i'.ker.ideal O'').AssociatedGraded) ⟶
          Spec (CommRingCat.of (i.ker.ideal O).AssociatedGraded)) ≫
      (GradedChart i).cover.f O ≫ (GradedChart i).toBase =
    ((GradedChart i').natTrans.app O'' ≫
      (Scheme.AffineZariskiSite.directedCover P').f O'') ≫ q := by
  have hspec := IsAffineOpen.SpecMap_appLE_fromSpec q O.property O''.property le
  set F : Spec (CommRingCat.of (i'.ker.ideal O'').AssociatedGraded) ⟶
      Spec (CommRingCat.of (i.ker.ideal O).AssociatedGraded) :=
    Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map
      ((q.app O.1 ≫ P'.presheaf.map (homOfLE le).op).hom)
      (ideal_le_comap_pair eq O O'' le))) with hF
  have e1 : (GradedChart i).cover.f O ≫ (GradedChart i).toBase =
      (GradedChart i).natTrans.app O ≫ (Scheme.AffineZariskiSite.directedCover P).f O :=
    (GradedChart i).ι_toBase O
  have h1 : F ≫ (GradedChart i).cover.f O ≫ (GradedChart i).toBase =
      F ≫ (Spec.map (CommRingCat.ofHom (algebraMap Γ(P, O.1)
        (i.ker.ideal O).AssociatedGraded)) ≫ O.property.fromSpec) :=
    (congrArg (fun t => F ≫ t) e1).trans
      (congrArg (fun t => F ≫ t) (natTrans_app_f i.ker (O : P.AffineZariskiSite)))
  have h2 : F ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(P, O.1)
        (i.ker.ideal O).AssociatedGraded)) =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(P', O''.toOpens)
        (i'.ker.ideal ⟨O''.toOpens, O''.property⟩).AssociatedGraded)) ≫
      Spec.map (q.appLE O.1 O''.toOpens le) := by
    rw [hF, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact Ideal.AssociatedGraded.map_algebraMap _ _ r
  conv_lhs =>
    rw [h1, ← Category.assoc, h2, Category.assoc, hspec, ← Category.assoc]
  refine congrArg (fun t => t ≫ q) ?_
  exact (natTrans_app_f i'.ker O'').symm

end HodgeAtoms.Stack.SmoothAmbientConeGeometry

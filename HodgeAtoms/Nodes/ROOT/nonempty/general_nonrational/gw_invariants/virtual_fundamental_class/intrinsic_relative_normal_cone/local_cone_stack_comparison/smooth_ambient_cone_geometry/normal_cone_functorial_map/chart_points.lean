module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Gluing

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

universe u

local notation "GradedChart" j:arg =>
  Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered (Scheme.Hom.ker j))

/-- The restriction map between associated graded charts in the glued scheme is the
spectrum of `Ideal.AssociatedGraded.map` of the restriction ring homomorphism. -/
theorem functor_map_homOfLE {P : Scheme.{u}} (I : P.IdealSheafData)
    {O'' O' : P.AffineZariskiSite} (k : O'' ⟶ O') :
    ∃ hφ : I.ideal O' ≤ (I.ideal O'').comap
        (P.presheaf.map (homOfLE (Scheme.AffineZariskiSite.toOpens_mono (leOfHom k))).op).hom,
      (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered I)).functor.map k =
        Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map
          (P.presheaf.map (homOfLE (Scheme.AffineZariskiSite.toOpens_mono (leOfHom k))).op).hom
          hφ)) := by
  exact ⟨Ideal.map_le_iff_le_comap.mp (le_of_eq (I.map_ideal
    (Scheme.AffineZariskiSite.toOpens_mono (leOfHom k)))), rfl⟩

variable {U U' P P' : Scheme.{u}}
  {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {q : P' ⟶ P}
  [IsClosedImmersion i] [IsClosedImmersion i'] [Etale h] [Smooth q]

/-- Every point of `P'` has a basic open neighbourhood inside any given open
neighbourhood, basic in a prescribed affine open chart. -/
theorem exists_basicOpen_le_site (x : P') (O' : P'.affineOpens) (hx : x ∈ O'.1)
    (U : P'.Opens) (hxU : x ∈ U) :
    ∃ (O'' : P'.AffineZariskiSite) (k : O'' ⟶ (O' : P'.AffineZariskiSite)),
      x ∈ O''.toOpens ∧ O''.toOpens ≤ U := by
  obtain ⟨f, hf₁, hf₂⟩ := O'.2.exists_basicOpen_le ⟨x, hxU⟩ hx
  exact ⟨Scheme.AffineZariskiSite.basicOpen (O' : P'.AffineZariskiSite) f, ⟨f, rfl⟩, hf₂, hf₁⟩

/-- The structure point of a point of an associated graded chart lies in the chart's
ambient open. -/
theorem toBase_cover_mem (O' : P'.affineOpens)
    (z : Spec (CommRingCat.of (i'.ker.ideal O').AssociatedGraded)) :
    (GradedChart i').toBase ((GradedChart i').cover.f O' z) ∈ O'.1 := by
  have h2 := congrArg
    (fun f : Spec (CommRingCat.of (i'.ker.ideal O').AssociatedGraded) ⟶ P' => f z)
    (Scheme.AffineZariskiSite.relativeGluingData_cover_f_toBase
      (gradedStructureMap_coequifibered i'.ker) (O' : P'.AffineZariskiSite))
  refine h2.symm ▸ ?_
  exact (O'.2.isoSpec.inv _).2

/-- A point of an associated graded chart whose structure point lies in a smaller
basic chart comes from that smaller chart. -/
theorem exists_preimage_chart {O' O'' : P'.AffineZariskiSite} (k : O'' ⟶ O')
    (z : Spec (CommRingCat.of (i'.ker.ideal O').AssociatedGraded))
    (hz : (GradedChart i').toBase ((GradedChart i').cover.f O' z) ∈ O''.toOpens) :
    ∃ w : Spec (CommRingCat.of (i'.ker.ideal O'').AssociatedGraded),
      (GradedChart i').functor.map k w = z := by
  have hval : ((GradedChart i').natTrans.app O' z).val =
      (GradedChart i').toBase ((GradedChart i').cover.f O' z) := by
    have h2 := congrArg
      (fun f : Spec (CommRingCat.of (i'.ker.ideal O').AssociatedGraded) ⟶ P' => f z)
      ((GradedChart i').ι_toBase O')
    simp only [Scheme.Hom.comp_apply, Scheme.Cover.RelativeGluingData.cover_f,
      Scheme.Opens.ι_apply] at h2
    exact h2.symm
  obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback
    ((GradedChart i').equifibered k) z
    (⟨(GradedChart i').toBase ((GradedChart i').cover.f O' z), hz⟩ :
      ↥((Scheme.AffineZariskiSite.directedCover P').functorOfLocallyDirected.obj O'')) (by
      apply Subtype.ext
      have htrans : (((Scheme.AffineZariskiSite.directedCover P').trans k)
            ⟨(GradedChart i').toBase ((GradedChart i').cover.f O' z), hz⟩).val =
          (GradedChart i').toBase ((GradedChart i').cover.f O' z) := by
        have h := congrArg
          (fun f : (O''.toOpens.toScheme : Scheme.{u}) ⟶ P' =>
            f ⟨(GradedChart i').toBase ((GradedChart i').cover.f O' z), hz⟩)
          (Scheme.Cover.trans_map (Scheme.AffineZariskiSite.directedCover P') k)
        exact h
      rw [Scheme.Cover.functorOfLocallyDirected_map]
      exact hval.trans htrans.symm)
  exact ⟨w, hw⟩

/-- Two morphisms out of an associated graded chart agree if they agree after
restriction to every basic subchart sitting over an affine open of the ambient
scheme. -/
theorem chart_hom_ext_pair {O' : P'.affineOpens} {Y : Scheme.{u}}
    {f g : Spec (CommRingCat.of (i'.ker.ideal O').AssociatedGraded) ⟶ Y}
    (h : ∀ (O : P.affineOpens) (O'' : P'.AffineZariskiSite) (k : O'' ⟶ (O' : P'.AffineZariskiSite))
      (h₂ : O''.toOpens ≤ q ⁻¹ᵁ O.1),
      (GradedChart i').functor.map k ≫ f =
        (GradedChart i').functor.map k ≫ g) : f = g := by
  apply Scheme.hom_ext_of_forall
  intro z
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : P.Opens))
    (x := q ((GradedChart i').toBase ((GradedChart i').cover.f O' z))) (by simp)
  obtain ⟨O'', k, hxO'', hO''le⟩ := exists_basicOpen_le_site
    ((GradedChart i').toBase ((GradedChart i').cover.f O' z)) O'
    (toBase_cover_mem O' z) (q ⁻¹ᵁ V) hxV
  obtain ⟨w, hw⟩ := exists_preimage_chart k z hxO''
  haveI : IsOpenImmersion ((GradedChart i').functor.map k) := by
    apply MorphismProperty.of_isPullback ((GradedChart i').equifibered k).flip
    exact Scheme.Cover.property_trans (Scheme.AffineZariskiSite.directedCover P') k
  refine ⟨((GradedChart i').functor.map k).opensRange, ⟨w, hw⟩, ?_⟩
  apply (cancel_epi ((GradedChart i').functor.map k).isoOpensRange.hom).mp
  calc ((GradedChart i').functor.map k).isoOpensRange.hom ≫
        (((GradedChart i').functor.map k).opensRange.ι ≫ f)
      = (((GradedChart i').functor.map k).isoOpensRange.hom ≫
          ((GradedChart i').functor.map k).opensRange.ι) ≫ f := (Category.assoc ..).symm
    _ = ((GradedChart i').functor.map k) ≫ f :=
        congrArg (· ≫ f) (Scheme.Hom.isoOpensRange_hom_ι _)
    _ = ((GradedChart i').functor.map k) ≫ g := h ⟨V, hV⟩ O'' k hO''le
    _ = (((GradedChart i').functor.map k).isoOpensRange.hom ≫
          ((GradedChart i').functor.map k).opensRange.ι) ≫ g :=
        (congrArg (· ≫ g) (Scheme.Hom.isoOpensRange_hom_ι _).symm)
    _ = ((GradedChart i').functor.map k).isoOpensRange.hom ≫
          (((GradedChart i').functor.map k).opensRange.ι ≫ g) := Category.assoc ..

/-- The natural transformation component of the graded gluing data, followed by
the open inclusion, is the spectrum of the algebra map to the associated graded
ring followed by the canonical map from that spectrum to the ambient scheme. -/
theorem natTrans_app_f {X : Scheme.{u}} (I : X.IdealSheafData) (W : X.AffineZariskiSite) :
    (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered I)).natTrans.app W ≫
      (Scheme.AffineZariskiSite.directedCover X).f W =
    Spec.map (CommRingCat.ofHom (algebraMap Γ(X, W.toOpens)
      (I.ideal ⟨W.toOpens, W.property⟩).AssociatedGraded)) ≫ W.property.fromSpec := by
  have happ : (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered I)).natTrans.app W =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, W.toOpens)
        (I.ideal ⟨W.toOpens, W.property⟩).AssociatedGraded)) ≫ W.property.isoSpec.inv := by
    simp only [Scheme.AffineZariskiSite.relativeGluingData, CategoryTheory.NatTrans.comp_app,
      CategoryTheory.Functor.whiskerRight, CategoryTheory.NatTrans.rightOp_app,
      CategoryTheory.Functor.whiskerLeft_app, CategoryTheory.Functor.op_obj,
      Scheme.AffineZariskiSite.restrictIsoSpec_inv_app, gradedStructureMap,
      affineZariskiSiteToInducedOpens]
    rfl
  exact (congrArg (· ≫ (Scheme.AffineZariskiSite.directedCover X).f W) happ).trans
    ((Category.assoc _ _ _).trans
      (congrArg _ (rfl : W.property.isoSpec.inv ≫
        (Scheme.AffineZariskiSite.directedCover X).f W = W.property.fromSpec)))

end HodgeAtoms.Stack.SmoothAmbientConeGeometry

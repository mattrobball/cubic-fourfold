module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_triangles
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_affine_level_etale_split_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

local notation "SmallRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
set_option quotPrecheck false in
local notation "CechDiagram" X:arg hS:arg f:arg hf:arg a:arg =>
  strictifyRepresentedDiagram
    (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)
set_option quotPrecheck false in
local notation "TotalRing" X:arg hS:arg f:arg hf:arg a:arg =>
  SimplicialSpaceEtaleSite.structureSheaf (CechDiagram X hS f hf a)

/-- Affine-chart form of levelwise degree-zero descent along the smooth Čech augmentation,
composite counit form: for every index `n` and every affine étale object `V` of the `n`-th level
algebraic space, the section map of the composite geometric/scalar-extension counit at the
corresponding object of the total site is an isomorphism, for every quasi-coherent module sheaf
`N` on the total site. -/
@[blueprint "relative_cech_descent_module_counit_affine_levelwise"]
theorem relativeCechDescentModuleCounitAffineLevelwise
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))
    (hN : SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a)) N) :
    ∀ (n : SemiSimplexCategoryᵒᵖ)
      (V : AlgebraicSpaceEtaleObject
        (ofAlgSpace ((CechDiagram X hS f hf a).obj n)).toSchPseudofunctor),
      IsAffineEtaleObject V →
      IsIso (((modulePullbackCompAdjunction (SmallRing X)
        (TotalRing X hS f hf a) (relativeCotangentAugmentation hS f hf a hX)).counit.app N).val.app
          (op ((SimplicialSpaceEtaleSite.degreeInclusion (CechDiagram X hS f hf a) n).obj V))) := by
  intro n V hV
  let D := CechDiagram X hS f hf a
  let I := SimplicialSpaceEtaleSite.degreeInclusion D n
  let c := (modulePullbackCompAdjunction (SmallRing X)
    (TotalRing X hS f hf a) (relativeCotangentAugmentation hS f hf a hX)).counit.app N
  let B := (ofAlgSpace (D.obj n)).toSchPseudofunctor
  let F := SheafOfModules.toSheaf.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)) ⋙
    sheafCompose (SimplicialSpaceEtaleSite.topology D) (forget AddCommGrpCat.{u + 1})
  let ψ := Functor.whiskerLeft I.op (F.map c).hom
  -- At a chart admitting a split lift, the counit section map is bijective.
  have hbij_split : ∀ (Y : AlgebraicSpaceEtaleObject B)
      (U0 : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
      (p : relativeCechEtaleLift hS f hf a (I.obj Y) U0)
      (σ : U0.V ⟶ (I.obj Y).obj.left) (hσ : σ ≫ p.liftedMap = 𝟙 U0.V),
      Function.Bijective (ψ.app (op Y)) := by
    intro Y U0 p σ hσ
    have := relativeCechCounitSectionBijectiveOfSplitChart hS f hf a hX N hN U0 (I.obj Y) p σ hσ
    exact ConcreteCategory.bijective_of_isIso (c.val.app (op (I.obj Y)))
  -- Injectivity along a covering family where the map is injective at each member,
  -- by separatedness of the source presheaf.
  have hinj_of_cover_inj : ∀ {P Q : (AlgebraicSpaceEtaleObject B)ᵒᵖ ⥤ Type (u + 1)}
      (φ : P ⟶ Q) (hφP : Presheaf.IsSheaf (etaleTopology B) P)
      {Y : AlgebraicSpaceEtaleObject B} {ι : Type u}
      {Wf : ι → AlgebraicSpaceEtaleObject B} {bf : ∀ i, Wf i ⟶ Y}
      (hTmem : Sieve.ofArrows Wf bf ∈ etaleTopology B Y)
      (hinj : ∀ i, Function.Injective (φ.app (op (Wf i)))),
      Function.Injective (φ.app (op Y)) := by
    intro P Q φ hφP Y ι Wf bf hTmem hinj x x' hxx
    have hp : Presieve.IsSheafFor P (Sieve.ofArrows Wf bf).arrows :=
      (isSheaf_iff_isSheaf_of_type _ _).mp hφP _ hTmem
    apply hp.isSeparatedFor.ext
    intro W i hi
    obtain ⟨j, hc, rfl⟩ := (Sieve.mem_ofArrows_iff Wf bf i).mp hi
    simp only [op_comp, Functor.map_comp_apply]
    congr 1
    exact (hinj j) (by rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hxx])
  -- Injectivity at every affine object: cover it by a split refinement.
  have hinj_affine : ∀ Y : AlgebraicSpaceEtaleObject B, IsAffineEtaleObject Y →
      Function.Injective (ψ.app (op Y)) := by
    intro Y hY
    obtain ⟨ι, Wf, bf, hcov, hLift⟩ :=
      relativeCechAffineLevelEtaleSplitRefinement hS f hf a hX n Y hY
    have hTmem : Sieve.ofArrows Wf bf ∈
        etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor Y := by
      rw [etaleTopology, Precoverage.mem_toGrothendieck_iff]
      exact Precoverage.Saturate.of Y (Presieve.ofArrows Wf bf) hcov
    have hbij : ∀ i, Function.Bijective (ψ.app (op (Wf i))) := by
      intro i
      obtain ⟨U0, p, σ, hσ⟩ := hLift i
      exact hbij_split (Wf i) U0 p σ hσ
    exact hinj_of_cover_inj ψ (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf D n _) hTmem (fun i ↦ (hbij i).1)
  -- Injectivity at every object: cover it by affine étale objects (the sieve they
  -- generate is covering) and use separatedness again.
  have hinj_of_affine_inj : ∀ {P Q : (AlgebraicSpaceEtaleObject B)ᵒᵖ ⥤ Type (u + 1)}
      (φ : P ⟶ Q) (hφP : Presheaf.IsSheaf (etaleTopology B) P)
      (hinjAff : ∀ Y : AlgebraicSpaceEtaleObject B, IsAffineEtaleObject Y →
        Function.Injective (φ.app (op Y)))
      (Z : AlgebraicSpaceEtaleObject B), Function.Injective (φ.app (op Z)) := by
    intro P Q φ hφP hinjAff Z x x' hxx
    let R (U : AlgebraicSpaceEtaleObject B) : Presieve U := fun {W} _ ↦ IsAffineEtaleObject W
    have hp : Presieve.IsSheafFor P (R Z) :=
      (Presieve.isSheafFor_iff_generate _).mpr
        ((isSheaf_iff_isSheaf_of_type _ _).mp hφP _ (affineEtale_coversByProperty B Z))
    apply hp.isSeparatedFor.ext
    intro W i hi
    exact (hinjAff W hi) (by rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hxx])
  have hinj_all : ∀ Z : AlgebraicSpaceEtaleObject B, Function.Injective (ψ.app (op Z)) :=
    fun Z ↦ hinj_of_affine_inj ψ (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf D n _)
      hinj_affine Z
  -- Bijectivity at V: injectivity from above, surjectivity by gluing lifts over the
  -- split refinement family of V. Compatibility is checked at an arbitrary common
  -- refinement object Z, where the map is injective by `hinj_all`.
  obtain ⟨ι, Wf, bf, hcov, hLift⟩ :=
    relativeCechAffineLevelEtaleSplitRefinement hS f hf a hX n V hV
  have hTmem : Sieve.ofArrows Wf bf ∈
      etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor V := by
    rw [etaleTopology, Precoverage.mem_toGrothendieck_iff]
    exact Precoverage.Saturate.of V (Presieve.ofArrows Wf bf) hcov
  have hbij : ∀ i, Function.Bijective (ψ.app (op (Wf i))) := by
    intro i
    obtain ⟨U0, p, σ, hσ⟩ := hLift i
    exact hbij_split (Wf i) U0 p σ hσ
  have glue : ∀ {P Q : (AlgebraicSpaceEtaleObject B)ᵒᵖ ⥤ Type (u + 1)} (φ : P ⟶ Q)
      (hφP : Presheaf.IsSheaf (etaleTopology B) P)
      (hφQ : Presheaf.IsSheaf (etaleTopology B) Q)
      (hinj : ∀ Z : AlgebraicSpaceEtaleObject B, Function.Injective (φ.app (op Z)))
      (hbijWf : ∀ i, Function.Bijective (φ.app (op (Wf i)))),
      Function.Bijective (φ.app (op V)) := by
    intro P Q φ hφP hφQ hinj hbijWf
    have hp : Presieve.IsSheafFor P (Presieve.ofArrows Wf bf) :=
      (Presieve.isSheafFor_iff_generate _).mpr
        ((isSheaf_iff_isSheaf_of_type _ _).mp hφP _ hTmem)
    have hq : Presieve.IsSheafFor Q (Presieve.ofArrows Wf bf) :=
      (Presieve.isSheafFor_iff_generate _).mpr
        ((isSheaf_iff_isSheaf_of_type _ _).mp hφQ _ hTmem)
    refine ⟨hinj V, fun y ↦ ?_⟩
    choose x hx using fun i ↦ (hbijWf i).2 (Q.map (bf i).op y)
    let t : Presieve.FamilyOfElements P (Presieve.ofArrows Wf bf) := fun {W} i hi ↦
      P.map (eqToHom hi.obj_idx.symm).op (x hi.idx)
    have key : ∀ {W : AlgebraicSpaceEtaleObject B} (i : W ⟶ V)
        (hi : Presieve.ofArrows Wf bf i), φ.app (op W) (t i hi) = Q.map i.op y := by
      intro W i hi
      have h1 : φ.app (op W) (t i hi) =
          Q.map (eqToHom hi.obj_idx.symm).op (φ.app (op (Wf hi.idx)) (x hi.idx)) :=
        NatTrans.naturality_apply φ (eqToHom hi.obj_idx.symm).op (x hi.idx)
      rw [h1, hx hi.idx, ← Functor.map_comp_apply, ← op_comp,
        ← Presieve.ofArrows.eq_eqToHom_comp_hom_idx hi]
    have ht : t.Compatible := by
      intro U W Z g k i j hi hj comm
      apply hinj Z
      have e1 : φ.app (op Z) (P.map g.op (t i hi)) = Q.map g.op (Q.map i.op y) := by
        rw [NatTrans.naturality_apply, key i hi]
      have e2 : φ.app (op Z) (P.map k.op (t j hj)) = Q.map k.op (Q.map j.op y) := by
        rw [NatTrans.naturality_apply, key j hj]
      rw [e1, e2, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, comm]
    obtain ⟨z, hz, _⟩ := hp t ht
    refine ⟨z, ?_⟩
    apply hq.isSeparatedFor.ext
    intro W i hi
    rw [← NatTrans.naturality_apply, hz i hi]
    exact key i hi
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact glue ψ (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf D n _) (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf D n _) hinj_all hbij

end HodgeAtoms.Stack
